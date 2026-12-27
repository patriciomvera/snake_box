import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s25788 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 140754334580840) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 8560289158177139441734) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 119861129461846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078722576) (lf 17180082196) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1974385)) (node (node (lf 84023517546404981246148614) (lf 16912539772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 124803965648908) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509769) (lf 1044917583902015510) (lf 123709622509769) (lf 123709622509769)) (lf 17248886969)) (node (node (lf 122606352326807) (lf 8855274911780210950174) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548469) (lf 140754334040102) (lf 1548469) (lf 1548469)) (node (lf 9371954918371161194654) (lf 1153022670817132582) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 119858981978166) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1044912086343876620) (lf 13490512069) (lf 13490512069)) (lf 1958125)) (node (node (lf 13758505101) (lf 963857190736281630) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 139653010145376) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 1044938474622779412) (lf 1744981) (lf 1744981)) (lf 1153054011597586608)) (node (node (lf 2214797333) (lf 1144026464464650316) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841255) (lf 138004279394324) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 140750105313306) (lf 122610245066955) (lf 122610245066955)) (lf 2056379)) (node (node (lf 1297089471455674384) (lf 8043744273325080887326) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 140200551866551) (lf 882808887701962812) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958062240) (lf 1153025970023153712) (lf 123709958062240) (lf 123709958062240)) (lf 3162395))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 125356808634426) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 140747018027022) (lf 1679437) (lf 1679437)) (lf 7584194661)) (node (node (lf 1140973581) (lf 1008905279020367879) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 9298140910026889052236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641470535) (lf 720658405899059222) (lf 52232641470535) (lf 52232641470535)) (lf 1859763)) (node (node (lf 10404369013426501148682) (lf 1144031962157006934) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1405154423445192728) (lf 138001460477978) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1567305452923551820) (lf 8560081971703559094304) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 141304358887615)) (node (node (lf 8338730055520019054755) (lf 8264961095818015064110) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 140754334236734) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1153049060304551992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211559))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 15906349221) (lf 9372026955618059157562) (lf 15906349221) (lf 15906349221)) (node (lf 16040845511) (lf 1044913185855504398) (lf 16040845511) (lf 16040845511)) (lf 7584211047)) (node (node (lf 1204243) (lf 1144016568860000314) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9372081014206750490710) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 6493992586751244533782) (lf 135804653068439) (lf 135804653068439)) (lf 2023655)) (node (node (lf 34636831121423) (lf 1144037459580928096) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 1022420480512458788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862875) (lf 8560262115688654241824) (lf 140202833862875) (lf 140202833862875)) (lf 3195139)) (node (node (lf 88858040197222780681601030) (lf 8043744282121173909550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 138003205521488) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 140750239694910) (lf 128108608413863) (lf 128108608413863)) (lf 3227961)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 8265105214304626065460) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1044912086343385100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 1044953867785797712) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 138552827412566) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 792723697592205332) (lf 6107603027) (lf 6107603027)) (lf 141303419363561)) (node (node (lf 118209782145171) (lf 17046757502) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 140752723230734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493385) (lf 1153043560464629782) (lf 123709622493385) (lf 123709622493385)) (lf 140753999036600)) (node (node (lf 105014031999119) (lf 119857371365406) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 140754334122032) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 8560181054193896308774) (lf 53332690018385) (lf 53332690018385)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3293529) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 139650191573046) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1044913185855012878) (lf 15638012101) (lf 15638012101)) (lf 1941675)) (node (node (lf 9961376916589078724614) (lf 1035914784640122910) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62125695688745) (lf 139653412798566) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704818709) (lf 1044939574134423572) (lf 5704818709) (lf 5704818709)) (lf 974931)) (node (node (lf 5972959257) (lf 1035944471454072916) (lf 5972959257) (lf 5972959257)) (node (lf 135802505322647) (lf 1022420479572934678) (lf 135802505322647) (lf 135802505322647)) (node (lf 137453652033738) (lf 17180524570) (lf 137453652033738) (lf 137453652033738)) (lf 1153060609606910140)) (node (node (lf 10805829777) (lf 8265123216608507674654) (lf 10805829777) (lf 10805829777)) (node (lf 105015642808479) (lf 103360737443900) (lf 105015642808479) (lf 105015642808479)) (node (lf 1859683) (lf 1153040263674527792) (lf 1859683) (lf 1859683)) (lf 3490079))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 12685025451) (lf 139650460008506) (lf 12685025451) (lf 12685025451)) (node (lf 5436448781) (lf 1153012773601722382) (lf 5436448781) (lf 5436448781)) (lf 7315693645)) (node (node (lf 2214731789) (lf 963870384741597238) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 9298239989218691383372) (lf 3557187619) (lf 3557187619)) (node (lf 122610110882003) (lf 882787994900316182) (lf 122610110882003) (lf 122610110882003)) (lf 8389566549)) (node (node (lf 1540256) (lf 1026940570868416602) (lf 1540256) (lf 1540256)) (node (lf 12416639157) (lf 846764697520144416) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 7010609512704666730528) (lf 69825498701915) (lf 69825498701915)) (lf 9445881521099734106302)) (node (node (lf 10773132748219717271556) (lf 8264979110216524578862) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161600707) (lf 1022435875822960708) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040516) (lf 8191210156016643063868) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457327))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 1062952877965000868) (lf 119860458373196) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130856783528134) (lf 792716001010696212) (lf 130856783528134) (lf 130856783528134)) (lf 7449927727)) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9298194960918998990938) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1153018271696814102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 34636696870935) (lf 1144040758115811430) (lf 34636696870935) (lf 34636696870935)) (node (lf 1126004373065261234) (lf 137999715794980) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17114603743) (lf 6936804524210208047140) (lf 17114603743) (lf 17114603743)) (lf 3178761)) (node (node (lf 100616656707747) (lf 9372026949020989390894) (lf 100616656707747) (lf 100616656707747)) (node (lf 8412634141899923931268) (lf 138004279394384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 1153049060707205182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 9371927873127721943092) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 1153018271025725452) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 1153049062452035672) (lf 892971) (lf 892971))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 126458467762266) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916739) (lf 1044926379994693652) (lf 14295916739) (lf 14295916739)) (lf 132507057856689)) (node (node (lf 7896026202252887867526) (lf 981896877879017548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 103360737280020) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 855771894291628058) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 855771900802154638) (lf 139648580960286) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216705583) (lf 1130507972423172152) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288929) (lf 1153043561538371622) (lf 6510288929) (lf 6510288929)) (lf 3293461))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 8855464076158700388406) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 7010438366023221690382) (lf 13758980291) (lf 13758980291)) (lf 1958059)) (node (node (lf 10671497359) (lf 1144001175831429150) (lf 10671497359) (lf 10671497359)) (node (lf 1369155862660448272) (lf 8043735291414593568844) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14497259730) (lf 118753162035220) (lf 14497259730) (lf 14497259730)) (lf 2056439)) (node (node (lf 14563877015) (lf 1144030862511161428) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 137998776270870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402715) (lf 140753058463770) (lf 8389402715) (lf 8389402715)) (lf 14093884496544902529118)) (node (node (lf 1008894837821472912) (lf 9298167906335885885470) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 860289795624386718) (lf 1044959920737026108) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 811043) (lf 855785089639366712) (lf 811043) (lf 811043)) (lf 3277089))) (node (node (node (lf 335889) (lf 3424615) (lf 335889) (lf 335889)) (node (lf 12684976269) (lf 9298113878533520130106) (lf 12684976269) (lf 12684976269)) (node (lf 129756131049668) (lf 1153022669206519822) (lf 129756131049668) (lf 129756131049668)) (lf 16175177933)) (node (node (lf 5436088337) (lf 1080963975053443126) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 9298167936022699835476) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 140747554897942) (lf 135804653084887) (lf 135804653084887)) (lf 7852433461)) (node (node (lf 1302559) (lf 1135026961925505114) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1022435873407041568) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 8191210140623480274976) (lf 69825498701855) (lf 69825498701855)) (lf 17249067261)) (node (node (lf 125906229436579) (lf 117659421818926) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 140754334285892) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1044938474622943292) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 1062952877964951692) (lf 131955086458956) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130856783495310) (lf 999881586956746772) (lf 130856783495310) (lf 130856783495310)) (lf 1974511)) (node (node (lf 10182981044251920580612) (lf 15033171973) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 9371981940512506298464) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 7010609507207108591638) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 52231030431771) (lf 8855220868584682405918) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548349) (lf 846767996055027750) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 999889283538616356) (lf 140202699612375) (lf 140202699612375)) (lf 3293449)) (node (node (lf 100617059360931) (lf 112162266251316) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 1130525566756962392) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 140750642348100) (lf 62129454243881) (lf 62129454243881)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 8264979114614571089974) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 7010609501709550452748) (lf 7047028805) (lf 7047028805)) (lf 811083)) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 125359358771296) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 101160438923284) (lf 14430134419) (lf 14430134419)) (lf 9445818464107210014896)) (node (node (lf 1677910037) (lf 1035940073407561804) (lf 1677910037) (lf 1677910037)) (node (lf 135802505339063) (lf 124807723646996) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 101160438923290) (lf 1794139) (lf 1794139)) (lf 1007675)) (node (node (lf 1318945) (lf 9298077834343338311710) (lf 1318945) (lf 1318945)) (node (lf 69823216672799) (lf 1044959920468590648) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025179297) (lf 8191183127821809025072) (lf 123710025179297) (lf 123710025179297)) (lf 3227927))) (node (node (node (lf 1613957) (lf 3244381) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 116560715481146) (lf 1532075) (lf 1532075)) (node (lf 1794251) (lf 720654007852548110) (lf 1794251) (lf 1794251)) (lf 2056363)) (node (node (lf 11745222795) (lf 918833288956182580) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849705) (lf 9298113888429124780108) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 1044953867785797652) (lf 1761367) (lf 1761367)) (lf 2056419)) (node (node (lf 50031738740763) (lf 1026938371845161046) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 1130525562327777302) (lf 1515577) (lf 1515577)) (node (lf 6510256205) (lf 6789194540624220913696) (lf 6510256205) (lf 6510256205)) (lf 115457101795695841518534718)) (node (node (lf 11208532131) (lf 98967723868206) (lf 11208532131) (lf 11208532131)) (node (lf 1144019320927797406) (lf 1022424880303865918) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859747) (lf 999900278654894136) (lf 1859747) (lf 1859747)) (lf 3195173))) (node (node (node (lf 598057) (lf 3211625) (lf 598057) (lf 598057)) (node (lf 12685025421) (lf 8265123232001670463546) (lf 12685025421) (lf 12685025421)) (node (lf 1062962225558880396) (lf 1153025967741452302) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941733)) (node (node (lf 11879456911) (lf 954865384510095418) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 9298167937122211463254) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 7010483406417541988374) (lf 135804250415255) (lf 135804250415255)) (lf 7986798679)) (node (node (lf 52229017165851) (lf 1026943869403299936) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 140752723378208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418591) (lf 972865486348484640) (lf 69825364418591) (lf 69825364418591)) (lf 17249050849)) (node (node (lf 8412526037914533249156) (lf 131953073193006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289283) (lf 1044959921408114758) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563297027211302) (lf 1153049060572987452) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424567))) (node (node (node (lf 7379454317793767374980) (lf 3506547) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 123159530176596) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 104457765601300) (lf 62127843418129) (lf 62127843418129)) (lf 16040911023)) (node (node (lf 1237015) (lf 15301910628) (lf 1237015) (lf 1237015)) (node (lf 101167217918116) (lf 138001326563388) (lf 101167217918116) (lf 101167217918116)) (node (lf 12691792317210438467608) (lf 882787995705966614) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16577798361)) (node (node (lf 52231030431759) (lf 100066161770526) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107381) (lf 1022424878693253158) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612319) (lf 6789194543922755797030) (lf 140202699612319) (lf 140202699612319)) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504451858438) (lf 1044959923018727518) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257893) (lf 999907975236288582) (lf 15638257893) (lf 15638257893)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8412634130898297126964) (lf 1384489) (lf 1384489)) (node (lf 14430036163) (lf 6789041407241773760524) (lf 14430036163) (lf 14430036163)) (node (lf 16175145189) (lf 1153043563685855302) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033385995) (lf 3375485) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 123159664394326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461164236816) (lf 792721498568917012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 62129454063665)) (node (node (lf 84023517546408279848181766) (lf 17046683653) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638441930775) (lf 140754333827084) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 140747555340310) (lf 15101272279) (lf 15101272279)) (lf 17248755897)) (node (node (lf 105014166282383) (lf 112160789856286) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091061) (lf 846773493613166640) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 8560136018197622521894) (lf 1843297) (lf 1843297)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 123157516910646) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 140746884251660) (lf 14564270279) (lf 14564270279)) (lf 1941731)) (node (node (lf 1679501) (lf 981871589245796382) (lf 1679501) (lf 1679501)) (node (lf 8781505959783715618958) (lf 138553766936676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973385285) (lf 140750105313300) (lf 5973385285) (lf 5973385285)) (lf 974965)) (node (node (lf 3825410069) (lf 963886877550231636) (lf 3825410069) (lf 3825410069)) (node (lf 105015642841239) (lf 17181728788) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331868874) (lf 999903577189629978) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 14020088513050675347516)) (node (node (lf 10625756950164884619280) (lf 8265105202209998159902) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911243935) (lf 1022424880169648188) (lf 105015911243935) (lf 105015911243935)) (node (lf 1153045214564909216) (lf 1153029268558086192) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195163))) (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 7010483402019495477262) (lf 44535388921869) (lf 44535388921869)) (lf 8389533805)) (node (node (lf 2214731791) (lf 1144013270325116980) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 9371927886321861476428) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 792716001010728982) (lf 52232641372183) (lf 52232641372183)) (lf 1728691)) (node (node (lf 12684894349) (lf 1008926172224684122) (lf 12684894349) (lf 12684894349)) (node (lf 1405154423310975000) (lf 124807723647002) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1567320846489043020) (lf 1153018272367902752) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 141304358756543)) (node (node (lf 1351717) (lf 9297978763947629002798) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1022425980218163268) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 7231979464182001549372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227943))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 15906152589) (lf 9372080998813587701818) (lf 15906152589) (lf 15906152589)) (node (lf 14966907023) (lf 140747018469390) (lf 14966907023) (lf 14966907023)) (lf 8523751535)) (node (node (lf 1543675923) (lf 13691297868) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 8412724223781565628506) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 738672807629848598) (lf 135804116066455) (lf 135804116066455)) (lf 2023639)) (node (node (lf 52229017165839) (lf 1144037459715145824) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559987) (lf 1022421580024102948) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321431) (lf 1153049058693939232) (lf 15101321431) (lf 15101321431)) (lf 3260675)) (node (node (lf 88859811084653856798556166) (lf 9298140893534214635566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 124809468690512) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 8191327250706466537534) (lf 135805189808295) (lf 135805189808295)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 9371909858729212428340) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 8559964867118130970636) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 1044957166320730192) (lf 16175145129) (lf 16175145129))) (node (node (lf 909820592747806859) (lf 3473789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524477583) (lf 139652339056726) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 90165322481684) (lf 6107619411) (lf 6107619411)) (lf 132507192074417)) (node (node (lf 118209782210711) (lf 954875280248963148) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 140754333843470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 1153049058022850582) (lf 15101272277) (lf 15101272277)) (lf 140753998905528)) (node (node (lf 122606218043535) (lf 123155906297886) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576148511) (lf 846777891659677752) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018337) (lf 1044926379995037734) (lf 53332690018337) (lf 53332690018337)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 9371900852629469298742) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 140747017977870) (lf 15638143177) (lf 15638143177)) (lf 1958115)) (node (node (lf 9961448974183116652550) (lf 1134993976442454046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1369121227842846736) (lf 138554572243056) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 64327135043605) (lf 140750239547412) (lf 64327135043605) (lf 64327135043605)) (lf 974899)) (node (node (lf 5973155865) (lf 1080980467727859796) (lf 5973155865) (lf 5973155865)) (node (lf 135801968320663) (lf 855766399216762902) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868874) (lf 999917870841004058) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 140754468946108)) (node (node (lf 15100813471) (lf 8855419026968287068190) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833775) (lf 972880880249536572) (lf 140200551833775) (lf 140200551833775)) (node (lf 827491) (lf 1153043562209460272) (lf 827491) (lf 827491)) (lf 3178785))) (node (node (node (lf 204807) (lf 3424613) (lf 204807) (lf 204807)) (node (lf 11879669901) (lf 7822338323837052616762) (lf 11879669901) (lf 11879669901)) (node (lf 5167947789) (lf 1153018271159943182) (lf 5167947789) (lf 5167947789)) (lf 8389501005)) (node (node (lf 3288473613) (lf 981884783251111990) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8265123246295321624660) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 82468741005334) (lf 119311441748167) (lf 119311441748167)) (lf 8389566517)) (node (node (lf 12617777292) (lf 1035947769988956250) (lf 12617777292) (lf 12617777292)) (node (lf 12416639145) (lf 1022424878290599968) (lf 12416639145) (lf 12416639145)) (node (lf 53332690034719) (lf 8191201133424225517600) (lf 53332690034719) (lf 53332690034719)) (lf 9445881521099733975230)) (node (node (lf 88255274414891845003001860) (lf 8855274920576303972398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 1022439174357893188) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 1153025970828460092) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211569))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 1062946280492531852) (lf 123158993305676) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 122059348295822) (lf 855766396733407252) (lf 122059348295822) (lf 122059348295822)) (lf 8523735087)) (node (node (lf 14161207443) (lf 14362386518) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9371981937213971415130) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 828744800177422358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783927)) (node (node (lf 52228882915351) (lf 1135039056553410672) (lf 52228882915351) (lf 52228882915351)) (node (lf 1126004373065261226) (lf 1044959919126413348) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15101321375) (lf 1153024869706203172) (lf 15101321375) (lf 15101321375)) (lf 3211529)) (node (node (lf 127004935774371) (lf 100067638165556) (lf 127004935774371) (lf 127004935774371)) (node (lf 8412670170696942895236) (lf 17181728848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 8560181070686570725444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 9371954894725486215220) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 828739302619283468) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 1153049062854688862) (lf 909411) (lf 909411))) (node (node (lf 1207006482449645572) (lf 3408255) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131403519221903) (lf 131956025983066) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 828759092217905172) (lf 14295916691) (lf 14295916691)) (lf 141303419347121)) (node (node (lf 7896026205551489900678) (lf 1008918475643289676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 124807186710548) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 999887084514967578) (lf 15101272265) (lf 15101272265)) (lf 1024123)) (node (node (lf 999903581619609750) (lf 7822338308443889827870) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 69823216705567) (lf 1022424879901212728) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 1153049059096592422) (lf 6510223393) (lf 6510223393)) (lf 3326229))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 9298239977124063477814) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 675618014800035854) (lf 14698520779) (lf 14698520779)) (lf 1859787)) (node (node (lf 11745239183) (lf 1144009971790233646) (lf 11745239183) (lf 11745239183)) (node (lf 11879702697) (lf 8265096220299510841420) (lf 11879702697) (lf 11879702697)) (node (lf 118761551708356) (lf 122052099571732) (lf 118761551708356) (lf 118761551708356)) (lf 2023651)) (node (node (lf 12416458905) (lf 981902375437156438) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 972859989528608790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107603021) (lf 6493992592248802672672) (lf 6107603021) (lf 6107603021)) (lf 14093884496544902529086)) (node (node (lf 1335331) (lf 9371954882630858309662) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 140750105632828) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876195) (lf 8560145035292481929272) (lf 1876195) (lf 1876195)) (lf 3326241))) (node (node (node (lf 598033) (lf 3457383) (lf 598033) (lf 598033)) (node (lf 12685025445) (lf 8043744288718243676218) (lf 12685025445) (lf 12685025445)) (node (lf 112713499443340) (lf 7010609502809062080526) (lf 112713499443340) (lf 112713499443340)) (lf 1974509)) (node (node (lf 5436219409) (lf 1135007170581987382) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8265123247394833252438) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 6493974572352735019030) (lf 122610110881943) (lf 122610110881943)) (lf 8523800679)) (node (node (lf 18144022454295) (lf 1144034161046044762) (lf 18144022454295) (lf 18144022454295)) (node (lf 833265998702641304) (lf 1022439171941974048) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451415) (lf 1153025968949411872) (lf 69825364451415) (lf 69825364451415)) (lf 17249067249)) (node (node (lf 12148088997) (lf 119858445107246) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 1022435875957178438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 140750105477180) (lf 57731273252903) (lf 57731273252903)) (lf 3375413))) (node (node (node (lf 1384601) (lf 3391859) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 1044917583901540372) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194287)) (node (node (lf 83418980840614172431630340) (lf 15033475168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 9372081019704308629600) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 1153024868766679062) (lf 53332287348821) (lf 53332287348821)) (lf 17249001705)) (node (node (lf 34636696838159) (lf 98966650126366) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 1022420480646676518) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 1044925280483409956) (lf 122610245099679) (lf 122610245099679)) (lf 3326217)) (node (node (lf 127005338427555) (lf 116560312827956) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027664485213765386246) (lf 1044959922616074328) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807456308923179341512744) (lf 1153043563551637572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 9297996782744185028662) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1153024868095590412) (lf 5973352521) (lf 5973352521)) (lf 811051)) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 126458870415456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 1044936275599491092) (lf 14698569923) (lf 14698569923)) (lf 1085498367919587504)) (node (node (lf 2214797335) (lf 1080976069681348684) (lf 2214797335) (lf 2214797335)) (node (lf 101717107859607) (lf 124809065988116) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087579) (lf 1044936275599491098) (lf 6376087579) (lf 6376087579)) (lf 2072827)) (node (node (lf 1297054836638023696) (lf 9371864810638310735902) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216607263) (lf 1130531062167699512) (lf 69823216607263) (lf 69823216607263)) (node (lf 141302345490593) (lf 8560118009296671146032) (lf 141302345490593) (lf 141302345490593)) (lf 3277079))) (node (node (node (lf 122887) (lf 3342685) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 117660227125306) (lf 1400971) (lf 1400971)) (node (lf 1663115) (lf 855761998686928910) (lf 1663115) (lf 1663115)) (lf 1663147)) (node (node (lf 11745353871) (lf 954862085975212084) (lf 11745353871) (lf 11745353871)) (node (lf 132503030849681) (lf 8265123241897275113548) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775721031) (lf 1044957166320730132) (lf 52232775721031) (lf 52232775721031)) (lf 2056403)) (node (node (lf 10404224882845061103626) (lf 1035945570965700694) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 31339772813353) (lf 1044959918186889238) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402709) (lf 7010555469509138186272) (lf 8389402709) (lf 8389402709)) (lf 141304358953183)) (node (node (lf 11476967587) (lf 9297969756748374245422) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 138001460625470) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1044936275599687736) (lf 1876069) (lf 1876069)) (lf 3260709))) (node (node (node (lf 79791760605869320014184452) (lf 3260777) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906349233) (lf 8855419042361449857082) (lf 15906349233) (lf 15906349233)) (node (lf 129756131000460) (lf 891790796914212878) (lf 129756131000460) (lf 129756131000460)) (lf 16980484301)) (node (node (lf 10805715085) (lf 1008908580038639674) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9371954913417183887446) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 720658409120333846) (lf 122609976631447) (lf 122609976631447)) (lf 7986798647)) (node (node (lf 18144022421519) (lf 1035951068523839584) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 140754333990944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913153249393756520478) (lf 999887084515360800) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 17248952545)) (node (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 140752723689542) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 8191246185913173721150) (lf 131407277777063) (lf 131407277777063)) (lf 3522871))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 131955623329876) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192777) (lf 5368922132) (lf 62128917192777) (lf 62128917192777)) (lf 2089199)) (node (node (lf 47832447049751) (lf 15301927012) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366241173668) (lf 124807724097604) (lf 103366241173668) (lf 103366241173668)) (node (lf 12691792317210304249880) (lf 7969876227838769135638) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 16577798329)) (node (node (lf 86441664369572064459407374) (lf 8264961087021922041886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021045) (lf 137999850012710) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587351) (lf 8560081975002093977638) (lf 17114587351) (lf 17114587351)) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 125356405981236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 1130531064717836382) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608659625) (lf 1044943972181082182) (lf 128108608659625) (lf 128108608659625)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 9298113875234985246772) (lf 2751782949) (lf 2751782949)) (node (lf 15503777987) (lf 792710503452540940) (lf 15503777987) (lf 15503777987)) (node (lf 15638241481) (lf 1153049061244076102) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 126458199326806) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 87966299193364) (lf 1728595) (lf 1728595)) (lf 13577312605488510992464)) (node (node (lf 100615985488019) (lf 17046741118) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 846754801915494414) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 8191327228716233981974) (lf 14564384969) (lf 14564384969)) (lf 15638143161)) (node (node (lf 122606352326799) (lf 116558836432926) (lf 122606352326799) (lf 122606352326799)) (node (lf 2072765) (lf 1022424879364341808) (lf 2072765) (lf 2072765)) (node (lf 6510338129) (lf 1153024869840420902) (lf 6510338129) (lf 6510338129)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 131953610063926) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 8560262104693537964044) (lf 15638012103) (lf 15638012103)) (lf 2056429)) (node (node (lf 1171471) (lf 1008893186875850782) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 139653278580836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973385237) (lf 104458973855764) (lf 5973385237) (lf 5973385237)) (lf 958547)) (node (node (lf 5972893717) (lf 1008922873824018516) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 17181925396) (lf 100617327796375) (lf 100617327796375)) (node (lf 137453853434066) (lf 140750239547418) (lf 137453853434066) (lf 137453853434066)) (lf 141304224653501)) (node (node (lf 1297089471455625232) (lf 8855401012569777553438) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 891816086956720188) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752589668512) (lf 1153030368069730352) (lf 140752589668512) (lf 140752589668512)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 131953878499386) (lf 12550758539) (lf 12550758539)) (node (lf 5436448837) (lf 720654011073822734) (lf 5436448837) (lf 5436448837)) (lf 7584194637)) (node (node (lf 3288473615) (lf 12214902838) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 8855446073854818779212) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 846759197344481302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1126035161941164210)) (node (node (lf 12617777292) (lf 1008926172358901850) (lf 12617777292) (lf 12617777292)) (node (lf 101717107974313) (lf 16844980250) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 828750297735561248) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 55528894275619) (lf 102266258800686) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 124807723745348) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 855787288662622268) (lf 130307766132901) (lf 130307766132901)) (lf 3309863))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 15906349197) (lf 116561923440716) (lf 15906349197) (lf 15906349197)) (node (lf 16040648847) (lf 1153043559927758862) (lf 16040648847) (lf 16040648847)) (lf 7584210991)) (node (node (lf 1812111379) (lf 13691314252) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 9298167939321234718810) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 8560027923010472411158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023607)) (node (node (lf 52231030448159) (lf 1080989263820882020) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015911276715) (lf 1130507971080994852) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862871) (lf 792723699739787300) (lf 140202833862871) (lf 140202833862871)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 9371954891426951331886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 138003608223824) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1153040264614051902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309881)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 8265123228703135580212) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 792710503452590092) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 140752387293264) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 123159932829786) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 1044925280483049492) (lf 14430150867) (lf 14430150867)) (lf 141303419363505)) (node (node (lf 6715326495144419672198) (lf 963882479369502796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730988573316399126) (lf 124805575901204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493337) (lf 792721498568917018) (lf 123709622493337) (lf 123709622493337)) (lf 135255501242552)) (node (node (lf 122608365592727) (lf 131951999451166) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705591) (lf 1022420481854636088) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 140748629082150) (lf 53332689952801) (lf 53332689952801)) (lf 3227925))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 9371927874227233570870) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 675618011176157198) (lf 6107537483) (lf 6107537483)) (lf 2056431)) (node (node (lf 9961448981879765196806) (lf 1134993976576671774) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11216124826914795094032) (lf 139654083887216) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 108857020432404) (lf 119311307530437) (lf 119311307530437)) (lf 679987)) (node (node (lf 10805780631) (lf 1135023663256404052) (lf 10805780631) (lf 10805780631)) (node (lf 7010591510958326464662) (lf 1022424877619511318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510305365) (lf 1044953867785797658) (lf 6510305365) (lf 6510305365)) (lf 139105000063164)) (node (node (lf 15100813465) (lf 9298140884738121613342) (lf 15100813465) (lf 15100813465)) (node (lf 140200551833759) (lf 999902478013808700) (lf 140200551833759) (lf 140200551833759)) (node (lf 843875) (lf 1153049059767681072) (lf 843875) (lf 843875)) (lf 3211553))) (node (node (node (lf 204805) (lf 3457381) (lf 204805) (lf 204805)) (node (lf 12684976293) (lf 9298077849736501100602) (lf 12684976293) (lf 12684976293)) (node (lf 112713566560397) (lf 828740402130911246) (lf 112713566560397) (lf 112713566560397)) (lf 16175177957)) (node (node (lf 5435957261) (lf 1008906381015384118) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 9298140914424935563348) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 999881586956779542) (lf 119311441748119) (lf 119311441748119)) (lf 7852564565)) (node (node (lf 1540236) (lf 1080983766262743130) (lf 1540236) (lf 1540236)) (node (lf 12416639129) (lf 124805307826208) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701911) (lf 1153024869437767712) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099197104318)) (node (node (lf 12148056227) (lf 112161863598126) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1044959921273897028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 1153029269363392572) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244337))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 1062952877965000844) (lf 125358016593996) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130855441318030) (lf 82468740972564) (lf 130855441318030) (lf 130855441318030)) (lf 16175194343)) (node (node (lf 115460667523219) (lf 14630821978) (lf 115460667523219) (lf 115460667523219)) (node (lf 93091568025198314593337364) (lf 9372026973210245202010) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 8560117995003019984918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 34636696870927) (lf 1144052852743716988) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126003273486450858) (lf 140752723410980) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862815) (lf 891802891542118436) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 127005338443943) (lf 9297978767246163886132) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 17181925456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 972885277557784644) (lf 1908841) (lf 1908841)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 102266795671606) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 8560117989505461846028) (lf 5436416069) (lf 5436416069)) (lf 909387)) (node (node (lf 1207006482650996740) (lf 3441023) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015105904783) (lf 138553095848026) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698602707) (lf 96762392346644) (lf 14698602707) (lf 14698602707)) (lf 141303419314353)) (node (node (lf 7896026205551422750854) (lf 1008918475777507404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 124807320944660) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 1044925280483049498) (lf 15101272217) (lf 15101272217)) (lf 1040507)) (node (node (lf 999903581619609742) (lf 8043699237328807100446) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 34638307647519) (lf 138001057972280) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287299617) (lf 7010591507102250238000) (lf 53332287299617) (lf 53332287299617)) (lf 3162391))) (node (node (node (lf 1155205) (lf 3178845) (lf 1155205) (lf 1155205)) (node (lf 1433771) (lf 9372080996614564446262) (lf 1433771) (lf 1433771)) (node (lf 13758980235) (lf 8191029986742780477454) (lf 13758980235) (lf 13758980235)) (lf 1859755)) (node (node (lf 96217938911371) (lf 12080685108) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702673) (lf 8412670172889455689804) (lf 11879702673) (lf 11879702673)) (node (lf 14295908548) (lf 127550328799252) (lf 14295908548) (lf 14295908548)) (lf 2023635)) (node (node (lf 14563942553) (lf 981902375571374166) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651826838) (lf 1022435872735952918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389353557) (lf 738678305187987488) (lf 8389353557) (lf 8389353557)) (lf 14093884496544902398014)) (node (node (lf 2617548835) (lf 9372026940224896368670) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298398) (lf 140750105829436) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892579) (lf 891813886658396216) (lf 1892579) (lf 1892579)) (lf 3522851))) (node (node (node (lf 335897) (lf 3539303) (lf 335897) (lf 335897)) (node (lf 11879620749) (lf 8265105217603160948794) (lf 11879620749) (lf 11879620749)) (node (lf 1062962225558880396) (lf 1153024868229808142) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980484325)) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 8855419057754612645974) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 6789122477532624715798) (lf 135804250415303) (lf 135804250415303)) (lf 8523800663)) (node (node (lf 18144022454287) (lf 1144034161180262490) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 1130525562998865952) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 882793493264105504) (lf 52232909938719) (lf 52232909938719)) (lf 17249067233)) (node (node (lf 15369314469) (lf 123156980039726) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 1022439174492110918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 1153040264479834172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 139651667968076) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 140747554865172) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 10182981059645083369476) (lf 15033171975) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 846777897163571364) (lf 9298194966416557129828) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103971162662587912732344344) (lf 8191210135125922136086) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17249001689)) (node (node (lf 52228882882575) (lf 8264952079822667284510) (lf 52228882882575) (lf 52228882882575)) (node (lf 173726931304500) (lf 1022421580158320678) (lf 173726931304500) (lf 173726931304500)) (node (lf 17114587355) (lf 140748494864420) (lf 17114587355) (lf 17114587355)) (lf 3178765)) (node (node (lf 127005875298467) (lf 117659824472116) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736542807803314182) (lf 140752723837016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 1153049061109858372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309885)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 9371783759039157452854) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 1153025967607234572) (lf 7047094345) (lf 7047094345)) (lf 614443)) (node (node (lf 13758472331) (lf 10604290078) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 140749836845076) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837104)) (node (node (lf 3825410071) (lf 1135019265209892940) (lf 3825410071) (lf 3825410071)) (node (lf 135802102669479) (lf 138003608223764) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 855787287454646298) (lf 50033349713947) (lf 50033349713947)) (lf 2089211)) (node (node (lf 10625756950164884619280) (lf 8043735266125826129950) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911309487) (lf 140754334187576) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441441) (lf 1153022671488221232) (lf 141302345441441) (lf 141302345441441)) (lf 3293463))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 119859250413626) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 78070694494222) (lf 14698504387) (lf 14698504387)) (lf 9224444023323630321834)) (node (node (lf 6420178585566483398790) (lf 981883683739484212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 8412697194487219961932) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 140752387293204) (lf 52232775720983) (lf 52232775720983)) (lf 2056371)) (node (node (lf 10404368998033136959498) (lf 1135024762768031830) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11511025036863824265240) (lf 140754333909014) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389402701) (lf 792721500716531744) (lf 8389402701) (lf 8389402701)) (lf 141304358953151)) (node (node (lf 12013838499) (lf 100067235512366) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1130525565012131902) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 140749837041720) (lf 57731139018789) (lf 57731139018789)) (lf 3309861))) (node (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 15906250893) (lf 9371927876426256826426) (lf 15906250893) (lf 15906250893)) (node (lf 13624729743) (lf 1153030365788028942) (lf 13624729743) (lf 13624729743)) (lf 2072813)) (node (node (lf 11879456909) (lf 1035930177802911802) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9371972927815693402198) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 7969714098252183502870) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 34636831121431) (lf 1080987064797626464) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 1022418281489170468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12913288357932669026334) (lf 1044923081460154400) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 1157564759124345056)) (node (node (lf 56628003266595) (lf 139649654702126) (lf 56628003266595) (lf 56628003266595)) (node (lf 125908377182403) (lf 140754334302278) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 999903577189777470) (lf 135805324288199) (lf 135805324288199)) (lf 3178809))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 138552693194836) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192721) (lf 122052099129364) (lf 62128917192721) (lf 62128917192721)) (lf 17114718383)) (node (node (lf 84022336846697872777953286) (lf 16107217008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366442524836) (lf 846753702403866636) (lf 103366442524836) (lf 103366442524836)) (node (lf 123709622509781) (lf 891795194960723990) (lf 123709622509781) (lf 123709622509781)) (lf 16577667257)) (node (node (lf 88521357582479) (lf 102265185058846) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548475) (lf 1130525563401519142) (lf 1548475) (lf 1548475)) (node (lf 14967038111) (lf 1153018272770555942) (lf 14967038111) (lf 14967038111)) (lf 3326221)) (node (node (lf 8486322021408760414342) (lf 131953475846196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052551) (lf 140754334498910) (lf 14430052551) (lf 14430052551)) (node (lf 16175145191) (lf 140750776565830) (lf 16175145191) (lf 16175145191)) (lf 3195205))))) (node (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 8043744285419708792884) (lf 3288670247) (lf 3288670247)) (node (lf 15503909063) (lf 76971182817292) (lf 15503909063) (lf 15503909063)) (node (lf 15638241449) (lf 999917870841004112) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 131955757547606) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 1044923081459761172) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510992432)) (node (node (lf 118208171532435) (lf 17046683655) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 1022424877082640398) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 8560262110191096102934) (lf 14564384921) (lf 14564384921)) (lf 140753999036632)) (node (node (lf 122608365609119) (lf 117658348077086) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 140752723509296) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 1153025969352065062) (lf 6510338081) (lf 6510338081)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 138550679928886) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1153049057351761932) (lf 14564270277) (lf 14564270277)) (lf 1941707)) (node (node (lf 81604190059559036492267526) (lf 1008893187010068510) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 999903577189629972) (lf 48933972254741) (lf 48933972254741)) (lf 958515)) (node (node (lf 3825475609) (lf 1026937272199315540) (lf 3825475609) (lf 3825475609)) (node (lf 105015642742935) (lf 846759199962005526) (lf 105015642742935) (lf 105015642742935)) (node (lf 137453853434058) (lf 127550328799258) (lf 137453853434058) (lf 137453853434058)) (lf 140754468946156)) (node (node (lf 10805829785) (lf 9371909846634584522782) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 1022425979681292348) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589619360) (lf 140749300170800) (lf 140752589619360) (lf 140752589619360)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 11879669925) (lf 138550948364346) (lf 11879669925) (lf 11879669925)) (node (lf 44535388872717) (lf 8191075022739054264334) (lf 44535388872717) (lf 44535388872717)) (lf 8389501029)) (node (node (lf 5435957263) (lf 918834388467810358) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 9298167931624653324364) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 855766396733440022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566565)) (node (node (lf 1310860) (lf 1026940570734198874) (lf 1310860) (lf 1310860)) (node (lf 101717107974297) (lf 127558583386138) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 8560118000500578123808) (lf 53332690034775) (lf 53332690034775)) (lf 9445881521099734106334)) (node (node (lf 55528894308389) (lf 8043618181331607306286) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 138001863278660) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7969849227131725791292) (lf 128108474179749) (lf 128108474179749)) (lf 3326247))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 846773498378748044) (lf 117661435084876) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 16040845455) (lf 82465117093908) (lf 16040845455) (lf 16040845455)) (lf 8523735143)) (node (node (lf 1812127763) (lf 14228168788) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 9371954915616207143002) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 6789194535126662774806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975)) (node (node (lf 17044242358287) (lf 1080990363332509798) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029098) (lf 1022424878559035428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025162911) (lf 1153018272636338212) (lf 123710025162911) (lf 123710025162911)) (lf 3514795)) (node (node (lf 88859811120685952419553286) (lf 9298194936729743179822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7822338331541218279556) (lf 127558583386192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 1153043563148984382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326265)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 9298140896832749518900) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 8560027917512914272268) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 140753058463824) (lf 909421) (lf 909421))) (node (node (lf 1206973497100812292) (lf 3359103) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015240155279) (lf 125358956118106) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 91264834125844) (lf 14698586323) (lf 14698586323)) (lf 141303419347177)) (node (node (lf 7895918115861830975622) (lf 963882479503720524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091763) (lf 124806918242324) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 846764694902669338) (lf 14564368585) (lf 14564368585)) (lf 140753059381432)) (node (node (lf 122608365592719) (lf 138549069316126) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638576082975) (lf 1022421581366280248) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510288977) (lf 8560262118987189125158) (lf 6510288977) (lf 6510288977)) (lf 3277077))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9371954895824997842998) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 5903633721598635327502) (lf 1679563) (lf 1679563)) (lf 1958091)) (node (node (lf 9961448981879698046982) (lf 1144001175697211422) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124826914795094032) (lf 139654889193596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118761551708356) (lf 972886377069330452) (lf 118761551708356) (lf 118761551708356)) (lf 111830139851395718072385586)) (node (node (lf 12416393367) (lf 1135023663390621780) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 1022425977131155478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510305357) (lf 140752387293210) (lf 6510305357) (lf 6510305357)) (lf 2089087)) (node (node (lf 15100813457) (lf 9371927861033094037534) (lf 15100813457) (lf 15100813457)) (node (lf 140200551768223) (lf 1044938474623098940) (lf 140200551768223) (lf 140200551768223)) (node (lf 811075) (lf 1153024871048380472) (lf 811075) (lf 811075)) (lf 3244321))) (node (node (node (lf 204817) (lf 3408231) (lf 204817) (lf 204817)) (node (lf 11476967565) (lf 8043735281518988918842) (lf 11476967565) (lf 11476967565)) (node (lf 130305886822541) (lf 8560117990604973473806) (lf 130305886822541) (lf 130305886822541)) (lf 16980517101)) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 8412724220483030745172) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1044917583901573142) (lf 122610110881991) (lf 122610110881991)) (lf 7852564533)) (node (node (lf 12617777292) (lf 1135026961791287386) (lf 12617777292) (lf 12617777292)) (node (lf 12416622761) (lf 137999447359520) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 855771895499833376) (lf 53332690001951) (lf 53332690001951)) (lf 9408965512754617893054)) (node (node (lf 15369281699) (lf 116559910174766) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 140752723673156) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 1153030368875036732) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260721))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 1062952877562298508) (lf 126457528238156) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130856783528078) (lf 972859988789870612) (lf 130856783528078) (lf 130856783528078)) (lf 17114734831)) (node (node (lf 10182836929063844724740) (lf 14630838362) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 9372081016405773746266) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 1153022669743390742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 52228882915343) (lf 95668115193886) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004372998078634) (lf 140754334023716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967070935) (lf 972867685371740196) (lf 14967070935) (lf 14967070935)) (lf 3260681)) (node (node (lf 127005875314855) (lf 102266661453876) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167501956) (lf 1022439175700070488) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 999906875724660804) (lf 62129454243941) (lf 62129454243941)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 8043618185729653817398) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1153022669072302092) (lf 5973286981) (lf 5973286981)) (lf 909355)) (node (node (lf 9731940491) (lf 3473791) (lf 9731940491) (lf 9731940491)) (node (lf 105015105872015) (lf 139652607492186) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 140749299908628) (lf 14430134467) (lf 14430134467)) (lf 1153054011731837160)) (node (node (lf 1253401) (lf 1026932874152804428) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 138001460477972) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265118743802991411352) (lf 140749299908634) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1007707)) (node (node (lf 999903581552427150) (lf 8265060166213724373022) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216672815) (lf 1130525564609478712) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490649) (lf 828759093828583472) (lf 141302345490649) (lf 141302345490649)) (lf 3211543))) (node (node (node (lf 1351813) (lf 3195229) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 112162668904506) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1153003977508569102) (lf 1663171) (lf 1663171)) (lf 2056395)) (node (node (lf 10671480971) (lf 12080021511) (lf 10671480971) (lf 10671480971)) (node (lf 16174686383) (lf 8855392030659290234956) (lf 16174686383) (lf 16174686383)) (node (lf 14497259716) (lf 17180524564) (lf 14497259716) (lf 14497259716)) (lf 2023603)) (node (node (lf 14564139161) (lf 1008923973201428566) (lf 14564139161) (lf 14564139161)) (node (lf 9076653868811560468630) (lf 1022439171270885398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389353549) (lf 8560027928508030550048) (lf 8389353549) (lf 8389353549)) (lf 14093884496544365527102)) (node (node (lf 87650737709102135901454371) (lf 9372080983420424912926) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1144019321196232862) (lf 140754334220348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859779) (lf 972878680488017976) (lf 1859779) (lf 1859779)) (lf 3178789))) (node (node (node (lf 598041) (lf 3178857) (lf 598041) (lf 598041)) (node (lf 15906250917) (lf 9371909862027747311674) (lf 15906250917) (lf 15906250917)) (node (lf 129756131049612) (lf 8191210130727875624974) (lf 129756131049612) (lf 129756131049612)) (lf 15906676941)) (node (node (lf 10805715087) (lf 918836587491065914) (lf 10805715087) (lf 10805715087)) (node (lf 12282388643) (lf 9371927891819419615318) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 6936696430122569564182) (lf 119311441649815) (lf 119311441649815)) (lf 8523800631)) (node (node (lf 34636831121435) (lf 1026943869269082208) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638710399003) (lf 1044959918857977888) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451359) (lf 891800692518862880) (lf 69825364451359) (lf 69825364451359)) (lf 17249050865)) (node (node (lf 15369412773) (lf 126455514972206) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943860034904068) (lf 1130525565549002822) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 1153043563014766652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408183))) (node (node (node (lf 1646761) (lf 3473779) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 119860995244116) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 96760244682772) (lf 62128917192781) (lf 62128917192781)) (lf 1958119)) (node (node (lf 10182981059645284720644) (lf 15033491552) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103366442524850) (lf 9372081023002843512934) (lf 103366442524850) (lf 103366442524850)) (node (lf 12691760790363645214744) (lf 1153025968278323222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249001657)) (node (node (lf 52231030431767) (lf 9371756724247253647390) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107381) (lf 1130507971215212582) (lf 12685107381) (lf 12685107381)) (node (lf 14967070879) (lf 1153049058962374692) (lf 14967070879) (lf 14967070879)) (lf 3195149)) (node (node (lf 127005875364007) (lf 119858847760436) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 140754334449752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 972886377069412422) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 112162400469046) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1153029266142167052) (lf 7047159881) (lf 7047159881)) (lf 109412288176133264657432618)) (node (node (lf 1187981) (lf 963857190602063902) (lf 1187981) (lf 1187981)) (node (lf 8781442908838841073806) (lf 138553498501216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8043744303020015894674) (lf 855787287454646292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153054011731804336)) (node (node (lf 5972893719) (lf 1135019265344110668) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669463) (lf 127558583386132) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 999902477677985818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056411)) (node (node (lf 1297089471455674392) (lf 9298113863140357341214) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 105015911309471) (lf 855787289937690684) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668568) (lf 1153024870511509552) (lf 140752589668568) (lf 140752589668568)) (lf 3326231))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 123157785346106) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 999877188910268430) (lf 14698504331) (lf 14698504331)) (lf 1941613)) (node (node (lf 1187857) (lf 1008905281503756340) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8855419052257054507084) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 140753058463764) (lf 48934106488855) (lf 48934106488855)) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 1144031962022789206) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11511025036863824265240) (lf 103360737280026) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389304397) (lf 8191147090228696973344) (lf 8389304397) (lf 8389304397)) (lf 141304358887647)) (node (node (lf 12013854883) (lf 8043600166933097791534) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 1044959920871243838) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280644) (lf 8560289150480558047288) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407))) (node (node (node (lf 1253511) (lf 3342697) (lf 1253511) (lf 1253511)) (node (lf 12684927117) (lf 9371954898024021098554) (lf 12684927117) (lf 12684927117)) (node (lf 14966939791) (lf 972855590743834638) (lf 14966939791) (lf 14966939791)) (lf 1941709)) (node (node (lf 11879587985) (lf 1135009369605242938) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 9372026971011221946454) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 8191075027137100775446) (lf 122609976533143) (lf 122609976533143)) (lf 2089207)) (node (node (lf 52229017165847) (lf 1135030260460388448) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178115550791936065562) (lf 846766896543399972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321435) (lf 140748226428960) (lf 15101321435) (lf 15101321435)) (lf 3162371)) (node (node (lf 56628540203047) (lf 9371900848231422787630) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 124809065988176) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288167) (lf 1044939574134571070) (lf 135805324288167) (lf 135805324288167)) (lf 3211577))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 139652204838996) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 127550328356884) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1958063)) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1022424876948422668) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 972859988790345750) (lf 14564384981) (lf 14564384981)) (lf 17248887001)) (node (node (lf 105014166282391) (lf 8264979101420431556638) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091067) (lf 140752723427366) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 8560118003799113007142) (lf 17114587295) (lf 17114587295)) (lf 3162383)) (node (node (lf 8486322024707362447494) (lf 138550545711156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15503794375) (lf 140753059471464) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 8560262136579375169606) (lf 15638257865) (lf 15638257865)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p25788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca643d88249e4f1eac792c87f0efd3c8e0ce88251e3f21ec3d74f0f853e0a7405d83b489073c4455a871d0d621c84241870b1e1e3c7c1a68f21056e0ecc5e04f21948e0e345134f1f8c160afc48080789e1f1c7455744839e22182c47d85bb156a18dc3408f0f0b06145428584831e2b18dc31689fa890701e405f80dd01b2115c1f78bed16062c2c5e8802d089201f420a84830122204c789c8810eed3c3e54f862d0c6e27ec55a8f110c1639645f6859316b5396609a8ae381be01e24fdc043009211b247dc62d11f6180c34b48fb956a18b44fd88fb157b089c3058698956b18b4304869691f72af455a82bf11f52ad6316869c91f723e447d807893f72ad45db8ae313f60dcc5514ae38e4229024fdc6bd05ee27ea567c09f04d92af655a86bd0e422b3c3018bb7157a2e7417b8b2505ca27ea55ec6031546180c55e4acf8d621c1c09b8708957b39641b98a40956b1ac478a870b156a2af409a8b5a957b2ad43588f150e1218243058f0f16b618dc316869d1e26037c55e4ab58d623c5438486090c163c3c551862d159e1a747898ae31e3e3c4c31b862d156a2af603c8e61008611b255ac0dd16062fb438f863708ae112455e853515693c7e358870b0e12182c304850b12b23c5a571c59317d92b3e3588f150e163c3c55185150a221c7c5f6859315c614d456749499292251c03c4b778e3a1c841d98b769e3b1ee43b54b7783fe2dda3b7c76f01e2219c3c74e8b89f6016c74588269e2b3c443828bf71e1e1aec78a814316b6169c59284b10b2212945674f159e1e2fb431b8b0308ae3c5278ccf190ed93c6e4128f1990f6205278bc2bf00f13c562248a6c9e272fb431b8039006a11545e88b03088e245a788c62d0d2d3c3e35c862d0c061a6412985ca9e1b19cc150472d8e361cb2782c35d1e0a147a785cef70a5218f424e849b047608dc0154f0987920f042574e2586fa3892783c2dd05b63ac275fc71d0cfa3afa782c7f30ff220ca781c71d0dce19d43a44f018e320e347694ef58dba3bd2393c71b0e4d3bfe06f81b0903b21f440e4e998ff21fca429c86f10a5223e38c838d1d311fa620385e48e67223c3f487150e661aac1ac4efd9c8e220a77dc687054e0a7277cc6d30cce1cc277bc6330d7e14a277ac0fb06193bce1ec802a9de310bc2284eef885201e2776c433091e14a275ac7211c360db470e82db05ba3ad23d0c87f0f413bae3d88ee99d16016a70dc7210c76090c1228e1a9dcf1ebc3f0c87b0fc120a641487e590861f92772c6510d2d219633187308c3f219430f4ee38cde1d1a759c6730539221637487468a571c8436182db05ba3acc29547658eca2212770c2d51d3d3b7e11f863c86df1c8411f83a50cfa1d3c35b836e9dbb02ec2374edb87ca1142763cec710393b6636184b09dab197c76a4ed784720df476ac0a304d91cde38a87369c771c8471d4e738ce239ca769c6d70e693a3602d8e8d06853b4639082d5073e0da2767c491092600aa766c7211c3113b6378810b066d139e27686b509cd3b2e33587150dae0e5c3994ec98ce218f2763c87d11293b1621d843700553b0e38a86d30cce1cca2ecc5ad0bb13b062da8677080e1bb42f54eab885e3aaa75fc3a50e913af61d587489d77087c10c85ca90c316d42dc81fa9063187c441889110c11d9e3b388309d73143403c4eb7910e20b275ac43f1d6710f40154eb1886a10c4015485190a22252757c5b70b7200aa756c885110e21aa434ce1f10d13aae32f8e729d4b16d47524ea98cc63a9e38a87329d4b189c2e54ea38e420dba750c0bb047e0e8c1504e9f8de2042c1984e9d9d2a223a428c87d10a1218e431861e9d37028c1374e9985960d6274bc23305960d82398c7150e613a5644888828f9321bc3e44e9383f219e40fe4e91808e07e433c8e549d1f0d0402d8e8d8fc63a2e433876e8bb70b6436280eb06610a3602385db051a07ea744c037043206e40ec4e87862e0d4a742c04704360a240fc4e838f16050644087ac827f0504003813e9d0303240cd4e7f859e0d9a73ec10d0de2043a70bc6ef1c2d39ee35b86c309c939e626484d10d8939de73b8d39042e350273bc213042a351a73ace751ac210746ac4e75883e106c6ae4e638bc210947314e738e4208e431e4e71826e10ac7354e6f8cee39b6217863c9cc7011c7314e6b808e087403c4e6984260cf2733c4330c79399644087ca9cc707f401484089cc3012421280789ac7358c3418d5e9cbf0bec1a94e5d85e60d4a72dc14305f51ee644087b89ca7011c7294e558432395272cc3510c0627ea72bc1330361395602381b903f9394e0fe801500f1201643f88048adb06ac2b685a29ca31c5436b83990e71393e43a887d0fd939362478e2d8e3e157c7164e4b80da145a724c67f08e5391e44887e89c8b042c0cb4e199c3214aa721c4030055390608584e89c7f0b3c17d4e3d8b66172271dc36b0c521cb271cc79910f61e0a71bc6f10d8938d638f84330a51388638f8e209c67109c3834e3182720d82717c3db005515be38f84950ade38b621c852a9c571c5439a87370d46183c3914e2991261fae44387ea9c4f0b1c1ac4e2584720daa408c77f10fe2042711c2d50771388621c84950a55218e44388629c3f22444474e1d8a521b0c1b64e1b8a52386624d849d0055385e2da867903ee17aa70ac6eb0e9d) (q (ReplayFast.packedGroup 6 0x1041f943fb80820fea1fcc04107f11cd638a8734908b221c424477191221dc2007c867001d200643388008f77219c3dd477b90ce1dea40bc86710b51f3e43387ce8f0b219c3c2480b90ce205a404c86710151ffe43d87fe8f8721ec3e1479990f61e623c6c87b0f191fe643d8808836f1fe40db47db8ff21f6a40fc847103d1ea642387a88c3f21bc30f484390de21b23eac87d0fa920f643e884a8fef1fdc422483b8fee20ea401c7f7100520de3fb885e90571fdc41548198fee2062407c7f7101d20b6421885c8feb210c3fa47d190861f423e2c8430f891ef642187bc8ec322043b047fd910220da3f9c8810ff91e8e44087a28ebf21fc3af47bf90fe20f23dac87f0f7d1abe43c86ae8ee721dc357477190e21aba0dbc7b5036d016e3b9805a8ed71dc402d47698ed6016a3b1c76900b5003e3b1800e8ec31d8400746ad8fe61fe444d873886bb155c1c9813906b61ab438a835d0c3a1aac30b87391126221c416851e86b31c641ac43618e320d821adc71906b50d7e38c835e8e731c5439c451f8e2e147a2e1c5ab0b853cc60228f3096b71c745ad4e658ca2399276bc65f1dad0aee38d82ba9c4b1c847124ee38e3a3b8a442c71d110939f60228e7c851b086c1464e9184323a42749c0471d253aee2d98eba9d4319fc7504e7f8e4239fa731c21f1cc507e602381f883f7011c0fd41fd808e07f2100c0470401102602484088e971c743a547498e3a1d223a6c71d0e991d1e38e87468e9f1c743a74e158e3a38520ffc04703fd149e38f85268a4b1c7c29245238e3e148a294c71f0a511cae38d872a838316e40e043cd8b6e0f322f5c5b50bd5043e022810e822301140884115808a0452089c045022502f602180bc821b011408645cb8b66172a2e6c5b30b9917a62da85e88bcf16d42f345e58b6a17920ecc03703b10fa601c83e887cf00e41f343ed80720fb21f5c03907d50fbe01c83ee86cf1c841b343698e420da21b5c72106d50db6390836c8b9f16cc2e747298e361ca2776c71f1dd9172632685c89783194c5e04ef78e3e3bda430c04710c11d7e3af800e9ee3033c0698d44810f02f40438d93811218f26c6cd930d0636327b7c4090b6e0f243624f6d8d8a03b47b34f6b8c6a091412186c51ed3125c24c802a9ecf18d47b34bf7824a00cc5fb4f678c66022c7574f65865e063419945d78cce175a7b1c043008e0a7a59ec5b503ee2cf27b0c5b30b961c241118f4e9ebf180c3834f5d85aa0e7c2764ae595ca15442a489ac95cb2b942ab89b08fd31b8c33885b50bfa1fa27adc04909cd3d662dc863503b209aa57ac5ab0b5a2bd2720c5671c81361e62c82791b0d3d1e1a68f469eaf1b8c27f870a93cf19ac33389e69eab14542d340b7887602dc04545158a2614527a9c131025e1c2a7a8c6b71e9f1c1c384813706a53d363388f4b885e11ba7a4c48f0d893d1e1a580789e8b1b94305834b0e113d0e0228047066d3d06287870697a31fcc3fc8bd09e7f16b433486db03be175a399c7130e653c5601c8f149e7b1b1c32387238e261c8a78ec5b516792d6e36f8b5a9d7f1b7c75f4f199ad6328c1738dae9e2b142c25b4f118a7e239a71fc379006e38fa74ac67108e1389e1198e269d1f00d40a34b3d8bfa1b8459e4e81849218f2732c6710d391cce3918e950e65393e2a9873097ef129c7324bdd89961b1216fc2df0d892f4644d8ec2978300d401b82b7046a09aa5cece4f0d5d2e0601b82cd06920be2568cad100b52dbe02d8ad101292d6e3378748967b19b42f34b25929e2c0e24784b48b9316cc30185c892df13fc272484d90de213215dc2bb006a00e431b8455006a00e44b788e2956b142c259496f97da2f442238b028eff00ec43f877f015123ee38e8721051e0eda412c97d073228523d9c3911775175633385d48edb21ec3b6805a8e2320640ce87f70f6517062408f1900b5120e4b7839112f90aee3588ab51e22182c316869d11f6120c78a8f370bfa17b42dd87110d7a1a045f68b5b104a1c1415d80790a0e04c42888b2517ee2f7420781c3005e2cf401e8b9d024e2fb4068862d0d3a0adc5e0802903660fac2e08b6f041e0b9c02d8f1d039117065e88b3d173a2fb435e86b10c6e3a2412a833317022c0c22a8305088e287a0e1c6c70c8e16ac17c82f703860dc42e08723109621f44444bf7964a00bc068840900520f045e88415056e2f0659e803d173a049c0fd8b81060a082474742bb973a049c5f680d101ba036415d8b03161601f401d8bc101521dfc43f87ab1d012f0638e872102a205841db8bc0904b2fb43588f3716b603443858bf7083604a42ca8481102a21ec41284fb09f212e479e84090782128c5e84f3d8c6e18b45ee84bf167a04bc03c80d908d93cee09780789e730a240fd4f379cb22b8c3854f3590421e5643f87948a2b145403c4ae382662b8a439c88710e61aba3b7c76f00b53cce0ce8f1f9e3e1e62732cf3301e21e2e411877791021e2a158c7771cca0ac2799c41709f52b46789876a959b209443d8acb8f5e0692559c53115652aee565853f15752ace29b853515652b1e07180fe890718b4241869c95732b3455c8ac70a662b4255cc52d0a5e2ae2566cae5158214e45664f31826204320a0c1410eed3cbe557839113b53cb67908aae93db0b1c16589ec8fb321f43ec4f2b8d9e21d643e88750d5d) (ReplayFast.packedGroup 6 0x1a9621483e8898f1a9c35186a50fb2207418584c7067213c438550ad8e3a1bac855c2cd0d8942a62a48ef8a14f06e40fc4f918d8642147c8836ca14b10cc21e83e890d7075c32c8268908b211443550a385a60bda850c27104da073411d802aa13f123c258509d8d6a1c327e9c6cb06e61c8a7e2c4951c69215632c8fc48fb71c847e9430d9e7e077c42a87db0619426e08783ad0221426607480eb0df31be4362509784fe078284ac2e7039139be7378408a12704bc38286fd0bce0c6c848c111211f03ac07486c4a11b203c3c3508b804a008406b817d025a02f40f8810ca11304c426b810e81e7038c0794fc99f92183222dc45b0c4e114a388c0d10e2211fa843c2d105ae0d4a842c2db04860db2841c0ef21030cf43f28790a0d310341de80f120d20f4a83fc1cf20fb19642e54e6d87d60f9c32b8e6ca0f709cc05e5079805a03343b150778c5218ec22b447180b201540288acd09e911ae2358470a0a319d43a747d18ed61f4415647b7a0a21eda3bec3d310061df27fbc0731fed41d607e800b03c141ce83480f0a0e3089c160506f891e14927a5c67b1e9541b635a84b08e9b19f41d7874ca0d718843178456a067146c819506990061e4a833c6831c254196040877ea0c7104c3b65061859a40a282fc6ef0cf207dc2f3505d8c4e18ec1344335841e00c401e811d1dd10cb619a86b70659416e09280e3097e040282cc6e10d89415e25686c4a0ab10bc22b505390a61dca828c7b503c5413e3c68782a09b171c1f5504b81c603c2824c7910fca0d0a0dec1bd03b10c7e18f83130d89411e7fc80f0a08b0394078504390da41063cb903f8eee03c23dec7bd0f2140d603e9034a07b2a8453a853d155d40ee077900301fd40e6169802a815701f40555035815240d43c0503781ce04f407f87990f4940d67898090a06701fc0479031827a1e843ba502f8d821acc199502d9d4e404e71483589c8710e42bb8522820f3da480984e5020e390a815c22103b140067629000a0531b941975027830e037c72b502582b6046c80f80e70f061e6407f4eef80723bba2e0c41b0b2a03442e05023885e3e1a810c49509d11aae3558358a03f0204054501d88362f9a80dc4a501e1406618b8112a02f2f9425e8b30a02b1fdc3cf50139ed213a2808c0ed00550a0e119828290c71084431500f836a0722806c31505123ec271bc72105aa38da805c23906d53fd616a8ff4a01304b408950078cee07d42f5500581de400e3bb8796a00319dc31e4fff8cd61ce27fec167188539fe11f8e7e9ff708447744ff98ef61e3a7fbc06d05813fd61ce823f1d453fce79a84f69fbb1b947ee4ff186923f827f7c0fb06153fb61c98a449fd70b543624fe98cee1bb420385e49fcf0e644244fe58c3a0d827f1c37310dd3f8616682f690e31bac33e88709fbf0b5c0fd4fdd86921c2a7edc23504d93f6611a82a09faf19f41d2874e9fab075c17d4e7f86f239fa7cac3791f293f4e1678f6b1cfd3f46762863c8f9b1f343f0c7e106853f3e7b5836c9f9b10bc7c5c6771f153f2e36f874a9f931b842f54fc18cce3f0444a8e509f8f075c17e4fc583ae172a7e1c8511e7d3f062d686db10e93efe1c58a609f7b09141b54fbb8bda179a7dcc77111053bae775819a9f6f0b2c77a46af8d5e131a7dac63b04d90d6e165835a9f6704c40894fb1843a07fa7d7c48d09610f661ec84ae9f5b0b3c17b4f7386fa3dca7d5c2610c793ea6096810c9f4f1ddc3b44fa583ae3e8e32c85ce9f4310cc7c34f9f8cba0e143964f9d859e1b127cdc36d047e0ee27ccc65f1de138ee1bf8e3a9f2f028c22c4f95847239fa7c9c2431f2309147674f8f839a09a27c6c4330a453e0e3708f829f17101c2344f89878a0f9a7c3c65f0146115a763cec7098d3e163fc88149f0717e42f285e90c4219e47bfcebb1efe07e27c0ce9d0e453dfe0dc85ca903f0b1c1b9881e9de70b4477984b4903f1c8c77e835a8d5f207c3574f7d82a633da7bdc21f03f1381e2798e069ef3021c23643e18cae0f8471e4f7790e6224a7bac22b0c193dce11c836c9eb30de41b64f49844e0d4a79cc2a1054608f40fe4f0b84161db2782c23f06cd1ab61c986ad06b938763248e1c9db71d843c04ed382021e543b14ebd885e195c76d4e9b885e11a274bc6df0e8d3a1e33e888487cb195c1f28e3c9cbb19ec4424e418cb61c9a718c67b0ad21d1a713c2290c1938761e885be9c3308cc1b04b6f8dbe2b8e33d874688d718bc235486387821022427c863109d2b1e0168b6e83871c4c0e148918e3e3c2a443c7191e09021e0218086910316cc7ac487f8e3e386243ec7211c3921ee38c8e308baf16b42eb48798de2390243bc71f1e9121c638e8ebc90df1c64713486d807a2b1a2eac5ad0ba9219e0238f3890bf089c571485d825e3a1a42dc65f1d35212e1c48e9690931c547694847844639722dfc5ab0b7d03be01780ee839700c40e541c9806207221e9c03307a50f5601983d4812700b4049408f805a023a048c02d012102560168094820300f408040ff807a03fa081c03d020503f601e80fc81e700bc07940a78076029a055c03b015502a601d80a8815f00ec05740ad807602b20f1c03f03c5079601f81e483c300fc0f040f7805e03da1ebc03307ad079e01f81e681eb00bc07a40f1805e03c21fac04107e90fde02083f687e7))) (q (ReplayFast.packedGroup 6 0x36404342a38d6a1c2a14dc2a30c620a6a8dbc6550e5946d644d873688a7114c22b865716153c1616a8f04a36716dc2d983eaa363190c7e951af827a1e843c44be781c62f9a8a6c4152299412e08c904a9cfb39f426d86c4a35b137c08748139026451a8d5c12f062e04328d4c3e722ee0f0c23451a78f2620ac27d51a5a27a10228d1c449234301f48d0518b84fe462a8d0c0c10121093e127863ca33f0ef48b5519d8b0a146c2ad519b836a07828ccc033082a3ba28cbd0650f5505060a08090a32b108c03c519382da02a28c8c59b0361463e407805aa31b1ec40ce518b8ba6079a8c4c1530339416621184cf20b21022568c07f019a2b448b85069888a41a28c3d04901dd09c6215903e84cf099c3148270a30b1bec362503f826a44b2411c5c7096913de27b903f10452c2658484f4a30711445585181877a0fca8bfc42907d545f625e84f4a2f7436c0ec50fda1fa066a8aad15501dd45e601383bb021e12e41f95177878210841f35175826a035c0c281b0a2e7109c28b5171819a111c048516f819a11248b6c07f01214526090815f22a12056374857b2255204e40a88130ff23c4c8a4916b881e0fca799c11b02a63ccc07f5169891e14a28b3c13522cb035c0d85163823a085c07e83410f3b1f943ce4be7823241045f35035818240d28b0c21d06a5457e3138472a2bb01f406080a8a2b7423c087515983363b9c1a0515781e245563bb87ad03350c8e19183290d892d6e3a98b5aa2a71eb40d2515181c644428a7c44507a545361de84c307e5452e18c830f0d8922c61128e608eff1dfc3d5474b8dd61d2a457c8b1115e01e28a4c0090121418e02090628037004c00d80788023004400c807885e30bc43625147881e11fa8a2c06d00de0c3c1778352a2870f0c1f451418dc61b84204513f90c644f633b85e6a2770484822482989f620a41a151398b8e0fa289bc16301514136214904ca26b09fc053513382ce09e4053513182ce407a3b7c02f0edd44be017812508361dba879c65321e544b601a80db00f144ae33d874ea25311ac217846920d6397633f90f0957715ec7eb4ab98af63972559c3c507d92ac65598ab9157614ec29e8ab095672acc55c446588ba119431e4293850e0a4c31e506981ca12a48345127897e03fa892c0e505ce03ba891c13109a6043a890c07100de0fac01481d8a23f00c408f803d083e3fea88ec11b01ce054c79980fca237039488cc125094a1e2e078878b09e9136e26d80eb021d392e0388e4aa22f07ec01080bca22b08ac11185caa227123427f84b2a0870464071816b208500064048ee900020fca888c19d1d0603c2887c081014d40960619024a21b0d240ee4b5d808a011c81749798086017415282c0904b20945248a2907162642412c825071a0e4c4bc4b0f961a2d745c682e9161d442e172812301dd442608c8be781c603f25f1cbe3179a10545f3500f85d2403a883c78f01e1441606a90f1810a02f2815c037006a09ba5f7c07f011d2d862d985b920552c4e0c282a4961b2d8458982e316192d8617282e716c12f8e20e841917892f7e017803316312d4e06c828f05812d4621190f0969b2f7c5a88b530b122d325efcbef17be162c5f14bef8b2a16345f750ff819201fc87f50e980ca43a2881c11f097a440607f8f3509e943fe04781418282067287ec7ab0f2a03f20eec5b30b72077287dc0b108dd43e635986c10b6a16e40fe81fb07560cc2877d0f921de2d4287cc5930b222f7a87bc5b30b7208940ec50f588ee0f445e24bf5979e129c5fa50f3857e1a72878c5b50b6e133c2044b5997ea2fac2ca8b58a1df163c5a64bd596d62c7c1738b9897a30e445e8886e966f1db48704231826e01e4113823085933a2414e4231844609aa0eec22303b107165ea8bef097e2cda0dbc23103ba071416481b6a1db08ac1a950eb8b6616d403a80730c1943a603780df01b6220252cc67b0afe385252ac5530a922952529ca530a9a29627f9c35305fe3fcc08045e3807a178c61b50e78ed61f9473450e58c4218a415050e39d12436e32c8e3c98bb04c426b811096170f041f54b099002209a2f1c03f1892010462e8b0b1612436c09884d70846438c0888027211e178c20450e3808a0cac192831b0e1217847b7470f843e1c3a86dc03f1892010462e8b0b1612436c26e84e30d8a0c940df90e303fa087c38350e38082101c62e50df83461eb43bb80eea1b700fc624804118ba436c86f50e18f5e068a86fc03f1892010462e90e11cc6437c097870ea1c30cac18d870aa1bf044473180250e1e437610e81fca1b717842f18706a1b3076474482250bcd0d9e16d824306cd3dee2f58f7b0bc90f6e32b83db0b9d435e37b86c4832f01140218196a1a714ac86950d58866149a869d0d31d4514ae361852aa1a718ec121824510fd434636b8ea6a19f19b42fe8696a19b1e143d3437b86f61ca2865c48d0d89432637283308d433e04398469f8d42188434f50c7825a043a862c6c31c363a8a3b8c2c50dba1dc2861c12f022514ae291843f0a55430620386ed09c9393e36a8e4e95971db456550bf8dca3faa85ec65904d93fae3908feaa07308dc11d9038a1773a6444d8ea6a17310e423450b78afa042c27350b581960aac0478f130f9542ce37685e4a1630b541b34e3387de10a471950af8ac21d1a40ec42907dd) (q (ReplayFast.packedGroup 6 0x91e12382570c79414e2d690531e7d4af604d843508ad4a4e31c82a0a17b08e485e523d8e3e48f27c0c60f1f01223e44186171c8e223a916c6792165474e2ba8439245a4a4a5cec0e9022918762aa861c957b198c8e941a18446471c55e419f833e013c0d0487ba11e045230ec38b05961c6424481391066147c30cc61d0c322e7443d483387160b2c09c8832a577198c72752b99616114295bc0bb0cfe3b7495ac63b054138d6339871f0ca238d2959c6eb25594ac6318826ca4071b0c901923ea55f10fc29145d98cce17624d1c5531345439e10990e69f730b1c7dc8fd2a55b19ec3a452ab871e47d291fc2d7247d4aa631d843d087e40ac01552a7a02a156a952c4390aee149a2b9c5731c413a3e0d88e8ea54700dc17d52a18aea44aa94fc4070dda19dc7bd4e4587523912569c55915a54a76338869aa5133bdc9448528a53731540b18d4c9dbf19cc76f52999baa37342538ca2910f19cc4435297884a139a925c4e909ce1aec35f8499092e012492552958aea0eaa949c57515c54a462b88884a51f1bac3a4528d87024a12945c57921a938d62198e351dee4a2624d849d2497492c31e52878ca2415222ac42f08a94a1615b9283846a3b52802c0e302324012940c3af24ff15fc895437f86fe0e7293ec135036149ee33a85e4a4f3109c1f750518afe414293bc039006e173a93ac3a71c4949ce33e83af0e9d49c604f814e9eb308fc7ac526f8ce60ee2936c6f11ed549ae1d48efaa4d3470436252678872149a931c5ed24c5499637283490e19498e19c870c9eb30b3c7ac5261883a1db27f7c6dd1fdd0dae11f83a306d5497e37085e4a4bb0e8c0ca525b8d6e1c322f5c047009217aa92cc63b04d5495e1be8eb4a4ab0de475a52539e4e06720a0c07f01920502802d00501f9494607280eea1bf039409090de8db316b436c524f8872157c293524d804e00a416f524b848208f4015524988723b7270ec7bf0ab921163668645108a3872923c3810146491683b8ed4a487471c34d5241892a1b1291fc2d9005548f633f84390c7948ee1f5845a9f7719fc23446d98db221d2140c7c910860a0434381db1f7548e6051906aa4030b4490045e78cea1b9c2f348338e3220bc41988751d32186c1b05237884e0f9a91ac0990295480611b9200a467189c31d826e9c2b00dc01a8266875719f41d58e149cff0e8c73f4e678ca2399a918c1cd04dd48be29285270d8618ec1b6522d8d6a148a915c44d089e18f2184c5ad0db6077c18452298dc613a2422c8450d0d489e2178edca44b18843178450a4470f0c1f65221884e0faa90fc5f91e0b1b842f341d18cae38f40e885ca873b0e74782521d87860f9a7cdcf9b06d1486e02d881908fd486616a8e9f1eba08740fd4f798c6218d431d8f78a42f04c408752158796127a909cebb03f5484622d845700723ac2409c449102538be38b848910e506562b580bb032907460e88e2ea41f0b541cf8ea29dbb19fc76e520d847e0e8c751520b8ca61a727c7c2371f1d4826058846a86b70b2c09c848b173a0d6a2b2c5651d0d481e90285250a4e127421f802aa40b126c901c43d0a4548060e681c0a3ff0b3c7b951fd8ca647ee11c82689df719e482f81f70bda3bea42dc8830c2e216a443c2350ca618f2354c55702721cdc39a86170c2a1aa444351f98e463a747f34e738ca610e473951f785aa0db27c0cf811d4d47d67e98efd1fc547ce2f78f3ea3d7003c3d3813c905304ac41450018b6a4002083c57d020d3f3e3908fcea3a7190c8f5515182364542409c0cd102541665a8905889ef049427b497980c225e2000c041000144460909110a107048c84150938b6a424a2e0c1290b813f0638a8fc09ed71c847b54f6f80923dba85dc6d721750f6e1c083daa327107c8e94f3381ce3cca8c5c20b231546260639192a293161c8a45133810244ca52ac11b2311294e52a8a52861b1b6c18646ad8aae1ab2440c6231101434633190d0a3cf04c48f351e1823e47828efc41123bd473e20f91cea39b048c8e65125824644928f8c0c7203d44de0639136a24f047c893500f840a403a0dbc5ab036d2af63298abca12b083c84a47d782621f5a8eac22523a944e6214913895771ba455d50e98c4643a2830c34920c1401e3779006815703040555019825e40622ebc6d30bad21b608c886c8bab1b4c2ea48678436219a425c7191095397606a8e5ca3df1d6472050a78432429a2f1c03b0bc52c2e2108b0a94b30eb452c50518dce414215dc62505753a460dc8e90a3db19fc05d82a4a1770e3485d888ea3830b4c8e051eb9f0243423c5c1250f153b8e36f8ee2834f06a40d3807890b7391c1ac43db83ae216c1ed823b046e00ac816c2d305f5183e3078611205947a637785ea8faf1364088430990e61f5c18451e78636133408851e5862a3a12584c58f1611478e20d80d30ec5478625f80e70201477e25d83f2a3bb19c416051db8c4e11ba8ecc50309cd475e33f846ca3ab171c0ec501b81ca049480d51d3842e04ac3b651d18ca61a6a8e7c12b09f52046408847e88e718c431d8472a39b0b9c07b51cb9e2646828e4c155221d471e310863104d1471600e83e8a3871f3c3d851c185a200aa3bfc77f033946fe338842f0ca218f2584c4150946111458483d29dc71d4c7714f9d8e423e728dec651085e3d348ddc2932373) (ReplayFast.packedGroup 6 0x16d4554888d036e220c72388890faa222c3348903120e1b1c32387130d8216a416392ab046621bc1af82ed1322187c1c3808301ca13b454586d9077e14748f548678d661b042da85b90662219c8174aeb8d6618d4360862304d621e415b8333076e04140c48f6690f318d4311826b056e0af4430485d85ce420a2dfcaf10a622baa272c6230e4d071e2df8349155a4d5c4818907121224142d98aa51f2e16fc35f81dd14023e7c557834b26be1c043818b6b17e6071c59d8879132213945a38f47203a4d82272c6b30d7e13942758b5710ba4d1a5a3c4211c4d2cee9ab8bf30b6a2cec5ec88631c4d2cee54584bf09762cec5fc885d0b3615ac5df8b4716ae055c4c853618b0602fc8748b5702522b2a9afcaad26ae2ffc2df93519f3e2abc2d986330d7e16d47ba870508523e1c53a853f095e29fa7cbcf97269f3e7c3ae50f58c46050c3964f978b7e2ab49ab8bff154216cc55286330d7e188c2da8f750e0a10a42578a7f21ea3e5a2dfd3510b7e4d3c55086230e4e2abc2988ef7152d4d760bf81b0a69f188c39385b70b661acc98b917f0c66188c2288aaf14fe14fc53a532b8b6616d4038806f0c1916fe7cf85be9c4f18cc35f8623265516fe5578aad26a2389c2d986ff0c661afc3118643154a16fc995c4af14fe14fc7cbcf9714e916fe36385ed0c6a16cc31185b50b7d20f62da8aa88b7f0f3c21485bf0c1a20f41128889265609a2713c5b50b664d4431586330452389c9a7842508d94d6e21391b2a6af16cc2da935715494d662a38a96a6af17bc5544b878d062e1a9a6c6b30c5618cc36086b90b6a4d329a8c6b30c5618cc36086b90b6a3e7c9a6c7090e1a4d443ae851326994d562de8aa4908b17bc42253539ee60eda9a8c6b30e121c34281875ca69f036416086b30d820a3c145832e89cb1acc35f859b0b3a13929a6c5971ede11a29a5c6c11ee54d26385842b1c4d4d1e5df8157168d4d1626b8468a43310ac30651e98cee101c8f44f438b6638da3edd2a30fb53b86090819a98573b847a148519956325c13e8c2a8bb33be442885d8a3b718848ed4e37891a38da7aec6590bf2172a770c0151eba0e7c770821d05aa483475181fb0c7615f47c54f43873e1bc416a8f43241a48629a1c4ff0e0d42be36f8755215d4d06304860b00f1457e310915ea67f19c402480430dcf10bc23646758cea1b9c2f5533d8ce2189c34b533b884611a299cc5fd24bd22c601b88b0a433042c2be839f241e090c12292191ed24b0290fcedb01513dfe90f86590bf23dfa99bd24f15394b86372887691cf239c47480788eff01f43bf5269889240d28cac0492329404e21783c108d93ede24586d88d4719ac3514eb787163eda30bc15518ad185624792e086c3154c24586151d6e0d8444986170e713b9e36a85590e713a9e38f8633087e49a2418c1f523d11cce2d5864710623cf2353cee703491a8e39986a30d4e404a351cea70d461cca99ac38d21a14cce321872284870b6c1218ea2a48333cc0ad8c549f031b4c350485b8e3e4902307c60f1f02216c3915331806e0be2997cefd25b14cb632884508a3f122c09c851e9de319447784a1587220e5c50a532b86e23cf2994c39914414c9e3388468a64b38342ce8d5a9d3b3a7439b532387221cda141c0a5054e0a0a803d2c1080e3e2c80381091d891aae39b87350c2e1aaa990c63b08ba0a9230ec6dd0c394c7e3dd87e2a63b198c39b46af890e13cc38c82cb01f61b743574ff79fee3bfa571c57f15c54c6e0729155824245527bdc4051ef5223e36b888e8807100c2774edf8ca23b7a98cc1db0bb14c5e285870aa62b19ec234531388d24c462118408959f194c567530f9ff2412a96dc43925b54c3632787570e4d4c2e36f875115c54c262bf8b6ea60f1534982c6d510c94c0e1d6874aa603142c2d352ff8afa391605d8e44a5fb04d403c842308d54bee24684ff09d14be6234846d0176160283ac6df0e9d1f0e3cc87c320e9477603e80a6a37303648ee91b8a5ef044c08686e3211d4bd66d48c97094e368a979c3cf096d135626a846a909f213c79f503983be2aa27d6c3791f593b963388ee49f4b123c72141d787023e940eb8fd507ba40e2978c0e30edd21ae11a82b7070221aa79cc0bb1e714bbe216861ea5db193c39652eb86e628021aec39306b9068615e81a08f6f08143db4edf8e423b7a733c71f1ccd46260409188a267031489952c38ac64b0a2ecc6d30bb149263288454a3cf15dc9244ff381d6479a137c11f1fe5075e32c83811f4a075c1378fd507ba02648e052e982421dba973c5350a7e2afa972c65d0e4d49ee373927aa5c7089417e52e18aea149296fc3830e554b7629d8a728cab195493b52db8176392281dc0e320754b661198358a5831bb496052d7856e474296ac4390a514b4e11b81f89fcb0f041f44eb78fd63adc7f24b13830e2c4a968c67108d94b3e3318684a387470c0cd4fd18ce23f42880c11f22013ae625a84b107c63ae27f2cfe50a3d4b360dc91d4a5970fa425a52c98ad61692963c42709694b161e784b49137158c2cf46a9870227fa1aec35d1c521aa23f8c2350ce60adc14e4767891a13f425846159d32226c3f887670916154c39c86150a3d1ede0da87b703954b0e24684fd21814b0620384eea57f034c3b4488f85960e343078723111e3e0212bc235053d)))) (q (q (ReplayFast.packedGroup 6 0x2c3e2cc8bc9178a106c95f4b0d82a21b045868b0701b20a3c5a1815302d62d2c5e58133036215a49a94b0d82a2056c0ba8b4b179604cc06f81b10b362f3a57bc2270b6a16e40fe900d10c20c6c14582ff17722cb458381732211277e01f820b0ed11f8e01f803d16f20c6c59647d58e022f3a30fc1810225072630f827303920bfc1828301165a2ee419f934b07610cfe0bf817d177206dc58341c98faa2d9c0da820913be0cfc98f81c88fab187c1398209007e088412a8b6115fe0b8419f87e30faa2f3a500c0cd17891f5601680df05821a545e28be3019a3ba23e1c0ad0f861e0a30fc3390d6616fc5008305165a1f5420585a90e16187c575cbc51553103c5e14aa5818603245838aff03120a3c04280bf01791f563ea8b4b067216fc500830117722c645b382e70d820be40918bdf041200fc4dc828f160e030c74645a98b6616d420584190b522f3220cc40b0832104c515c61f17851f5619c85bf14022c645b382e7024608243ea80e1230d280658c812304122d9c0da82e703c21ed43ee833c93bf0b845b08b6705ce2c62470cbc90b3a2f3a3eac2ff060a0c045968bb9025a05fc0864661851e43c22d4c2290d2a1832159c12101dd0806104830503c106de2da85b904e609fc1008b78816b049c06791c30555020e2d482b3016a0e1c04189dd036e18ac31a85b51caa2d8414e41b7856628043ea8a490b5202d41c389dd1f3e06dc041862b0c6a188c330829d04d6240c0518bd5145640f2330cf9f155e16cc55286470566280415382b7155a46c475686608fab02d41c386350d823a8a2d4c7d5016a0e1c31a86c10b510ace3ea80b5070e18d436082b30b530e247518a48856727747cf80b5070e020c31586350b6a238472a829d054a0adc15982b50086277c2d486ff21d63bbc7138aae91c306dc36082f88fab020c51440b5810628a447089dd016a3e7c3ea85b3154a2abc32382a706e23cf444588430cc20adc55646618b6a2aa49ab866093bf06dc35985b30b6a4d2438448c38b6a16e410d81fc8b5306dc9a640b5816a16a43ea8379140102d636081b70b52230c4ef80b51401230e99888c2816b06dc04186c1016a0be2446c0f70082104c7d340b58c6a18ac7b186bf0d8216d42dc85b71caa0a7c14e83b5016a062480845a98b520df43ea45a98c6a18ac4ef8f63036e020c57b890515d616a45ea888d12060ed40c4829e95d718ac31a85b515d52bde31586230bda4d5c34d8aac95d739547874a2b8bda06dc35993570e121d6c55649df91c22772481c5b50b7220f610f81fc8fab20f43ea81b70d820bdc48140a7818621e40534903940206dc04185b512062dcc72a8b0e920706dc5c6830516520b840db8b8d0d6616cc2dc8b0d21ee07645d880770ba62e9c30f870c90f33c943d5819a8fab1f547cf8879155d1f560db87d48cc3198434348e1810616d42dc827304024d2c1d988e116e90efe38184b085db01d403b8352836f1acc36083bf1206109c35c85b526b6020c27f8f6f0a16277c7cf869705da2ffc5bf8bdb0ba606dc57b49df8e06240e1df86330d7e16cc2db84b11f0e0fb220cc419083e2f2234bc5b50b7243721dfc9030d2e1d6c34b86bf0e0612cc4ef83be93f718cc31184508d2f0bb431189030c561a5a4efc7571207240c7cf81dd05c20bb44ef8bcd163e2ffc3ae87030b062fcc20b8125094e469c07b49dfa6ae2ab2481c90313be2ab4176870326ae2f345f984a314fd277e35f8703095d240e17685b317fe2f3c9aa8b6c91c3240c4ee42eda6a20bb4315863313f50bb647086090e0208ac35982ed120a3cda176c70105da1c142d34903a07228a2470c70112050bb655082ed0e021c142da80830b7208ac0fe862b0c6a238414e82a501b2277c72b8b5893bf18d48f6401b825e006c8d5496d8306395a470c96d05da1c04382863316b223840998eff204e3b724b6c2ed0e021c142da80830b7208ac0fe862b0c6618d49958b591cae2c4c76e490994920e2451442ed85da1c14459c6bf09610bb62db85b322fe1c0438285b5010616e411581fd16fe242417688b313bd242638287010b6e16cc8bf8083116628aa176c5b52071020e7cf8082838f2bfc2248bc481072414484808305da071c1a69341057e0bb4041870115d5020e04182ec92d32abc9758a4891c318ac311869b0e021a72459cbf5164516a635f86350d82188c2dc85b704d6026480842ed955e16a417686350c4609ac0518a751dee0bd629b8a9685db16a436082ed05e921e636092eb1ee62922176c37d0d821acc0e385a904b221e41978387056e219c31986bf0b6a0bb41db933112da230c4b488b311c23d9408587130d963f8c1638523127e1fb47db8952962b03740a346d9881e1dba17ac2f50db12bc6037807303612bae48181c6920f04d438549038c56188c34e488d96c62e3c1738b148b531acc2d4870d21ee1b04437c38105ed16a60e3862b0d82188c43785a90d3521be01b8b5d0d6618ac31186090c161bfc879869d00f23d4c43347d58d820bda36ccb0f140119a601b82211e2d187e2da85b709ae10222dfc6c10b532d8412982f6877f18cc311845106bf3bdc55842ed96ba1acc36082b7057a09644308aeb065d06de77b85be8107188c0e3862b0d3616cc5528227038e2abc15b88610c8e0d2419c8a0113ba4d2c52492eb1fa6) (q (ReplayFast.packedGroup 6 0x2e4c109820f170a16fc5b34005978a00445c98123000a2cb407181b715fe071c077878f01561eec0698083170a2de443388c2838f00445c982e705ca2d9c12f8ba2836f001459680e3007a2f140088b93024600bc57d862b0b66188c06680ab01de0b8417382e516ce16fc74490f7170a2de48178bcd17c61a6c7cf83050d062b1c51887d11466110c13d82750e6502ae071803d178a00445c98123005e16d42db87890f1e1e54774840b17c6103c5e184090972040417f830512062de2002cbc5036e00143c780ab00222e4c091802f0b6607245c281c716ce2d0c07280ef05c20b9474490f717462de45e6825f13be2bfc789801a838f00143c78011038e2e4a0e4c011172616fc5b381c7a24a2d0a0dbc0111726048c05f80d3018e03340688b85160e2bfc5a581c9010a05f45bc828b017900165e287bb000a034c0638083170a2c1c5bc821b05162182002c02f178a02ac0088b9302463ba401f8b79000a00445c985b3036e3a245b382e7116d06de36085b505c20be484182ff1ca902ae205841b081e28ac5e4401b80fe032c047401181562e1400d8b79005e00fc103801116962f140db85c117921c0c5e741b795522f3a04ac4490129004600887b900362de404187771e2618cc35f8623038e2bfc5a190f5096a114477b901b11c22ac2055c1b704b209545b3801b16f200443dc80aa83bb039415941c797de2d0a0dbcaff00221ee400d8b7901063c4c5a181c722d902ae8078ba281072f1406980cd01a22e1457f8b4b028609545d1900f16cd006e0418bc5043a218400d80d3018e2e141458b068037006c34b831b165a038c08c821d10c20c545dc87e305fe00bc31586351dd23b4c3cd8b1315ee44245918bcb054205440ae8b4b179e035c8c8401b843a21841398697062a2ee418d8b2d00361e6c3c280ab170a0a2c5838173015902ae34b820d161d006e34b831517720c6c596821d10c20bfc315863515ee44245c282a102ee0574106821517962d2c5b38bcd01ae118c01b8bc31ce2416c5e44011805e18ac31a879700221a5c10e831b062a2bdc17f87e310c22cb40418bb9170a4424150811902ee2f2c2318bc51786034c82d8769179208543344011805e2de401f801100362cb408c8b0d01061da45e280cd15fe1b0406980d1170a2d2c1138255028604cc72f408383ba2f1200dc0110f0204bc0418bb9036e0ab45c280ab03c22bfc00d8b0703120a3c05e801f021907861568b85044e04bc00886c104aa096472f401b8f02020c5dc81b7055a2e1400d840b025e00445bc803f005e03048ee8151022614145e4812503c1006e0558227025e011400d807902a205fc0c4803516962c1c57f8aa523b902ae06c80dd160e02ac57f42ad8c5618d4153833f053e02cc20c8b79040e06dc01f87cb005e16a45a58121055a1da22d4c12f0022020c5dc86350c560a9c19f829f0312044c20c8b79040e00fc01781b10b522f240928aeb0ed116a62b1862b0c664d1220cc0d317890cfe0418bb9067e02fc06580cf018a2bfc5a58b07010a05fc05e42ad8b6616d42058419179a3dd434082ac867f2de40418bb9025e0044017862b0faa2f3420c89df024204945a58bc902fe1c0c08983b909a622120dbc083177204bc0088b79007e00bc13981b7170a081c13c8b070312043400f80bd017e035c5a58bc502421da40eec41b17c61c145e441b784e6020c5dc80110f0206dc0ee8743179d07761138b79005e1acc31587471dc61c042d4870305822f345e480bf024a277a0dbc2730772054419f818916962c1c5a18aa5203d020e097801116f20e1c0ee8273036e09dc5838b8501b22ca40418227070e0d4c7ca8a149653089c5ad82c083bb2de43e581dd170a081c5e280d3179e0abc554c6830e022f32500c17d036107760ee8bce83c32c343b441dd844e04bc0088b79007e00bc38085a9179a0d4c381820b179204943b48bc50d8203440668b4b15fe095472d401196f21f043d686b30c560bfc554831700221d3c04187d5179a082c0ee85d3178628040f081b5161f44345b34a0197721acc315874f010604bc31a86c104fe09dc1cd8391160e2e1411380d91d462f144be88d502fa46545a58b4d0242079e068819c83bb2ee42da81e703ca09dc1c881b5170a290c5b38f9516c1004618b8bb905fe1f0435f86c10d7216dc0088055024204945a58bc920b206048918bc3003e0774334c705179907768c585d3160e079c06b907a80230c5c5dc82ff0f8200bc5868011179a10644ef8a01036a2d9c0ee82f31f2a2e8c3348b07018a030458746698b6a2d0c1ab86691485280684b81e5160e19a62e98463178500463348317177204bc17f803f0f8208ac8868b67036a425c0f08b0704e6062c05e808500222bfc2058a010ed12c3e57f825517092c3610587d5179919a609780450b6616d40388b0d040a081c1058b67170a2f343348f74961b02fc01f876908322f343828bc915d7106c5e24aa985fe2de401f8797005e1acc3608b2d066e04640719109020212e45868b85040e2c4c5e58b2315d605445548b0f160e056c5a54b238232038c08084b90d661b0435c85b500ea04dc7b78bc920b62f0a575c6b30d821ae42da8071017e3dbc5758768955305445878b4b019e1da45e2846315512c3e58781b0962712e42da85b7097a130c5e493111785) (ReplayFast.packedGroup 6 0xdec1bf892d073a2e0445d86cb00d2019c032806b108a005411a8bc11256198c32187230d42222c44186d31086387c49488c50e6d0e765c088bb06e20dcc1ce88d886ff0dec32a88a10b562e04034806700ca01ac42280150072444c255865b1e2a1a14489890d11722444367837f1df24c1c48c8b3d12350dfe24580150daa2e0445c8715112a21d4163837f11ad1a1678a84ab0072444c34289370a5e24ca342cf15095616ac5c080150d0a22fc4a186cf0e62198c333895d167a256a398c48b170222fc00a86d500d2019c032806b108a1c54398889510ea0b1c1bf88da8d0b005436a8649095601a4033806500d6211429788890e62225c421930d129a11dc34285ed0bde417c4a54889802a198c333894d167a252a32ac65500ce0194034806b124e12ac32d8949122e3c54297895686f70dec47c8039006e3e8a432c03700723e8c45545a9807a16a21bdc06700ca01a4035837b1e2a239a327c6e10bfa1c1a1bdc889007222841bd88cd096a123c465852f118e196c29888d286f723cc00a86d70e2a0dec449864f10ca196c25588ed0a5e238a432c039164a14bc49a891c8c9f16ac01c86c71e7a14c41b884b5090a1b0c247887325460b1445e437b802a00e4889864f06f62292327c54d0aa223247d2889e86f7005436b8f0110ca1b8401a803900d2235447e85fd2492238c29e88ff0c9e1d5c1bd8f4e9113222445048a5802a019c032801700d201ac72984091152151446492db114a24dc2a8889e914b15342ac88a49193232449b8549126522a600a86d71e023f9c39a8ef911520e1c46e823f23d923262a68553128522d6285875b0e0d222601c91131106387c00a888911922f0446886631c9e12ac46548899106387c00a8889266a2f0447e488991aa005436b80392226220c70f88890b561c545e08e3f116a23ac47e82c50d9e21942a6887511e6121455a48c5870e3bea144c2890665196e01a80390cb61152451c5ab1e55005600a88a3120922ae5e0896491471b7c940806700ca00d44558583114522ae78a88f2914706c40a3489d82de059c66f46af988e05ac61745658d8612d2272c6b5096912ae01c8b0285bf34447fe8cd8802b2414450801505be1b7c2ba8fd711a90b7e490867d002a12ac27292950aea42bc1aa806700ca06c403582df00ce004c0868753006e00e445186ff0b9a227424a8f8d007223f447188f908ee0f446aa8cf902be37ba272c67d215e23ca255c35500ce248433e8015215e01ac438929105bf145c35740159242019c03280150b063a3a00ac9311d7e21c449080150d9223cc2b2889d11da231446a861d11d50056498892100ce01944558e8f002624844988ebf00ce21c408686df0e3a005c01c8565093e005446988df127a253c09c861d01f633242558c66802b004c00a84e525be0b7a455cebf10e2248436f871d0026005400b88a51156159427292df093e0b7a498c75511e61d4429d88fe92431b7c94046af80ce004c08888d5118a23ac44e86af11e5228e37490208d5f03ec01c854f09e62ccc6378cfb09561aba450c06b00ce01a403288e6908b15141d588a100f200e44518845124224c488991e70a8a0eac49f89530a8e3c544b04921914201e4451892123ce23ac2a988ec908b2114490c8a30a8a3912422c8a100f2228c42289450752005c2a283ab128224842a9891125b610240fb823523d925064a088a2928b24344a0c545244d211645188a100f221142a28edd0c4e49da422c8a30752228403c80170a8a0eac4a08409128a255433f80bb08e60a8415389630aa6251c4a58e950cce21144a649638a6624ca4aac545114201e44518941002e102496d4945802e10242a2853325b6254a4a0c3a90a8a19e470b81f726423b72451c8a100f2228c44e48af8de20b3442d48a3914622844578078926b00d401c845a915f493c45785590aa215bc49b465d870a08d432e902a915f15141d589049147228403c8545075623b44828557113922862a283ab008a010c02488a11c9210e44518955075222bc2aa854b128247644b148a3808e010c31d862f054922860248047008601142a2867f1c9210e423982a50752228449a88a30a92476445349358a8a012402285570aa247644a248a1914215642ab8934914322842a988a29627087c21285e10c192c3e2108fe4961b01dc1ff81fa960f0b749064affa12a1ef63de912495f7277457bc39313892bae0a9811b21f92b063758e308db71b6c8294aa9a4fa13a2552c05300a220b42fa4a4d8dae0b2c1b04a3383120a3c05e4a318b0e146c26192a701fd28ae06781a493bf3fe48b648c39186412a4cec40f1dd1240e2098ee891c303dc461c77722a522de71c9108910b1eac0ce486781ca1dba3f1c22b1ddd1f5625f84f48fa3106c23f8f1b09e91f2e0c784688e6717bc5534697810a0532002c2f9000919a637f84b085f318cc7c382f88b83163c88d45bf823240ea2d4c11925e1110e28d84c3206d1066096935c867f18ac319846c85f31afc2d985b707da0fa421384b085672ffc5c38bea855b0c0c8b141c5838a0ab425d84bd165d0ab65e984c3166909ee319862b08dd09d6866813c83c314dc4ce41c98a6614fc4d641c79582293409c8998800b001458c41b78d661afc022804909d502ae10f87088107174c521401186ae28fa002c0050022))) (q (q (ReplayFast.packedGroup 6 0x450a56dd08f218d2b5e25f80e309ed2b4e09a851694bb1c4c7dc4a578a16168244ec1551139284e33f92f8942319fc79c454794ae151c52e4a0d883613ea505c0d900f126ce4d98c07019632524d9c0cd01a630124d1c9a1134626cc56d855515cd2826023821f00f1281e50485490a9a281a504ca0d0aa628224d3ca131422151c50549a393462b4c4d449a38aae268a353c217024e1a9c1a146a38d460e4c4d34a2f8dc64bea4f2cd171a521a0c69849a793ca28ba4d0c9a10aa2153c2a58ad6934326844d78547134d26862a6854913412f3e0bb8cd093cb0e2c52f49c98dc64a5c38349c19382297c517838913c927064e089c9072e28624e0c391071a27025e6cccd02b630fa5e5c07700e6145a5e4cca905ce36ca447c6cb06e6223a5e2c55126392f0e21e843f00552f068048cf6977f0d243844bb98af241ba59ac43d16690be636282f9095d2ec603683528bef0b741b440ab83f20874055400d8ba617dc42b88050f6a0fd400681e4816702cc15a8256974f0b1c4514b9397262e8c4a1809902992e8e96384b09727069c9388078926b24d429a853f14d12e3e1e283ea971b08d49694b87844e088c133485d81ca21725c2c0e322152e060608bee83470c0c0d18f1f12512dfe08f84f91e6a19b25bcc0cd22d92dd61b690850d820b74592435986e60d6250aca15137a0e344e2477da2e2111c3be4b7381ce059c09e4b6d8b661b123e1c2070f852dae0c38efe92230304929891096cf0e447ff4b2f8dc217e438444c589e21312377c6ef0cee17ac8f481f5165e258421d8f8a965f1bbc33b85eb165d0dde1bb82cf1fa9177e2ef8e5496c71c5c9774b61814648cc7c34b5d8b22163c6ab4b59860a24322e1c6470b852d5e1118352969b0afc34f4b4b8ab203ec76385591ca1170e36385c28f3b05a408e830312521e747344b47946e0dcc4f84b4381ce05a409d491384fa244a59dc30520091a1e097817f0d0d004e0099340966b004c75341a78026069a599c01323292cbe0099006965b004c97e41d78026075a594c0131d712c960098fd09647004c8694b19802648fa581c01324052bfe009928895ef004c9364aeb802638d2571c013249528ce0099256933b004c92a41d1802607424bdc013240d0f6e00983da92f3004c8e04231802608c24b7c013214125b60098f9292cf004c7c8452b802614aa4b2c0132001041e009810692c7004c7e7496180263da24aec0131de5256e0098f6a9103004c440495780263db24aac0131ea9254e0098f468a2b004c28a494f8026396242fc01310bd25360098f069297004c70d4891802622424a4c0131d69251e0098ec4928b004c758494380263b3a4a0c0131d5d21fe009887e927f004c766493d802639aa49dc0131ce124de0098e608057004c0154079802601e249aca770a6e2992499c66f24dd24c635f92c5000924b600986bd05ba0b6c11c8fd090f71afc35a86bb10f524ae74e93329253047407e461180821842486c0e715d51f6e16787da86c31b541b046398c722432493c39b15ed248606b896c923b10bc87d40ef823203ba48dc0e52215246620691808cbb10ec32e491781b228ca102c2052335244e06191c8922303048ee435b8e320d6a486c6291ef1241633891bc91ff46cc73648fd8c4e4aa247cc04712f123ce009842b04523962476d1370b1a3c9c45040ef81c603ba2f0c5e11edd1846068899c86b31d943f582c71fa618441ac48eb80264312473c58111c710e48b448df9f42160246ec48d09fe12c246dc16102e6336a46cce9b08d6397483548d7800a0f3c4fd4293852646e20dac1b515fd2356233845f0c79234e2698fb291a33c8c27c48cd81ae395a465c12f09b60c7c086811309c2423a462c2cd1189232632890ce918f130c79948c58de2432a45fc427161645dc1e0914109ae181c32b8ebb234922f63c28809015200241f948bb81c6449a45cc12305ce0cf2455c02d019a1daa454c1811cf922961de84a9229d22860b1819c913f0d2c8144889a5661602432c48d0dc625ba196c32d1fbe0cc2422c415083a37aa398c6e32685027632f823b013a09aa351c9b312f60e344bf46a1825e4bda343c31725ed1a160188ffa8cdb047c07f465d848202e4045465b8c9a180c2e546558026011479d40ad818e02b2255c303221101960328748873b0e248fa437f8dbe01a63aa8e3080cb2b8c1d840398ce2157c85c401380720e74009806500d20b041bf4039895600e497688fe895700e41c288fe873b00e447f437f870a38521bdc37300d500e649a88e300723c42035c39100d500e61bd80391e2a12d424785370a7a250a1bdcf15007224d448984b5091e14c448841f78cda4ce2035c2330d45019e1c88fe2806f0b1445140359c8e387c2a883930d55005e44b8843259d005633186868027004c49a88e28027004c32e88fe802714fc1bd837f073a23fc01c8013160600e488988650c86019c5c0801506e208d4815865911f1005678a87230d9622fc29888bc802700e488980130c8e019c79e8f15096e12d4361848f03ee005c035840906e200543978035006e08d4919902b0c424be20fbc6e520be385c0fb8705066640a41d4908880cf01a4033806500d6211400a888b1106210c70f8ef909561954331931d070e08d477d4655967a23f2255c01512762f049828966873b) (ReplayFast.packedGroup 6 0xb84250810d06860bfc16682f70286047410984ef067a302463f87df019601fc7898091089232d21a1c4a1021a3eb42ec814305c2151c1a1821318121c6c63f47918e861d7238dc0e700fe032c85a8273076205440c390331975151e2a38343a0961e443f2811d04260d0a2ecc00b008e0bdc17e86c30432053413ccba304f1151e6548c7f0803039c3ce410d8426002c17084a1021a0bfc16682f7028613bc4988b2118e63024462832b15b605440be8c2924d232d2180cc0b0036333a13cd03f09610436109800b135e31cc1c08101825a011c85182fd021a044410c8e55214e06a4916840100f1002e13c810104f2002c6bf84a11936412c3c48f2505c2151c6d985d91b823eb41da87431b7e346c83783008bb3060c68d9133189d002e25082790016412c3c887e5023a0a9c67d82e106850c060b5851b131108062ce84b0801708046488279054e33ec1708301001632a2100c279020303e416686e50665002e182811d05c20cf43ee87b50f2a3eb40058201197e1d0c0808cba8403039c63f4101823a0404494854f097a288c2ce8cb880170c1408e83b50766054413980fd00160802180c305023a0c0419e4547860e40140b48d1a86031f743da82770402002c3ce8c7e84f33eb42a38c9b18e609e42a38c7316422c7c16685d9205109e60968c9116422c7c15389c3185209e41808ca902fe044c08688cf07690c061c38301053626f22a3c54705fe3eb415382e1094226dc6768d7f0e3609dc1c389c3189e0a6c06289c50716346c072910f209e03d24e1c12d01ae05f40d88767022526fe50a89dc936f0a9c67d89af85c212844d3c1231343412407b48cf8dd20b4c8654547854e33ec7d682e10942151c277871b97322e6c6d98ced025a05fc2ec83b502260434374908e8bb305fc462832915b5151e1538cfb05c212841c384ef19da35fc13b85470bb21bac166832e8bb304b45cd8b99137a0a6c0be92f68a8f1a0409683870a8e0e0c85188dd20c204422a3c3870a8e1d746e04547825a1d9c0d59061022513be091908101ed13a650389a687fb21b4801904a855b0ab41fe85870b0a2d3a1fec2ad16aa164c5f242ad8d7618dc31685d9055a0ff4257842108d10ff62c183fd09d20ab427785d90e3a1aec31b862d0c4a1c6c3ae869b0bfa11a443184b289df1c7435886370c5a1c6c3ae86950e1a217c021846e855b17642748583026a143c1568eff0a8d0ab627784e90d7a1ac431685830dfe1c0c5fd8b97055a26840228047009217ac59c8b7d06662f5c2e98305119d26864a78546855b054431b862d055a05f423742ad89d21c0c2778583167226845de82ad01c62c724d0c71d0d7a1ac4390871b0eba151c10d82b906660eca156c703172e1bfc1568bfa89df161427745d989de16141fe84ef0b0617642de858f17e1176638f86370c4a1c6c8c145bd826a45ca2a3c71d0c5a189438d875d0dfe1a6a276c441094245da274c54709dd0ff627786370c5a11bc27485bd03060ff42c28bbc87fb13bc31b8f8b0c5a11a41f883fd08de13a42de8edd02fa060c35e84ed0bb21c744d08a1d1451268638e87211491176638f871b0b0a2ef459c85d907220e344df85311385176638f87210e36290c2ec8307142e14c450d47b390da1e5c2df87a306e604fa274c6bb0d6204b409a84e88b7b18dc3168d808a8f16145fe44ef8c6e18b42c18be50a8e16f42a685490f6613bc096810b22ca11ba3d9cbe50e3e1c7431b862d0e42268c5298edd08de27840c187b289df151c35d86b10c6e18b427784e908de108c09a86bd0b06035c0d884ed8306035c74f893d09d916f62de8bbb17ca1c7c38e86370c5a160c237818301ae268420c86bb0d622aa22dec5470e3a1af435886370c5a18941c3846908de035c4d78edd02fa0cc419b8133043a24f45998937161a10841fe8be117d206e45e38e3d202e2da42de8adc935f2f944e3871f0e3a1c6c4db8531135d271e0b88b448a8f35ec6bc817d03062eec5f2871f0e3a18dc38d8edd138e151c50e8a350a6228b250ec71d071227722a3cbe5138e2cc438f871d0d761c8450e8547060e0c0c9608b7b1f622e524e3c71f0e4215244df8a17072e271a4dfc38d072226fa6bdcbe50e3e1c7435d86b10c6e18b44d08d7b09d204d46c0c46f0b0645926bdc583025a45946bcc6370c5a11ba568c41515a1355638e871f0b011df620a83bd0ef934c68f8908d123133ee67d8d31042a081c6bf4d3199f635e41058d9a99f7082410b82131af533e66c082071b3933260988b328feb085c930428b8516086c0fc4375a4a20d5c3c887f506e930be7de802a95ef0b5457b4c1f9b3236e43418dbe96971b545a54c07998e34440ad8c3a980b30140b6815702d230ba602c2df02aa054c61847c384f21f0a44ec6af113a054c0ac8c348d5f301444e86ae980b30e466081751a25241e72b890703612fe6987808e97eb2fd42248445183d2fd66f8844b18452fce3a381870e912f8e3a892e497bf083c1098d6697b71b347174bd98ad23f2a425ca471096289a526c139149920d611a87ff8b66196431e43d39f863b2a004c541107220d43ff87a107a6002409e4b7f81ce106c5bf4bd5842e00bc091906297a7007c08280bc95cf462484683f483fb04c410e831b166607f474987d70bc925160dc828d008e10a42e38247128a)) (q (ReplayFast.packedGroup 6 0x77617084a1002232fc15389e501ca03d43c9882b012e036c0a1800b026612c425b86c305f6088c48181dd1c1e38447028d0b0b1e049420d87d483bb002c258848d09260114467833c8023004400dc381029900460058703012e1a04005876701b6050c00882150d0604cc25084b1096e1b0c17d822312060774180802f0232412c3c783af1bee1a9c062801b18bd0ebe82587931056038c08c8215083e16a406283af1cae2b5c27b8c5b097a06146fc43af8b06166c27a84bf097a37e2180c14301b612c436182fb04463e7c09984b7120612342508c7b19620ebc6568301097e32b43ae834924f6395454285d3191d0c062c1859b11c232ca0eec00b012e04cc06d84b7028612c436182fb0446240c10a868318da332c67f8cfd005e049420f901b00821ddc3b480c51866006e0218697039a250a008c0110f3a025c00582e10942053417983bf03ba1c0c069888d118a1e3c3bd830108ea16a41068d150036303a23ac41b08ea30945bc8d2c911b034c6048c73191a32e4224803d041a047c20d8ac683bb04cc0ee401180161c0c00580970f3a00443b380db0286034c09982e1094212c483684b7118a1b0c24884930f120bec3ca8223120626844d78059040e22ec4468d8e917726dc72b8151221222ec17f8d891d22179472a49b781c6160c2cd878b097e12f470049af81c600f42d4912f081e37fa4d0c4a1118a1e4c4158d07024a163c50649038092108403c40118ece036c0a184a1194231cc00887031971004663f841b0b1e238465d859b1cae061c6548f9500212386073816b22051e7617084a11a4e32d407280f50f1e1dec3ce801b18411e7617084a1196a349c07280f50f2620ac04b800b028637443b38d0102321e7402980c506ea31846ef89210b0616742cd8e0922fa382a3cec00b012e1d9c680814301b604cc3818cb5094212c483684b71c121244249848d0f3a16a41038d8b111b02643ee479d8816104449e913f1bf51d9e381813309620776249848d11c1025e04b82a713ca358c067800b05c21d9c3418cb701ca07743bb87ad0f3a340c0a991548f3b033c0908bed17d60694770858702a2232c7064767997e358c15389e505c207743bb87ad17fe033c770815102a605646008d0b1196384a0adcc05187a056c665440598da31ec2028cb28e7b31cc65d8c7f080b046c0a9851b033a38743d540f78e3a426c39e908e812f025c381800a812f051c20282150d06002c25084b1096e05242488493091a0bcc1a4835102221d9c04b8cdb1cea356407185a915ae13dc0628d57097a31142318d5a812f1a0c0a482f306a204443b3834f042a0b84090888d01ee1e3c40b87bb0f3a270c024842110c601e42e880a1012e2c3c01585bb036617d40e5841f1add1e7634189af0ecf321465885911341101600582e1094212c40a48493091a0bcc932835102221d9c4628793105610146ae8e751ac21e742c784fa8ecf240c65a8c8718e632e46468767083626dc01e8031041a3a2a446c02f042a033c090888c93872d746fb4405880a26de2c985911c1126be1708404934331ec6428cb119161d9c63680cf223e054c8c648cf825e233a3eec0470fb9240e06780d31ab923861a48110919f0c6c08848c581ee03bc0928d0690f321c47d94829869e01e21e4c3c909691f8603e8bf88fbb25e401581b905f51e76092811919b91e4643c80a88ecf046c0948c6e875f107c2098cae867b4804100c09912850406836870680170cf4005868305c2128464c82010202050c6098d190707032c072807f01ea1e3c3bd808e8203002c341833d075e080409a82f705fa1b0c5d18101018a032c6268c130086074c8964101867a002c34182150402053417b86c3096a0b3435b82fd21460ebc09a8c99005e0b8425080db1a32039446e810101ea33ac3c781190d4e36d45998219227d08060058683067a32646de8201054e0b8425086811a8a3dc409080f70eee1eb40a483830eba066c0a8871b19d645240ae8db10e86307a353c0411205176606280cb1805151e29889d2880b048407b8e8314550806498833d00161a0c15384a10ece36f45ca8c99080a06ac100859d0b361ad46db8c1f15b633ac68c84bd208510160058683067a32642c182e1094235147b8812111c1100634182a71846006c4f243afa0da1c3219ec4a1067a0b840058215134d0cf61c0833d080a002c3418681196e053417b86c3096204d416686b705fa428c17080db18f606c40a88f9f0eba040463680e722c6100418283af214e323a19ec33d00161a0c6424405867a002c34182e10942160c2a384051961151e10a841f10511016642859d196d100663d840119490cf6005821505c2128409389a10016085406784050a8e0e0c341812705c21a042ec833d0336054c0af815d190231e43c88c7c8bb31a9c0938681067a066c0a885d9196e1d743a1871b0b0e31c22ecc1510bb21c6c640815719551c6e498875d0dbe1c3428888dd0e3a456a2eccc6702ae31aa2a3c0cf05c2160c3534405833205221a1c58719650cf63f087ae80170e04005410d8b2632d2080c70d0a2213fc088400b82920b84250800b021a326c0808143182a346c06580e501ea1e3c3bd916d089236ea080cc9b008e128417b82fd0d6e1b0c1668e910432395408082790bca33b460a80cb17f201ec2028978821b) (ReplayFast.packedGroup 6 0x2c5403c45cb843615947b2410d8e3a109c0a381490dfe028c08640f78dea03dc89545b994e611dc54f40f78b7213fc041813101ee1afc25a45b98ea213fc28586ff010604c434083cf000a183407b86968b531b2c99944f7824e4562067d17b037a033a150c3110d8a18d4150886088fb0c0c48642df932e11f44d4401b80360b7a23ec537136111e6297853d13590efe0408790875f16dc926437582d2343a1a1c16318590cf633d846f08d610dc204433581a206743d787b10eda184442242df85be301461c817319810c060a9815d02be348a0d1c04908d504361e7800504be099412885cb228618f2041c083028d033e2dc86c481071f34381850b0dfe128404180cf1b2e35146758c991ee2046c82591490eee307c3d68743033605746d840cf8942043406881a3067a0c0434180cf19d90c060688ce701c6164c8a49111183e05743a18d948347324c3418c9a821b34e43418d468107020c12f8148819f164c4614083894204340d180831aca338c6b98c8b0426033c82585a922921ddc2098d710f5a35b43a18ee108c6056a041c72f0602325463d8c6d019e24341818ca50e860d0c0414301841e128440041a39cee32144008d34821b002c25083af01a204340d18c8d19ca0dd468a41a38d06107410b8c890b523382086c4a1041e0c04086880118e5043609380d10e5e128419a8c7f021a054c073873d13f2068c3a18bc8866b083c4004301841e049c0688683083a0c046348cc30b260b9c46088668603083c2d48767041e049c2d48335060246321d7ce77075e34cc3418d36875f12841d786831002321a1d7cc831a1a334c8e683bf0f121e4c23e84790f2a20ec1d784f70e8634ea400c2e7134d1f863bc91a28faf1ee40e547d5808e086c03c47cd828e09640a4479d81ae04b45004767990631dc0a98c688e37312c68b816719d11a9e8ae901f181917a66a1815319d112ae2148b0f1f910ebe0b484aa82b7056c1d743e980fa44da19ec1230242046466a42ab882a0f52154c043141503d6023807880373014603816102ba30b2005c2a910aa002c19e801a8017142c1c0814d00160aa4155871b192e0fa437d813510aa0e0417084a101b627940d886a701ca073407a8b930f12010c79285e88e370fa437d82a910aa0e0406f871b02991a9e1c08b610d4d1c6e1c080a304aa1a9a1f4c38103a60d3c17e42ab855221541c082ab02990cf604c80a3070212c425b849109261f741f4806306791bee1c081488d4f0bec17e86c3026e1a9625a8ba30d490aae04f80a307021c0c287851105ee0bf436181d305551a968e280788d2f1d7436f927e8cd31e3c3bd916f1b4d110e0b584428c1b1c0c38d45e9826a06c40a885d99b4e47c462543af875e311227bcd0d1a7e11d628d8540880b3dbc23644018dca2efa1dfcd3d1a82334c20e85a8875f236c6a7438381a20dd60a9859322a10d6e02180d500f10c0664a859319050aa61c0814d0702028c04f82a90e0a10ac2888fc705fa0bdc11286c300f212d400e86a4855312c425b86c3092244e417d42798dba0d6a0eec1ad035e01e2008c5931b4d002e34082a70016004411586fb0e0a0e0425884b70d861244249842905f63f5489c860d01463b5432f86310bd625ba04bc0970a7a14c4534409794d6019629b8a8c80230044361886e80230e0400840518cf60192008c00b03ba10ac7d68011054e0b84250868105ee428c17e86b7059a08942888f57022209e404b8fc70c1a0aa403c81a704e2035c1d88050855300742f586311daa4b2a04bc375029d01461538051012e0c0415489a710a10dd600581dd08560bf41128fc70a22028c04f82ab80f200749654051854e01444d989a70bb109e60ee868100160bf4112842b05560bdc35b801104e63d5c85182cd03ba1444088800b05fa089421582e1094209e403c80bf013e053c06b8097812e0c0664e8cef182e1f8462840978426025c180811d18e90c061098123012d0aae411860c84f319e42f541fd9a52357c0a98d0283bb004415184b08023002c3808381002104061208d93053d025e3e682aa8107321406784048023002c17b86c30cd1002e15382e1094200444f2800b01061a0c65b80e501ea1e3c3bd840081070b846138383197d002e153801113ca002c04b813305c212840a180db03ba1a0c10a8cb71ba600bc07280f50f1e1eec0418d03023204040fe8223166637f435380c506ea318c6f080431242142481f41fd9ba632dc17d83bf1ae90406008810081070b8425081dd0d06004465b82a713ca039407a878f0f76025c0a18dd317da24c406d800b008a0c040fe82230d0e332413c8f951bc237f435a8ff306ae36342f4808283fb374c65b82fb205a07f46ba430197da24c409984b120da12dc3618493091a22a486388cf02fa44fc23541dd812e036c0a182a700222794005813305c2128465f80e501ea1e3c3dd880103ba0c0470780d31a1611d41118b331c0a103c45285a91bea081c21383ae88eb376465f82fb1aee0efe361900f17460ebe49e8d8c8603077417084a1002232fc15389e501ca03d43c788010f76025c06d8143001604cc0228301075e0efc111903f1992109c70288a51be90efe6ec8cbf05f640b46bb81fd85a2403c0fe8d8c875f102c20784150caa24f47028df504460d1426b913f205a1f5a180c0111c1d))))) (q (q (q (ReplayFast.packedGroup 6 0x25663298ec890d319c44cc8e64886325c41c9843089ab13544344791800a112c2228b008eff194495e877e8b9f1e442e7492588561a7a48ac92512b20f4448a499f8a7e29aa4ccd1bb08d9264e74c91b48347010c0d142bd857a0afc03c497193020e444b8495d8726291a4abc6031ec1250638a86d31eee3be249ace650dfe24ae328929c8bd324ac2f4492d8cce3e02495c791153e242629a8a8c91f314d454948f5955629ec29d8a9c9103445444044318736272a1c7ca61136a0e3c4f4429188ae10c491d4285850a0a4431e48f182de310a13bcd8704ee09f462448ed881e2b9a470c8e111da05a40b68c3691db31040b98cd091c3316467b81671a49236e50a8909137d227604088c28d5f0ef420683f6868716340ce415f913a1abc5e6815f0685235643688bd0f35233e9578b02918b1b0449648a181862282461c0d111d92306331892a819304840644095819a02523a6ce870e9922ee1c68a4c917319c487d427b841e22e2079c11901e5097612e827a915319c474d46078c0e208a140c66505011dfe361895c819303243bf48a58e3e2bfa255cda11a2e05c46d54453895637821c2c56f09fe0e1455880a30ade13fc229874f870a2ac2229d06b09fe14143a7814722ce10bc229846c911b2bec493838f14911d3e27f83850ae62ac405184ff0e9d220630387088e9f15f43a7857310f33e7c558487191e223d459b406380c601dc596486f9b4233a41818d9c90d311ac13d8bdc90cf1e543d58ee08d2f37d434b8da290c302045b9474fa0aa41ac312874e83cf164c0f34855819a277a428ce0d20ce36aa315c67f256a475a272d1410782139214cc3cf000a0a6414a922a8bf73aa443480148b6f2c3c2fd88628b6b16dc2da86330c564c4a422cbc322d1208e0ea907c8e9b1d3443c47c393a614dc4ed40cb818e034c6254083819603346d3406580ca020c5b7473da4823532395c6df25591a5e3418df08bd329e42e7ca7d0a6229da032d02300c915a636086bf12ad159632f826c8a23342c67486831a0512ae3418de888f3197c11b826a818b03143e142018412360a032c56900ca020c39586970aea01940a480650106142c42286df255a14445b580830e56142c0e3916724fa01bc100873d1046318c69481671a050c862c98b3685df0bbc692815d19a10bbe0ab8f7c85bf325c65f8683196d0ace49a8a7d14e614cc54a40658ad201920f0cc970952368a0e4c1c9133e07844c941c9839226540e485351331098681a8c4a80cb0e14032808323a62ac212cc6c50e120bbc7a742018d0216d42d99219056507f6725927c838f0b7c23c89990a622652032c8450a22142c03282591dfe051a04bc5e91a2d019642280650a161b7c04191d3255a19ec1c2837d0a22143c250871d126208040a3873d04ca094446a80971ec60a7c03c821f127a1c2204bc3b105fe208c6818cb703fa2f9a032c50b0dbe020c8e992ad0cf60e141be800b0a221c74340814324fa43a4037805d01ae1cf425583b10642098438289e5012e01940e344ab8cf61b7c11a8871053e3d3c1a98e6323ae07a47448b2f1ca9098636284930e120ccc13081e90b9e2c4c23642619d1217140e7826124250c8602e806f0aca451419082d905ae1c244a391d5095611b47ae8862908b020c9844823812e16e2400c60100f10cf6498833c8f9b26144c587918a7614b454a47678a6a26223a7c45b20ee10bc21388ff078211a221ac02f15950d9e01e8b3686bf10d404540ed86ce17dc617408381da028c04142c1846e21fa152c97905ed020e3aa80830ea204360868a6b25ba2992086c10d153e14fc53c410d8a7214f453e40ed829a04342db85b50c664c4498a8083021a03b42cb8f9f01460d7a076c755021a18ac35980ed0e9e16d42db9311010618cc3408e4b17960e0444082c1051e3922076c0830b2e2f2c08680ed02620e04440814703023bfa076c0830b2e1c0c5e58e4b0e86043431586350d0243e41c0888111f20b0431a862b054a1afc36080ed0172250237ac427243904363aa810c8d2f15d4558410d8cf6020c08682510e3a099431e8751085e10e4558410d81061bd434b81471c962b4c09a810d0361096e12d8e808d2f020c72586810e861d440a381350d2e06c239ec1310e790cfe11482a884c3098412681b912c909765a8833e8497092c12e863c8e7b1c740878fb30dd6423a39dc6271f6919d631092b08b9f19642e7826b20ae0f7411d8b1917190f961268faa867b415c22d4083810604d42ce83e5067a18360d880db02990f96041859d026a0cf40d88be30dea1bfc30a806f12623bfc0a1871d00160f942f3c06514d629a42988a7280cb019429e85cb8a5e2a52032c065153d0f961f28f8708b607a40de9056867b15fc19e424f84c6093a21dc9d30a62275219ec0830dfe13fc28786f524e644ac52c8183067a19d42f381a7214e07ac93d86750cf611bc7a5843b1d4a2c3c4a184b4865f27e4116c53113ed07a63139258821b01dc0318b2d030644aa041c703010503de0908eea8107020c00580f70e861cec39f810d0dfe07a4871822d2246234c074832e845b15fc07b41e98dfe020c07b85970e761cfc08686810ea21834269813103d2044424984b483d3143c09880450b9607a403c8201813e051a0f4c045045a07a425a8201028d172e09880450b96) (q (ReplayFast.packedGroup 6 0x24e600289448d0f001434346a1800a1a82465c00511950a4e00282929263001476f4247800a091a18fc005063d22be00288ae925f00149704915800a38da42dc00510b5243e00292f6921700148dc4905800a2c92478c0051d55235e002923c91a300147334887800a221a467c0051ce5231600291be91670014482487f800a3e72232c00508c90bc600282f090ef00148a5485d800a423a3eec0051fd51e460028e6e8e9f0014856472d800a426237cc0050df11c9e0029056810f001404346c5800a21da2edc0050bb51afe0028e788c7b001431e46b9800a1b121cac39514511ace33992d68cf3008c014843d10fd18d6576855515bd18ce21c8fba8c470e6486846178d961b1c50144a38fba4802180c959094629441808cc68c030594528416382c618040b8816502f230e2300c1630c2e344c0b68c4682c718040b188f11a21058e0ac81631875180630b8d508b6b0e644de45b3943e27341e98a6e873f19ac1cf4597808628722b4c6c3119d128e0ac8a0088a314144e442f98ca62312150c6790c0107b633c81ec84f30874150426b82522342028c6df00a109760178ad0838b1c845ba40b5842602d20dbc38b04f10036209800c819f083c42e4005800a097406740058d7e00141e784af036e033c31189fb094618cc39641b784d6033c0db8049008a114400283cf0d72166c17c89fb0389128e00285b30b2d09ae00283cf13f6033c35f84af0946242c2228bea838b071448740cf84d63bdc00283cf13f6033c311872d0bcd09ae228826b0b32140c2da426b819e3bdc3118005079e27ec39686b905f20aca067c63505e6114409a86b30e9e033c384859d028624c472581b10b6a1acc35c8568819f1d3c31a84510d66188c38180cf0e4e050c77b893104d6037c1138add11ad1d3e31a82f308a210ac4988ad30b3216d22b4c185030215a231ac005079e27ec319c6b905f218cc3c88a650947128c00246338286114212ec04304b9114622881488b2f24bc48a4523888a148a228c451126200141e789fb1dee1d3a291cab725ce2b22228c4510a1600141e786330d7e18d43ac859713f6148c15946358c461c9c228850b1dee00141e789fb05650bce281838484d718d4311826a819f00141e786b30d7e1ae42d9822305e6033a228d0ef08a1128e25184a91635114622888b3000a0f3c4fd85b31365248e26f8112921f00142d9890f12460f4449c42a1862a0a82228c005079e18cc31184510d7e2ad42d387590b42157c1594b3985e609aa59bcde10b2a3792598d00301e52c8e4a184b09497292c67c4b218e4208e4349863c86eb2c84591837519ad00660108019003e08ec5924b2f9baa163c6e94b2382ba055c6624b219a9233c40a98d1c963f314c67881671a390836109820d1ad12c761c2806490d34924217886310d111565858454962b2c546d3427784ee36846be827f18952c566d28c4b1b4634c468b4b138ce2476c34e4201842e08024a6c6e309fe1c3222bd07708ae253475149618b2a3522275c48d09d5099612b83b284a30944132863c880700ac4b084029603106c23f8f1b1601141e283850500f120062fc8e3c8bff17fc4004b0d843a3a4a581c59516fd2c0620d84f895ff01bc5d84afb825a42424c9c1370a2d127e25b849e873f0e444c992d8872f0e5c5574197873e065a1f0c60507c126fe30283e321b50e5e4ed8397144d25062d689408c0308f44df43ff8cee0ffc2ff925e83df1b8430081ee83db07b43008f0495cf20a43854add8a2a1c1a1c6c38d14412b5e33b8f04958f1adc3854811818e204480f4197832e2c8a554cdd519e612f46eb4361858e0d82542c18f04ad0be635982f894bb1b2c52e4a618dba0b2c43a49c38ce60adc905440196ce096671489c2837f1004384834f04b102ae0df80aa83df07bc89e4a5f947e2a841c889d494a70bdc4f0c6b70e11114e2298da087934c4443183c892b327844ac8d5094a328046888177198129360178fa71235292e10482131af90036105800c92db42fc16a896d1d4523ae122808a8d8323ac29442f98d821afc17c4a35961e208c4814a2d949614f452849f5951228ec1b989f4906b28b450d816918690b2641a8235059128b60b68a1a8c5f189c317869a943b021488281f100550d7e120835e93c325644f04a1b98ae348c0b38cf4942b378c68281691a5524be50a892f142a14e448f4289a1921b941444a198dca42aa50bc4291411285629d853d12151c9639286930eb9283614283b694171cb43ae46179416055c30b4a0b9a46058461f495992b20c046668165198d03260b180c8940f18a4318869a940305ac0b88cd893d31bdc097915a92b3055c0a98cf4877f05541df42c18e3e10e4160895886070c0c494497f92e6263c1b9897c87b3250c1ec802a8d471a8c52f897f073228624f0cd1302d2337a358c6b10d7a0cc20cdc11b0335277e358870c93870e4470c49819302270a4e5c67f1069271e37986c4802f005c98e49c3944a3efc4da4981944a0e344c044318dca2db2196c6e506590e3e218838e93030e644c049bf83e60a7a4dbc21d25a5235e46b8ab093672a6453c83d114d526c62a69358935f1c645d349ad839e196a414c351105126a635a87068027004c38349a7846e00aa4d0c48f11ce14924ccc2151dd10efe06183be92e32a7c51f837313f1) (ReplayFast.packedGroup 6 0x8140a082d506d2090c75186290c7609140e38181020a24fc01584730782050c71d84590bcd071e31480450152050c71d84571296071a102cda11a2e05b41ab8d9f0286369c9348c10828302a44be8a3f0302042c6d5874b1476153452440d58a7a2d1a054c0a901aa36a40928c9681ab02a406a8b251a8503560d58d170b3236ac28d8da70152015c08b80d519d2160c0a084ab040a12e427e84d71b4a156c41f88d90ff2467c8bc92371b4508162558d171b56146c054811701aa33a408780eb0a4a26220a0c0a901aa33a42819019192e048c6ce40a98152345a089c0c3232e2282054c0a91a8601b46d381e70f563c942c18141182203442d280d519d22e2480f8c4b03161382054c1ab1a2e08146d48da70b3236ac06a8ce90152135c6d2840f0a0213f425c81310226467441f88d90ff2467c2a1411381aa33a41028da90152135c6d2850109fa12e42cc8dab1b4e160c0b78c4b01ae325c8348da31026304472e9129235102a61028da90b3236ac6d380d519d204c40228b891a2e146c64b80e50152431c089802501d625ec4c48323095502a60a8817d1896032c04082750151081664b84f10b4e13c42cf80d519d208145c4818111950816102901b1a2d08162c187770f5a08146a18b4f0f21081610280d519d204b46ce878b182212942c187931056473c6d6878f101600bc2788b891b4e167c20d818115f612e486381131a2e009c3d985e31dd2292c193832b0bb51ece2c18463028636946cf847f008241a452684411b4644e45ef42059b3a1e2c60880db01aa33a409684a50b061e4c41591cf1b5a1e243da84f100a62bec25c8d171b4e167c0658463030244146d290c70226050c1399069004a0bfc7f08da323aa285c6b382051af91e46036819c8f171e3c3bd8da708922de468b4543a2f20f9c6d141ed8242227206ac0d5192e345c6d3878b094a36a42cc8dab02d607b46d284c3089f467480a886c83db345c0738da70f1612946d485991b5605ac28d84711822036c09a81e10942160c5c48b3322ee110422781ed097221b43cb87fd0a861ecc2fcc1431b3d07b61e08b0b22ee109c20487910bf245040f7870915ae07b44db478b9a2e04640738da70b0603c43c48f2511fe36a42cf841b0f1612fc6d284631896032c89848ff8232345c07380f10f2620ec6d38583026a16646d5816b0a36410c23a84710972130c2208445182236946d180db120616dc51a4611a08e468a26fc4a12096325a06acd171a8601b408d8da70b4a03442c18b890282447460884df18960354270ce5d08be09440a444df81a201b408d81e70f563c9489840d58b4a03e402180d5031e368443783071afa08744aa4471810601fc22490310121119e67484bd143910d62508516812f2bb46b3406d80da066404b43e5881e0a562318da480db2d141f28da90b220f946d4806d09be369464b802f169e10440208b2515960f9403684b9192e36a4252847080db369c0368b311b4101b61f28da9083616540a8806d021e04bc08a8b25064e35f4525803f01a210d464b406d87ca0544013801f01c2345c0aa8157189636845a7846708c6369c6d2804109c24064036811306521842036cc971b522e2403a806d017a0a5c14a8a4b225e128447f92f48c232e2442e44e19712138442e43e582a22c945988b4d168a36846ce88d31a2e0c9c0aa8c971afa292c625803f169e00bc5c4846708c6117c6d38da5081e1844526878f1b3e44941f28d66969f03446d34b4d966236840a8901909a62d1668b81591b552cc60ab8d16964b048464b4b218196407a58dc22b126d255e91c88f08c9b0b747b945a38b46493c4fb45a38b4627fc514853513e515b63aa856c8b471d64326850b035615ac2d1464da49e27cc4fb87591c8214cc4f8401d8c9a180c2e486270eb63d7c4ab92371e8a00745a685149337299c2aa899a91371d6c2cf483d8a061d6c44d472983564b22313c83d0c4e1824305875b0e52169a345c68b049520f694386270c164cfc05085148e534cfc0ee46278eb63b92265c83d21ba1c32264c4cb092a1324179850309fe11a4313842f0e522ac20a0c44902812bee25284f495db39540dc8e9324bd2b7e1ab8b4295b7039c18380fc814f058413e80a6916f05cc18388b722692b56215807904564b8a568c85d1e611a7628180648cdf0adc3a9866f0d392ade07184a901e12ad6598886c94df01147ad4a5190ba04524dacf731c46389242dc6e310b500d62a8839306e600d41ac8883112638aa4d2c6e3091a1ae231ac9a50c6a26d2514c56b0356295a40ad051102a10224d3c23b134d22f606388bc943b047c071886d094a41024acc42b267a4cea31ac9590c6926ae2ab8559150126964ac89a50ab2154c4d549598aae156456a46019f122db2180c9590c020c02418c37313ed0e361c68a3c85f30be47b943918722274a417c6771f16430420388310932251a263c82f0dbe131a427c0fb144d00662d68233109d0016002801890d300144344a19800a2c82128c00504a128360028afa837f00140df496d800a25b2160c0050581280e0029184864700141914a01800a28324f4c00513d127ee0028a18938f00144e3424b800a092a4e4c00521ad0a160028284937b00148ad425b800a096a4d9c0052121093e002824e87cb00141f24101800a04024a2c00515b5))) (q (q (ReplayFast.packedGroup 6 0x3044048c0db24f9020e0088d43009e33a46ce811d010600446a180470152050c8b38c97182205046d38c4b0c22345c29684708107369c02380a9114e00446a18135009e33a404b8d9d0106367c04880db192e0b948028b3b12ea0bfc6be82fd15aa0bdc72a82191d221adc59985e48123011c0548c11089249144cb40838022350c0278ce9008e02a40a081431a2e304403f8471010611240488519132e1de4720878d09be1f3204bc0111a8604d40278ce9008e02a404b81431cae459c6088071192e050462581190c220bcc21a406180c2304204bc0111a86011c054806d829a018606d8e568023011c03680a90022262a023c09700c236a40238d43015e33a40a88d171606369a04bc0af19d201846d480cb189612f425f82951b55018603080470022350a030cda700c236ac0578ce9192e038c01780471a86034408d803d02a202a468b8a55222244744638f330f5e128417f8da50972108c4c98d9d0fea2d646d68e631af901860578ce9192e038c0238d4301a2046c01e80cb189601840a880a9031e0f9468b8da114aa444423e911d1e661ec42508d9d05fe0c1c25c87051c9604dc6be8dad16661a1404b40af815e325a07ec4bb04d502be057804702d902be07e8047015e350a07ecd170f5a1ddc07e901b1b5103f668b80471a861ddc89d84a1015204c407e82f30a2e109c0f040fd8152011c6a180cb1896062468b818b1b5601840988da70b1a048492882e11b42367c0a2835712360d6c51f8d9d1da20bb2065cd17192e011c6a18121077d02be0a88ee0808f05440278ce9027636ac0c38da1008e35f418380af0f061e648848c96815f054409d8dab030a345c0c38da1008e35f4625827f010202ba023c13b1b56061c0c28061033e011c15081f11421011e0238061034e067c139813d009e33a409d8dab1a2e039c0c28c4b030e00f40a881b31b52047c25f8da5084a10846d38dad1b46032c019910f0f061e648c980fd1b3a0bfc5868fd8836704ec6d58187030a067c211862a833f011c09d8dab030e36840c28c4b1a2e01840f78da9036607ec2e8819f084e108c0fc41b383de36a4023813d0972013c674813b1b56345c07381851896061c01e806102a200a40d982430372359c01881ff03ea4c446d281a70102109c6d38da323e20ef476d41ff827636ac0c38da100c208140ff41f99b4a369c6d183bd11d907be09d8dab1a2e013c67480e7030e36840308151023e07bc3cd830301fa367417f81f91f62090c102cf0311b507be09d8dab1a2e06140a887850bb104f609d8dab1a2e05440278ce901ce04f46d4866d1b4e0614625879b0f0a2c820cfc061034d04f60a8813b1b5606140cf8061027a01240d3413d827636ac0c28da70196013c6748c4b02a2369420788d5192d04ee0278ce900c204ec6d481351a2e04f4625804301ae2ccc03c8da71b4a109c2618da3229a1fe441f8204827b04ec6d4804f19d2018409e84c31b4a012421181a6833f109c2118b14827b013c6748d1702a204f43cd886d192d04f63c291f11b4d04ee0278ce9097a054468b80e70cda09d43cb412785c22ad2030c0611a2d040e1798bca80c3049c081813d02a2067c674833900e601bc03080770152325c0f78bcb09720bcc09d85be83df13fc27283c90bfe1c220cfc127020601cc03b80a91712135c5e584e5079207bc4d94127827a080c0a880a91b5204ac0938ce9009e350c12285911b4e106c4384127827a36a40a881271a860b243ca87ab0b22067a164c13d01ce0ce40a88929060a1c3c6be412781ce04ac0a882750f2e03fc18184bd024d09d63bb901b192d049e6d081871b55040e08180a9254a4b942f341039b4a040c0278d43027a049c22082450022013c6a18151033a1ec440591471b4d0916027816d969e350a081cda5027a0544674811d0206350c68b80e702da28c46d5416d82a204f46748d431a2e05b4625818f1b422d3c23e416d99d2030c8128ce9015212e425f8da91796137c83287888207345c0818c4b19d211046d2813d02a2039c040816d030e368418187971e261e8c8d08adf0bf230420b6cc4b010204f4674811d02d9040e09e8ce9023a369419c8151030a060c6d5886f1a2e130c081879f0fee369c102c151233904f66ce813d1a86369c068822b040a088c6b3803100de01dc039893d1afa00fc1018151164a0c82102cdad083a369a09ec141009e33a4037807700e624f46be81511a2e09140a18c971822046403f82751b56081428d8c4b027a060c3d28da10f322b6a13ac04f19d206140c38c4b1b42030445b42459a2e013c67482231ace01bc03b8073127a35f40a88d9f192e0ba480280ef060e1e246d087a1030e060c6d58c4b0a3621820b6c4431b5505060278ce901c6325a09dc2e51b3d013e68b80a90f3a013c20c8da71896036c60887e1192e2e2402780a90d0e367409184191b4e02fc3ce85e3005e1e343fa9125208a49446d68d6709420b840f085c72241013e054879d1896325c0968da1028205b40a881811a2e36ac0728081040a367c1ab813b0f4a1e9c3c6878512363674040901f015e013c13f92511afa0b848b0416d81521e746258da1025a06c468b80db1b4e30440b69268840b345c04080e502a2050c60880c10a3604f43d387850d4d071e13386750e760b220a0c0a51b4201140548d1702da) (ReplayFast.packedGroup 6 0x12362aa851e88cf0df48fe436589260b7435c41ff86ca07fa177c2ef0ea2291c233853d147d119e3aa82ee8027119c03a801285df19f474b857506fe28f42978a3e819705440cc82ef02ae3ecc0654323891a0c8c51742598916154c4a0409584b202520b1c01b02c6136c18f40b38cfe02ca11bc2372461091633b8f7a8047008c00f80990489137e1c98bc489072234241899089b34a944e944c9846a0adc1d480bb1e1906561d481ab032912ae5ad86530cde0ec20c7c563031e06ce2b184070365025633593228033006404a40058032001223bc01915a9018600c806088e300644d342f980320be2233c01915cd116600c8b2288af006428344038032100a224c01915b9110e00c896c87cb006436043d980320f62009c01900250f6e00c882887a300643bf42bd80320af21dfc0190ad10ef600c8844873b006490842a580320a92076c01901d9077600c81dc838b00640e2436980321f8a1afc019207d0d5e00c88f28643006459a41a78032069a186c0191659075e00c81d68613006459443078032241217ec01916310ba600c88fc85cb006445242c980322bda160c01915d50a8e00c8a32854300644ce41d18032074214ac01912f50a0600c83da84eb00648964271803209c2135c019129108c600c823084c300643ed4245803225ba11dc01912cd08ce00c852a845b0064777421f80322592102c01912c507fe00c895a83f300644a941f1803214520d1c019129d05ce00c885e82b700644a5407980322dda02fc019128d017600c8942805700640154049803201e2022c1731999010e6c283051b5d006600c804325ca24040f881a28087006447b92e50086240200cc1f9003223dc021c5310a7a14ec47788e51dda23a200ccf9f03fe07e40d1896b12be08143a1873f0092010c00c88ac8087017c02e8043008a05440d8815a8093012402184770dce247a102c1f90eb907fe0fc804900861d5c4af933f123e14bc4a8843925a107e60d18759120207c62af88ef0a6e408c47241ef892a1c7c3718b6c83d74a6c6eb41b38dda19dc2f58fe908563b0410f81b3258204c403c86ef08d2482431b890e83673fa433b86ff0991063e537882e820f15fc0c7930b020d063e2bf8ee280330064555410786fe041c00c88f482771854549410780322aac1bf8a9d0c2a14c454940d5885e035204ac9790d71006604a80191546063c52c8a27059615fc33d9075070e1b7c93987190e3a04ec217891d2516195c31e8a95020e0194544848b13b6289c4808ebd07b63dfc53e89ff154e1b440d941079202181c11d82370a0e041a09dc09506fe2a7c539813b0b9507862038f8282772ee409d401986fe025454f857f0cf641d41c386df24e6063c93a8a5900322ee4945813a803307ac32085bb0b56276c1198a270596240454f8719152a006454486dd091621d43b9852f10a629cc8f9891d154e0a0415381e10fda0dc496c41e181460ffc76a8267046e43647bd882903c107ae36686cf14fa002c4ff4019952a19044ed82330cca289c16589010e3207bc3f7884b25b207ac55385ef00320c3428e80f90db628bc3668a7c83d70dc41ff929f1d8207ac0d3814883df19042d5866510a62d8c8f98a731f9a2a9a06ac65f0c7902561bf818f14b2025416382cb03e227aa04ac18f03fe07e41bf81ef012a1b2c116409586fe15fc36f92730cf641d41c381ef03f2190c93a854723ea035404a41ef977207ba0ffc37f03e107e6321857f0dbe49cc1bf8a59144627541ce89f903e3002c0f7c10d251617a20d9c30924c61b6a0c7c18f24ea291c298853b0366185451e41e184760a920d9ca2d2516293a0c7d27506fe28fa09dca7d0a7229ca00bc017249e25c200bcfa10ade04ec00b8615087215d498a917714fa19ec2c1818f155616e453989010e3e01944fa81b309e6153c6f6897f07a2390c5518679093a269c3ff41b380ca381c4fa419f8cd63b9a002c6530e3e0014160401782763e842c180170b722aac0c7c6530ce204ec4808439112105b60de89c6802f04ec21c80170ca619c44808890802f04ec4b4816d1c8625fc4ae84390b061c7c3ae8de1076e08d446b863f1556160c3ae896912fe25742a88de1002e0ed41db85ed1396417c3998aa282db3e842c1848f021905062bb90d4827704ec7d08b46827b14ec51c413b827614f44b8413b81aa0dcc726853f1471035681180d513e627fc29f8b4681ab27fc08d89f7091e38b44b88fa101a9047e2be811d821628ba08dc9ff204614dc5a340cb966e354a05cc60d029102be06d81b081532b4426c8fb2812f13fc0324095a65e1c8a041c0b901360d7a030c50f174612dc4d487e30545013e2089118808f00fc7854011815200446a1804f00c21c6c6748d1702d236844908d9d02d636ac0238c97010630440a18463220a367c6d28297170a35f43c483050f2a47848b38da88107325c0088d43009e018468b871b01ae011c054927d1b5219a480d40619a2e00446a1804f19d201846d4811f0282325c25280f10f123c9404a84bf1b4a020c6d584630bb1025664b80111a8601846d4804f143a33a2041cc9700c236a40088d43009e119a030c0830022350c02380a900c2369c0088d430106011c0548e57089200446a180d704c1020e6ce80831b3e00446a1804f19d2011c0548c97170a1e3c3bd8da7012a)) (q (ReplayFast.packedGroup 6 0x16b42d5805b1756109c1ab81a304362ebc100822116e22d7c0188fb302fe05f45888b9f160a0b9c13f87b6806300c42d685ab00ae0c7c552880c80b7037c096807b17162ea402585b10b5a106c05f87d500922dc41018229044200fc5d78b5f043a00c442b8837105a016c3da88ab018e078c57e8b0504e602140be80bc817f106c09680070b5e16b42148421175e2e9410e8857100a0fdc8ef84b90c3e2eb203dcba9000e2be42d785ad025e089c03d836912062ebc5d280bf16921a1c59f8b9f0d4223b40be8b04817f2c445d480d10082089c32a840b009616bc2d6802f017e2bf41fa88050ec6084412a8b5e81932eac5d4859501a205440c580fd175902fe0468199028901ee5d480df01b203745a48b0515fa02fc03d8baa817f01f4097800700962be42d785ad11862eb446984d3031a2cfc0888b9f11da009c5d2931108c2424a03dc0dd15fa036458280df169202fc0978ba9000e165458880c9175a3d2457c82e11196054486f8b3e800f012c03d8bab02122dc4003812f062e2e7c0928ba103ca080c1058207175e2e0c11680df01b203745d48b49160a2bf42ca816104fe24420f2c07b1756079420d8ba883cb0bfc2d885ad02122dc40f285ab000e1f1c41b87c5162200bc0928ba1025e00fc025876b017e0da42fa8bae824b2c4403d8bab082e012c253820d10061e4c092400782122dc403d8bab05fe16c42d68b8b041207943e087f31622001c5d08093882e0832003cb8b02122dc410482ff0b6216b40f287c10f722c440e58b5f1fc201ec5d587c7106e08745d787771e26012c21485c723aa00a41f591390942110405180f115fa001c04941cb8b6216ac17381ca82130c6c5c5807b17560bfc5888fe104321f7c42c8109174208745d792cd04f62d7a10ec5ad0b56085c20f85f4821301ec979810884331ddc5888bab20362cfa084c31b171601ec5d582ff009616b42d58109175e085c20f85f5106e1f9c1a0420d8b5e16ac25383d482130cac1928af90d720cac1928af9043a0a340848b83041a0c6c5c5807b17560bfc025804108222ea4069821917420f148268b5f00622c4417390e6843b04245c1820d00f62eac02585af0b5a12e426e8ba5008210441fb8805162200bc8f18ba88213091c084810b17520a6426e8497174a087406380cd160a165c57e429986560c9457c86b8848f0cac1928af90d720cac1928af901d6091c10e828d974a10942f0424786562be45d480d1018e2d24582817d1289087603d8bab08220104106831b1716012c57c85b10b5608645d0893916be00c4588876905ce1f5a10cc07b17561044020804b0b5e16ac019805b10060f542538b10841b0c6c5c58af9043a083c10980eb16be2e0c0dc8939051a2e84106807b1756012c2d784b916122ea2106c24705d2485203dcaf9026201ec1068b7106362e2c7f0821d042e083c10980eb175e2d7c5c1842b14123a240dc8939056a17144009212841b01ec104820b17161c145d7407b80f60522067c0d1068501ee17f85b10b5a033c5b881e50f8e203c2d7807b0972135c0ddc3fb174901ee17f85b10b5a033c5b881e50f821ddc01f81bb162200bc0988af90b5e2cfc072876100f6020403f8b0515fa035c0be80bd242e151c01382d909522e84213923706b60a6444f40cf83762c4417f831b06562e2c7f0820d16920c9c067842715a616745d940cf967e03940178af90b6216bc4a2817d019e2c145af803b010206e410c917b0ebe09c43ba8b8115f91036254851b14ed0c9e18d8b8b064a2c4417f85af0b5a12e426b8ba5064e2e8420683f7100e104e3f9804d89520132193c4cd15f2109c19386f9175d086e10d81a2864f00bc0988057063e203405f87e5009209ec10c8b5e863f135c5d280410096015c209918e841b0c9c5cf831b17160bfc10684f702ae2cfa106c0d1175106ee58882ff15f216c42d684a103762d2410684ad063e2e2c7f0821d09de0b9c5af855b03ca150c5b892cd175d156e3e087770ab508361068ba0843b2be4104821c841b06ec5a484a1162216bc2d5820d07aa200c3c9855ba2762cfa106c415175106ee7f884a116220bfc0258af90b6216ac0dd8baf06ae2e0c2ad8803009a2e842568055063e2d7c1068b8b05ce072c98f8e688ab712842ad8b10837706ec2508b110a862e8402688030ab71e4c59f8547809641122a1c2ff15f216c42d684ad063e2e2c10b81e5043b2dc4192832b0d7106ee2508b1100961f043bb8125a08a2cfa02bc5af0b5a12e426b8ba508260fda02ac42706ae4754112802903760d7c2b29138809b16bc2d582ab1751012e0258b4902422c42025c547167e2c4408c8b27024a2eac072804d0096015408b85b10b5e156c57e80db00ae215c3da875f01022c140be821d0a862dc202bc705175e015c02a85ad0b5617d22adcb3f162204945d58705175e0394026804b00ae01542d885af0b5a16ac03f876110b217d22a3cb8b02462c422a1c5b10b5a078c0f2827305fe02f400f8f30843b05f406b821d0636422c49d8b332012437458690b28a57262c4c48531131d147e6538c7d02d231c228eca830ab22a8228aca1b02eb05d40b7816b186105d661d8175198d143e39086b10d45141e550839b07260e644ea8a3f1fea288a278c00b14c9139628185a08003034400044e1893a00aa007c00f220d) (ReplayFast.packedGroup 6 0x9cc05a8010807f36bc5db82090426085c6c28d9f007e3762026c0410bc6118c6e7404b81a2374a01fd2cd214624e2018c0e103720f3c1108bb701be0d5c6ea841719464a640188daf0266479458d8dcb1b9e00fc42e8d2119e612fc0b4812704dd00fe18e85de80630d5c6ea812b0672105c070801f004e06e41e7822119460a9494c81d904aa16ec60d844b20e60f5a007c8552089001e11081a2800701ec0038b491752000c5938b3f01ce054c0078b050102015a007c0071692000c5938b3f02a62ea4068804b0c26186c00787a30b26079c88e87ab0f7e00c45d28463175a146c2ae90bb027d00c65d480071692012c0f387ab100a16bc2d6840f07e9003e3d680071692000c5938153175203440cd400780622e8401f8bab084e2ea40018b27007a012c2d885af026a2cfc073800715fa00b4066807f0ec21d7c3c48775001e2c1406b804904061da4588840f22da41142768ba4801f000c59380e702ce015a003cb1100622e8401f8bab084e0d7c0018b27167e039c5d4803d009616c42d7802f009a1284078800f0f121e4c040883b160a016c25c8007175a16142618475174a110458785b71045001e2cc800722cd016e0018b27007a012c2d880e7005e16bc0078081160a03c43c488050b5a410c5d68463037501360188ba1007e2eac213835f167e021437a92791f1246dc32c8529156201342cc805a810b00c45d0844d1f0d016e5d48003164e2eb40b5844e809b00c45d0842700062c9c25c8ad30b3a16645d684c3174a0f045859141110100fe5d4803f167e2c4420d85c0807f01340018b27007e2c140b38b3e809b2ea40268b10807f000c59384bd007e2eb202bc0c700062c9c01e805a809b000c593803d005e038c0268bad00ae00fc58280c700b6020459f405b8b6216bc90f405780062c9c20d886d0f3e20ac2c78056809b000c59380e3083612f42c484a5220100fe0018b27097e118c5d2403197522c4401885af0b5612a4155403b8dc6145a018cb1110061e4c0018b2700962ada003c003164e00f42d885af030a2cfc58280e700b5000e5888149167e000c5d080330b6216bc072800702fa2c1401d80810ebe1fec0264007800e052459f80e500062e8402585ad201212e401888070d5e2e9426b8bab094e41cc04940318006104c5d04003800e2ea4001803f00622d242ca858d1756234c5d64031967e001c0018b1100622e0c57c90091f52009c012801f01d202145d7808d015a2e2c15287bb23aa1e3c05340858006001c80484b9025a00fc588802f00622e0c5d480d30b5e16b42d58215083a1a0c18f85f31756215c2c48805175a0fdc4918ba4807f001c0018ba900622e0c2d685ab007e40247d480e9010a205c3dd80ad175e085420e86830be502b600f8025004e2c4457c808d17160a9410981cb23aa2d7a042c003000e00fc7d480e9003e00940139009167e2c4457c878f010a2ebc0468b8b054a4754053d12516bd023624c8a02810b1e3c0018007007e402459f8b11005e00c45c18ba901a6085418f901b175500fe0188b8300962d2401f87b1145500fe0018ba9000e16bc404803f1f6612e426b916b174900fe5d48bab0836205c003800315f200fc25c887b173a430c5c5821d1766271c5d7403f97562c4488d8b3e8007000c5d5815100622e0c5d480d300962cfc01f8bad0302062c0c68b49160a2e7c2ca9253122500fe59f8ba900062eac20d815100622e0c069800700962be42c4803f174a10841e0808502fe05f45cf8b0504fa02b440887830f0e1104794881922ee1204250868309ea2ebc25c84090bba2832042cb3f007e2e945d48003175616242a28031000e2d242d0808503122c140f68b10810b0f042108b9f01da4adc40a89c0807f2ea40018bab0b12106c02585af23be12ec402882109f1000e59f8b11005e02145a48427026205440188b831752034c02580e5007e000c040807f160a2bf40c5835b175a080c2c68eeb2222103c25088bf174900fe0728085169200bc213813102a200c45c18ba901a6012c2d885af011a2c140c58bad0b1a033c88887ab09421d7c020803f174a2dc445f80b101e902365d480311706012c0f680a7175a06345cf408582a22ea40188b83000e16c42d785ad02fe05f459f8b9f160a23b413e803b01022e940568c5d0f0203843b0807b805e2c4202dc0810ebd015e0258afa806300c402b805b09722d245d48bab0b2a106c0688bab1692012c5888acd15f5016e0188b491752015c5d5859501a2012c2d885af162200bc0428b05007601ec0708b3f0102055402d407b810a2c1401d8007162200bc0188b491752015c5d585950836034403d8b8b009604540a890e100962be48c9876d175e083c1048b5f12722dc2042c08d15fa001c588803116922ea402b8bab0b2a106c068807b1716021448b8b9f017e044408a80750192062c5d285a10782205407680bb138102fe0178007004a0a2c59f8b7102ae00fc10480f6811b00c4046814480b71d7c442405780622d2403d8b8b1752001c57c8131084e015c5d78229067e08b458280dd15fa016c396811080b716bc25c84d309ae2eb45d283e9211a45aa02bc13101a2001c02585b10b5e085c20e805716be088402482a901ba2c1457e803b005a41e403e831f0ebe03840884057842e2cfc58887bd039500c603d8b8b000e)))) (q (q (ReplayFast.packedGroup 6 0x3484020802d1ba604d40268d21000233cc65180e3023203c45f387891e4a1e8402a8185030e31546e58081008e0e245a14055800233cc65180e3023203c43c48f251a42053488291f118a901360008cf31946038c08c803d02a2059c0b48c551b9644145b589211836118c0088daf019a373c10986d8808300b46e9800119e6328c0718119007a010409a804d1a42059c0b48c551b962dac4908297002236bc6c28a4b01a60c143b780f109de102c018878e809b00046798ca301c6046401680f10f123c9402082731ba63484023917518a9011e063910e808300b46e9800119e6328c07181191a9a0344020873d22ad01060008cf319463534068827301c6046401e80f122ae1e3c3bb815d0f9e1eb46e581a5051e0a5c0088d85040e4ba423d82ae805b00b40208043800233cc6a681531a410106016813502a202e2016cca3005a109c03f402d8942374c0008cf31946038c08c802d15a612e407f879b006600c42df4033800233cc6518119005e00f40b9870500223764069841d133100c6170800119e6328c08c802f007a36bc78c80070022034c1098ee9233210746e680551bb100b62508d211a9a328c6e980d1000233cc0718119005a12e443380fe805b35346e980d1000233cc4c9890d000233cc6a68ca31ba603446d7847d1b960bfc1828d852636015c78c400f9cc63612004c2ff000233cc3828e630085000603d802d000200246a68ca3009644440728d20800300246a6800f1bae161c2508001001235340078dd700b63754098807b009a392c5e585171992102c213842b1b9e37346e98dd9008200cc0688047022200c46908025066a044c10a820b18aa367c1458d8480ff12a46e64047801235346518121033a011c3d7407b80123534007807b1bad011e6ec8ca3005e2f540238daf0636361202dc4a51945000602d8001253200046e68dd3001e375c0048d4d00b637542c5812901a212e422287d08003003c6eb80091a9a016c6ea858b097200042208dd30252034458040018002373c1e084e30012353402d8dd50252003c6eb858b09722edc587885d1ba6106c27c882100fe11c432c846480ff003c0048d4d03d631540618f25203e3482000cdd30972016c6ea841100123534094800f1bae162c27c8821100a0fe41f983bb12323734413880b07e239ec5db80d10002120423f85f10882376421489a507cd016e27f80091a9a003c6eb80310b0e374c02680091a9a003c6eb805b131601ee0ac8d2080b712e426b8dcf02a2103c0048d4d001e375c06787110f561104402919f22d637341dd9236809b003c00485a48063002402d8d4c805b00246a6800f0b0e375a004c02d0012003c2cf402d805a34840048dd5001e375c6e98589131605bc3ce8c54805b34840048dd5001e375c0a8817d18aa02046908ca301ca406c28d91ae801300b40d5802d001e375c0268d210a36374c2c18bb71f66431c01380e101d203ac651852500f612840048dcd0e4e0ca403f8dca8013328c0078dd70a36105422280090a8205c441c8dcb0f1a4064018407b976e29dc2548dcd08624882026c02d1ba6160c09684b90a02135c6e7840f009a05cc00880d300f6036c13a893d045636146ec86830ba612047c283f8809b00b40d5800f1bae01346e58d211c42146c03fc171131101366d784d71b9e00b428084fd0972374c2c1812d02fe328c091807b04ea0134690407b9026306a026c20300de328c01790691026373460d804d01a6031c6cf866118a9013620780410ec6486c402844122f248da016cd21005a135c6e784b9001e375c6e9840f009a05440be8c55117a21048ce404d809a2edc054404d805a042c01fc091029900b6096800f005a043c088817d2606375c0a680db061a2f2c7d28ff10dca0d2c2748709044a3c62018c0f1024636ba016cd21001e375c0758031005a3ecc01f80d717a61d3429289a2807f306c62a816f22ba306c62a80c10f023c4c5f7402d9a4200c460d8ca3025a2edc0a8817d020a178c62a80c1203e1e0c0168daf0dfa2832018c0eb1a42003c6eb809102fe04142fb8dcb0a4a146c1c68fcb152d00b63c6802f01c20ce409180310eda102c21a80f0801f2edc0a48181025a136c0538daf1a42003c2cc84d32246328c01380e101d2048c82c8dcf0082374c2078031005a024460d40319b5e08241098217041e00fc6c28d9f1bb235ac0188dcc805b033412e876f1b9a12842de400f801e01340168dce809b118c0498c54805b00b46e680a71b5e34846518dd5025641a46e9402d8292029c6d7800f1a42328c6ea84a5005a367c80d8793105604b46e98b2f018e473c62a8dd908520cfa016c0d31ba5003e6ea800f1836328c2528d21194603940538daf025600b46e7804108221dbc109820f1b3e09546b5402d9a4203940a480db014e36bc095812d08c601ec2f1876f0406085c49b8dd8801f029c6d78dd5025634840a4812d030201fc6e7807b235a03846518dd3005a003c2238dcd009a00fc3b7402d805a36bc6ea812b09424a640268463007e45dc62a87690882472a03fcd21005a029c6d78dd502560104208807f1dd21e3c80d8ca280ff348403f80a71ba600fc04640a7829206045db88ca8127031c6e9408d9b9a4a643be408588c6315201fcdaf041e00fc6b5407b8836374a02dc1211945015e0dc90a71d0a) (q (ReplayFast.packedGroup 6 0xbb409081730291048624e862f0a51045e38086b30e02045c33891d0822f3e7c3a983b3002e1c0c46d8dc71b8a045c176871f1e921a343498173025e18f464f8d4919e20ba40718595135a42945fb8dc2822f3e7c3808a071e9204bc08b82ed02e618ec31880170eb61d4c38f870302420ecc46d83751b8a371c68e8d490496165487f8c18824318ec3148285050e0dd40c8898b104a37144b08dc6822b0454090816502e2343a090cd4902b2347208acdc91a3e055c6a5411386920e047f040bb8796127405d41119f3e2a7a085cf9f152903063758068811f1d5455c407d80fa0304158808e82130a844e941059f3e2a2207fcf9f01fe2bcc2a78ae081ff3e7c2a8855915b103567cf810c818f19ec06a40c3818e030a074c13101d103f635b86fd05ed00f6370803c81ef24bc16c82d7077903d6083806081e710e433f82e481e314742a78551151503be1c88a3c819f1c5c06740ed9c1a11146f940eb8b460182074cfb30dca26f2073d2a5152503961c9813906c1038602e830881b31d5453a40d383e60172068c2ef1389033e165838b09161864246848b106503361c0865f014608dc1ce4045906a14540228c3e819318c43108b3904d9031e1cd8394818716d44ee40bf8c5a4a4a05dc43f005502e67c380a303d102d64ee8ec3016a275c2a280b90176275405f89d10ab2154c26c8060817f3b0420381b3253e11ac273908b0b4102ee2a6854913a215bc4e940b9816a151476189d70172153437789d081733b0c4eb80b513aa02e40308559031e274205cc9d5016a02e44e8855309b102e6761818f13ad02d676189d7263a1cd44ec86d50fd22742058c6890d1e18f2056c84f151102a64d88a810a922a2a053c345068e0122030c061131a024c053930d0a55029e0308039131901867cf80a700c202a4285898a8153160c05440a7812626240308f9f131e190c05388830a6e260c00589731fa6255c4be40a79c3e02b404989890162261c95d80a681633ebc03040ad9f3e02a6295809391c601864c28f9f00c2024c4c589850a763e7c4c740a786fe2642049c98523de263c9278766812323ec5a9828f0ca6242a046c17502ee05e40b88c2c8103197c148407f8c020fba03dc29b1cba0a7202dc23504da18940e34059829a08e480591ff06da0b5402c83a700b63e7c0d5807f04c6021403d89e1038a1d7203fc0592016060c82e91c708dd016e7cf814d014608e41b68ed900b206ac9178ab080b308e41b6814d23fe1adc16e82d5245e036c7d48f9f1dae01648fd84670cb2016c0998e5721da01fc8e3859d0a16140c3a39279011a18d44f280810a2102362ce819910a2021e99285231be502060b581c880b708e41b6814d1dae3e7c91780db00b601cc03fced9056501ce2ce927c80b71adc56389070a160aca02cc23906da0b548ff814d010a01fc04091ff04720db416a8085029a421416e809900561adc361805900e604d40de870d0b8e016a02cc23906da0b548ff8085029a1adc36180db00b206c202dc437079901662ce870d00b608941168058810347fc11c836d05aa02140a68263210a0b7404c802b0d6e402c06d8721078e093c49980810e82282c0d6859d11621c32042c13316ad020611c836d029a01fe56389e100f70894138405b844a1c8443f816c808f011c4cd8ac2808f299c2ac8553132900e63ad8039260201ec02d80390eb605cc099804680b701fc02d875b0d3d01fe01c850b0eb6169a03dc0390a161d6c8369316807300e43ad8653219d00e601c807b261a29f201cc07b0c4e299429b8a770eb620f4338855f0072226c9028959081101ee31384a1261a493c1594061931e14fc4c1405b8c12182c0ee40598c0e436c30281dc80af0a5c88b4055839206ac558405395820ec2026c671010d012e38c8a60808f01c4030404386aa3cb2020c2d307a1000e03b800280470e04011403d80520912019c1ab24b900c60ad887c805f1c841b2402d863a09e2004c6bf09a9000e1f1917b0b9900060018dd5000233cc0168aa9097e373c0428093001100b60048053000637546518d21165e446a004c003165e000c6ea800119e6328c071803d001200b48978dd2805b00046798ca301c6046400480f10f2620ac0018dd500b213ea004c00300b63752001c00119e6328c0718119176a000c0078583005a35340258031001244440ce87ab0f5a1e543bb886d221203bc24386d1058a0cec3b88daf0fa61c1417582111bb100260178dd30062003c0168d4d0096160c0008cf319460464207841d1b9e37640ce87ab0f2a21b488484b9001100be018800f005a35340258583000233cc6518119005e0d9a018c043005b003c0008cf30b32375c016816b1a4100b600785990356375c690851b249e2622007c00119e6328c0718119005a03c46e980411bae00046798d2102d6011c4c5858d1a9a003c65187890f1e1e5443684c30a9a373c211803300622dbc4bb4047800233cc0208dd71a4205ac0168dd31946038c08c80471a9a03c41fe8be70f121e3c2618f250f2a373c21180331b5e0c0c1828dcb1b0a060c10d8b2118a9003e0008cf30082375c690816b005a374c65182e101e62ad43c4878f0972130c3ca8dcf2212108c17f80331b5e294c182800e808f054407180d10b1a4442020c02d1ba600046798ca31a4201041c18d4c8083) (ReplayFast.packedGroup 6 0x1c0c09a800d1dfe00248b380bf01d22384030400f826a003477f8009015e459c00790e505e63f6a007c135001a3bfc381800f036202bc382869f001200ec02d82f3026a3bfc8b380af00220e3c02a80c300c100460088de9183a316410a807c80b71ba40648748807701c41c2800b08a600ec1a48261104a19d43a4400f801a459c09a81b1015e1c0c77f800915fe0bcc02a800f0cea4a3a02ac2c92161003e007818d02fa05fc02d86750e7615444938de7099e11b2006c00d0a0a021409a8703001a0bcc282870502e6063c398815116ae099c2b980a300a90036031800d00dd02161a581a680df3e940bb4063801a0352028c06d0a72044201fc183025900360068ad3084e3e62006c6fd0e061c147a08173034e088c05c4009801a002449081350e061bf438283ff15ae003c7f481730a2e0c5449e814315fe211c01f818706f206944738051037e1974069403f8cee07a4237400d8012248438186fd001e0bcc0a1800d007e0c3403b8103079211cc8af8230807f01c48a2846b1af23dba006c7030e0a002400782f3001a050c37e8921030e04840fe81a511ce45148e98097067a1c9c5fa80b2801b2484006803f204e1a7a01fc0e106190036338892100de089c08181210d320f248af400980122484006812100c60f6a006c1a906e200fa004c7030012003406f8010801b1c0c0048135001a3d24008400d826a06c420c81210e060024382837105fe0c5476883ad0752005c0fc84510846066c00890710d023644709800d1c050026153870506e22484042807101b62bfc37e830f062a06a404d87210fba002411d81fc81370dc433a873b04ae3c141db871d1d2e1afc2024085854e248409a8121083206c40a886fd013602dc00b808505fe0eb418a819b197a31946848d9102320312042c08522c2074205bc2a706e2016204dc121083204d40d886fd06e2248427f845108ae24f40fc822303a248bc84281ff040a0b7420180b7013621e20e8c371238e2fcc13240e181be035c589409f83aa026604f809901c1008e9468653046a0adc1c081d1004609a40d6805d03a61a9200cc23d048200620f1c1b90e16180c9a740038cb20ddc3268e3d1046000c1ee81dd246a00aa0ecc2db1ee5074615f8ace839b3fdc02c41ad835a14340a784b1013201720e5c65303ae0af47c792470046017422c814d013e1a9423b81d32485072629b8a7680bb124424984a300b9046e08d89f680af015c199404b8b561b1c025405383761d54029401d8c4e0aec2e4865b0c063d7c21388b50e1200747c482f0838f12e407d8bc0838b0d6444983730d563bf471541c1838212841d0837f022e06220e0c3a106fe110c08b8a7914ee14c403641bd8a6214ec53b41bb8eaa2f620dcc70d00361c1a0d9c3791fe102f61c382ad0a1d022605e8089264d02f605e8eb30c764c9a0d2cd551af1068e5a38158833b09ac00b40b3958a2afc29880b2833702a40be402188d6476c10f93108037006c01086fa83270c040c9806083230ed449883b881170a5484381cd05f5006638f84e10031008621c871f00360d44952834f0dee1c0404580290042421c00c86c503220d440d880710042009405780d508b607445c741918b36149a045c529254a006c0c88351119a3bfc05783490dee1c0424e849b0056022c4758a0704824d3c1d892a08323166c14a418f869e069a056cf9f0159021e7cf808680ab3e7c02a418d9f3e25a200bcf9f002d046e7cf811a83133e7c2f441839f3e3cba0c0cf9f072d010e7cf804282ff3e7c4bf417d9f3e25c20bccf9f0b9d05de7cf85e682eb3e7c3e1416f9f3e0aca0b6cf9f0d51059e7cf8ae482cb3e7c57a41639f3e279a0b0cf9f13d9057e7cf8f2082bb3e7c55141599f3e29ca0abcf9f144d05567cf89e282a73e7c4ed41479f3e26ea09fcf9f15d104ce7cf8aa6825f3e7c579412d9f3e291a095cf9f14c504a67cf8aae824f3e7c55541259f3e2bba086cf9f141d02ee7cf89fe81673e7c564406d9f3e29f200fcf9f1409006e9528f9f0036499c2af8575119e1d7200dd2670e3e232c059801f00c201b40a1801a80db3e7c38f806d069a1c0c84f81250622272405d81470372166c77f84790219049637b871f00da02cc46583370d864b52059c06d003e0c5409292670e8602cc1db41258e3e21dc1878315069a049492781b0824b126c24e84710176070412f814680db1bdc03692d50d8612742388127024a02ea093c1330e3e4b5424a89e90dee01b400f82ed00c21c0400d83b507621d0c0af8297234a18ca00dc71f00360c0422f81471cba0942092cb5722c2070205dc49b093a11c405d8295005602640a3808b0b362332091c6c5005e0b6c1de411782b6090c1f28ea3087a10fc08ac2dd005501b638f849b075d00c60ee85a0803f007c93380310ac215e4036814880633e7c3ae859b0291007e00f843d093614a200fc1150d261a3438f801f087218f200fc031022a007c38f82fd13921274238401f8d261a3438f801f087e11c431e41159f3e00c43ad87530e02281c8fb8017022e048c08a8315076e19cc14f8921029104563a9875b23ee1c7c37b8125119a0dd44658114824b0d3438f81631e1a120c58f89450626216a091c061022f1c042bb862f0a4d00c63808117024618bc01841238d1a10e450c4121830e395a08bc701022e))) (q (q (ReplayFast.packedGroup 6 0x3603080450326035c00680730362395c05e8075009e02cc37980bf017202ac057808d0d761b0c02690c901120214012408989ce117457140258d861aec06b8f6f011211a431984cb086e009424f408d8a4a48a404284b3028621e2042c86308d204d48a1404f81ae06c403a800d017a395c0398061213a496c29292292192268c28f8085034a013c0468824810b035c72b800d00e6427429289df15e212cc43c808b085e48941498084809f427491485251346377467a8061142a06940278dda801b01840068d2519ee05ac6f3400d801a05c45e78d24811b3a8c318863b08d101160468044829b0e1c712400386fa41fc001409f8cb20df411c8399210a000c2f685fb054e09a404f90bc825f00dc0ae412581460532071c12f0a960492027c0e3097e163c02741ad8ace13920d4c10b0a6605620d3c48f213e41bc8b489a109a20c820adc71f02b6037a0d2c3c122821c320ceca97147a223c510402186e20672008c681004100060088000801f003c000402380460002044c08900010686996800083230644000401d803a00020cfc1cb000102c60588000807300e4000404d809a0002009c0130001066e2558000833313240004005800a00020c7c68b000106363138000830f0be40004033806600020c1ca19000105fe99e800082eb193c0004173a5a20002020c041000105a649a8000829f24ac00041439de2000209dc8b9000104d64548000824f232400041238cb60002090c1f70001046e7728000823321ac00041158fe20002084c2c10001040e943800081db4a1400040e991a20002073c88700010386771800081bf231400040db91660002069cb3d000103363f480008197172400040c996b60002063cf1d000103167a680008187399400040bf8c06000205ec681269d02e62fe8000816f1d4c00040b58eb60002059c695000102be347800081571a2400040a78ce6000204dc6710001024e3298000811719440004087856e0002042c69b0001020e34f800081030204041815281030204042875b13a9021639489d4810714c429d853d13a6273c77689cc810338940108001070e054c05a88930eca020c4dc85a906e2255c13580808107054c00589cf0a6a0422040c175139901f616d8114804300841bf807d13aa054c040853d139901f603e837f02ee0206040857521a902060408abb000201941d2837f0dbe0624017824301060f62040c37f004210ec0a94021810a02043aa827324ea00843a18e24810b3dcc7128363029102061bf8b6f0aea1cac3a288f102ed01ee4ab817680bb005c08d405b8702017202cc3810359003e7fa800e80ab1c74063403b8736067a019c65110d100b64cf811080030004556802d024e14c401d4001806629ec01681270a6e015402d802d00020d74522400180aa016c7f68059005a155c28c812706e2291453881c50236028c06682cd05ee053c24980010961016e01681270a6e255c538405980b62374016812700b228944ab8055005a291445d8a8680ab00cc53d80551452018202cc53714e1015654e8059005b016c5498e4d152600b403d808102a22a4c02a89a08103039c030407d8aea0dba03dc6df024500b60198a7b027600b49278a92805b00b417f80e713022a4c02a8033076a024c03d89a114f101ee9a78055005a2a1c037c2ff038e354c0658d2480c713fc84f402d8066018c5498573144a29ec378806f0ae20eac0e085710e3e00b4895406f80c222bc093891513fa2ab452280351c9a2a72031ca93150e016c7d2805b144a018c0498aad0ab2123c38f806f05aa24ba037c127148a3fb40e289fb13f9018e24781270e9e024c4fe892f05aa29147768a710c964aac94a89d880b700cc53d40598a62049a019c1270a7600ca02ac56f1525011e1c981c480674cdc019403b86fe2a72019c8f9024d00b619183b080430df40e640118f964b42007c36b1cfe48341d182430d6e08fc583872124fe00cc1838ea10d221c9415c8f50801b34bc0b48d08801302f45de4001801206bc00680110012167401680010356003c0108599026a00ec38280470d3e05fc00b818d0906379c2298557021620c452d403b802200240d581af001e00b401085990b3a04d402a84831bce01640ee893d04560684900845300760a5431a40599bce01dc280842b124a022c229863480ab002409a8011005a011e2898235035606bc0ee893d00f62e1a01dc5030011004601d8705002100ee01680090356003c01083b700764a0c1da859d000216640d1818d002e05fc281830f063226ac5fe80ed084e1c9c7c48876802300b400481ab001e00841db803b250616744e183b5035e166409a8199068a029c04585010a12109c0088635010d00ee00481ab035e166411380910619003e01680090b32003c02c402d86fa00242ce851302e6142c28186fd004216640d781ab03ba050c0fc8825076a088c30381e90102149c7198bf5008e379a010c37f0011004616f869710a210344f2400f81be003611381f08013004400787050e0604d40068eff0d3e0024578916703fa00841a9800b005a09dc4ec402d86a61bf485380ab0702397a010c00f001a1bf43819167034a04d40fe803b0e0a3bfc00480550cee3c14188802d03ea1b1424984910b0211c40104055a2ce07f41e4846b01ee222201dc70300121bf49564011801e) (ReplayFast.packedGroup 6 0x31406d80910011011e019844101a900ce008818d249e06a200ec70300221c14041822702fe007437e81a100062fd406e844901a9009601280c8803b1bf40088137084e145c0c6801d24f1009600880b70066041c0128ebf033500960198011020e009400a83b0806700441bf80250e3a0eb405b803302ed00f654b85310251008e2208176802b004401c807a8023408c00880030a6e00f4011801506fe2a3200ac015002100f6011800300220bd401e804f0046004432180d700a229dc4fb8a3d033a0dec7e989d3110608d470f805900c2137c0238393151a26ac76192c31521016600886431fa6220c70f888b1086214c1bd89d30cc60ea49358a910b5a1b4c77c8a5d0a8a047454084c1263247b2028c0110a6e000a01ec04f0046000c008803d0016072201ec05b0022014402780030a6e01640308f7306fa0dac0408239241e008c5478a211d9605dc44b81ab10a648d48f9807d007a2a4202cc0110046000c29b8a7713ee016400886cb0046000c29b8a8f0e26288499482c50dae188c55e8897112a05dc42687d9114623742858485150212bc7f783cf05c6170a028c37d0046181c0ec816f137e01440bb405b8046000c54b85370021014604c81dd0295013e008802f8a7e000a011c8e3005d005629e80028023013c08880110006014447180228023005408280110252013c0889307112a1b547d0810b0916016c0058ebd017605744d789570259016e0c4804f809e004402e805b00be0de416781b31f35017e02d805d00c20054082801102521b54331812d0d5a22ec1b88ff102ad016e02e8061002a041424580110252016c36a86630e2a02ec072812d12ae000c7b982d502ae3944299889500da04bc4ab80030c8a027a02ec1ab0ad6408c001853314ae01b202ad02300050136296806c802b015481180150a66000a00ac8dd00d9004636f8069002202240c4401191ba002c05d80970112042c3978011002a049475e837102ba16ac367804d020a04b42b68061018206dc0ab405b8aa6013a02ac56f0215013e927810a809b2c7402a824d0492013a01ac0b7016a2a5c085804d00c200d402d8a3c806b02dc54b80b5151a013403080351eb227da01ac10b006a28f429e800306fa03b2026ca8d02162a5c0078053147a01344fb819d01a62a4402e8ef925fe02a202ec10b11261d9429d853d1e7a29dc0018ebd151d016e546803513ee014e1c08087250605da01bc52f0005008608881332152042a00ac1290042005430a80d480630414279806c802b042c0018015004306ec01080650ada00c400180c102ae03440308387249e1d5408280ad02161b742aa842d019e131c2464031804201942b6827300a5008637480690ade0082011c52f021500860858003002b14bc088400382b2000c00a80f48007000c53a4015800629d400a8a1f018200c40bb4015802a28dc0188a690272008c4f886cb0042190c1c5881e806300c4001861514e900c6532853514d200be92780d4804700840058023143e29940018a750a7629ac06c869d1fb9008e53282ff004629a429d924f14d5008e50f86c9000629d400a8a370c3a299c047853b14d500860018a7506fe00940bb40158006005453a837f14d50056298800314ea29a400880248007008c0c38023054600840ac8003006200bc00a81ab006e0e1c4608371029100de7128022805f005401180210a8a06ac0a6837d1ee648d4534805b00fa154c5328a670a163c24432402180c200bc01b924f02b2000c018864314d6154402e8a1f004247e202ec02300b30b547b9403780460a8401740318d9213c430b402f80461cbc0188a1f005e26d2018c00314da29a403087150dae188c44a817702de002c4f8850b006e3ebc2458a66805f3fd4011400380460534011805914ca000c030801503560df430381d90132052a00ac023054605da001c0230546054439780310006160402c8a6500461b8c0178721134a0b6c02f8f4303c21cbc05e8731139617b42d9400382b200c42a2931d112e210c02c8a650c86008c1be86590006181c2f68015054e47ec85e81cf013100c60bb805914ca142c30389bf006101660ac802300b2151402d80610a6a15645338a69046607ba02dc54502b21b24011805b14d2065c9178371157a287a02dc53502b101660ac86c9004614d4460837104d629a2011c02300c2030c51b805914d20d741b88ff10345016692780fc804703f40d58023035a299a011c02314ca03f492780e2804703f4927805d0daa05440118a3702b229a44e6855316ce224c3f5806701d6016402d405d804628dc0ac864301c62994005804d00b9038e0ac853514d1008e07e8023249e038c533855314d1038e08c80fd0046493c030855714d1008e51b81590236018407180fd008e14d453289f10016008a071c0e301f9046e061819501f9046697f80c281fb035406180f702ed030e50f8a3702b2030c44789f08187035c01c80c281c7493c53440d78186002c927816e81870e0406a8177213e123c07e832122d1008e08c802280b70e040d5819f246a016c5d1409d8e1602c4386408d950a0452044c57524cd021631d8629257218e2039c06102ce038a035c12101721b841f884c50371017603589cc8067049c08d80c3085e063c019404f8146027423c8458809b0dcc02e4045810e095a012c57501c1)) (q (ReplayFast.packedGroup 6 0x7600c80230a920b1c03684890da22504099401b802e00040068015000e0024030810b02ae001400c801b06722534026401b8032008c2a48849112a1f6436b80050afa058418580f9145e013200bc0070259003600480610ae60012003c00900c200142b9800d00120184011800100320cbc019800700b6071402881bc801b00240308005006615cc51e40098012007400680171479003600e800d0032008c2a880050002009400d89ef0d96009c4a6813c804f004405f80b91482290c323892c804b00740048a3c803b00340048019004615440028393038a14f40018fc513ed004e00b810a801b0024085856f00090026019812d002200cc00c802300121544297835d027205840018371012a03b40a940098a3200640bc80110032000428c8015000a25340248036800b00140094007802200d400e40058022000400280031dda10cc00d871f0282001c06f8103014214a408486b500b20212002c0190a7a009400c80051f3200aa002cfa10942000400d8005005a2aca002c0010942006c00286e5001200340188058801b49e440e925a801300448bb81210002006c004871f00fe2db4038807500ee488c1f68027005200347b280e703f50036008810f013611b402b833080131c7c1df920521aa0fb40168b6c800b004400280110546000400d84a125aa126c24e86b50e3e012c43d800d0a420024238809c8063390c004c009000100b600880bf0196126c91b909c8047011400c802d000600c477680228063011401d853b003100b6022853d0031000600c80010a7a0152007c0110086003c027402198564bfc01f40018002004e8118176800300440108045003202ec016806d087215bc08280310002121c0ba8fdd0266055c3338b4b00c2390c2bb86b50276004a016c02101760a8438f848f13f6055c0218063020a00647218061009601ba015c53900050096471806c80430044002801101260b84022801900c20a8c2a88017025a0b1c1cf80f302a5005600880b5003200f400880b50e0202e405f85ed002a009402981330042199c36988971126214c2eb81db00560b840b682f68057004442980b9026602fc0ae81650dfe02cc05580af0bda1af416182cd05a20b4c0ab8f3f02a604040158bdb00da12dc02083c3000602c4324822f16c50096008803502162a3c54889d307a6288416681c2802b004437980b9017e1bfc05980ab0bda011c00880b50032152400a805302ca057405d8133004204b436786d3112e224c44c82c710a61ea471782590baa175c036810507e2076c275886501f200b40a98025022a0234052838700c204e40bd402d8da60f4c01690b702ad014e00880b50065011e008803502162a3c4fb89d30c8e0dec00a8a3c804714c4029400b80aa002c02380228017011c0058055088205ba023d24f008e408c06a4047891e2e8c0eb84b5214a45a2005c00b0071010e0af8043008d01261a6834b00ba01241ef814280bb0284081405181ee151408e8050803b03bc029400d803a003201ec01d0079016e00e819c80b300740f1403f803a00fa029c01d152d014600e80a8809f00740c04043803a010a025c01d0769011e00e812a808b0074094403b803a29fa019c531003100be1518014805b0074030807302721002012c0a70089006601280110032011c0cc801d004a004400c8047001e28fc55081111446223c02989f88033007401680610a0e004401780330032056c06a4033803a2a8401280110dae1b4c51180d31535006600e801913f228fc163817d02221b2c3078aa0805f03dc00e802d0e3e00bc4d0811704d60d8c4d2402f803a288c00c89f9154204444478a3e80330064016c02d1f4a29e2016c011004a042401640198ade00cc53c80250e3e044400880a700761b944fd849b003203a4017403b803a00cc53c8a83090e2a8436a806101e2044436480251eb228fc1c9871f0e26004451183b501f60b2c7e08a9b0dc201ac528881b165621ca019c01d034d009601289f900a2013a012c01d13aa2a84019806100962a0c01d88930fd60e6c088802500223f8c51f815b13420352028c9d50022014400e803305fe0ee44ea8aa100c2012c541803b112a1f641cd8ef51d6e0b1451f8f9513f101460ed81df018e2a6a025c56f004900ce0088025000b15dc00240258066009400a8a3e804b009400e835514be04445418a8d13aa1b5424585530cd61ce444a88930fd614dc033800313f20a040898a990096288a027c1131445011e0198015004a01845468a3f150622ec0728a23022627e2019c8dd14f2242408840259542007600880e10af60092004c011016a0354003c0110286004405a800902d2026c2178183004a007421385170262001c0064009802205a45e580250a8a16040278050800f0044045819114020edc35e8288800300249528009006621e400881690002048c1f080070022048c051825302890006008808b000204d4051845480030044217800116160682000c0111796392c023842f02d20054012809b003a0484000817314260cb40c288db0146051412d825317222d945a08b17036a01e2023c42f199204d40c58172801300cc7258bcb0022009400e806101fe011c0018169009e01442c0813519920022028c42f0022022c04d871f0526050c8099220809f05a45e5801d07c2145c09888df0013) (ReplayFast.packedGroup 2 0x4401c802f001600140048061000e0004010800e8003004400d80170002003400a8007001201840028023019a15f408f92ff00060434009813f17a20552001c011000a033401181630032152439b88970f92007400f81470a66000c0a782830189))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25788 : (runProg 6 (evenMask 217) (s25788,get4 s25788 0) p25788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h86 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25788 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5351 u32 32) u96 96),Z969,Z969⟩,⟨Z1799,(R Z6712 u64 64),Z1799,Z1799⟩,⟨(R u124 Z2701 124),Z7830,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R (R Z5617 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2055 u39 39),(R (R (R Z7067 u64 64) u74 74) u77 77),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2859⟩,⟨⟨Z517,(R (R Z4464 u32 32) u96 96),Z517,Z517⟩,⟨Z1346,(R Z6006 u104 104),Z1346,Z1346⟩,⟨Z2273,(R Z7281 u104 104),Z2273,Z2273⟩,(R u124 Z3096 124)⟩,⟨⟨Z738,Z4975,Z738,Z738⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6448 u64 64),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2450,(R Z7587 u64 64),Z2450,Z2450⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z6872 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u78 Z269 78),Z4088,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,(R (R Z5637 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2136,(R Z7135 u74 74),Z2136,Z2136⟩,(R Z2911 u104 104)⟩,⟨⟨(R u4 Z557 4),Z4510,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1378,(R Z6164 u74 74),Z1378,Z1378⟩,⟨Z2332,(R (R Z7361 u64 64) u77 77),Z2332,Z2332⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5021,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1592,Z6537,Z1592,Z1592⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7659 u64 64),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3754,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R (R Z6931 u64 64) u77 77),Z1924,Z1924⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z335 4),Z4287,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),Z5685,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2200,(R Z7173 u77 77),Z2200,Z2200⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z623 u14 14),Z4620,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6260 u77 77),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7432,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3246⟩,⟨⟨Z859,Z5215,Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z6600 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R Z7732 u64 64),Z2582,Z2582⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1120 86),Z5583,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z2020 103),(R Z7025 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u53 Z2807 53)⟩,⟨⟨Z387,Z4418,Z387,Z387⟩,⟨Z1288,Z5816,Z1288,Z1288⟩,⟨Z2234,Z7203,Z2234,Z2234⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z713,Z4670,Z713,Z713⟩,⟨Z1473,Z6362,Z1473,Z1473⟩,⟨Z2430,Z7481,Z2430,Z2430⟩,Z3319⟩,⟨⟨Z938,Z5277,Z938,Z938⟩,⟨Z1750,(R Z6656 u104 104),Z1750,Z1750⟩,⟨Z2649,(R (R Z7786 u64 64) u104 104),Z2649,Z2649⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z5383,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R Z6746 u74 74),Z1815,Z1815⟩,⟨(R u124 Z2709 124),(R Z7835 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5623 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R Z7083 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2890⟩,⟨⟨Z535,(R (R Z4468 u32 32) u96 96),Z535,Z535⟩,⟨Z1363,(R Z6098 u64 64),Z1363,Z1363⟩,⟨Z2279,(R Z7291 u64 64),Z2279,Z2279⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨Z748,(R (R Z4983 u32 32) u96 96),Z748,Z748⟩,⟨Z1564,(R Z6492 u64 64),Z1564,Z1564⟩,⟨Z2459,Z7616,Z2459,Z2459⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z6899 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2741 117)⟩,⟨⟨(R Z303 u39 39),Z4102,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1189,(R (R Z5646 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u46 Z2154 46),(R Z7143 u74 74),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z564 4),Z4570,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1386,Z6194,Z1386,Z1386⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R (R Z7387 u64 64) u77 77) u104 104),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u78 Z786 78),Z5029,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1596,(R Z6545 u104 104),Z1596,Z1596⟩,⟨Z2507,(R Z7681 u64 64),Z2507,Z2507⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1104 86),(R (R Z5520 u32 32) u96 96),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u46 Z1939 46),(R Z6970 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u4 Z345 4),Z4334,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),Z5703,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2216,(R Z7180 u77 77),Z2216,Z2216⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),Z4628,(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110)⟩,⟨(R u124 Z1424 124),Z6309,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2404,Z7444,Z2404,Z2404⟩,Z3259⟩,⟨⟨(R Z885 u22 22),Z5228,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1700 65),Z6610,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u122 122),Z7738,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1124 86),(R (R Z5590 u32 32) u96 96),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7041 u74 74),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z4432 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5830,Z1305,Z1305⟩,⟨Z2238,(R Z7237 u64 64),Z2238,Z2238⟩,(R u121 Z3037 121)⟩,⟨⟨Z717,Z4706,Z717,Z717⟩,⟨(R Z1496 u77 77),(R Z6380 u104 104),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u103 Z2435 103),Z7512,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3351⟩,⟨⟨Z945,Z5309,Z945,Z945⟩,⟨Z1761,(R Z6668 u104 104),Z1761,Z1761⟩,⟨Z2663,(R Z7796 u64 64),Z2663,Z2663⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z5396,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z6828 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z7848 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1164,(R (R Z5627 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 Z2117 121),(R Z7105 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2898⟩,⟨⟨Z543,Z4482,Z543,Z543⟩,⟨Z1369,(R Z6129 u74 74),Z1369,Z1369⟩,⟨(R u124 Z2284 124),(R Z7298 u77 77),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3105⟩,⟨⟨(R Z752 u77 77),(R (R Z4990 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1568,Z6500,Z1568,Z1568⟩,⟨(R u46 Z2467 46),(R Z7631 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),Z5495,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),Z6908,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u103 Z316 103),Z4120,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5664,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z7158 u74 74) u104 104),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z581 68),Z4586,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1390,(R Z6212 u104 104),Z1390,Z1390⟩,⟨(R u46 Z2351 46),(R (R Z7397 u64 64) u77 77),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z809 u96 96),Z5040,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1600 u96 96),Z6562,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7699 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1110 86),Z5549,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6991 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z352 4),Z4354,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z5772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R (R Z7187 u64 64) u77 77),Z2221,Z2221⟩,(R u57 Z2956 57)⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨(R u124 Z1436 124),Z6330,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2411,Z7458,Z2411,Z2411⟩,(R u124 Z3291 124)⟩,⟨⟨Z899,(R (R Z5238 u32 32) u96 96),Z899,Z899⟩,⟨Z1729,(R Z6628 u64 64),Z1729,Z1729⟩,⟨Z2613,(R Z7757 u104 104),Z2613,Z2613⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1128 86),(R (R Z5594 u32 32) u96 96),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7050 u74 74),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R Z462 u14 14),(R (R Z4441 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,Z5846,Z1316,Z1316⟩,⟨Z2242,Z7248,Z2242,Z2242⟩,(R u121 Z3041 121)⟩,⟨⟨Z721,Z4933,Z721,Z721⟩,⟨Z1500,Z6409,Z1500,Z1500⟩,⟨Z2439,(R Z7554 u104 104),Z2439,Z2439⟩,Z3357⟩,⟨⟨Z954,(R (R Z5340 u32 32) u96 96),Z954,Z954⟩,⟨Z1765,Z6680,Z1765,Z1765⟩,⟨Z2673,(R (R Z7807 u64 64) u104 104),Z2673,Z2673⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z5424,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z6839,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3885,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1175,(R (R Z5632 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u121 Z2125 121),(R (R Z7122 u74 74) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2907⟩,⟨⟨(R u4 Z548 4),Z4494,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1374,(R Z6138 u74 74),Z1374,Z1374⟩,⟨Z2295,(R (R Z7347 u77 77) u104 104),Z2295,Z2295⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z758,Z5000,Z758,Z758⟩,⟨Z1572,Z6526,Z1572,Z1572⟩,⟨Z2487,Z7640,Z2487,Z2487⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3745,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5511 u32 32) u96 96),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6917 u77 77),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u103 Z323 103),Z4266,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1215,Z5670,Z1215,Z1215⟩,⟨Z2189,(R Z7165 u74 74),Z2189,Z2189⟩,(R u121 Z2939 121)⟩,⟨⟨Z615,Z4600,Z615,Z615⟩,⟨Z1394,Z6224,Z1394,Z1394⟩,⟨(R u46 Z2359 46),Z7423,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3237⟩,⟨⟨(R u65 Z840 65),(R (R Z5195 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1604 u96 96),Z6570,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7720 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3794,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1116 86),Z5559,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1975 u110 110),(R Z7008 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 (R u86 Z2786 86) 117)⟩,⟨⟨(R u68 Z366 68),Z4382,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),Z5800,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z7193,Z2225,Z2225⟩,(R u57 Z3013 57)⟩,⟨⟨Z709,Z4652,Z709,Z709⟩,⟨Z1469,(R Z6346 u64 64),Z1469,Z1469⟩,⟨Z2420,(R Z7474 u104 104),Z2420,Z2420⟩,(R u124 Z3302 124)⟩,⟨⟨Z914,(R (R Z5243 u32 32) u96 96),Z914,Z914⟩,⟨Z1743,Z6646,Z1743,Z1743⟩,⟨Z2639,(R Z7768 u64 64),Z2639,Z2639⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3840,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R (R Z5610 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2046,(R (R Z7059 u74 74) u77 77),Z2046,Z2046⟩,(R u117 Z2845 117)⟩,⟨⟨Z493,(R (R Z4446 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1338 u74 74) u122 122),Z5914,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R Z2267 u60 60),(R Z7266 u104 104),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3086 124)⟩,⟨⟨Z725,(R (R Z4953 u32 32) u96 96),Z725,Z725⟩,⟨(R u78 Z1532 78),Z6418,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2443,Z7567,Z2443,Z2443⟩,Z3375⟩,⟨⟨Z964,(R (R Z5345 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1790 u39 39),Z6702,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2694 124),(R Z7820 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5357,Z970,Z970⟩,⟨(R u103 Z1802 103),Z6720,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2703 124),(R Z7831 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3873,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1153,(R (R Z5618 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2056,(R Z7070 u74 74),Z2056,Z2056⟩,Z2878⟩,⟨⟨Z518,(R (R Z4465 u32 32) u96 96),Z518,Z518⟩,⟨Z1347,(R Z6028 u64 64),Z1347,Z1347⟩,⟨(R u124 Z2274 124),(R (R Z7282 u64 64) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z739,(R (R Z4979 u32 32) u96 96),Z739,Z739⟩,⟨(R u78 Z1545 78),Z6453,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2454,Z7595,Z2454,Z2454⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z5436 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R (R Z6873 u64 64) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4092,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1180,(R (R Z5641 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u46 Z2147 46),(R (R Z7136 u64 64) u74 74),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z560 4),Z4556,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1379,(R (R Z6166 u64 64) u74 74),Z1379,Z1379⟩,⟨(R Z2342 u110 110),(R Z7367 u77 77),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z783 u32 32),Z5022,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1593,Z6538,Z1593,Z1593⟩,⟨(R Z2503 u110 110),(R Z7666 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z6937,Z1928,Z1928⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z339 4),Z4310,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,Z5686,Z1235,Z1235⟩,⟨Z2207,(R Z7176 u77 77),Z2207,Z2207⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z692 78),Z4622,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6262 u77 77),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z7433 u64 64),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,Z3247⟩,⟨⟨Z864,Z5220,Z864,Z864⟩,⟨(R u65 Z1692 65),Z6602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z7733,Z2585,Z2585⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1121 86),Z5586,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2021 103),(R (R Z7026 u64 64) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u1 Z389 1),(R (R Z4422 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,Z5817,Z1299,Z1299⟩,⟨Z2235,(R Z7209 u104 104),Z2235,Z2235⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z714,Z4672,Z714,Z714⟩,⟨Z1474,Z6366,Z1474,Z1474⟩,⟨(R u103 Z2432 103),(R Z7488 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3323⟩,⟨⟨Z940,Z5290,Z940,Z940⟩,⟨Z1752,(R Z6662 u104 104),Z1752,Z1752⟩,⟨Z2659,Z7788,Z2659,Z2659⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5389,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z6762,Z1818,Z1818⟩,⟨(R u124 Z2710 124),(R Z7840 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z225 u77 77),Z3877,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1161,(R (R Z5624 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R (R Z7089 u74 74) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2892⟩,⟨⟨Z538,Z4476,Z538,Z538⟩,⟨Z1364,(R Z6100 u64 64),Z1364,Z1364⟩,⟨(R u124 Z2280 124),(R Z7292 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨Z749,(R (R Z4984 u32 32) u96 96),Z749,Z749⟩,⟨Z1565,Z6493,Z1565,Z1565⟩,⟨Z2461,(R Z7621 u104 104),Z2461,Z2461⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z5472,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R (R Z6900 u64 64) u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2742 117)⟩,⟨⟨(R Z304 u39 39),Z4114,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5648 u32 32) u96 96),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2156,(R (R Z7144 u64 64) u74 74),Z2156,Z2156⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z566 4),Z4574,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1387,Z6197,Z1387,Z1387⟩,⟨(R Z2347 u77 77),(R Z7389 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u78 Z788 78),Z5032,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1597,Z6549,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7686 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1105 86),Z5522,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u46 Z1942 46),(R Z6981 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u4 Z346 4),Z4338,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5761,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R (R Z7182 u77 77) u104 104),Z2217,Z2217⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z4630,(R (R u78 (R Z702 u77 77) 78) u110 110),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨(R u124 Z1429 124),Z6318,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2405,Z7450,Z2405,Z2405⟩,Z3260⟩,⟨⟨Z888,Z5231,Z888,Z888⟩,⟨(R u65 Z1703 65),Z6618,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),(R Z7740 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1125 86),(R (R Z5591 u32 32) u96 96),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7044 u74 74),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4434 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5831,Z1310,Z1310⟩,⟨Z2239,(R Z7242 u104 104),Z2239,Z2239⟩,(R u121 Z3038 121)⟩,⟨⟨Z718,Z4716,Z718,Z718⟩,⟨(R Z1497 u77 77),Z6394,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u103 Z2436 103),(R Z7530 u64 64),(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3352⟩,⟨⟨Z947,(R (R Z5314 u32 32) u96 96),Z947,Z947⟩,⟨Z1762,(R (R Z6670 u64 64) u104 104),Z1762,Z1762⟩,⟨Z2665,Z7801,Z2665,Z2665⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z5402,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z6833 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),(R Z7852 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3882,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1165,(R (R Z5628 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2119 121),(R Z7107 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2900⟩,⟨⟨Z544,Z4486,Z544,Z544⟩,⟨Z1370,(R Z6130 u74 74),Z1370,Z1370⟩,⟨(R u124 Z2285 124),(R Z7304 u77 77),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z754 u77 77),Z4992,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1569,Z6502,Z1569,Z1569⟩,⟨(R u46 Z2469 46),(R Z7632 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z5504,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R Z6911 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u103 Z317 103),Z4250,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u86 Z1209 86),Z5665,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z7160 u74 74) u104 104),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z589 68),Z4590,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1391,Z6213,Z1391,Z1391⟩,⟨(R u46 Z2353 46),Z7399,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3233 u64 64)⟩,⟨⟨Z811,Z5041,Z811,Z811⟩,⟨(R Z1601 u96 96),(R Z6565 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7703,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1113 86),Z5551,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6992,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u117 (R u86 Z2783 86) 117)⟩,⟨⟨(R u4 Z353 4),Z4362,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5789,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z7190,Z2222,Z2222⟩,(R u57 Z3010 57)⟩,⟨⟨Z706,Z4646,Z706,Z706⟩,⟨(R Z1441 u96 96),Z6338,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2413,(R Z7460 u64 64),Z2413,Z2413⟩,(R u124 Z3295 124)⟩,⟨⟨(R u86 Z901 86),(R (R Z5239 u32 32) u96 96),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1734,Z6634,Z1734,Z1734⟩,⟨Z2623,(R (R Z7758 u64 64) u104 104),Z2623,Z2623⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z5596 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u103 Z2029 103),(R Z7051 u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 Z2836 117)⟩,⟨⟨Z464,(R (R Z4442 u32 32) u96 96),Z464,Z464⟩,⟨Z1325,Z5852,Z1325,Z1325⟩,⟨Z2243,(R Z7256 u64 64),Z2243,Z2243⟩,(R u124 Z3083 124)⟩,⟨⟨Z722,(R (R Z4939 u32 32) u96 96),Z722,Z722⟩,⟨Z1507,Z6410,Z1507,Z1507⟩,⟨Z2440,(R Z7555 u104 104),Z2440,Z2440⟩,Z3359⟩,⟨⟨Z956,(R (R Z5342 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1787 u39 39),Z6682,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2689,(R Z7816 u64 64),Z2689,Z2689⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5429,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z6847 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1176,(R (R Z5633 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 Z2126 121),(R Z7126 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2908 u104 104)⟩,⟨⟨(R u4 Z551 4),Z4498,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1375,(R Z6150 u74 74),Z1375,Z1375⟩,⟨(R u46 Z2299 46),(R Z7351 u77 77),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5001,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1573,Z6528,Z1573,Z1573⟩,⟨Z2490,Z7641,Z2490,Z2490⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3749,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5512 u32 32) u96 96),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6923 u77 77),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u103 Z327 103),Z4274,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1218,Z5680,Z1218,Z1218⟩,⟨Z2194,(R Z7170 u74 74),Z2194,Z2194⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z620 u14 14),Z4602,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1396,Z6226,Z1396,Z1396⟩,⟨(R u46 Z2360 46),Z7425,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3243⟩,⟨⟨(R u65 Z843 65),Z5206,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z6580 u104 104),Z1659,Z1659⟩,⟨Z2560,(R Z7721 u104 104),Z2560,Z2560⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3797,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1117 86),Z5562,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7016 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u68 Z371 68),Z4394,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5801,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z7196 u104 104),Z2228,Z2228⟩,(R u57 Z3014 57)⟩,⟨⟨Z710,Z4654,Z710,Z710⟩,⟨Z1470,(R Z6348 u64 64),Z1470,Z1470⟩,⟨(R Z2423 u39 39),(R Z7476 u104 104),(R Z2423 u39 39),(R Z2423 u39 39)⟩,(R u124 Z3307 124)⟩,⟨⟨Z917,(R (R Z5245 u32 32) u96 96),Z917,Z917⟩,⟨Z1744,(R Z6650 u64 64),Z1744,Z1744⟩,⟨Z2646,Z7779,Z2646,Z2646⟩,Z3579⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1136,(R (R Z5613 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2047,(R (R (R Z7062 u74 74) u77 77) u104 104),Z2047,Z2047⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨Z512,(R (R Z4448 u32 32) u96 96),Z512,Z512⟩,⟨(R (R Z1339 u74 74) u122 122),Z5923,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z2268 u60 60),Z7267,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3087 124)⟩,⟨⟨Z731,Z4959,Z731,Z731⟩,⟨Z1533,(R Z6428 u104 104),Z1533,Z1533⟩,⟨(R u103 Z2444 103),Z7576,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3376⟩,⟨⟨Z966,(R (R Z5346 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1791 u39 39),Z6704,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2696,(R Z7821 u104 104),Z2696,Z2696⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z5380,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1803 103),(R Z6736 u74 74),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2706 124),(R Z7832 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,(R (R Z5620 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2083,(R (R Z7076 u74 74) u104 104),Z2083,Z2083⟩,(R Z2880 u64 64)⟩,⟨⟨Z531,(R (R Z4466 u32 32) u96 96),Z531,Z531⟩,⟨Z1349,Z6061,Z1349,Z1349⟩,⟨(R u124 Z2276 124),Z7284,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3098 124)⟩,⟨⟨Z740,(R (R Z4981 u32 32) u96 96),Z740,Z740⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6462,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u46 Z2456 46),(R Z7596 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5439 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z6876,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2739 117)⟩,⟨⟨Z281,Z4094,Z281,Z281⟩,⟨Z1181,(R (R Z5642 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u46 Z2149 46),(R (R Z7139 u74 74) u104 104),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z561 4),Z4564,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1381,(R (R Z6168 u64 64) u74 74),Z1381,Z1381⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z7369 u64 64) u77 77),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3199⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5025,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,Z6541,Z1594,Z1594⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7672 u64 64),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3757,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5517 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1935 46),(R Z6940 u104 104),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4318 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z5689,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z7178 u77 77),Z2210,Z2210⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),Z4624,(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨Z1422,(R (R Z6272 u77 77) u104 104),Z1422,Z1422⟩,⟨Z2401,(R Z7438 u104 104),Z2401,Z2401⟩,Z3257⟩,⟨⟨Z873,(R (R Z5222 u32 32) u96 96),Z873,Z873⟩,⟨(R u65 Z1694 65),(R Z6606 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,(R Z7735 u104 104),Z2599,Z2599⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1122 86),(R (R Z5588 u32 32) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u103 Z2022 103),(R Z7035 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u1 Z392 1),(R (R Z4424 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,Z5821,Z1300,Z1300⟩,⟨Z2236,Z7213,Z2236,Z2236⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z715,Z4678,Z715,Z715⟩,⟨Z1484,Z6368,Z1484,Z1484⟩,⟨Z2433,(R Z7506 u104 104),Z2433,Z2433⟩,Z3331⟩,⟨⟨Z941,Z5297,Z941,Z941⟩,⟨Z1755,(R Z6664 u104 104),Z1755,Z1755⟩,⟨Z2660,(R Z7790 u64 64),Z2660,Z2660⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z5390,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z6767 u77 77),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R (R Z7841 u64 64) u104 104),Z2715,Z2715⟩⟩,⟨⟨Z228,Z3879,Z228,Z228⟩,⟨Z1162,(R (R Z5625 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u121 Z2112 121),(R Z7093 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2894⟩,⟨⟨Z540,Z4478,Z540,Z540⟩,⟨Z1367,(R Z6114 u74 74),Z1367,Z1367⟩,⟨Z2281,(R Z7295 u77 77),Z2281,Z2281⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z750,(R (R Z4987 u32 32) u96 96),Z750,Z750⟩,⟨Z1566,Z6494,Z1566,Z1566⟩,⟨Z2463,(R (R Z7622 u64 64) u104 104),Z2463,Z2463⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,Z5487,Z1018,Z1018⟩,⟨(R u53 Z1879 53),(R Z6901 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2743 117)⟩,⟨⟨(R Z306 u39 39),Z4116,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R Z1205 u22 22),(R (R Z5649 u32 32) u96 96),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2164,(R (R Z7152 u74 74) u104 104),Z2164,Z2164⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z577 68),Z4582,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1388,Z6202,Z1388,Z1388⟩,⟨(R u46 Z2349 46),(R Z7390 u77 77),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u78 Z797 78),Z5034,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1598,Z6557,Z1598,Z1598⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3780,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1107 86),Z5530,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1957,(R Z6986 u104 104),Z1957,Z1957⟩,(R u117 Z2780 117)⟩,⟨⟨(R u4 Z347 4),Z4342,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,(R Z7185 u77 77),Z2219,Z2219⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),Z4634,(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110)⟩,⟨(R u124 Z1430 124),(R Z6326 u104 104),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2407,(R Z7452 u64 64),Z2407,Z2407⟩,Z3261⟩,⟨⟨(R u86 Z895 86),(R (R Z5235 u32 32) u96 96),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1706,Z6622,Z1706,Z1706⟩,⟨(R Z2610 u122 122),(R Z7747 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1126 86),(R (R Z5592 u32 32) u96 96),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7047 u74 74) u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u117 Z2833 117)⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z4438 u32 32) u96 96),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1311,Z5834,Z1311,Z1311⟩,⟨Z2240,Z7246,Z2240,Z2240⟩,(R u121 Z3039 121)⟩,⟨⟨Z719,Z4730,Z719,Z719⟩,⟨(R Z1498 u77 77),(R Z6398 u64 64),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2437,(R Z7546 u104 104),Z2437,Z2437⟩,Z3353⟩,⟨⟨Z950,Z5325,Z950,Z950⟩,⟨Z1763,(R (R Z6672 u64 64) u104 104),Z1763,Z1763⟩,⟨Z2666,(R Z7803 u104 104),Z2666,Z2666⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R (R Z5418 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z6837,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2728 53)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3883,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1169,(R (R Z5630 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u121 Z2121 121),(R (R Z7112 u74 74) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2903⟩,⟨⟨Z545,Z4488,Z545,Z545⟩,⟨Z1372,(R Z6134 u74 74),Z1372,Z1372⟩,⟨(R u124 Z2287 124),(R Z7318 u77 77),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z755 u77 77),Z4994,(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1570,(R Z6512 u104 104),Z1570,Z1570⟩,⟨Z2472,Z7634,Z2472,Z2472⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3742,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5508,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1907 117),Z6914,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2748 117)⟩,⟨⟨Z321,(R (R Z4262 u32 32) u96 96),Z321,Z321⟩,⟨(R u86 Z1211 86),Z5666,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z7161 u74 74) u104 104),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z590 68),Z4592,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1392,Z6214,Z1392,Z1392⟩,⟨(R u46 Z2354 46),(R Z7405 u104 104),(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z814 1),Z5053,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u96 96),(R Z6567 u64 64),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7712 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3486⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3792,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1114 86),Z5552,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1973 u104 104),(R Z7000 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4370 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),Z5792,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z7191,Z2223,Z2223⟩,(R u57 Z3011 57)⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨Z1447,Z6340,Z1447,Z1447⟩,⟨Z2414,(R Z7462 u104 104),Z2414,Z2414⟩,(R u124 Z3296 124)⟩,⟨⟨(R u86 Z903 86),(R (R Z5240 u32 32) u96 96),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1736,Z6642,Z1736,Z1736⟩,⟨Z2634,(R Z7762 u64 64),Z2634,Z2634⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,(R (R Z5597 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2042,(R (R Z7052 u64 64) u74 74),Z2042,Z2042⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z465 u14 14),(R (R Z4443 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1336 u122 122),Z5855,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2264,Z7262,Z2264,Z2264⟩,(R u124 Z3084 124)⟩,⟨⟨Z723,Z4945,Z723,Z723⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),Z6414,(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨(R u103 Z2441 103),(R (R Z7556 u64 64) u104 104),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3372⟩,⟨⟨Z958,(R (R Z5343 u32 32) u96 96),Z958,Z958⟩,⟨(R Z1788 u39 39),(R Z6686 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2690 u60 60),(R Z7817 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5430,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R Z6855 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u86 Z264 86),(R (R Z4070 u32 32) u96 96),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1177,(R (R Z5634 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u4 Z554 4),Z4506,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1376,(R Z6160 u74 74),Z1376,Z1376⟩,⟨Z2313,(R Z7353 u77 77),Z2313,Z2313⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z780 u14 14),Z5013,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1590,(R Z6532 u64 64),Z1590,Z1590⟩,⟨Z2499,(R Z7642 u64 64),Z2499,Z2499⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3750,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R (R Z6926 u77 77) u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2752 117)⟩,⟨⟨Z328,Z4282,Z328,Z328⟩,⟨(R u86 Z1221 86),Z5681,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2196,(R (R Z7171 u64 64) u74 74),Z2196,Z2196⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z621 u14 14),Z4614,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1415 u32 32),(R Z6232 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2362 46),(R Z7428 u104 104),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3244⟩,⟨⟨(R u65 Z845 65),(R (R Z5209 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z7722 u64 64) u104 104),Z2576,Z2576⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1118 86),Z5565,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2016 103),(R Z7021 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u117 (R u86 Z2788 86) 117)⟩,⟨⟨(R u68 Z372 68),Z4402,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5806,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z7197,Z2230,Z2230⟩,(R u57 Z3015 57)⟩,⟨⟨Z711,Z4658,Z711,Z711⟩,⟨Z1471,Z6358,Z1471,Z1471⟩,⟨(R Z2425 u39 39),(R Z7477 u104 104),(R Z2425 u39 39),(R Z2425 u39 39)⟩,(R Z3314 u96 96)⟩,⟨⟨Z930,(R (R Z5246 u32 32) u96 96),Z930,Z930⟩,⟨Z1746,(R Z6652 u64 64),Z1746,Z1746⟩,⟨Z2647,(R Z7784 u104 104),Z2647,Z2647⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3861,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z5615 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2050,(R (R Z7065 u74 74) u77 77),Z2050,Z2050⟩,(R u117 Z2847 117)⟩,⟨⟨Z514,(R (R Z4454 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1340 u74 74) u122 122),Z5989,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2269,(R Z7272 u104 104),Z2269,Z2269⟩,(R u124 Z3088 124)⟩,⟨⟨Z736,(R (R Z4966 u32 32) u96 96),Z736,Z736⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6440,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u103 Z2445 103),(R Z7577 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3380⟩,⟨⟨Z967,(R (R Z5348 u32 32) u96 96),Z967,Z967⟩,⟨(R u103 Z1796 103),(R Z6708 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2697 124),(R (R Z7822 u64 64) u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5382,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1808 103),(R (R Z6742 u74 74) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2707 124),(R Z7834 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3875,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5621 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z7080 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2881 u64 64)⟩,⟨⟨Z532,(R (R Z4467 u32 32) u96 96),Z532,Z532⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z7285,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨Z741,(R (R Z4982 u32 32) u96 96),Z741,Z741⟩,⟨Z1553,(R Z6490 u64 64),Z1553,Z1553⟩,⟨(R u46 Z2458 46),(R Z7604 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5441 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z6883 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2740 117)⟩,⟨⟨Z302,Z4096,Z302,Z302⟩,⟨Z1182,(R (R Z5645 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2151,(R Z7142 u74 74),Z2151,Z2151⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z563 4),Z4566,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1384,Z6193,Z1384,Z1384⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R Z7386 u77 77) u104 104),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u78 Z785 78),Z5028,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1595,Z6542,Z1595,Z1595⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z7677 u64 64) u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1103 86),(R (R Z5519 u32 32) u96 96),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1937,Z6943,Z1937,Z1937⟩,(R u53 Z2758 53)⟩,⟨⟨(R u4 Z341 4),Z4322,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z5691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z7179 u77 77),Z2212,Z2212⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),Z4626,(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110)⟩,⟨Z1423,(R Z6286 u77 77),Z1423,Z1423⟩,⟨Z2402,Z7442,Z2402,Z2402⟩,Z3258⟩,⟨⟨Z879,Z5227,Z879,Z879⟩,⟨(R u65 Z1698 65),(R Z6608 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z7736,Z2602,Z2602⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1123 86),(R (R Z5589 u32 32) u96 96),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2023 103),(R (R Z7037 u74 74) u77 77),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u1 Z398 1),(R (R Z4430 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z5822,Z1302,Z1302⟩,⟨Z2237,Z7227,Z2237,Z2237⟩,(R u121 Z3036 121)⟩,⟨⟨Z716,Z4694,Z716,Z716⟩,⟨Z1495,Z6370,Z1495,Z1495⟩,⟨Z2434,(R Z7511 u64 64),Z2434,Z2434⟩,Z3337⟩,⟨⟨Z942,Z5305,Z942,Z942⟩,⟨Z1760,(R Z6666 u104 104),Z1760,Z1760⟩,⟨Z2661,(R Z7795 u64 64),Z2661,Z2661⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z5395,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z6804,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R (R Z7842 u64 64) u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3880,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1163,(R (R Z5626 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2115 121),(R (R Z7101 u74 74) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2896⟩,⟨⟨Z541,Z4480,Z541,Z541⟩,⟨Z1368,(R Z6126 u74 74),Z1368,Z1368⟩,⟨(R u124 Z2282 124),(R Z7297 u77 77),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z751,(R (R Z4989 u32 32) u96 96),Z751,Z751⟩,⟨Z1567,Z6498,Z1567,Z1567⟩,⟨(R u46 Z2465 46),Z7625,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5493,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6902,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2744 117)⟩,⟨⟨(R Z307 u39 39),Z4118,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R Z1207 u32 32),(R (R Z5652 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7153 u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z580 68),Z4584,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1389,Z6206,Z1389,Z1389⟩,⟨(R u46 Z2350 46),(R (R Z7396 u64 64) u77 77),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3211⟩,⟨⟨(R u78 Z799 78),Z5035,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1599,Z6561,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1108 86),Z5543,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1969,Z6990,Z1969,Z1969⟩,(R u117 Z2781 117)⟩,⟨⟨(R u4 Z351 4),Z4352,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5768,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z7186 u77 77),Z2220,Z2220⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4642,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u124 Z1435 124),(R Z6328 u104 104),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2408,(R Z7455 u104 104),Z2408,Z2408⟩,Z3263⟩,⟨⟨(R u86 Z897 86),(R (R Z5237 u32 32) u96 96),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1712,(R Z6626 u64 64),Z1712,Z1712⟩,⟨(R Z2611 u122 122),(R Z7753 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1127 86),(R (R Z5593 u32 32) u96 96),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7048 u74 74),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z461 u14 14),(R (R Z4440 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1315,Z5837,Z1315,Z1315⟩,⟨Z2241,(R Z7247 u64 64),Z2241,Z2241⟩,(R u121 Z3040 121)⟩,⟨⟨Z720,(R (R Z4924 u32 32) u96 96),Z720,Z720⟩,⟨(R Z1499 u77 77),(R Z6400 u64 64),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u103 Z2438 103),(R Z7552 u104 104),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3355⟩,⟨⟨Z952,(R (R Z5327 u32 32) u96 96),Z952,Z952⟩,⟨Z1764,Z6678,Z1764,Z1764⟩,⟨Z2667,(R Z7805 u104 104),Z2667,Z2667⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),Z5423,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z6838 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u78 Z256 78),Z3884,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1172,(R (R Z5631 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2906 u104 104)⟩,⟨⟨Z546,Z4490,Z546,Z546⟩,⟨Z1373,(R Z6136 u74 74),Z1373,Z1373⟩,⟨Z2290,(R (R Z7342 u64 64) u77 77),Z2290,Z2290⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z757 u77 77),Z4995,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1571,Z6524,Z1571,Z1571⟩,⟨Z2486,(R Z7637 u104 104),Z2486,Z2486⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3743,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5509 u32 32) u96 96),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6916 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u103 Z322 103),(R (R Z4263 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u86 Z1212 86),Z5668,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z7162 u64 64) u74 74) u104 104),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z592 68),Z4594,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1393,Z6222,Z1393,Z1393⟩,⟨(R u46 Z2356 46),Z7409,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R Z3235 u64 64)⟩,⟨⟨Z833,Z5056,Z833,Z833⟩,⟨(R Z1603 u96 96),(R Z6568 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7718 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3793,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1115 86),Z5558,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7006,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z365 68),Z4374,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),Z5795,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z7192,Z2224,Z2224⟩,(R u57 Z3012 57)⟩,⟨⟨Z708,Z4650,Z708,Z708⟩,⟨Z1450,Z6342,Z1450,Z1450⟩,⟨Z2417,(R Z7468 u104 104),Z2417,Z2417⟩,(R u124 Z3301 124)⟩,⟨⟨(R u86 Z908 86),(R (R Z5242 u32 32) u96 96),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1738,Z6644,Z1738,Z1738⟩,⟨Z2635,(R Z7767 u64 64),Z2635,Z2635⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3839,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R (R Z5609 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2044,(R (R Z7056 u74 74) u77 77),Z2044,Z2044⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R Z466 u14 14),(R (R Z4444 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5868,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R Z2266 u60 60),(R Z7264 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3085 124)⟩,⟨⟨Z724,Z4951,Z724,Z724⟩,⟨(R u86 Z1531 86),Z6416,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u103 Z2442 103),(R Z7566 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3373⟩,⟨⟨Z961,(R (R Z5344 u32 32) u96 96),Z961,Z961⟩,⟨Z1789,(R Z6688 u64 64),Z1789,Z1789⟩,⟨(R Z2691 u60 60),(R Z7818 u104 104),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5431 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R Z6862 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4086,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1178,(R (R Z5636 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2131,(R Z7128 u74 74),Z2131,Z2131⟩,(R Z2910 u104 104)⟩,⟨⟨(R u4 Z555 4),Z4508,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1377,(R Z6162 u74 74),Z1377,Z1377⟩,⟨Z2321,(R Z7359 u77 77),Z2321,Z2321⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z5019,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1591,Z6533,Z1591,Z1591⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7651 u64 64),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3753,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5514 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),(R Z6929 u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2753⟩,⟨⟨Z334,Z4286,Z334,Z334⟩,⟨(R u86 Z1224 86),Z5683,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2198,(R (R Z7172 u64 64) u74 74),Z2198,Z2198⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z622 u14 14),Z4618,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1418 u60 60),(R Z6253 u77 77),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2365 46),Z7431,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3245⟩,⟨⟨(R u65 Z851 65),Z5214,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),Z6594,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2581,Z7730,Z2581,Z2581⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1119 86),Z5571,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2018 103),(R Z7022 u104 104),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u117 (R u86 Z2789 86) 117)⟩,⟨⟨(R u68 Z377 68),Z4414,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1282,Z5813,Z1282,Z1282⟩,⟨Z2233,Z7199,Z2233,Z2233⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z712,Z4668,Z712,Z712⟩,⟨Z1472,Z6361,Z1472,Z1472⟩,⟨(R u103 Z2429 103),(R (R Z7478 u64 64) u104 104),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3317⟩,⟨⟨Z935,Z5276,Z935,Z935⟩,⟨Z1749,(R Z6654 u104 104),Z1749,Z1749⟩,⟨Z2648,(R Z7785 u104 104),Z2648,Z2648⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3866,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R (R Z5616 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2052 u39 39),(R (R Z7066 u74 74) u77 77),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z515,(R (R Z4462 u32 32) u96 96),Z515,Z515⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨(R u124 Z2271 124),(R Z7278 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3095 124)⟩,⟨⟨Z737,Z4972,Z737,Z737⟩,⟨(R u78 Z1536 78),(R Z6446 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 Z2447 103),Z7586,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3382⟩,⟨⟨Z968,(R (R Z5350 u32 32) u96 96),Z968,Z968⟩,⟨(R u103 Z1797 103),(R Z6710 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2700 124),Z7825,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25788 ok25788)
