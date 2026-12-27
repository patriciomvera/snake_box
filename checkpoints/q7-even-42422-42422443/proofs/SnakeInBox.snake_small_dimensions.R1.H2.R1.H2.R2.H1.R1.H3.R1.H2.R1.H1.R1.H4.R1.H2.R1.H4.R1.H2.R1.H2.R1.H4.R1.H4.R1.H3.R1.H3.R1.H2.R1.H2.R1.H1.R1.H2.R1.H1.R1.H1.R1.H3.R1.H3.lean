import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 999902481302142996) (lf 90117)) (node (lf 2617548835) (lf 1144052852273938437) (lf 2617548835) (lf 2617548835)) (node (lf 14698520779) (lf 1135030259721961518) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 9298167939321234718810) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 10604306534) (lf 140750106132512) (lf 10403029131)) (node (lf 34637904994319) (lf 1008918477321011276) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369429) (lf 7527109351664846848054) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248985273) (lf 1130525562327777302) (lf 17248985273) (lf 17248985273))) (node (node (lf 10182836929063844724740) (lf 98964972814388) (lf 855787295641944120) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 837769590141796396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1008908577555464250) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 1022435874480783408) (lf 3178761) (lf 3178761))) (node (node (lf 10805797013) (lf 119855827861582) (lf 999920077514719312) (lf 10805797013)) (node (lf 105015911309471) (lf 819754091852234798) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709890896033) (lf 9372081008709192351820) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178809) (lf 17181925596) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335431) (lf 3424627) (lf 8191147084731138834454) (lf 1335431)) (node (lf 55528894341157) (lf 138549069316140) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 8043618184630142189620) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941681) (lf 1144052852273938532) (lf 1941681) (lf 1941681))) (node (node (lf 1171471) (lf 117656670355500) (lf 846773497975144484) (lf 1171471)) (node (lf 3691421747) (lf 10604019796) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9371864823832450269238) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 1022407286104293408) (lf 2056411) (lf 2056411))) (node (node (lf 118209782145171) (lf 981884783385329718) (lf 120959433932868) (lf 118209782145171)) (node (lf 1515577) (lf 102261292744748) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 9371909862027747311674) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 140754334187576) (lf 3326223) (lf 3326223))) (node (node (lf 12684796045) (lf 9060532308) (lf 12684796045) (lf 12684796045)) (node (lf 175925618933792) (lf 1008906378532012078) (lf 175925618933792) (lf 175925618933792)) (node (lf 811043) (lf 1135026961187029070) (lf 811043) (lf 811043)) (node (lf 3260741) (lf 990896381021896716) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1351813) (lf 3383707) (lf 140752253534230) (lf 1351813)) (node (lf 100066766635142) (lf 98966650388532) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535523106831) (lf 981883680853704756) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 140754333827084) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 102263507337262) (lf 8191210143922015158310) (lf 3288604689)) (node (lf 12550824099) (lf 123155906347104) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 8265105215404137693238) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529118) (lf 140754333990944) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 963872583899070522) (lf 1153029269497610302) (lf 10268893333)) (node (lf 11585104751532957909018) (lf 123151745400876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 112155823816780) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 140752723623998) (lf 3293467) (lf 3293467))) (node (node (lf 122606352326807) (lf 1144031962022789206) (lf 122606352326807) (lf 122606352326807)) (node (lf 55531042086981) (lf 963882476215304238) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 1144031961552699476) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 1153009475066789902) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 98966650789940) (lf 1153043560733065242) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1135007172259708982) (lf 3959775243) (lf 3959775243)) (node (lf 12396644407632368042000) (lf 9371909858729212428340) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566549) (lf 1130517865612050452) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 138547391594542) (lf 140750106263600) (lf 1812111379)) (node (lf 103916265447589) (lf 119852807602220) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 1144014369366769718) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 1130507971215212582) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671579283) (lf 981896877879017548) (lf 1153040265016705092) (lf 10671579283)) (node (lf 12685107381) (lf 1144031961552699436) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315920) (lf 963882477289128012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 124809335406672) (lf 3522861) (lf 3522861))) (node (node (lf 8191210140627843104918) (lf 1135030260326170720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362927238) (lf 123151745450030) (lf 14362927238) (lf 14362927238)) (node (lf 1958091) (lf 8265123247394833252438) (lf 1958091) (lf 1958091)) (node (lf 3391835) (lf 990906276760911886) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 1153029266679037972) (lf 155659)) (node (lf 11208532131) (lf 10603577388) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 138546787434542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927727) (lf 1144034160576069722) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 139648581034110) (lf 990899680899006496) (lf 11476787339)) (node (lf 34637770711055) (lf 1144026466142371916) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544182333624451366932) (lf 8264979114614571089974) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105561) (lf 1022413882771505178) (lf 2105561) (lf 2105561))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 1153025970560024632) (lf 12147925139)) (node (lf 101717107957911) (lf 963870381587218476) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1144016568389845050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 140749300523056) (lf 3293449) (lf 3293449))) (node (node (lf 10403094669) (lf 138547391594574) (lf 140752254074968) (lf 10403094669)) (node (lf 105015844192414) (lf 963869282075574318) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345441441) (lf 6845792334) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391803) (lf 6493893502061884063756) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3252619) (lf 999902481436360726) (lf 1597579)) (node (lf 98967120789636) (lf 112160789856302) (lf 98967120789636) (lf 98967120789636)) (node (lf 114912724033677) (lf 9371783757939645825076) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105521) (lf 1022407284762116108) (lf 2105521) (lf 2105521))) (node (node (lf 711647915559436422) (lf 8926298156) (lf 990896382632509476) (lf 711647915559436422)) (node (lf 3959873587) (lf 981902377114878038) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1008906378532208694) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756268) (lf 124807187529760) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7896026202252887867526) (lf 100064618659894) (lf 972891881338503248) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 112155421147180) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001999) (lf 9298140900131284402234) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 138002669469776) (lf 3277077) (lf 3277077))) (node (node (lf 846764701211852940) (lf 138547525812308) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13356277955) (lf 918836583665713198) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426180) (lf 1135030259721961550) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 990906276626694156) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3506559) (lf 1153018271965249562) (lf 188423)) (node (lf 2751782949) (lf 98966650519604) (lf 2751782949) (lf 2751782949)) (node (lf 52232104534031) (lf 1144013269854961716) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007267) (lf 1022424877082640398) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 9060335662) (lf 1153030367398641702) (lf 10805715087)) (node (lf 29140480991253) (lf 138549069316196) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 9371909859828724056118) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457101795695841518534718) (lf 124807187562532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780629) (lf 102263641899066) (lf 1153035866567475262) (lf 10805780629)) (node (lf 105016045559987) (lf 117653516222508) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699579551) (lf 1135019264605536332) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277089) (lf 1022435875822960708) (lf 3277089) (lf 3277089))) (node (node (lf 87421577519247) (lf 119855827943514) (lf 87421577519247) (lf 87421577519247)) (node (lf 112163408068740) (lf 1135019264605519918) (lf 112163408068740) (lf 112163408068740)) (node (lf 909355) (lf 1135026961187029076) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 1153018271159943182) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 102265185689658) (lf 846773497706709024) (lf 1187973)) (node (lf 26941055131685) (lf 102265185271866) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329734800) (lf 9298140896832749518900) (lf 123159329734800) (lf 123159329734800)) (node (lf 7852433461) (lf 140754333892628) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094675) (lf 819754097153851444) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 103915996881045) (lf 139646432821292) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002698) (lf 918836583800078394) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105569) (lf 1022435873809694758) (lf 2105569) (lf 2105569))) (node (node (lf 12550627475) (lf 112159246549068) (lf 990906280519008326) (lf 12550627475)) (node (lf 138551150198964) (lf 1135026961187029036) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025212121) (lf 981896875664425036) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457327) (lf 140751447810128) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 1144037459715145824) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 981902372551442478) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 9371927891819419615318) (lf 2056395) (lf 2056395)) (node (lf 3539291) (lf 999920073085534222) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 990910675210141716) (lf 548883)) (node (lf 12013854883) (lf 112160789856300) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 7896026217641687826484) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 123152148234336) (lf 2089199) (lf 2089199))) (node (node (lf 7453250302387237781643) (lf 102263507337260) (lf 1153035864554209312) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 123155906297934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 9371783759039157452854) (lf 1761367) (lf 1761367)) (node (lf 140753864687800) (lf 1022424877887946778) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10256632912558071889926) (lf 918834388467810358) (lf 8191291218610912624696) (lf 10256632912558071889926)) (node (lf 105015642841239) (lf 1135007169977434156) (lf 105015642841239) (lf 105015642841239)) (node (lf 139103053766861) (lf 102261292957754) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 1022424879901212728) (lf 3244301) (lf 3244301))) (node (node (lf 14832328845) (lf 117656670355540) (lf 14832328845) (lf 14832328845)) (node (lf 139650796011678) (lf 98962892029998) (lf 139650796011678) (lf 139650796011678)) (node (lf 9445746397716005191840) (lf 1008923970718318670) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522875) (lf 6493974566855176880140) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 1153025968278323222) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 119857371365422) (lf 30239321546787) (lf 30239321546787)) (node (lf 130306960629901) (lf 8043699249423435006004) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 1022424876948422668) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 138546786959365) (lf 1153035864822644772) (lf 1187857)) (node (lf 3959840787) (lf 1135024764445753430) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 1144014369366589494) (lf 122610110881991) (lf 122610110881991)) (node (lf 208915598835820) (lf 1022431475360464928) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3825410071) (lf 1144014369970962486) (lf 120960776110168) (lf 3825410071)) (node (lf 12416639157) (lf 1008918473160097836) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 9298167921729048674362) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 124809469460574) (lf 3211543) (lf 3211543))) (node (node (lf 990895282450497676) (lf 981902375571374166) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161600707) (lf 981886979388424238) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 139646433263694) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 140752253452300) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 117656804573189) (lf 1153025968546758682) (lf 1237127)) (node (lf 3825541157) (lf 837769596852715574) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 98962758074420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056403) (lf 1022405086275698708) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 117656804573230) (lf 140752253665318) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 1144052854421438588) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287332425) (lf 9298140897932261146678) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061709118554302) (lf 1022435873675477028) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14563942553) (lf 1144016568860000314) (lf 140752253861950) (lf 14563942553)) (node (lf 103916399583387) (lf 6845792300) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621479582) (lf 1008918473160163404) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227941) (lf 1022431477910601798) (lf 3227941) (lf 3227941))) (node (node (lf 122606218076303) (lf 1135026961925505114) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630687883331) (lf 119852807864366) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133264657432618) (lf 1135030259721961556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473751) (lf 990896381156114446) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1138699) (lf 10604306510) (lf 846777895753285664) (lf 1138699)) (node (lf 59926672416781) (lf 102265185402938) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 9298167918430513791028) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 124807187447830) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 918833289090400308) (lf 990906279042613296) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 98961281417260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 8265060181606887161914) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227907) (lf 140754334040102) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 1135019265344110668) (lf 8191327255104513048646) (lf 14698373275)) (node (lf 8523341883) (lf 1135030259721961516) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179345) (lf 1008918473428697164) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 138003475005528) (lf 3391797) (lf 3391797))) (node (node (lf 10805829785) (lf 138547391594596) (lf 10805829785) (lf 10805829785)) (node (lf 5302231115) (lf 1135024762163740718) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 117654590095446) (lf 8389501029) (lf 8389501029)) (node (lf 3473761) (lf 6789077440436839301140) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 6789122477532624715798) (lf 1335429)) (node (lf 24741763391523) (lf 119857371365420) (lf 24741763391523) (lf 24741763391523)) (node (lf 12249124497688531386436) (lf 9297978767246163886132) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248936145) (lf 1144037459110969440) (lf 17248936145) (lf 17248936145))) (node (node (lf 9887797105876965343236) (lf 8926117932) (lf 140752253616160) (lf 9887797105876965343236)) (node (lf 3288719377) (lf 139648580960334) (lf 3288719377) (lf 3288719377)) (node (lf 52232775720983) (lf 8043699250522946633782) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 124809334964250) (lf 1007707) (lf 1007707))) (node (node (lf 118208171548823) (lf 100064484294710) (lf 140752253812792) (lf 118208171548823)) (node (lf 855785096552530070) (lf 102260219002924) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305037) (lf 8265105217603160948794) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 124809335210040) (lf 3211535) (lf 3211535))) (node (node (lf 14832378005) (lf 123154362794068) (lf 14832378005) (lf 14832378005)) (node (lf 3825606689) (lf 918834384642424878) (lf 3825606689) (lf 3825606689)) (node (lf 1859683) (lf 1144031961552699470) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 1153018271025725452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 303109) (lf 3473789) (lf 8191291199919214952470) (lf 303109)) (node (lf 56628540203047) (lf 139648580960302) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 9298077846437966217268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 1022435872064864268) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 139647037456428) (lf 7010591501604692099110) (lf 5435957263)) (node (lf 12148170899) (lf 119857371463770) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 100062269702198) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 124809335013408) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972893717) (lf 918836587625283642) (lf 17181671612) (lf 5972893717)) (node (lf 1531963) (lf 1144026463994478636) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1144016568390025274) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 1022431477373730878) (lf 3162395) (lf 3162395))) (node (node (lf 105014166282395) (lf 117656804687958) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412128323) (lf 1135009369000722478) (lf 46734412128323) (lf 46734412128323)) (node (lf 909421) (lf 981902372551442516) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 8191029986742780477454) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598023) (lf 10603560967) (lf 1153035864151556122) (lf 598023)) (node (lf 3020251171) (lf 963870386419318838) (lf 3020251171) (lf 3020251171)) (node (lf 53331750412305) (lf 8043744285419708792884) (lf 53331750412305) (lf 53331750412305)) (node (lf 1728691) (lf 124807187431444) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 8926298158) (lf 1153022671488221232) (lf 14027202705)) (node (lf 101716973740181) (lf 112155286683692) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438467608) (lf 9298167919530025418806) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249067261) (lf 1022413883576811558) (lf 17249067261) (lf 17249067261))) (node (node (lf 50031738707987) (lf 112159112200268) (lf 1153030369411907652) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 1008923970718318636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 1144026463994544204) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 140752723689542) (lf 3309863) (lf 3309863))) (node (node (lf 122608365592727) (lf 123152013983749) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821732469624815622) (lf 138546787237934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 139646433263700) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 8191237152325639897102) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1812062219) (lf 123155906617440) (lf 936852087324147744) (lf 1812062219)) (node (lf 11068532859376786292748) (lf 112160789872716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134419) (lf 1144013269855141940) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1130517865746268182) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 963869285229969460) (lf 1153040263674527792) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1008905279020367916) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 9371864826031473524794) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 1022421580829409328) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820747) (lf 1144026464598868044) (lf 1153043563685855302) (lf 120407194820747)) (node (lf 34638576148527) (lf 139646433263660) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490593) (lf 112157031956556) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408183) (lf 140754334449752) (lf 3408183) (lf 3408183))) (node (node (lf 123705863954577) (lf 138547391594598) (lf 123705863954577) (lf 123705863954577)) (node (lf 6107553867) (lf 1135026961187029038) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 1144031961552830550) (lf 8389500973) (lf 8389500973)) (node (lf 3391845) (lf 7231862348601457147924) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 140750106034196) (lf 90119)) (node (lf 2886000675) (lf 1144052852743716988) (lf 2886000675) (lf 2886000675)) (node (lf 13758980235) (lf 1144037459110920238) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9371954915616207143002) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 138549069389948) (lf 990896382364074016) (lf 11476770955)) (node (lf 61026184060943) (lf 112160790052940) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933972254741) (lf 837769591484006454) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007257) (lf 140754333909014) (lf 2007257) (lf 2007257))) (node (node (lf 10182981044251920580612) (lf 98965107032116) (lf 999902483718062136) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 918834384642424876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 102261292908602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 124809335144496) (lf 3211529) (lf 3211529))) (node (node (lf 10805797005) (lf 123154362794062) (lf 140752254009424) (lf 10805797005)) (node (lf 140200551866551) (lf 918833285130780718) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345474209) (lf 119852807913550) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277113) (lf 140752723886174) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3473779) (lf 1153018271696814102) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 139648580960300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 8264979113515059462196) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248919761) (lf 1144052852273938534) (lf 17248919761) (lf 17248919761))) (node (node (lf 9961448974183116652550) (lf 117656804573228) (lf 1153018272636338212) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 10604036180) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 100061195911222) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056379) (lf 1022408385615937568) (lf 2056379) (lf 2056379))) (node (node (lf 118209782210711) (lf 1008906381149601846) (lf 999906882033008708) (lf 118209782210711)) (node (lf 3825655861) (lf 102261426962476) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034775) (lf 8265123232001670463546) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 124807321976894) (lf 3178773) (lf 3178773))) (node (node (lf 14832279693) (lf 138546787287045) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 100062403674158) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1144034160575987790) (lf 1859779) (lf 1859779)) (node (lf 3342661) (lf 1153025967607234572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1153043560464629782) (lf 1613957)) (node (lf 11208507526) (lf 963869286907691060) (lf 11208507526) (lf 11208507526)) (node (lf 61029271347279) (lf 1008905279020580916) (lf 61029271347279) (lf 61029271347279)) (node (lf 679987) (lf 1022408384407977998) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 102263641554990) (lf 1153025969352065062) (lf 5436088337)) (node (lf 12550824083) (lf 1135030262003892320) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962077846) (lf 963870382527004726) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544902529086) (lf 1022408385884373028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 981886982408585274) (lf 990900782423916606) (lf 10805780631)) (node (lf 11585104751532957843482) (lf 6711525420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612375) (lf 963882476215320652) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 140754334236734) (lf 3178785) (lf 3178785))) (node (node (lf 105014166282383) (lf 1144031962157006934) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 981896874993221678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909411) (lf 1008926169741606996) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 1153011674090078222) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1106053) (lf 98966650806324) (lf 1153011675298037792) (lf 1106053)) (node (lf 12550758563) (lf 1144014371514466358) (lf 12550758563) (lf 12550758563)) (node (lf 15101206733) (lf 8265123228703135580212) (lf 15101206733) (lf 15101206733)) (node (lf 8389566517) (lf 1022435872601735188) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 138547525812270) (lf 990896383437815856) (lf 1812127763)) (node (lf 103916265447573) (lf 123151745138732) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866687640) (lf 1135007169977827382) (lf 123159866687640) (lf 123159866687640)) (node (lf 2105597) (lf 1022424878693253158) (lf 2105597) (lf 2105597))) (node (node (lf 10671579275) (lf 981896878013235276) (lf 999920076709412932) (lf 10671579275)) (node (lf 139100906021045) (lf 1008926169741606956) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315872) (lf 9298122895628379537484) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359023) (lf 138003474939984) (lf 3359023) (lf 3359023))) (node (node (lf 8191210140627843104910) (lf 1135030259721961479) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528773) (lf 6711574574) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 981902373222563926) (lf 1958059) (lf 1958059)) (node (lf 3440987) (lf 1153035863346249742) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3539303) (lf 8191246162823429537812) (lf 286731)) (node (lf 11476967587) (lf 98966650126380) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 139646433280046) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1135026961187127386) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 8925855788) (lf 1153029267484344352) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 10603888718) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308436063486623764) (lf 837769592960401462) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105529) (lf 1022418280818081818) (lf 2105529) (lf 2105529))) (node (node (lf 12147957909) (lf 1144013270459334708) (lf 990899682509619256) (lf 12147957909)) (node (lf 105015777091751) (lf 981884780365135916) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709890977997) (lf 963872580610719802) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 140754334122032) (lf 3326217) (lf 3326217))) (node (node (lf 12684845205) (lf 138547525812302) (lf 1153043564893814872) (lf 12684845205)) (node (lf 139650796044470) (lf 981883680853491758) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345375905) (lf 138546787287118) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 1152999579327774732) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3449251) (lf 140750106050582) (lf 1335443)) (node (lf 98967120789636) (lf 10603839534) (lf 98967120789636) (lf 98967120789636)) (node (lf 121510062301325) (lf 918833285265195060) (lf 121510062301325) (lf 121510062301325)) (node (lf 1712305) (lf 1022413881831981068) (lf 1712305) (lf 1712305))) (node (node (lf 79174434898054) (lf 9060515884) (lf 1153025969217847332) (lf 79174434898054)) (node (lf 3691405347) (lf 1008923974879150166) (lf 3691405347) (lf 3691405347)) (node (lf 122610110882003) (lf 100062269653046) (lf 122610110882003) (lf 122610110882003)) (node (lf 208915598884980) (lf 1022421579755667488) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 7896026205551489900678) (lf 1135007170581987382) (lf 120960239239248) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 112155823800364) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 9371927876426256826426) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293461) (lf 124809066807384) (lf 3293461) (lf 3293461))) (node (node (lf 990879889287708812) (lf 139646903238740) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624713411) (lf 102259816349742) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426148) (lf 1144037459110920270) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375437) (lf 1153035863212032012) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 3539327) (lf 8191183115727181119514) (lf 319495)) (node (lf 3288670247) (lf 98966650535988) (lf 3288670247) (lf 3288670247)) (node (lf 52232104501263) (lf 963869282075836468) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 1022431474152505358) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 8926167086) (lf 1153035864956862502) (lf 11879456911)) (node (lf 31339638464533) (lf 139648580960356) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 8265123229802647207990) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358756543) (lf 138001327095844) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12416393365) (lf 102263507697722) (lf 990910678028714046) (lf 12416393365)) (node (lf 105016045559979) (lf 119852807913516) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621479638) (lf 1144026463994495052) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326241) (lf 124809335308356) (lf 3326241) (lf 3326241))) (node (node (lf 105014032031895) (lf 119855693742170) (lf 105014032031895) (lf 105014032031895)) (node (lf 13691822212) (lf 1144026463994478638) (lf 13691822212) (lf 13691822212)) (node (lf 811083) (lf 1144034160575987796) (lf 811083) (lf 811083)) (node (lf 3473749) (lf 1153022669206519822) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253509) (lf 112160789856261) (lf 990888685782564896) (lf 1253509)) (node (lf 26941055131661) (lf 963872585442574394) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 9371927873127721943092) (lf 1728595) (lf 1728595)) (node (lf 2072821) (lf 1022405086409916438) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 819754097288069172) (lf 990899681972748336) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 819754091852234796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844703002650) (lf 918836584202731578) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162371) (lf 124809335062566) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 112159112347724) (lf 8191291226307494019142) (lf 14698111123)) (node (lf 1564735) (lf 1144034160575987756) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 981896875798642764) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522863) (lf 140752723771472) (lf 3522863) (lf 3522863))) (node (node (lf 6509830169) (lf 8926314596) (lf 6509830169) (lf 6509830169)) (node (lf 5973286981) (lf 1008923970718318638) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1008923970986836054) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 140752253468686) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 1153040261795479572) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 10603839532) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162629) (lf 8264961099116549947444) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105583) (lf 1135030259721994336) (lf 2105583) (lf 2105583))) (node (node (lf 1155085) (lf 102263641554988) (lf 990910676015448096) (lf 1155085)) (node (lf 1450033) (lf 10604019790) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 918834384776822838) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 1022431474957811738) (lf 2056315) (lf 2056315))) (node (node (lf 10256777027746147745798) (lf 918834388602028086) (lf 1153035866164822072) (lf 10256777027746147745798)) (node (lf 100617327796375) (lf 1144014369366392876) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 102261427175482) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 1022431476971077688) (lf 3260685) (lf 3260685))) (node (node (lf 14832607387) (lf 117656804573268) (lf 14832607387) (lf 14832607387)) (node (lf 4228325425) (lf 1135006070465789998) (lf 4228325425) (lf 4228325425)) (node (lf 9445746397716005126304) (lf 117654455763022) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 990879888347234316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391869) (lf 990900779739562006) (lf 1089541)) (node (lf 30239724216359) (lf 123155906297902) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 1022425976460066828) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 138547391594540) (lf 140752253648932) (lf 1140973581)) (node (lf 12282405043) (lf 1144031963700510806) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 963870381587464246) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224522429) (lf 1130517866417356832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972893719) (lf 918836583665713157) (lf 999917877149286488) (lf 5972893719)) (node (lf 12416639129) (lf 112156897542188) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451407) (lf 9371954898024021098554) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 138003608993886) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853150860) (lf 1008923973201428566) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14161633475) (lf 1008908577555300398) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 138546787434574) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359055) (lf 1153043559793541132) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1368199) (lf 139647037456389) (lf 1153029267081691162) (lf 1368199)) (node (lf 3825606697) (lf 918834390145531958) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 98962892292148) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1022408384810631188) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 119855693643822) (lf 1153043561538371622) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 98959536537644) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287332377) (lf 9371927874227233570870) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118423230) (lf 124809335046180) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14564139161) (lf 1144016568994218042) (lf 1153043563148984382) (lf 14564139161)) (node (lf 105015911276699) (lf 138546787287084) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621446814) (lf 112156897607756) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309861) (lf 1022435875957178438) (lf 3309861) (lf 3309861))) (node (node (lf 122608365592731) (lf 1144034160575987717) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630687948871) (lf 123151745400878) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 1144037459110920276) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 1153025967741452302) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006739467) (lf 10604306516) (lf 8191183119025716002848) (lf 1006739467)) (node (lf 59926403915789) (lf 102265185419322) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586627) (lf 9371954894725486215220) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1022424877619511318) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 98965106835508) (lf 8191291214212866113584) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 98961684070444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350227) (lf 918836585276473402) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260675) (lf 1022418282294476848) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776339) (lf 1144026463994478597) (lf 1153040265150922822) (lf 102815008776339)) (node (lf 4228309039) (lf 1144037459110920236) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179297) (lf 1008918473562914892) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 1022439175700070488) (lf 3424565) (lf 3424565))) (node (node (lf 10805829777) (lf 138547525812324) (lf 10805829777) (lf 10805829777)) (node (lf 5167996995) (lf 1144031961552699438) (lf 5167996995) (lf 5167996995)) (node (lf 7315693645) (lf 1135024762163855446) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 6789122476433113088020) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8191075027137100775446) (lf 1597573)) (node (lf 29140078338083) (lf 123155906297900) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124497688531386380) (lf 9371765743541136310324) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248936113) (lf 9372081019704308629600) (lf 17248936113) (lf 17248936113))) (node (node (lf 13758472331) (lf 9060335660) (lf 1153043561135718432) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 117658348077140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426915254343) (lf 8265060179407863906358) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007675) (lf 1130525562596212762) (lf 1007675) (lf 1007675))) (node (node (lf 118209782161559) (lf 100064618512438) (lf 1153043562746331192) (lf 118209782161559)) (node (lf 828762948696850582) (lf 963872580610506796) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980386013) (lf 963872581550260282) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 138003474743352) (lf 3244303) (lf 3244303))) (node (node (lf 12684894349) (lf 8926298196) (lf 12684894349) (lf 12684894349)) (node (lf 175926021652528) (lf 100060793061422) (lf 175926021652528) (lf 175926021652528)) (node (lf 827491) (lf 1008926169741606990) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 990893082486964236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3506557) (lf 1153035863883120662) (lf 565253)) (node (lf 88858040197222780681601030) (lf 837768497341087796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 9371864822732938641460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 124809334849548) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 98964972404782) (lf 8191183122324250886182) (lf 2214731789)) (node (lf 12550856883) (lf 1135026963469008986) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 1135007169977679926) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513899808129212) (lf 1022439171941974048) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825475609) (lf 102263641718842) (lf 140752388063326) (lf 3825475609)) (node (lf 34638576115739) (lf 5637783596) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195679) (lf 1135009369001082938) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 1022435875420307518) (lf 3195163) (lf 3195163))) (node (node (lf 122606352326811) (lf 117656670486614) (lf 122606352326811) (lf 122606352326811)) (node (lf 55531042021443) (lf 1144016568389681198) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 1008923970718318676) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 1153003977508569102) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204817) (lf 10604306476) (lf 990910675612794906) (lf 204817)) (node (lf 3959791659) (lf 981884784928833590) (lf 3959791659) (lf 3959791659)) (node (lf 101553310987325458780586000) (lf 8265105214304626065460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126034062429536434) (lf 1022421578950361108) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 7674638256168252850316) (lf 9060515886) (lf 855787295105073200) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 5234868268) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210304249880) (lf 9371954895824997842998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304359002337) (lf 1022418281623388198) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 50031738707979) (lf 112159246417996) (lf 990906280384790596) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 117654455762988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018337) (lf 8043744298613848326220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 140754334302278) (lf 3375405) (lf 3375405))) (node (node (lf 122608365592719) (lf 123154362826848) (lf 122608365592719) (lf 122608365592719)) (node (lf 117661100425350) (lf 139646433083438) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941675) (lf 138546787434580) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 1153029266276384782) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885804043) (lf 10604290148) (lf 972880884343177248) (lf 2885804043)) (node (lf 11068532857727317475340) (lf 112160789921868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 1135006070466199604) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1022435872735952918) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1008905281637974068) (lf 999920075367235632) (lf 1220629)) (node (lf 31339772698647) (lf 98962757812268) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066955) (lf 102260219166778) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 1022424879364341808) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 9060384846) (lf 990910679236673616) (lf 120409073901723)) (node (lf 69823216705591) (lf 138546787434540) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 1144026463994675276) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 124809469722718) (lf 3424567) (lf 3424567))) (node (node (lf 15100813465) (lf 138547525812326) (lf 15100813465) (lf 15100813465)) (node (lf 6107521091) (lf 1144034160575987758) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 9372081014206750490710) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 1153018271562596372) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 990896381558767636) (lf 155655)) (node (lf 3422871587) (lf 1144052852273938439) (lf 3422871587) (lf 3422871587)) (node (lf 14698504387) (lf 138546787418158) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 119853613351002) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 138549069406332) (lf 8191210140623480274976) (lf 13624254603)) (node (lf 25841409253391) (lf 112160790069324) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610133) (lf 7896044233139708969014) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007225) (lf 1022405086678351898) (lf 2007225) (lf 2007225))) (node (node (lf 83418980840614172431630340) (lf 1135006071070359604) (lf 140750106329144) (lf 83418980840614172431630340)) (node (lf 105015777091763) (lf 100060793061420) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 102261427126330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 140749300326448) (lf 3227913) (lf 3227913))) (node (node (lf 12684894363) (lf 9060515918) (lf 1153043564356943952) (lf 12684894363)) (node (lf 140200551866527) (lf 98961281417262) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345441489) (lf 123151745450062) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309881) (lf 140754334498910) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3506547) (lf 8191183113528157863958) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 98966650126382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849485) (lf 837768493582991412) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248919729) (lf 124805710831654) (lf 17248919729) (lf 17248919729))) (node (node (lf 9961593089371192508422) (lf 119855693643820) (lf 999902482375884836) (lf 9961593089371192508422)) (node (lf 3557187619) (lf 138549069316180) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 963870381587415094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 1022413883174158368) (lf 2072701) (lf 2072701))) (node (node (lf 6715326495144419672198) (lf 100064484425782) (lf 140750643232836) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 1135009369000722476) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034767) (lf 981886980059775034) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 124807724630084) (lf 3195157) (lf 3195157))) (node (node (lf 14832607381) (lf 138547391594580) (lf 14832607381) (lf 14832607381)) (node (lf 4765294659) (lf 1135007169977434158) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 123152013983822) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 1153029266142167052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1153009475872096282) (lf 1105927)) (node (lf 100066766635142) (lf 981883685417205812) (lf 100066766635142) (lf 100066766635142)) (node (lf 52232238784527) (lf 98962758025268) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 1022413881966198798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 112159112134702) (lf 1153029267886997542) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 1144037461258649696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 963870382661222454) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544902398014) (lf 1022413883442593828) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 1008908580172857402) (lf 1153030369009254462) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 138546787237932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245099679) (lf 981896874993238092) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211553) (lf 1022425980218163268) (lf 3211553) (lf 3211553))) (node (node (lf 122606352326799) (lf 1008926172358901850) (lf 122606352326799) (lf 122606352326799)) (node (lf 112163408068740) (lf 1008918473160097838) (lf 112163408068740) (lf 112163408068740)) (node (lf 1007727) (lf 119853479051348) (lf 1007727) (lf 1007727)) (node (lf 3342673) (lf 8191102044336818536462) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187975) (lf 100066162434102) (lf 8191102054232423186464) (lf 1187975)) (node (lf 12550758539) (lf 918836589168787514) (lf 12550758539) (lf 12550758539)) (node (lf 14027432081) (lf 981883681524891700) (lf 14027432081) (lf 14027432081)) (node (lf 7852564565) (lf 124809334915092) (lf 7852564565) (lf 7852564565))) (node (node (lf 3422773267) (lf 139646903238702) (lf 8191210149419573297200) (lf 3422773267)) (node (lf 101716973625493) (lf 6711263276) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1144014369366786102) (lf 1794139) (lf 1794139)) (node (lf 17249050849) (lf 1022425978204897318) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550660251) (lf 1008918475777507404) (lf 140752253911108) (lf 12550660251)) (node (lf 16980091067) (lf 119853479051308) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457250336) (lf 9371909871923351961676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408175) (lf 1022439175163199568) (lf 3408175) (lf 3408175))) (node (node (lf 8191210140627843072142) (lf 1135030260460388448) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416071) (lf 138546787287086) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 981902373356781654) (lf 1859787) (lf 1859787)) (node (lf 3473755) (lf 8191327224318187470862) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 8191291198819703324692) (lf 548875)) (node (lf 12013838499) (lf 100066161770540) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 1144052852273938478) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 1144034160576086106) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 98964972404780) (lf 1153030366995988512) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 117658348077134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308434414017740820) (lf 837769593094619190) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248755897) (lf 124807187480602) (lf 17248755897) (lf 17248755897))) (node (node (lf 810731505810817156) (lf 837769595174993974) (lf 1153030368606601272) (lf 810731505810817156)) (node (lf 105015777091735) (lf 1008906378532012076) (lf 105015777091735) (lf 105015777091735)) (node (lf 139103322218715) (lf 981886979388637242) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178765) (lf 124807187726392) (lf 3178765) (lf 3178765))) (node (node (lf 14832328853) (lf 139646903238734) (lf 140752388325470) (lf 14832328853)) (node (lf 1144019321196298398) (lf 1008905279020367918) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9445746397716005191888) (lf 139646433132622) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473723) (lf 6051198665889813790732) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3187075) (lf 990896381692985366) (lf 1597587)) (node (lf 12080947332) (lf 10603888686) (lf 12080947332) (lf 12080947332)) (node (lf 130306155323533) (lf 918833285667848244) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248690353) (lf 1022418279878557708) (lf 17248690353) (lf 17248690353))) (node (node (lf 86871083442310) (lf 8926314540) (lf 990899681167441956) (lf 86871083442310)) (node (lf 3691405331) (lf 117658348191830) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 100062403870774) (lf 119311441748167) (lf 119311441748167)) (node (lf 208915598884972) (lf 1022424878290599968) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1677910037) (lf 1135007170716205110) (lf 999913479102775376) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 963882476215304236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701903) (lf 1008908577824047162) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326229) (lf 14765490275) (lf 3326229) (lf 3326229))) (node (node (lf 990895282853200020) (lf 139647037456468) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161584323) (lf 102260219002926) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 6845923406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440973) (lf 990910674673270796) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 98965106622469) (lf 120958896783386) (lf 581639)) (node (lf 3825541159) (lf 1135006072748081204) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465414) (lf 981883680853753908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 140752723230734) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 9060384814) (lf 990910676418101286) (lf 14026940559)) (node (lf 64325255864341) (lf 138549069316198) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 981884781036519478) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 1022424878559035428) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563877013) (lf 1135009369605242938) (lf 1153040264614051902) (lf 14563877013)) (node (lf 105016045559963) (lf 123151745450028) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973726) (lf 963882476215369804) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359011) (lf 140752723673156) (lf 3359011) (lf 3359011))) (node (node (lf 122606218076311) (lf 119855827959898) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 5637783598) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 123152013983828) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 120958896685070) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253521) (lf 112160789856263) (lf 8191147090228696973344) (lf 1253521)) (node (lf 24741897609229) (lf 981886983952089146) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1008905279289163828) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 1022408384944848918) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 837768495663366196) (lf 1153029268558086192) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 837768490630152236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844702937114) (lf 7896125300132025040954) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3187075) (lf 1022439172344627238) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 112159246565452) (lf 1153035867104346182) (lf 12550627467)) (node (lf 4228341815) (lf 123152013983788) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490653) (lf 9298140910026889052236) (lf 141302345490653) (lf 141302345490653)) (node (lf 3309873) (lf 140754334384208) (lf 3309873) (lf 3309873))) (node (node (lf 6509830161) (lf 9060532324) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 117654455762990) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 9298167937122211463254) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 1153043559927758862) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 140752253517844) (lf 1138821)) (node (lf 8338730055520019054755) (lf 10603888684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 819754094939258932) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958097) (lf 1144037459110953056) (lf 1958097) (lf 1958097))) (node (node (lf 42334217707533) (lf 112159112134700) (lf 1153040262600785952) (lf 42334217707533)) (node (lf 3288719405) (lf 10604036174) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 918834385179476022) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 1130517866014703642) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546404981246148614) (lf 100064484245558) (lf 1153040264211398712) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 918836583665713196) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353243) (lf 1135009369000935482) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 1130517868027969592) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 119855693643860) (lf 10805747853) (lf 10805747853)) (node (lf 4228325409) (lf 1144013269854748718) (lf 4228325409) (lf 4228325409)) (node (lf 9445746397715736690848) (lf 117654589980750) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375425) (lf 1153009474932572172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3416479) (lf 8191246163922941165590) (lf 106501)) (node (lf 56628003282983) (lf 10604036142) (lf 56628003282983) (lf 56628003282983)) (node (lf 8117504253868195217548) (lf 918833286741590068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 1022431474018287628) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 139646903238700) (lf 8191147093527231856678) (lf 2214731791)) (node (lf 12550840499) (lf 1008926173902405722) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 981884780365381686) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 1022435873407041568) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214797333) (lf 918836587491065914) (lf 140751985410136) (lf 2214797333)) (node (lf 12416622745) (lf 112157031759916) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 102261427306554) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 17181728956) (lf 3277079) (lf 3277079))) (node (node (lf 88521357615255) (lf 1008923973335646294) (lf 88521357615255) (lf 88521357615255)) (node (lf 8338874188302428700867) (lf 102261292744750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 139646433280078) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408207) (lf 8191020979543525720078) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1630343) (lf 10603560965) (lf 990900780007997466) (lf 1630343)) (node (lf 1400875) (lf 100066161967158) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1135006070466052148) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1022413882368851988) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 119855827861550) (lf 846777896827027504) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 100059182383148) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103971162662587912732344344) (lf 1008906378800791606) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148555359906676926) (lf 140752723410980) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7969822190145161576596) (lf 112159112151116) (lf 7674737355146901635140) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 139646433132588) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915530088606) (lf 112157031825484) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227943) (lf 124809335324742) (lf 3227943) (lf 3227943))) (node (node (lf 105014031999119) (lf 1144034160575987719) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 6711525422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 6845923412) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 7305793436785970806798) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1812045835) (lf 117658348478550) (lf 1153022670414479392) (lf 1812045835)) (node (lf 11068532859376786292772) (lf 1135009371282964538) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698602707) (lf 98962892423220) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 1022425977131155478) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 98964972666932) (lf 1153035865627951152) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 963869282075574316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610379350219) (lf 918836585410691130) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293443) (lf 124807187660848) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 1144026464464650316) (lf 999920076843630662) (lf 120407194820755)) (node (lf 8523341879) (lf 6845923372) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490641) (lf 9298167931624653324364) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 1130525566756962392) (lf 3473717) (lf 3473717))) (node (node (lf 15100813471) (lf 139646903238756) (lf 15100813471) (lf 15100813471)) (node (lf 6107537483) (lf 1008926169741606958) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 1144031961552814166) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 8191075026037589147668) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1153009475603660822) (lf 1138823)) (node (lf 29140078370853) (lf 10604019756) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124496039062568972) (lf 7527109350565335220276) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2105581) (lf 138546787434596) (lf 2105581) (lf 2105581))) (node (node (lf 13758505101) (lf 8926167084) (lf 7674593222366639472676) (lf 13758505101)) (node (lf 1450128) (lf 119857371365460) (lf 1450128) (lf 1450128)) (node (lf 48934106488855) (lf 918834386253217846) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 140752723329050) (lf 2072827) (lf 2072827))) (node (node (lf 100615985488019) (lf 963870384875814966) (lf 120959031279678) (lf 100615985488019)) (node (lf 855785096552431766) (lf 981886979388424236) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16980353229) (lf 963872581684478010) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 1130525564609478712) (lf 3260687) (lf 3260687))) (node (node (lf 14832377997) (lf 9060515924) (lf 14832377997) (lf 14832377997)) (node (lf 175926021652512) (lf 100061195714606) (lf 175926021652512) (lf 175926021652512)) (node (lf 843875) (lf 119853479051342) (lf 843875) (lf 843875)) (node (lf 3490115) (lf 1153022669072302092) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1153040261929697302) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 918833290633904180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 98961684283444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 1130525561656688652) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 100064484048942) (lf 1153022670817132582) (lf 3288473613)) (node (lf 12282388643) (lf 1144034162723766362) (lf 12282388643) (lf 12282388643)) (node (lf 999917878962176198) (lf 1144014369366638646) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9335178535360133824700) (lf 1130525562998865952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972959257) (lf 102263507550266) (lf 990899682912272446) (lf 5972959257)) (node (lf 32439015923739) (lf 117653516173356) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862871) (lf 1144016568390041658) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244315) (lf 138003474792510) (lf 3244315) (lf 3244315))) (node (node (lf 88521357582479) (lf 117656804704342) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412161093) (lf 112155421147182) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007725) (lf 117654455763028) (lf 1007725) (lf 1007725)) (node (lf 3178833) (lf 1153006176531857422) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598033) (lf 10604290094) (lf 1153040262198132762) (lf 598033)) (node (lf 3959808043) (lf 1008906382693105718) (lf 3959808043) (lf 3959808043)) (node (lf 12396576851988690042896) (lf 963869283015376948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 1022424877485293588) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 8926314542) (lf 120958896963632) (lf 1204243)) (node (lf 103915996995733) (lf 5637521452) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 100062404050998) (lf 15101272279) (lf 15101272279)) (node (lf 2105599) (lf 124807187578918) (lf 2105599) (lf 2105599))) (node (node (lf 1270046982567772170) (lf 963882479369502796) (lf 8191291225207982391364) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 117654589980716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 8265105227498765598796) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 1022435876628267088) (lf 3440941) (lf 3440941))) (node (node (lf 7010483411371519295630) (lf 123154362843232) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13356253318) (lf 117653516222510) (lf 13356253318) (lf 13356253318)) (node (lf 1958115) (lf 139646433280084) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 990900779202691086) (lf 3342681) (lf 3342681)))) (node (node (node (lf 5033385995) (lf 10604306532) (lf 120958896832544) (lf 5033385995)) (node (lf 26941189349391) (lf 963882481047224396) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 1144013269855158324) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 124809334931478) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122323) (lf 98964972798004) (lf 140752253747248) (lf 46732801122323)) (node (lf 30239992635415) (lf 1135006070465789996) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 963872580610670650) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 1022425978875985968) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868939) (lf 117656670355534) (lf 8191327260602071187536) (lf 120409073868939)) (node (lf 69823216705583) (lf 139646433280044) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 1135019264605732940) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473719) (lf 138003609256030) (lf 3473719) (lf 3473719))) (node (node (lf 15100813457) (lf 139646903238758) (lf 15100813457) (lf 15100813457)) (node (lf 6107521035) (lf 123152013983790) (lf 6107521035) (lf 6107521035)) (node (lf 2072813) (lf 1008926170010091610) (lf 2072813) (lf 2072813)) (node (lf 3457381) (lf 1153022669609173012) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 1153025968144105492) (lf 548871)) (node (lf 87650737709102135901454371) (lf 1144052852877934716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14698504331) (lf 139646433263662) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 1135026961187111002) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 139648581017726) (lf 1153025968949411872) (lf 10403045515)) (node (lf 34637770743823) (lf 1135019266887614540) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308436063486623812) (lf 8043618185729653817398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443449529) (lf 1022408385213284378) (lf 16443449529) (lf 16443449529))) (node (node (lf 10182981059645284720644) (lf 1135006071204577332) (lf 8191210153817619808312) (lf 10182981059645284720644)) (node (lf 101717107957927) (lf 100061195714604) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 1135009369000886330) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 140752723509296) (lf 3260681) (lf 3260681))) (node (node (lf 14832378011) (lf 9060532302) (lf 999920078051590232) (lf 14832378011)) (node (lf 140200551833759) (lf 98961684070446) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622460577) (lf 6711574606) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359035) (lf 5903597691702104670220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3539315) (lf 120958896750614) (lf 1335435)) (node (lf 11074289796) (lf 102265185058862) (lf 11074289796) (lf 11074289796)) (node (lf 121510062301381) (lf 9297996781644673400884) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105553) (lf 1022405085738827788) (lf 2105553) (lf 2105553))) (node (node (lf 9961593105863934074886) (lf 119855827861548) (lf 140750106165284) (lf 9961593105863934074886)) (node (lf 3557187603) (lf 139648580960340) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 981884780365332534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436586065756268) (lf 1022418281220735008) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7895918115861830975622) (lf 100064484442166) (lf 140750777450566) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 1144016568389681196) (lf 3825655849) (lf 3825655849)) (node (lf 69825498701915) (lf 981886980193992762) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 124808529936464) (lf 3227925) (lf 3227925))) (node (node (lf 14832607373) (lf 138546787287047) (lf 14832607373) (lf 14832607373)) (node (lf 97322144410151951708749891) (lf 1144014369366392878) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 64328208785445) (lf 123152148201550) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260743) (lf 1153030365653811212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122887) (lf 3473791) (lf 7969741122048971030554) (lf 122887)) (node (lf 12215181446) (lf 1008905283181477940) (lf 12215181446) (lf 12215181446)) (node (lf 43435743043599) (lf 1135006070466002996) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056437) (lf 1022421578547707918) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 8926117934) (lf 990900780813303846) (lf 9731956877)) (node (lf 1482805) (lf 10604036196) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 9298122883533751631926) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 1022418281489170468) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 102263507681338) (lf 990906279982137406) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 139646433083436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612319) (lf 1008918473160114252) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 1022431477776384068) (lf 3244321) (lf 3244321))) (node (node (lf 122608365609119) (lf 119855693725786) (lf 122608365609119) (lf 122608365609119)) (node (lf 13222035588) (lf 112156897542190) (lf 13222035588) (lf 13222035588)) (node (lf 909387) (lf 119853613269076) (lf 909387) (lf 909387)) (node (lf 3375445) (lf 1153012773601722382) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253511) (lf 102265185673274) (lf 1153012774809681952) (lf 1253511)) (node (lf 102266058326154) (lf 102265185222714) (lf 102266058326154) (lf 102266058326154)) (node (lf 15101206673) (lf 981883681659109428) (lf 15101206673) (lf 15101206673)) (node (lf 7852564533) (lf 140752723279892) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 139647037456430) (lf 1153025970023153712) (lf 10134659219)) (node (lf 134702591025301) (lf 138546786975788) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232909840411) (lf 9372080996614564446262) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249050849) (lf 1022431475763118118) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698143899) (lf 112159112331340) (lf 1153043563551637572) (lf 14698143899)) (node (lf 16980091061) (lf 119853613269036) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738332016672) (lf 8265123241897275113548) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440943) (lf 1130525566220091472) (lf 3440943) (lf 3440943))) (node (node (lf 8191210140077751713934) (lf 1144037459110920199) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5973286983) (lf 139646433132590) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 9298140915524447191126) (lf 1859755) (lf 1859755)) (node (lf 3490139) (lf 1153040261392826382) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 1153035863748902932) (lf 286739)) (node (lf 11476983971) (lf 102265185058860) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 819754093865517108) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 9372081016405773746266) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 100064484048940) (lf 990906277968871456) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 119857371365454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486509076) (lf 9297996782744185028662) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1777849) (lf 1022421579353014298) (lf 1777849) (lf 1777849))) (node (node (lf 1237015) (lf 837769595309211702) (lf 990906279579484216) (lf 1237015)) (node (lf 101717107859607) (lf 100062269456428) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1008908577555513402) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 1022421581366280248) (lf 3195149) (lf 3195149))) (node (node (lf 12684845197) (lf 139647037456462) (lf 12684845197) (lf 12684845197)) (node (lf 139650796044446) (lf 98962757812270) (lf 139650796044446) (lf 139650796044446)) (node (lf 8302034753247350751392) (lf 981902372551442510) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506491) (lf 1153003977374351372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3219847) (lf 8191210135125922136086) (lf 1597603)) (node (lf 1368103) (lf 117658348077102) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362329948336) (lf 124807187365900) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 86871016292486) (lf 9060532268) (lf 1153029267752779812) (lf 86871016292486)) (node (lf 3959840803) (lf 117658348208214) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748119) (lf 1135007169977630774) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 1022425977802244128) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 1144014369836744758) (lf 140751448539216) (lf 2214797335)) (node (lf 101717107974297) (lf 981896874993221676) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909938767) (lf 1008908577958264890) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 15235514556) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853200012) (lf 981902375437156438) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13624729795) (lf 963872580610506798) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 138546787418190) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 1153040261258608652) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 100064618266629) (lf 140750106083354) (lf 1171591)) (node (lf 3288670245) (lf 1144013272002838580) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465358) (lf 1008905279020630068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056419) (lf 140754333843470) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 117656670355502) (lf 999920074696146982) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 139648580960358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348761) (lf 981884781170737206) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153061709118554334) (lf 1022431475628900388) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12416458905) (lf 1135009369739460666) (lf 999920076306759742) (lf 12416458905)) (node (lf 103916399648939) (lf 6711574572) (lf 103916399648939) (lf 103916399648939)) (node (lf 9371954918371161194654) (lf 981896874993287244) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3506467) (lf 140754334285892) (lf 3506467) (lf 3506467))) (node (node (lf 105014032031887) (lf 1135026961791287386) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 117653516173358) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 123152148201556) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 140750105985038) (lf 3424599) (lf 3424599)))) (node (node (node (lf 83572548485252) (lf 112160790339660) (lf 1153018272367902752) (lf 83572548485252)) (node (lf 26941055082509) (lf 1008908581716361274) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1008905279423381556) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 1022413882503069718) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 918833288956182580) (lf 1153030368069730352) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 918833285130780716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388194831515674) (lf 8043699252721969889338) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 140752723427366) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 1135019265209892940) (lf 990910678565584966) (lf 14698111115)) (node (lf 4228341807) (lf 123152148201516) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 9371927886321861476428) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375413) (lf 124809335472216) (lf 3375413) (lf 3375413))) (node (node (lf 1297089471455625232) (lf 138546787418117) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663051) (lf 117654589980718) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9371954913417183887446) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 5903633724897170210836) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1153043560330412052) (lf 1204357)) (node (lf 1351717) (lf 117658348077100) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 819754095073476660) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958065) (lf 1135030259722010720) (lf 1958065) (lf 1958065))) (node (node (lf 9887652990688889487364) (lf 112159246352428) (lf 999920074293493792) (lf 9887652990688889487364)) (node (lf 3288719401) (lf 138549069316174) (lf 3288719401) (lf 3288719401)) (node (lf 65427317923927) (lf 7896125297933001785398) (lf 65427317923927) (lf 65427317923927)) (node (lf 1040507) (lf 1022435873004388378) (lf 1040507) (lf 1040507))) (node (node (lf 100615985504407) (lf 100064618463286) (lf 999920075904106552) (lf 100615985504407)) (node (lf 855785096552530086) (lf 102259816349740) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 139103322218701) (lf 1144016568389894202) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162383) (lf 1022435875017654328) (lf 3162383) (lf 3162383))) (node (node (lf 12684894357) (lf 119855827861588) (lf 12684894357) (lf 12684894357)) (node (lf 4228259873) (lf 837769590141796398) (lf 4228259873) (lf 4228259873)) (node (lf 9445746396616225063072) (lf 1135024762163740750) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3408193) (lf 990888684440387596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3441021) (lf 1153030366324899862) (lf 172037)) (node (lf 30239724199971) (lf 138549069316142) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707800064226900869260) (lf 918833286875807796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 1130517865075179532) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 139646432804871) (lf 1153018272770555942) (lf 3288473615)) (node (lf 12148170915) (lf 119857371447386) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1008906378532257846) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872513900345131196) (lf 1130522264463933472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825410069) (lf 918836583665713159) (lf 122060556173406) (lf 3825410069)) (node (lf 101717040857240) (lf 1135019264605519916) (lf 101717040857240) (lf 101717040857240)) (node (lf 123710025195735) (lf 1135009369001066554) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 17181925564) (lf 3326231) (lf 3326231))) (node (node (lf 88521357615247) (lf 117656670470230) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 102261426962478) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1144052852273938510) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440975) (lf 1153002877996924942) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204807) (lf 10604290092) (lf 1153030366593335322) (lf 204807)) (node (lf 3154485291) (lf 100066162016310) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 1144013269855010868) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 1022418280415428628) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 123154362794030) (lf 8191183127821809025072) (lf 14027071633)) (node (lf 103916265447603) (lf 102258474074156) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691760790363645214744) (lf 1008906378935009334) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067261) (lf 140754334023716) (lf 17249067261) (lf 17249067261))) (node (node (lf 1269787) (lf 112159246368844) (lf 8191246189211708604484) (lf 1269787)) (node (lf 9224227824150620029098) (lf 981902372551442476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1135019264605585484) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1022439174492110918) (lf 3260711) (lf 3260711))) (node (node (lf 122606218043535) (lf 1144034161180262490) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217785703672605851654) (lf 6845743150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 138546787418196) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 7674728318260832927758) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033271307) (lf 119857371734106) (lf 855787294031331360) (lf 5033271307)) (node (lf 90673421184014633310388236) (lf 1144016570537721914) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134467) (lf 1135006070466183220) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 1022431474689376278) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 98961684070407) (lf 990910677089189936) (lf 14161240211)) (node (lf 1499191) (lf 981883680853491756) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 9298077849736501100602) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 138001327194160) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 1144026463994478599) (lf 140752253927494) (lf 102815008776331)) (node (lf 8523341871) (lf 138546787418156) (lf 8523341871) (lf 8523341871)) (node (lf 123710025113761) (lf 9371954907919625748556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 140752723837016) (lf 3522869) (lf 3522869))) (node (node (lf 123705863954585) (lf 139647037456484) (lf 123705863954585) (lf 123705863954585)) (node (lf 5167996939) (lf 119853479051310) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 1135024762163871830) (lf 8389501005) (lf 8389501005)) (node (lf 3375461) (lf 1153009475469443092) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 8191102048734865047574) (lf 1204359)) (node (lf 55528894308389) (lf 10604036140) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 837768492375031860) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941713) (lf 139646433280100) (lf 1941713) (lf 1941713))) (node (node (lf 918813498284261508) (lf 9060384812) (lf 1153012775078117412) (lf 918813498284261508)) (node (lf 1466419) (lf 123155906297940) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 9298077847537477845046) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089211) (lf 140754333941786) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 981884783251111990) (lf 140750240579646) (lf 118208171532435)) (node (lf 855784546461073558) (lf 1008908577555300396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1135030266232520908) (lf 9298122885732774887482) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293455) (lf 140752723574840) (lf 3293455) (lf 3293455))) (node (node (lf 14832607393) (lf 8926314580) (lf 14832607393) (lf 14832607393)) (node (lf 175926021586976) (lf 981884780365135918) (lf 175926021586976) (lf 175926021586976)) (node (lf 811075) (lf 119853613269070) (lf 811075) (lf 811075)) (node (lf 3227973) (lf 140750105968652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1220741) (lf 3359103) (lf 999920073622405142) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 98966650339380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232238784583) (lf 963869282075787316) (lf 52232238784583) (lf 52232238784583)) (node (lf 811091) (lf 140752723214348) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 100064618266670) (lf 140750106181670) (lf 5435957261)) (node (lf 12282388627) (lf 123155906330720) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962176150) (lf 8043744286519220420662) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089087) (lf 140752723378208) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 102263641767994) (lf 8191237178713918963774) (lf 5973155865)) (node (lf 11585104751532957909034) (lf 119852807864364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025162911) (lf 9372080998813587701818) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277083) (lf 1022439173955239998) (lf 3277083) (lf 3277083))) (node (node (lf 105014166282391) (lf 1135024762902249558) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042054213) (lf 112155823800366) (lf 55531042054213) (lf 55531042054213)) (node (lf 893003) (lf 1135024762163740756) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 6493974567954688507918) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598057) (lf 10604306478) (lf 140752253567002) (lf 598057)) (node (lf 3959775267) (lf 100066162147382) (lf 3959775267) (lf 3959775267)) (node (lf 12396644407632502259728) (lf 963869283149594676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566565) (lf 1022431474555158548) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 9060532270) (lf 999902483181191216) (lf 1543675923)) (node (lf 99517816152213) (lf 117653515911212) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 1135007169977810998) (lf 14564384921) (lf 14564384921)) (node (lf 17249067233) (lf 1022421580158320678) (lf 17249067233) (lf 17249067233))) (node (node (lf 1270064574753816586) (lf 963882479503720524) (lf 1153035866970128452) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 1135024762163740716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 963882477154910284) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 1130522267685158992) (lf 3457325) (lf 3457325))) (node (node (lf 8191075032088930599054) (lf 1135030259721961477) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117661100425350) (lf 119852807913518) (lf 117661100425350) (lf 117661100425350)) (node (lf 2056431) (lf 1144052852273938516) (lf 2056431) (lf 2056431)) (node (lf 3359067) (lf 1153030365788028942) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597722763) (lf 10604290150) (lf 999902482107449376) (lf 9597722763)) (node (lf 26941189316623) (lf 981896879556739148) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 9372080995515052818484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248985305) (lf 1022439171270885398) (lf 17248985305) (lf 17248985305))) (node (node (lf 46732801155093) (lf 98965107015732) (lf 1153043562209460272) (lf 46732801155093)) (node (lf 34638307581975) (lf 1144013269854748716) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 981886979388588090) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 1022431476434206768) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 117656804573262) (lf 1153040265822011472) (lf 8043618172539877081226)) (node (lf 69823216672815) (lf 1144052852273938476) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345474257) (lf 1144026463994691660) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522871) (lf 17181728988) (lf 3522871) (lf 3522871))) (node (node (lf 1008894837821472912) (lf 139647037456486) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980291) (lf 123152148201518) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 1008926170144309338) (lf 1941709) (lf 1941709)) (node (lf 3506533) (lf 120958896734228) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p38501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe848e992f39d82067c7c051d38bbe18bc7bc91d31f02069473484831e9e4bb602184270795474e785869f0d261a8c6888dd91baa0e5c8e9927a8e0f1c1c08188190e51489603092250fb50e861d081a71f010e8631592eb0d1e3de47b683ed05260c8497186930bd2390401a80bf25da0f2c205843925e619841e386ab075220cc7ad8835009a1e5c1d0813d0abe018423092efa5de1c12979c40b25e6067c76052f387da04f42af84db08c24bc63ec92ef90521f02976ce411eda1a7c2f486a3086e3d3c20a8d7919e635ec1b892e124f54bae7b685e9008600f421b8f4f1c8210544b3475190521d42974c9f513ee01ba973c69f0d460e3a972c0cd00dd4b8e34f8e210d4634dc1b886a11c0e1a4c70e86050ce236bc29983f90d92210c41a87e12346375a970d19d07354b7e1b88f42a5bb054c03752db8a66365a96cc25b06851a9e8d286610b7e1a9a96bc2c30582496296ac7910f361fa2969c69b06f64a328edd1db0fbd4afe34c8527257d4b4606a81fea59f20ac3e752cd89924622965c7f50f754b2606c806ea58f1e6c3c852c58efa4b0e40d88088ed317443b4878ca4731a6c1bd9238a5830a5414752bf86e21b1a95ec83f0f0e4aee34b86c30c7a0cfa95cd1e110614ade34d836d24714ad6238852309d14ace1e98f58a56320d43f7523d8b3a48f2957c6710c0a1b02956c5e50caa141a955c3d30b6549ce14a839e901f1f844079272a5531a8c8c9835d232a0b04161925c8e7320b439c52a7a44a01828c9c6a30bd6098c13291928f0b1fac3c252a588e2129a37fc6ff0eb54a8e40985d0a5431844367529f8d2a19cc362525b8d46196416082c324b6142294ec6a30a0619641af46f78dee20ca923c69907ea17dc923529b8cbe47ca94cc16525114a5e42087dea52b1a5c363417d8d4609940be835ca527182c363435b8d460d6a948c6950bf20a54356839f251f20cc41a87968f67476c3d9528d8cea1b123f9c695107e210c37f86f710621f8494646fb8df61fca946c4ed09d616fc31a86a6a517132425352898d460aec1c08358a4ef17e493b86c0a50f1a8c1c286d48ec748b43b152858d4605ec928528382460c7a940c75b04f149fe30686970cea0dfc361527d8d2e1a9c3b5927b8d2e19c430286c28b6f16742db52798bee1ac633086b0a4ef1dac35652758db21b42406c7df101a49ce274863f0ba149c637f880d0ba149be29f8594a4db1744146880f106a1d92935c6af24d3174441888411019499e2d282428fcf1bec3f352498d464922932c5f724c714cc34b92610d4e20c437f87df107e471a930c53307f2182c34b86310c6a1b048ec84e8a4bf20d43f0525d880e496e2028030a4b3100c1ff8030a4af1b048ecd1d90fc149569208844a4a7168c2d28030a4a311d42a28508a49f19cc29a86c0a49b20e43d7c81b0f5d492e0b9817700611bb63768717014949261b286bca48f210c37b87e1107e1bfc41886a70c6a13a2922c6970d85490e09183188ed748b441f46fd8dfa1daa3c4c69504ba0a343b187650dfe1bdc41887890d5218dc19f46f98d2e1be2920c82b100d48fe12e828ca34f469c2e8523d87a616da3e8c80910361f4237cc25706ee1be291dc5d10fca1da640d88128df31b2442386f90ed20a54146523985520cfa91bc46d094948d623a854502461312360c6970d8148c691887dea46720fc918c8410f5548be3ef922d908220c2915c81b0ed148a63b4881b108d489e073810ca44b2064383522387520f72910c041041208a217ac30d066d0bae175864d05e9487e0298240a43b1c9490dc82f0e89486623a850281d703b4075865aa42f0ad41ab521585660c622bcc5790aee18ba909c4ab0cb5484601f814b00dd483e1048226a41b19b4177424580a60912905c05300dd482627f85eca40f10042f64245848a00bc1ef520580aa01ba7facff70d963fd2901c337240319b417951ff8302061417951fd85c20cda8fdc19503360bca8fcc14f03fd47de0298209048947d6029824680030034001800100c20f5438087a5905a1e928f9c6ff10621aba8f8d1ef0d5e20c437f8787103a0cfc2e68644a3df16ec2e091ed8c8a0cfc8f5c82110561e2a8f4c06d09c5479e3d885d10df620528f2c17502f200c28f1c4750d42142420283dca3c321043c351df8d2e0aa433a8347237a1b0a8eed1c50ac1476e42087eca3b31bdc42151d788aa0fc420d5191a32214228eac4550ac9474e41f88430dfe1bdc41887890d5618dc8e151b58b36199c2fa91b4a3a30c8c1ce51cf856a0bca8e6c4c90ac10d6e1ac835b0c9a176c35e51cb8e6620a438d51c98d42100428351c78d2e182c1fc86c10c7613a23ccc6fd0f3147168cd87eca3871ab42e0833ea383198c2fc86a8a37f1a5c8df51b98d2e46e437f883123621e2437b8843237f1b1436386310b721aa28d8c3410c6e46c28dec843237720d43c451b98d2e1e1c41f83410c7a1b128dbc2a3067d46d611085aca36711542b051b18686170435451af8d2e1f7c3f086ff0dee20c442186a70b721b028d6c717105a1ef28d5c6970c1a095c36191a98ba2210c8d3c835101d469634c91a388de13a28d0c3a9078d467e14a860d06ee0e6c361919d8f2a466e420883ea33317e435651978df621228cac5070cb20d728c9c507232311ec23e8030a31f14a41f883d30899) (ReplayFast.packedGroup 6 0xfb4328849109b21f6441487c108c2488c99484c101964cd60a2806ea447102c1ee922300523d3c20a8e4101a2027a999cf6d2666137c03780cb1c9e4ca422284b11f094cce7b686a10d3e0f849948f5b019610fc0378f8509c2152a998d31309b14cbe7708e9f0d214cb606f849d09b2044c995c7d50e5f20b4397530f89c201ba97dd2c30fc93a7e0a78e9e9de317c402780551de21a3c97d9329261d207e41a881f0c894ca67b68f5b0882393a987c65100a20154260897f1ef212747ad52fb80a23a0a778c05300a21a8434f865306364bec7418ef105f63c82778c0531de14bee490891724c624c27a1d2fb0c8e4c3c348862b1e164ca4037814f06663d0c76047078e0e0182988c1ef26221cca7a1c69f0d460e2c1cb8f42a6533de4785865100a2013c02980551d06393c7788f5b098209fc24e88d0a64b4c9408193278fae1c964178724a5f7119c97d532587d6136a991c061012e4c6e96d8702a61f18ac347930f01ae3c8498d8f0aa61f1a3c3158f211e164c3c037815126370e64760530f809e014c028865306363c847858e831c9e3bc417d827f117d4c3606f81129b1f1a7c6c79307a60e148c29285271b314c1e9838dab0a5e37ba983c5310a6636426c7c6a10d3e363c70192e39b3614d46f04d8f8d421a7c1e287cf9bd214a46d143c58a5614b46c7424787421a8434f86930ca6177c32382470c5e1f3c348930f078a4c7c98392fb00de137c97152fb88ca1a8497d5307a6361a7c351838b071e14843298651261a048c262831b260e0f72990c1470249486e90d870ea63f1384982c46700dd0f162cd805100a6274450389fb06360f14302867111c624b44f282390a4e4c142da531ba61e3d0a3e7c7cf261f1a7c35193091a7e0ddc5dc530986e24c22973c36d19cd482e15182a918313bde1818ecb908a2766415877a8f9f0e843e7931b13b11f3e2ef82470c5e119c34783a10b361a8434f86930ca23d0c90587cf06620c341168ecb25ce3e142a592eb181a2dfc14a8ef6a5cf194429084bf2619482e12385df0c5e035c7a1846508ce034c34786a10ca21a8c1b492e705c6147c0d581d303964c3a4ecc68f0b361a8434f86930ca21a8c0379205241601444e88a07129e27ec26086050ce226fc4ec853108e20cc43648907108a0a8c98ec667104320ac41086448ee320d43b8531b86661f3a98cc8290fb14c5e3a19315905a1c5a989c7d9262320a43a3530f897e3e14986c6a10d3e378c7078db70a5e37ea3e7c69f0d464c32123c3a10f9e091a986c38b1e854c2e1b88375191d3b2e351836916f63b2c63d52eb8ce2181426092eb097d4c1692a86c8a5d714841e686c924aa16ca96fc25b2471091e323869125d61a8c97a833123ea276496f8d3b1772323c1bb8246a5bf1a7c351838b25bd276634f86a3071627ec471892d06ee2762980d2c30f194bd635183691e6d4bae34f86a316fe4bd419892eaa5eb1a7c3518d3f181a0dbc7118a07048e339a975c369045a31fc765c2211d951f3e3e7869f140e4c0470d930525d64bd403747d18cee12943e885b2a6130dbc60652eb8f9e1a7c9808a070d4634fc347862b0d42194c2f4806d01a2138c6068f8106de147c7a1843725d60f1c983c02f04854c1634f86a11c1e3e142928db6a6031a7c3e786a11c1e13746fd8f810ad23e1497cc52f1b6d1f3e35087cf09ba378c7c285691f014bce3df92db905e1c3a6f1cde30a624b6a6f1cde70a6a36823e7c6a10d461f3c7008d2913a24bcc2968da08f9f1a3c34f86930ca61a8c6f18e170f9e14cc6d447cf9a620dc46008b710ce2181426386f90d9208bc11c884519b220ac18d83170f9e043c97592a51bd9378e347862b0d26194c3518de31dc24be476092fda6023cda97cc5271f0a4bd6350869f09be152a979c62b1f0a4bcc350869f0bd2090c017854b09be01bc1e380d1086e4bea979c68f0d421a7c32986a306e23d0c975854f03b20c6c1c552eb89be138c1c5838f22c7048c18d4ee182a23a7e06a806e9bc7149c0288053129e27ec18d86050ce224b44c5837b07f21b2442188350fc2468c4d443c58046118c2b8857b12e20f144c589a9078214cc8b149d984723b823c4c0d700dd0e8679b92f30c8e0e8434885df1e4204ec3c48de325fa18bc7b692eb01864c0497a84dd13b2276c0378f8101963a7c97c8e4f088a3e1297ad2eb09c64bd4037920513da26e47ad930387a6261297acf6d0d42032c7278f810ad23e1422292f51b394c067b680c31e4204ec32386910aae15747c08f851d3f1a8428f84e30816069c0d28193092212cc7208e691d3e3a0c01a807501c2012404c811325ff1c3c4178730a5fb18ac1cc8f0a9bc71e2432383a10d22019c27084df028e378c74152fb8a3e3e026f1c6a10d3e152c1f08f851eb64bd42508de2a5f33db435085e90a3e064c20581a71d3e390421b8075078e02641d4870f1eb620bc1f287bf08b91e2632383a10d221a8434f8e090f12138426f8e151bea148c971c54b1f09474e1db84868f130e8434f8e1f0d4634e479092e30ca64ba41cc83951e163d0c31580cb1eda393c603838b071e2de430485f90f1208bc18d81d923a63e1297bc9c9138e01ba97ac5310a66364a8e9c4451b61091e11c869f0d460e2c1238ee087431a8c1d0836906620b8476b824923ea3bc21d0c68f25c6)) (q (ReplayFast.packedGroup 6 0x10499e838510c123a601f8041267a23a299fc03f0082242499ec66d1dad4cee4f092fd921225841c388608af30e8497e910d0af14ce68ce839ca66f1afc03582c7066e0e2c33191ed1e9e0c8c884510d80d60b1c19b910ca6371ce40ae510d80c600641208663221a236445e88dd0be20dd493e510d8cc61a541bb8f4f0cea0c8c8cf90bd047222b27a7c925124e1dee2f8927c8af34bf40358069048e1dec2bc877f925e23944fa89fd06e60a84191859b0c1219e411c83010efe16d43cd880a8ef7018c00c92fd048201ac16383370742091c98d801b125e0e2c47289fd06e63d3a00dc96106d60e244aa806300360f7c03582c7066e1dec45e88dd119e231c19183d322191dee33186950d5620c43bd8841124e252c3c3932984ba4ada355c6950d551dee41b8831105621043bd8787236e243433c823912dd46de12e91b6a63701a4123829d26364a843088961265218ba996c8d9117a39a44455329807e00f400a801b265a0d341a581ab0bda13d4994532d807e00f400a801b036606a427b83550bda4ca620f8408a6374c6c4fa52fda5fa4cb41d0866326524ce446c53338bf249f2994c5f12652088402090a7033e42ca97ec247265a4ccc97e89f4a66701ac0348579a54218444b081c7053a15e40ff52fd858e0e8402082470b3617c497e8369266d4bf6034804125ea239414e92fca65b0e843318247265a236499989f526730ddc45485f924fa27aa999c961070e21ea996c3a10cc60b1c03482470be20a749998369265a17c42cd8041266f4cdc11090a6a66f006400a82670d2a22d4448888b115a184412e82a306de18242f6833f07de1da2999c069053a17c433192f526364cb699482210082418c8518295072e49f446e53298cc6222c456932586ee49f298dc069053a010447292fd916a0a5411090a2a5eb0e0c4b052ef883e11a295ec4710a6213aa935c25d245b1aa4911d22d25791ee640d87b8a3e749f48f6c37706e223028f5c2bb00c6006412186950ce2181493e86a906ee20c442e8841250605ec41f88cf11a6468e29886c0a18b47cc3c350b9907a1e641cd4f7989064c92734c2211cd125ae110896a9eb708e41918eda93c319b44f04f4f84720c8c85c4f43909649ea790d2c512dd3b5e15a836105e539a62fa859b0cce0a8419185ab139f0b3c4d2c7fd10361dd24c4c25b256d0e861d080630032090c47089f900822624482866d13c224ac11c909e931327c447083a1116625ae333859b0bea0a5412b85ab04ea201e3fd882b0eb90e864fc88e10c1227c42cd824712d60e844958679047216d4403882b0ece22cc407c295101d25be1508323060125662f1862e91070a5445943a193120e844ac45a7a4561e321d0c9f10b4e23840318019048627e4326866d0d0a269448283c112de0e844958239064642f21d0c905048e23844b580630032090c4fc804313e2166c01e8317074210dc20089cf08de220c1c08e6904ba2532734c381070e2534501869b054619c48f64e41a3d619124c4c98900c6006412188e113f2010c8628239125625664f089588743118c1d08a03070e220a4f0c03f00820acc19882f093570884764499fa63601824c4c66d12b324144ac89f092d70dac1bb8a0312c318443684959844222ca4aac549254122968f087949027166c2da480f84ae0a323efc7df10821fb42b047e1900e20ac3db43a193c226241d083ef13e227e4338859b11c20ddc45985f523551b1e034829c8d270a7c8b143a18a5a182c34b803d008610ec1d086c706ee23821d0c843106a1f8428989a5139e11bc1fc84e8848f1a8c349869f0d420e8412388a512aa114c4098463101d255601e80430bd210dc790896e914b091c01e804307421a7c34985e90d4617c432f88a5086e2554790896b126a0dc493e49558cbe17c42cd89751cd226aa452c3a10be2091c01e80410d4218ac4aa89611149255601e80410d3e258445a48a59132498c452480f8b36273c501894d13f222cc4f0898904b619c430285f50a4e0fe440788350f6a2014421844f0b6a1b2414488e09027166c350869f0d261a8c4aa85f312b2273c501894d13f222cc1fa825b0c0a1744409881b0fca26244d28533234525662f9859b0d421a7c34986a30cbe3d0c4ac499590361ff24b0cf0b1dae09bc720495592ea25ac49a896f112a2584302825b0be2197c4aa853307f220368f9880c92b324f444e89591356267c4ca825b0c0a0fd49354f438cbe17c42cd86931cd30f0473485a89e433db47a784151c811bb602386ec9de318142d9470590521c14030474b8f8a07bc3c9874a8e2f117c387d2ef00c1091e91186470bbe3d0c31783a1048e3bc499786930ca63b04387868f0e2e01bc0a692f51d07197c2f8859b05e2085c2d58e698d521f663fd882b106d1c5e790813b1eda030c03680d1019639047278073008e029438b882d0e864bf40f7470f9eda191c9978ec101861a447bc83ed027a157c22f87c10f7a1efc414882d105e1f6438b870f09b613642488e8307be0ea47a7803b0782120c7348f812422068c0658e411c9e01cc04c4e839eb6013424e8e83028a01bc06880cb1c82393c03980a4a447191c2ef8f430c5e0e841238ef1265e3db476080c326661a447bc83ed027a157c91183e126523d6c065804d00de48440a28e69265a3a0a911cf6d1ef2) (q (ReplayFast.packedGroup 6 0x29602380a4814f011c053423d809608f211fc04b047d08ee025823a820f00dc0834103806e040a1ebc04d07ad0f6602683d887ab01341ea46c58d2e1b123fac8350ff11d3e420874e8e13210438447c39082200a009c81900251e8640c87a08eaf20643ab471390321c4a38ec8190e391e9e40c87c28f3f20643d346f190521bc23cdc8290f3d1d5641487548e6720a4399472790521c9a3bbc79b0eed1d863cd8760874f1fd41d347d38fea1f4a3e6c7f50f991ec63fa87b08fd7206c951477390561dca3e4c82b0f911e8e41587fa8f271e4c3d147dd8f261f723e2c7930f891ea63c987a88edb1fac3b647598fd61d623a9c7eb0ea51bbe41786ee8e7720bc39d46eb905a1baa322c8270c89204641286448f3b208c322474f903a19122e8c8170ba11d3640a85d08e1720442e843a78f3a0e9a103c74f040d1c263a6820680c31c2c03047038e120182380c70300c11bce380806080271bcc00946f58dea004a378c6f100251bbe3778012a5271a5c949433f8d360cfa1a3c69b068d0d0634d8340868b1a6c1a246ad8d2a1ab2364c6970d9113b634c84ec89e31a6427844e98d3213a2275c69909d513be34c84ee8b57166c2d545ad8b3616b21d7c055075d4c86028932092c31a7c4b042478d3a091a950c69f2541489e01f9226a49f182c92752518d42494290cc6a12431485e35192168487014c12143dd80aa0f721edc05507b50f8602a83e08da71a7c36946d18d3e1b42367c69f0d9d1b5634f86d4844f010411345058d421412281c6a10a050d7e351835e8a131a8428445018d421402283c6a10a0d1ae634e86b8842b169410a43b58b460ed2055c04f015502be02780ae824f0144093412980a204a2095c051025502b602780ac8153013c054409f807a027a086c03f021904960288124845b0104116422b808208aa1e4c04307910f1e02183c68797010c1e543578d460d5a1acc6a306b10d76351835ca3831a548e046bd8d3a1af235dc69d0d751ade34e86b68d6b1a7435a52b18d2a4ac2114c04104514ab635092aca4cf014c93351a180864682375c6eb00254d2e04585eca6930bec81143df87be168c1d8865aa68f196c07c933ea68b179c13282630cb64d0e23b847900614d06840912f0abe44d299fc5e7267d3de609c803b1ef14cfe2f2809124a54cde18b81d906354cce840932da20a0e64870532587661024980c02508fd465e0d981ad0102027a2dac6050b69113e34b860b089e1b243ddd1970f750ebe1d783dca5fb17d41108274a5070aec1c09282a5df2b0c2938abaa5631a6434b8e0e9f6b3ed494dc055098549ae2cd859d1c3948b61f88455089d47ce88d8399213547ae33886731bed4436199806ea18b4314296852b1b2d43166d485351bd9245608d89149e873d6c7a1500d8c961a42805c11909be3ed626184bf07620f727adc52d0a4e36827a1cda90a6638024a5c3af080a252c2aa49cba61e165a4ddc147028a1a424a5c4df0981245626f84c28453008411448e9a01a3ed4220900a91a70144029831e907f0ccc08b83188f231e443cd8f4290671a5486248098b3a182433c88088ffb0df43fe480da56220ca404c2390b691ff630687878d2a48b237fc6ff0f0d1dfe32584af0d211dd62cd87f70b551d7e32f85f10d531a5435445798eea0e8640d875e84830dd49994063a14e400c165910480370e8412382410af2006c031477b93b220da031c77b00c6258498091ed1e81018e031926706d60e2c1c492a112aa14842a3877f11b224944f582391ddd1dfe03192670d2a197c777877f117a230446e88cf267e234a3bfc695101a08e44a589cb25de26ea3bdc9e124d64bf200dc5790742091c3bd933700364c023bdc3a10cc615e4123877b11b223742f891f311ca25841c3885c8ef709042bc82c706d201a401f80431e4a39643bd829d1dea1a3c14a8f2b09062272357c3f9234915e612083a1048e15e4357877f267a22ea3bfc06324ce23a43bf8eef04720d84480477f9dba4d0411c89008d5f278497a88fd1176240448485998be2197c992457984820e841238579221a4cb403582c7066e1dfc4b0838500c6499c2cc86af124a3d6c4f546af8be2198c34a86af1072206c3fe85ab0442215a3bdc03f00821b0e72c8ec905963c322bcc3a10cc609042f38657048e4bd42bc86c306d60ddc1af88d911ba17c48f546c38cc63d041c0887b0ef621fa2bcc9f511ca01a4020829d116a088414a8ec484830e841238579122a202435f8063003247b493589e104820e2c86193430c1a1a547a7867504721b0c4f5883f0be24a6a935d1ed0d2a23f445d88ed0be2197c306926aa67b0d849a04809922a4cf4404837506ee22f2404c06300320904404934391b24cec46e48098d2a00fc02088091202249c33682b50cea0bc4190919f11594d0601f8041102719b48e74809a4f6211c40d88090ce218347a78239102642fc1b088fc9e9f249432f8f4ea67b2784480891513c222ec1bb88fd2677197c3bd4915a67a4cec98092a10c2225841c4854103a6071c48a533f855219e423891f0a5df0aa4238891f8cf647c248ac069007e00f400a801903560a74133862f25de17b2406c695124a249c48f8915121a17c432f860907f209744065301925e23944fa89fd12a2166c30486790472097495b93010b694cf699f8961007e) (ReplayFast.packedGroup 6 0x1d2c22d54bf8582098c1ae54ad87c60e9408194ad078552f63978110a977187c30a85eca9730b9408654b789060e941e1476d809a012481a47038e060a6e3b6829aa96b0ddc1b78373192152ce2af918a8f270f0c3c98714a9630444007823aa95f059c28154ad8f261cb2a3dc0e128f552ae87e94a9833e4382a53c6630d5152961598316a94719bc35e442d884210b42f654a184a200e40248131254d527e25884e2a93b109c234549ba5861e72a31c0c728c5526607a865aa92f0334055549581be040aa49c57b09c55246184865aa91f082c113548d884e0f22a45c0e10205522604480aaa90f12ec1ed54858e62520e39281028ea7037c08187230e5e208a395c7530e5551f6039947ca9034b6c38c543b820250ec089547d814a51f438c547f81c6057c08987330e7951f696d8098a8f701d404b815f28f31ce4386547780fe031c05452bba336478495d54758f2e1e548dd919b257551ce32b831aa8e31a6ca3787eb0f1a211c95d546f8c721904a36d24528d746f419f546985420c8c1675467825e515407194658e361ccc089546380fe027a894c47108da372283dd1332252157483d54618b724912a2fce41104951763ec85a8a8b718f419f54599e661564794545781c60442a2ac079014943a61f683e921d13fe601b803b00723fe2a29c0d1053904ae186812aa0d741ac87b855f21e15146338927b24aa2072a27c25d051d51361e38432a897198c632544981960a72a23c043007a10daa22c6a3056a19b41ae85e70cb5508e3519422a8871dac356544188da122aa1fc143025502b606480aca87b0404a1dc7250e6150e630686c8a86f0a849f954358cc24df2a12c2bb07065094a1354078be6501aa19c665104110761fa841ca8634a9c3ed84d6a85f17dc356542d81de049aa15c63b0b8e13a2181c32305420c0aa0ec331283950a6424883b237d509e1c186d0a84b178c1af54238576196aa08c66d2821508611086670b55507e3069294a83b0acc906541b8fce506641d94178cc21aaa9f1c66f0d6d4f869f093e30d6d50563358690a8270af4121541186621a42a07c5c10d515036159833105d9502e11082cea81311bc2755407878216b2a02c39127e1500e1b09216a7e30d849f85401856a4d1490b445187f2183c22853ff8d521dac36253fda68a0d729fdc5cb09d14fe60a08124a7ef08e414653f5a4aa2022962d2c506014fce2ce867910414fc615a8358a3bf183c8ef53ef8cc61aaa9f6c5bb0d514fae3a78830a7d308e4861528b88da4a2a9f3c2a906814f9606784368eef1ddc32253e38ba61b429f0c64d0da2178c1ab53df8b861b029eec29507354f6e15a82eea7b3050c09253d78cc24d7c91791b6a7ab16fc35453d382e24aa29e8c17127954f3e2368486a79b0d341c653cb8802144c28353c9856a196a9e3c66109921aac40685628e1f1c3c22e53c58fce212436253c38dee1aa29e0c65f0d514efe28e86bca77b11bc9d652d988024b629ddc3cd09794ece330867309924ecc2b153b9875a0f228d7d1af09d216fc2e393b78d521dac36053b58cd220829d6c6610d4e46bc274884327594ece3f787ed0dee466c9d8c6a90b721b029d7d19b09d24eb62e386c0a7571f9c27553a98ed61aa2106c20d04554e9e3e6883aa74b4d7c22a934fa69e20ea9d1c6a926df4ae41a047cb8be61324332846d0782121c20c87af0f95145e28b936ea74307f42cb539f8a361ad2846d091211a11047e0539d82960cda9cdd25f09d14e6628d858ca72f0f0c3c98060a72b207c42153938fce20429c8c3c127014e3e1b18388a71b03bc0a28124a71719ac9a6538986c20d72252c4a5259e1f8a9c3c2a306814e161108774a707021c05751f3a3e643fa8f8c5f323e14e0695591b6a6ff210c92f91b6a6fb17e4354537b8a32165a9bcc3c122c94dde28984328d4f497c37b86a6a6eb0f04264846d0cca121a9b9c1150e5e1bca9b8c51b0d714dbe30086b4a6db021c054536b8bb21ad29b4c3f5102945ae22a916aa3b7476c2b153678b524d9624393638f9a1ffa9b0c5150d694d7e2fb86a8a6bb180428886b4a6b748bc355482988aa20a297ac5f725ea4d6691786a8a6af033405653558f721f929a9c6010d6d4d4628e86010d754d3e37d8560a69b1804986c51d0d694bd623892eb87ea13a296cc50b0a014af641c86a8a56b0fe427452ab890e1f243f152a3805a0492946c5f724f949de26184bd08f2049293ac537241f11d428051f1878216a28f7c7b7259e12928f1c0cb0159477e12b87eaa38f0ea41ed51c38fce13a28dbc3f523491dd63338774a3631a5c9754e838d2a3a0a8cfc69524ed466634a91f0a32b1a548e1500b80ce402a3e8c59d0fa11a9e34a86a6a3231a848c8518f8082483a2dec5bd23dd3bc634a91b092ab1a5c8cf48418cee4aaa37cc60d0df120d602a91e2905f1a8c8ca482d8a66471a415c37b23bd20a6303918e8b6b16742da48278d3e4bd2412c69b236d208e024930c903b1674778481b8d3e255240cc6972579205e34d92d8902b1a6495a48038d2a466217ac14505e91fee34f92748ff31a5c94643438d360d0a2d4c59b0b51040601b81008b6716742d942238072088a112c03904490f0e01d83c2812f00d404b4099806a026208ac0490229044e0248112822301240884105806e0412051c0470145)))) (q (q (ReplayFast.packedGroup 6 0x494ab01c3f10831145e33585168eff130c3bf84bcac03168c32a83dd097957fe5598a990a5e2af2ae7d45501c6573aafed3150e5e02940048110abf70e049f855f9abf22a442a48d90abf3150429e8a8ca2fb212c94a517188ea150c280482b84ba20aa7f2cfe522fa11048b8520f8a8a483aafbc15f0e721c8aa42c0df290952560969494abeb12ec09355f3828a0c3409255f1a5b65712a5ec32d297a1e02af7c07301660262af6c3a52b8557ae01280aaabd3080411d55e780760fa4953546780f202d4097946728fe149498855ad80f256b2af2c68701d5578e20595c4a437486c04c55e183ae51daaefc1c528ed577695387db09b1576e95395d98e9207baaebc02d2ba1575606680a8aba71c4404c840b0791526607b9498aba312d41ed55cfa3960442a41c4d729061f5aa9ad53503dd5736342865aab970ea41e455c9885211a2ae3c0bf082a0262ae2c0750131570e1f283d4a62304bc9888112ab83054406481feaaeb13942a65485825a5214aba55bf861e0cdaadec1b5285956ee03980b3014956e6a61812691131b744b04305860a196a443c889110e01baadbc66d056a484a00bc017003e01baad9c015003a01ba0e6c1cd2b6556d640f88050b6d0b9e08682d905ce196a042c1352915020e04180850bd956ce25995a8ab63051c25984e2ab5f111405255ad88820292383c0370e0d56ae0e7936cab53051ca1655a786de2092ad2c37104b64aeaad1c67506ea0c8c9709244ab430734a16559f893a044a210c0d30842021404f559d81c20b2c080531383de4c4c26a559b825e038c9888110a64f040c99384d4ab3312dc0798126ab2f03bc9904225849208041124753825a1d4aacac5ff087548760f7921d0205564e01d83eb254d564603c80a28feb1fd4402558f9dea0e647864e359c6a157c71c558d816a519aac5ce970abe3a4aac4c3312a8d5616028805328e554262379508ab07560cac2558799b60db4699558594ee0db4531558386e20dd4528558186e20dd4644557f80a203bc9298163024955f605a8e4aaaf7466c36255799ca204e475a5577825a55d606f81109cc704f409a8e62aae71ca40815571817655be03a8096aadb3c9c2af8f2aaad7559c38055698176030c71a55678e4a041aab2c71b0149558e01b803b1cb9558617295469ee701fc0554ebb9ee63ad475d85591d613dce7b98f5d0ab63d927b9c55f0aba3dcaaafce630abe397aaaec7350225556e0708f78a657044c99584d4aab302ec03a80972437486c0f755579e263c4420a8e2caaab04bc0895553809a012473a55518caa553e2d183dd0981553675c954b9ec2157c7b7554987823d32aa3c5a504554d9e2f983c126cd55167a684831eed550e75684831d695506291953f88e213aaa9ec5a3078d54e68dd833e9e4319e41b9880904723c82a98cf771ed6157c75f52e39d723c641cc8f02a44b034c23441798a6a2a420bac17902ea494a7abc6bf260e4b8a73fcebf1e3e0e6478348f79eae3dcc24e8e7e8f131b6495043df82de05ac0184005809200147dd4313a44a135202cc147096a04a2002c3130cda0c4c00286831fcd00169138fb700963f1c002830f1f960f7c24180591fb50f7e0258fc711ee0b2c9108fc280b301348d08fde800b01347ef800523423f6a002d5311f6e01347ef83df096a3f9c25d831300963f1c241800511ee48847e182cb0d0a3f2a02bc1430f1100162418fed0922001c002805700b20b1c08287290e5a1e843ee83c309aa102c2ab855b0ab23f047f180d708d154c61898e4f8cda489a1efc04b1f8e01341228fde8627012c7e3804d1fbe393c7269531028e12d4a62805106260f7aa98c04d1fbe393c72695392a6254ee25c865aaa73012c7e383130423084490f55379f920e647e555358e8a54ce3928100aa63012c7e3804d1fbe09141878690a44f0504913552f8cc62e3e32f8b8eaa5b0b041318356aa57034406c84368d031a0432d53e581ae4f92954c1710a264aa2a94c0c926d9549e515852d1465079e028804f03cd54860bd925b2a415496a8f835caa4710042858504aa4305eca8f835ea4b7196492d551f8bd6098c13291908f871f0c354551d878253c29d6c46f0a664eb2a8dc4010a0154661ae81d30721545e0e98550aa2b1c7439f53e38bfa0d8c9f155138ce611c48d7477784421ddaa88c4712a1521062ce8840aa1f050c093550d8cb213cc27e919306bd542e354922f256954263ef92b48f871f0c418525b8a12101c92d550788ea12f28d1c6732345541627e92a8aa070fc42265285a50a05ec2f5835eaa030edc2d454ffa58e212c92254fd8a6e4862a7dc37524894b6629b92d8a9f349142e4833ea9ef1fac3ce4777a8d20a843bb54f5a7720f241d484bca9e726543f254f18b521064a77c7b10ffd53b629c86cea9d70dc412d946ca9d30f4c9278535108e1ee422654e7a56a1f9c41d86aca9cb0f4c3e848a5914a0e6aa71c69f29c30acc32d54df84b60cfaa6ec527255d536e0a894d981ae07faa6bd19b2489535615c810905dd534e1989214a9a3053427154cf82e2533623a93caa8031a8ca0054cb81e2051c0939321095e0c44a6354c9803601ba078c0f101e6531e341865aa98b04a4a61c0f301e2196aa60c3d5087b1ea439044358ba6178421b4431887a176421a4425886210942f6474b8186) (q (ReplayFast.packedGroup 6 0x5d26b0f963eae8f0d9494c57178d3646ecb8b57458a624ef240cc531278a2062ba1c60d24895d060b8962482f305e4555573b8c1a5ceab9fc60d29ae20c2a7cd1d925691916a37864510424b1c42294f8a8df1734a37572fae5e34cc1bb8bb2ae7b0ddc519408783ca078404380aaae77182c5e9562bac562092b9ccac5156a14cc5485737a26a44942419002ae6b17e49d455fb82ca57eab99d09922320e6487e57319ee6077ab97c37106de300ab96c59d07f25a9ab95c19f1e6d5ca60b893f0ae4f10042899170ae4b150c36957238a921b4ab90c36125515c7e0b89192ae3b150c367571b870e1b42b8cc38712c10d461a885ecae2f5b8440f52878a924a1ab8ac36f14655c4e2a3971182ce5892b87c3870da95c361e08d2cae1717dc6b850f7a2960e5c87b51db8a4a476cb8156bf81be04b4b5f570982a207fa197c2b302160cbc17751e7a3ce580ab83c4550a4a1f7c8db5705870a5bdab81c5250d5d4e462379390ae03019401856ff82960432b50c5f926fa0a5412b96a110715bf62ce860707f21faa23cc12108f203e29eec37327b95bee15d83812cb605dc469817324a55be614a8bfaadef05949f856f596720a545e5491f8d2a0db4154891eade74784b7056f1a4ba5bbe2f2865aad8f0aa433096c6acc30e04b30569d82f65a72b76c66d056a4d149c4525d856e4972b75c0fb03555ba6b07865aadcf19b4159833129a60bc40859654adcb198434a96e388da5a62b70c5cd0c820cfab63c46d2d8d5b7e1b78a388e1b1bac38656dd96d61abc5a356db89c2137409456d999420dcc5e556d783c2489c0f18f7303555b56669837317f54e2615a9388ada70f04b0156d182f6596aaeec3eb2bb95b3e0258047052110761e0841cad9b14bc35756cba5724df2b64c60f0fd55b1e33d9198ad8b0c8c168475784761d5c39a568f88de5a3a979d2f308b50826104831aad870d84b1e54fd8a1e05c4a7e56c1814a4c5e98b81eea43701d405d921aad7f50f408856bd81c20402a9ac0e1026a54d2b4cc59d2d311bd63ac86f4a6c74d8c2d6441d891a107407d80930351390634d82a9131219ec720540d8cda5032b5dc36f04ba0d0ab5ac5f5132a0e84b5a8279076e024c21856b98e1209e2b5bd2c310815ad62fa85a8a7cf0db49f356b3a9de1072408c4870f9a2042b58c1670a76140ab57c59d0c0e1faab56d2d506855aae23a865aad5314dca8356a78c0e49c2b52c2bf00615a8e27785cf0685528e30094a2ad430e8413c569f876e114c21955238a76059ca91569d8a765892b4dd46303555a6633b8820ad2f1e348f0922b0f2a0a341cd9695845e0c8418b470b8f461c2ab49c0e902195a4607f82d0ad1f0fe42775665acca05fab46c7970735443e53a836f146d3e6e88784151f35481e2ff9206ad1701b414e568981a2027ab43c5fb0fd55a1607795f2ad07547c92d835cad03140c28286590bd60d72b3fc59d0cf208e4b0e567d88de0fd4277567b8e9e1fdab3cc5d30bc210ca1d5c3ab079159de3f291b6aceb0e441ac567380c21f1422d47718ee21e5ab38c14d021959be0a38126acdb11bc277566b80a2013c0f25669876611fa94ed29d0bd61412b33ce0d1bf214bc6da5665805211fab31c1652cb559860bd853b2cbf547c92d835eacbb339c1b98c0cacb70aec1c0835ea737468c23885312736210ab2cc25d055208e43bec301051a48ac3be5657828a049aa92c17b2a4959560738126aca719d48cd91e1248a172495b56518be2197c2d5525d8cb20ae492e8508ac9f14ecb26c50f2c8e0f7cb25c5030a0a11f4b24c4070061591e23d84050a015916a5f8226ac870a5412b92fcac8309743af92b9256d58fe354883123c20dc433a92b70b924ea2b13c8310b92589ab1ec50f27a54b6623a92d8ac77059c2845639a5fa58de3b0883ca7534ea49225635a94e4ae441256338546537ab18c0130e7e057aadac59d2b694ff635193fc92970ecc4a551b18b3a46c2b17c6972c5d520e09c9482a97b04c4a5e42e782960b9a90ec1352439539e29294e6a68b1a8c9a252398cea48e29e7c661279d56de35195b6a8cf038ca33531181c64c42ad8c12f03dd53a630594e8aa0b13cca82546f8b8651ba9c0c46f27014e46332939080af014402b559d826e5672ad6c0b92b5956be05c95aeab3f04ccacf54b7825e5562a3ec13502051c26059947c8b430f9ca5b42078b42081a2cfc5a10e110e9e2cf83a6a9470d9ca5154ff8ae256c2a5cc14b2971529619894a49083181c420412b828a04aa2dac6710b69208e0968822903b19c440e47fb8c221fea28bc6e50a2d52260659488800b011c0024f73818e3dca123c5d7048d48e61bd94ff247158be2ce91a924f5583e15c960eac5b496496b816906b94c9e09c9326914b0dbc45295a6ac574b1c41e86aaac5307cc0f8806eac4f478419f56258802144c28256238a6613b2b10cb4d0bea3732b0fc5b90b8251b2b0ec81f0ef20c02b0dc1c926d9586602481330e094d2e06580ab29124d2ab0bc4dd0985585609f87048f3700ec3cd8705000e0f0a8d6c0b300e611142ae95af235a116a376c74300121bb2b09c023078d584602180d3085201bc01183c8811b023c04685ecac1f0adc018560d805e089ab05c0cd08d158262fb83f50831581e36e92a0a7931a8c9e454a38a3a528ab02c16d02d2) (ReplayFast.packedGroup 6 0x5ff43604b239a76581c98685f916454c361628d1d0a42151c6828d2708e26024a85520f870e1b4a5dbcbb71a7a32362a09606976f0b1468e86731a262edcba28d26976f344ca918cf524f220c48cd82c51a3a19ccc0542c5858a34d23ddc5fd0d690b163dd82c51a5e34ec2f8853d1a7a341493198068f7719ac3dd82c51a5e17f49cf47bb858a1b9469742c5858a34ec6829803300234f429687bb098e2edc693920f19ea0fc422a91b30fe21fb43dc919b089a1b041e68675246a32325dbc7bb098e344c68282c51a7619acb838cf50c021b8c98647bb9a2634141628d3b300234f429687bb08ea349cb8187e710924a4c1bb8bb68f770b1469d866b0f76349cc0e981a8f7734141628d3b300234f429698030a8a483cbb584bd19ea32341e683f108aa19d422687bb0d8160766898d05058a34ecc008d3d0a5a600c1fc97030fca1f9c3dc88490d8219d4646812309820f3422684550a3a33d2c0dc5fd30331b8c35a58018a921e22162cd05058a33d4bff8d3d300a20c494b919b105a349c9ddc4750a8a5dda162d8011a0a4994693854508ea14b422a83f10bee600c68986b10cc220e49d287b9098e4eec226421384260b12c0bc527277960561508669103d604e2939256b023149cc07d2950d4e210ac06c20f063553ee33a94fab0175d745db58098cc2344ac03d7b11a4d60164018b22b0072edc30698019a7a5ffe2a49606affb18345db54b18e661d54a5857fb80e6028aa61d4c302495fe633586b4afef43e47fd848321d95fd6845909509063fdabe9c2c306bd44261cb9108820b1ca408256b3905e0f04b59571f898e120cbe953938d324da423893928bb3176428a971eafe7004c39f815cafe311c429792b4afdf5cb441857edaca21f643af57eb8fe21582bf4c52f25e95f962ff97e4af77037c38356cbad962622bb9c3f50fd5247e238891ea81f46ec37b940f256d5cb634c972ca40f1a8490355138a4e544ab58c50f2d615bee33997baa80f1994a0354218ce25dca8f8c5e72df520be33291f08db717d4a1045018db614022ecc51506ca05c41ae864d0bb220ba4e7c5f5284208844e757e797e230241e98bd8810f021c06581e48a1b17ccbed430185520c0499445018a721434bf385010bc253b2bf3c5d329d94fee12e87692651140e28d81670a76140a2ddc46f27f61aa42dd85bf10421f8c8d2443188c60ffe21c843107fe0f1aa27c709289d5f96231862eafc7114c21c57e187121b4abefc3670a3619babeec46f08da37a28b8d71d0bc214548b857db87821af2becc8390f5e1af2b01c6ff067d479e1f891e68d7b1154b0145d98bb21af2bebd2b926515f5603c947e8a7b1b8429e57d38832114c2ca543b825a50eabe8c16703bd14f629e92a0a877037ca1d57cf84ba0cfa9b7d36f0d551aee28d86baaf9b1454bb456878c165a1a8eac52d23a9540e22a9502aa03540421957cb88a61582995c13326555f2634d860d04ba1faa337c66f0d714b4e154869b0a4e11bc96957c78a5a4a4abdfd7bf10915f160e981aca6ff4dfc36454f9a6d614cca7c57c3a48a49ec3058db2af83149c97557bf8df646ce29691b2af7b105490d536b8c1614cc36445038a061414325936aaf77182c29a86c8af731834bdc574985520decba457b98c162f62bdbc0e92ce15ed62ce949b10115ece28c84630b2520462cd83c110215ec628797689057183441557af879a1132bd6c14102515eae23a9776aecb5d94b8e57a9ac3e4ea2a30c46f28c15e9e12e8832af4b09742f888328a03140435a57a3803e5e8a419c833067d5186a3085bb0b864ea2bd1c06702194efe30093bea7d7166c9f5875eaf43014402781dc8a03192c280579f84b648e2180c2390f162764180579d88de11b46f053fb906e20c4410929727f55e6e9af876b249d5e668dd86f7281e0cfabcbc14502515e5612e9778a5a74b4cba588450b862082bc9c25b286a4ae419f435b86ca0d6a9f0c36527c15e4634d825b2d0d483e2008511241d5a1e1f89686acf759ec8f8528582f6151492d9284a8c31a5440f8821108620dca30578f84da09cc3f5578d8cde0d8ca00574b8d321b04422974b10855e2e8c7831aaf13201c97e42d5844250844d282d4af0f14840f157858db2209aa36c37d0c1a0974a36578390425e063f184e8aeff1a5c2ce860529ed5df68f087f6aef719bc1b386b6aef3183c1f89270ad930fe4b6457778a26546abbac6592d4a10142845461a8c21aa2b24d6472c9214020b7c16f080e1422b53c59d2d4d5dce30285b68ffb096c2fc87fcaee314c455553d5a4be1bdc9ea966caedf06b40d9808102fd5db606480a8aed711d40918545097d5a9615e96a4aed3059c90c43ab87564ee42845767816a07ba8dcc37123715d962f09762aec317f436c86b4a433151490c54718bf651c216dc2db0cb55a0628081930a114fde12b829527ed1b2e99c927a86b705c428a835b2d021b2c35c864b0c9a5d82bb1c4750a861422bb0c1710a2a0d742f5850685e7010401f82f2a8e3182c1f89470a7bb4a3c9ee575fa3c258cab2ac1412ca95d761bb9742aeb71814b175759a6fe1b12936c59d0c1208e49365257a4ae46dababc7890a4246dc3f2899523e15d563c797538fce46daba8d0152312120c8b2574f86ea0ddc5d0574d8a661ababa5c82124be4fea322c6970c89))) (q (ReplayFast.packedGroup 6 0x250cbe88868929308e44614511abae1444b0389528a23155c03384e31292253caeb98ab222e250c288951aa22f575c4a4894f3156149cc5086590a3a575c0298051231a433c81f868d222e0c6c17d890eaa3711d4a8d58ab9272575c26398af1286149cc5898ab127562c68d9893ab15f575cc564949abae01540288949128662bc23a84c4b15f155cc5358ad88ea62824a4c93b2bae581c4a992630be22522c55c3f900aa01443f7925f256a205423584c5128162a695782c4b14f019c27155d7abae24eab25c3f129d1575e4a495d7129e0b14b25865f0a42591c40288411282150c4a19857127d592e2f8852112a64abc42186f70d6224fab23c6f70ebd575e3718869129219acaeb852100ce131c271893f0a8a250c9c8934d1271575e49d88690a8214fc29d89531282344c4a151e5ac8e4794b2551a78bf2469a02cd5d700b1629612b85f906ee183434b83f5100620e441887eb233618e4ba152c184ae4b02c51c67506ea25bac50c05100aa1312c4fc16724a1627633194d6a087125424e9042ad8301ccb60589b872e447a9fcc0e727f1626611c923d100a46ec994589784b66002408c66510214bee1fc881525f648f2c4ac1452b413ffe8908fff090644c2c49c843237662461b896328dff569c37f964285231a64a73863f2d910a2e14885c90515623e150866906465872c36c60930d9623612d837d311718343c3562f8c0a096c2fd962eb1134a5c31f92b4b10f0c5c0e5831a8b6f1d9c92085b6add7024cb7557cbaf96211ac42c2a30cc620cabb1c6370d5148f633b923cadd319b435085e5080e5ba2b77c6a12dde1422b78c66d0d4211d42a196f12ec5191623686730c89620e33886c88cdf0d9c33743018cf20c02c40d63330ff46f4b7d53b588de4ed2c3ec36f21cd61ee04d843a867b11c434d9699067a5cb2b79c69b0d5220e441896f3303546662cd85f124d21d7a320c63f0c6618e43209198b08b61144185879a4f21f64a035877907261d64ca86daac7f197cb1f587384b60dc43c3c78730e618dca355873a48a18c43c353c18be64f023a6c59b0be60fc43a658718bfa5deac37c7e710921fa4963982ab0db0de499482390b4e0a32160c2c104c60d7aa6bc32327b91e563069273251e1e5431894d6a4db095c14a926cb0d709bc713523d8c0e48f2134c2690fd546be23885310ce646bab11c3f92c454f16040803089db4f1427658698c1a0ddc36456ab8d425aaabd4c6430c7618d4b13c3712c3e5ea4b1386a8b0cf19b4020803f05e161960b29388a39f19b40848227239d1f3e98387ceb0c729b42918a6ab0c317ec13a585f8dc24a82c00c59b300161763708960964717c422a8b22a54b043c952528fa6fa4a3c93958398b3660e2c11c5f3304620babcac69b2f29616e1058266b0b30edcc29545d8be251743af5853b0a610cac2bc5f12ed561562ff84630a1710042858432b0a7069c21b5847b08e20bac28c5eb086549d62879274b09f06dca945235906a48d2c26c52d0a5633f29e7c377146d4e9e1e09279274e4f3ac25c52d19fd61265f4853517a1611e3ec9278b08b466c93f5843953a14c454d584182f64722c1fc27b017a09d2c1ec2512ca10a6614c92a6a75f4a5c9d7583bae0634768ec8d1cb07317d48ef583786ee28c2c1ac60b0c1a2eaac19c3750ff160c6418982fa3c2466cc15582d86ee4a4ac15c37128b560a630683772529609e3b59294b04b17c43585823a9de5f6aa20c4c92881469e12b91a6b0430dd493d82c4b03f46943f39428b03b19ccbae545ba52a1b142e4945aa3cf0f048f3581b84ba5b22c05c75f106e1f2441c87af08de0f049eb96090ab2121a69ac6e11a6960061e085f330014dee231937ab00711b4c01580982ce4f2ac03c46f07821232a1ec0df025a50f2c02c5332525600e2648486b00311548f357fda36e1f94be5c995105d4b4e33a92d2ae3f5c7c24357458ce65d12bb5c46f2a1513c60ab84f0aec320bc3ec86a8ae3f07d4b8f574988de1494a85441d88de1072a79c6752e914f769ee937ca9db59f49179278a84318842f6520f809a012ca104d3da6361c8a69ac61129d934be1b88d27a48a1daca0b4d1d8c1614cc3604d1387f25d82682c541241d1f2e22a83f10f9533d6335939e94e746dca799406858b0b145394bb7a48e50a436287e70c765f02591c65f0d5220342b24503888240ea162cd1316462edc69782c50a2e33d2162cbb71a5e2c8c20586e50a06349c1fa8d3d1a6a0f045918bb71a5e1b941628d1d0796341429791669a7b2edc69782c51a3a150469e8d052ec3182c9cd4503976e34bc2818b22a6c3151cb034bb7976e3412986c5fd0dc619ac9b04bb7976e0b1468e930d1a4e4da494b87ed2ec14c365db82c51a3a4c342a38d3d249e212437d97619a264d7622a852923994c365db8455058a34742948d13099215843f6919b249e581c69e4d3ba3d211a25dbcbb7252e2c8c67a82c51a3a344c33586e326ba349cb668d04976f2edc67a4c2587f60ff4bf94bb7858a347468984c908da1fb43e38b230c022edc24383b70a3a309469385230ac2114c21983ef102a34143f38849249e34f43359760984b2c8c28e8601058a3474b8984011a7a10cc29597ca976f2c8c33494a318492c8e69d8b2310626012591cd3b176e34bc5918d3d058a3474339852b2336) (q (ReplayFast.packedGroup 6 0x120c5f384db052e0a643ed51178242014449889ff11ce554411c89c31dd239b424e8ee49bf3070c8fc49758242179c32b85a50b4623945d388e706da2eec925835e866737e41998be7180625d4345868f02420e4488b94c917e537e64ba868b0d1e048466d8cbd0722445ca648cc8866725d4345868f0242169490f838b07220ccc77782391bba445c6fc94c989923dda88bc68f2aa20764b0043338242179cc32833292eb25d488b868b0242179ca019447a96a3d0288bc9750d1604842f38ba728062eec1b68f409c671a2c324932f299125d62d183c70d161a3c09085a5243e192419b89bb02960cccaa88eef1c6625d4762cea117cd38ce347868b0b460f1c0908e299d4232f24bac2391bba37e41b984c91e750cce6398e1918063c8466d41698db65df4b1941218b4a048432486e3044e175435b85e50666445cac294730d22051ca9e862b12ea01bca9580d106ce0484371953d0c921a44ae885a5044e05a470f8db11af638cc1e98df502462b2a0b4c6490d2238a40b48c7d1876312471983d318c2137462b98231d8938a6324869116722d1c71484dd16aa608c5b9416992d608840b48bca92eb179432b85d5007a619c4fa88b51212511c110816912e9445e199911706620c8414986490242175437186b70d6a18ac347939f033e0d94a988d331c2a630463951178c92048437188b5117218ac347932f2a624e7c5b943338b4a048432486e3044e175435a86b72a7a0ccc0d2819f1cfe1a3cc698ea116a93b165b98e1518e625ac6014e2996fa2ce45b08b4707a638ca199c5d50c921adc0d386b482d33b3c71484151d990486090816906661a2c198814b021a068400b80d11d890cce88b816902420cccb089453299317742ea868b0c5d445e0b4803d024217742ea911723e21a3c3459545299218baaa2c33301a2221aa64c12102d200f4069910d1d4226b288bd11702420cc41b45117824205a43458ec501a2445a762c12102d200f42ee85d50c5e034c77a910d1d8a0a5447351ff9c5e3c9420a8f269d4355147334169824205a41988ea0a22f048419886550baa1a3c0c2805100aa242c4ff88e712a61304ad3898f13865adc3c64ec58242175445c81849d430da43458f3482d304842f3865702d23a84034806523e25624c35960506ba0d7c1868ec531a61a2c0904ec580ca01a42f286550cae193c2ea8649019603649a381a508721a2c0f4868f0b2e552c5658e1b1aee374c2fa91169d4361ac09083331d422394473806e9d43048419992e902420cc42ea896b12160616199868b299105a6c3585e70cae06141ae8ea902d205b474581210cae1924762958923fd3a2e2d285a300d25c020c2d86b0242179c32b83611d4206141af965b061a3b1403480651d153b160a785d50d165324974890b12d6239a750c1210d163afa745c6550cae193c3248197015a4d1a716ce891d160e647424121b18a0484ac78e2d034e4b8a716d8c30cae1924c62812131ba0bc4ac7836930d638b47508ea51d8a39541ca82cb1d560e04527586b916a47c45114ea1873261ac7504121b1a2630cac286570c9204841b4986705e2062c08481a128924cfa090c6c72d1651ccc6295850bce1924c75965b053a5124068933f01ce04840d586290d22138c2878569319d63aeac286c72c0963463148f34b18b62f4ac298eb318a169437482432b0a179c32b83170636050c0df98d100d263841c758c5a4ce63b4ac28657062e0c6c0a181bf0dd207fc03480c9019e06140cf83df267e04842a798c4b1db5614c75c64931d6054434858eb8bba175431780d7299138b67798ec704de38b2c74c25104a63b12c73c6490c4e1a42c6ed8dd2b1d57462d195d0b1cb42e43af58e3a6fa58dcb2158e1ac0a0d72c6fc19731bb069497154738b4a090ca39556daada3aa2c3dc67727253d462f285d530f50f7e2d285a307bd38ce7a88f45082a38ca9cfc5d50c924e7ac6dc2a3059d6366151874eb1af39542418efab1ab067421958d39daa3c1c1378e3eb1a306fc0ff58cfabfe3e0ac66c6550cae193c32481bf03724d1ac65c5a307b90f7e1ef92acb1930d9416258c79b8236342978dcab18b57fc7bd558fab1e3aa2b01c25b05460e641ca960325f9630e2d28226b1830a8c333825b04424bf42bc82cea8fb0024a3e4eab9e1e3be41cc8eaa85e719b41799400b17f09940bb965ab17b035414e58bb8ce253e2c59d099230615748c6528387024a0c0b298b2b17342648c4855f23055a96b5290fcb16f43d4858826f1f555a96b529150b1670b0412158b1805e0f72b52c3972131575e00c82432505445e33097608f770b8c19b4511ad4a196a280d1170a222514aeb8055009e137433586e5128224ec3dd951b0a6a14bc4a9850112851eee2bd87baa22f14444a284dd3162013c02a95d71276253c4a09117128614bcc59951aa2eb46047f4844122e962ce28889450dbe24fcba28952a22f445c28889452a4621a2c58c511128a445c49d98b110d262cc4a0852f2a46250ac5ac3d322ed62ce28884dd128962c628889450af61614aeb918ca22f445c4a758af9fc6112c8b658ab8af6463288bc511128a575c88b985f12a5445e49c91172bae14444a2893b315614d426e8940b157013c02a893b0dd2546e8c2917908823fb288bc04f2bae14444a2893b00a2161cc2f895324ca) (ReplayFast.packedGroup 6 0x2cc0588e930c563914c6581510caa07fc0e284c509c53a4e0b980bd00fe3b8a2c4c17300fe3a4c2c485870af63ae22c4c0bf00fe3ac42c48f6a9d271954aa781731d2602f403f8edb1dc718ac7524edb8b1616047bf4e938aae05cc05980bf00fe0bbc1db85e50baa10dc7588e771c963d740fa8f610ade3d9402e80b11db64db47494edb89320bbc071932b155a0f0453e41739c7601fc713819f1c5d01fe0b9807f0c5655a203fc07f01863b8c17783b71db63c9a03fc0b500fe05cc3168e4c80ff01fc05880aa9c570e941ea47578eae04420b9c0c1018605cc7158eff1e0610aca314f49a5b61c94a3e80989e8f038490e4f4587ca4a9a792c0cb2b551c5638a87c508c13c8eaf887009e233b9474495529e1f038438342d58cce0b52177d53d05dd3bee1cc8f169c57030405d8e2a9cf704f40978e7a9dcb01340258ee48153009408e80a89d9b3b347aa4eed82763c5a774d3172b213b8e061957c82c714b4b9c416182c2058a3acc12d2f751c7e3ac871e9dbf0f9cb0a4e89861e3a22766cf6f093a39f2756c46d09193a460ce819b1e5d39d67bd8f55094239f21e2c3c51ead39ce32f945c91ef23dc7398495093239d2739cf53094239ea72ec1432b79394ea4080969c93044c39b87dd09b1391e05d93109c6319545cbc05100aa13024fec0e302250bbe1778f4a9357168c1ed42ef85de39740d28f2485df0bbc7238f1104a2394a177c9fd1c8e3c4409b82ef1ce6037c718810113562e5a718ce471e2216941638f0e972f037c0248f471c8e3c4409b80370b461c8c394872f254e0f947a283db0922045417b82fb1dc50bbe7238f11172e1ca41778ecd2b3a3bb47484e258b4a168c01e93c485df391c7888137172e1ca407d86570c92551c16382ef020203847248e90972f27f44d5803713fa3d1c5cb8e471e2204dc953804d31963d125cbc3ed07ca2e5c7a449fd9c8e03ec32b864913fa630c17849fd9c8e3c444fe8ee91d5927f671295471d9a3b7c74880e11c8e3c4409b8f2302021ca43898efb13fa38c41378f4d80ea02f404b4f239c8e3c442d28f0f859608ac7664edf9e1e3b7c7564f0f9c8e3c44774c3991dd13bb67248f249dd318ac77d4ee39d123b8a76fc1871e9525d607089749db717942ea81a70866518a724c1931e9526ae7a380b9017e030c7248e3113563ab276cc2f72aed3aae2b884e29d4712444114e8781665fea729d8c31d99391e3458f4c9c8701fc05880a89c4b18a47a64b97aba23d124fec19b1e4926ae2f285d531aa518a4bac1350201058e0b19252852f0dd45cb427d8cce198c5bb4173816a03047224121824209f41b9827d06d625d451c412182422e9c090892f126209f41b585e70cae52d41af817314c509f614b8f35052e048413e8ce131863d0476a89fd07150a5e090827d19c21b8c67389ab0ebe20e44ca9651042e0a5c32b8649162618a436d8c1b31be0bc24d5c12104fa338414b86570b4a1924589822705da26ac60d49fd86c22c4c1108c1a9067619c4844333b0ee1d7a141c25b106509f613e828306660d845748c07052e169411589fd17290cce13e8333181a301c32f8bbb2d962ba2199c28306ce0ccc14b86e31e3d0cce19985d50c926062199c2830d660c8c63c851d2a7a30ecaa48c5685073c8c141812107150a0e14b8f0d1c4a0484141832312120cca141c6570bce0d747868e250c92619c17682ef02e647dc1414e2580a2014c88b4283a7f2445a13ec12104fa0e2c79185a50242487c13e838b1dbe08e414b8f0f064631f414183671c450a0e09085a5243e09f41c58edf0472387cb208ee884fb0a0cc61827d0472387c32b85e706ba0a5c1b08c7d16fa27f619182211d8d09f632b85e705060d7413e82930b4a048490f82971db60c8c1b2836115fe31f463c8c7f04ae182414696470ec90a0e2d28121243e0a0c76f834d1db90a0e0908e53047227f4b02427d852e048413e8e53047227f4141817307223aac77c952904fe391a141c23902420a5c2f3865706be0e441418ef30646619463e428384720a545be427d8b4a048490f8edf1db20e4476e834d0b4a048490f8e871c4a0a5c76d86550cae19241cc82951dde3a8c0e181c71c863bb4b77827d05062de45b586e309ce46645bf51179ce20bec76e4ee9858a08e45dd4ec58cf218241bc96589d4314fc9fc47bb82961eea744c5a5243d394e49889ff0472239a0bbd5431ca105ce0b9817724a538a6c6b8f0086af556c74443338bce195cc7042978d161a3c14b865500a201544ff84c1131e4acc4e142978d1604842d2921f1dde38a414b868b0d1e168c1e38ec4852f0a5c31583330d161a3c09085e70cae192401f814b265e1eec2ca8ea1174e0d5c5dd836d1e4538a614b862b06661a2c34781210bce195c714806d01aa165472987bb1d420d5ca234ea18bce195ca8c838a9ca71a3c34581210b460f1c7508e529c5304849088e291ca7377411c8cbc9c531a2c34782998b460f1c75042978666155c345868f0242169490f85dd0baa168c31797e508ce0f24c65911724220a5c14c8e53047238a2729c5a30d160ccc2ee97e50792175431784670242169490f868f3196445c9088ea11bb90a662d1868b06661774bf283c90baa18bc23381210b4a487c34798cb222e48447624297aac63ba476c8ee31dca394c1f5804d0272))))) (q (q (q (ReplayFast.packedGroup 6 0x1be00c806e80d7006496440698032014499a404185f255da01fc66126b259b2019c02908060f1c21d401b807610541f493968033006446c8041003223043ae88bd007e197cb65888a803301a400c80330082006c4f088892c0e223c1c48549115a2284c4c889880d3006402088908033010400d801906de0dcc45440198d8e0a5401f8041003601a44a398e50642619c159890d0032006c19098670566487c019804111121b74b03838903b24d2485b406984ae0a5401f801b00d21d7c4f0892510ba27aa034c01b106220f48f08799067e0e6c14f832130cd00ce01988e500d601a49748833052a22d2419c03311ca01044a8836f007e006c1638857203620ca42bc03f008200cc4a888e52c8224ba020d33d003500fe00d866d007e010476b886110ae25343ae892b11c221744fc486190ae220c470475d93c2006a021c19321f9006e42b875d120a1a5445d80331212010c36e88fd0036240432f85ff0c421824477888d04ae0a54b509199082243b23aec8570066218450188e113e2222433388b30dfe590c110894d0eba0e0c3b9946912552186019806b00d2219c47292e910c222d2433d6070a42219c44a899b27ae271c2a3887a912b219c44a88f91195225642b86dd003617bc4448663112a5d8444e48958cc61bfcb218221204224f43ae83830ee651a448c486790ae1b7400d85ff1112198c44a88c512ce1bfcb218221126a1d741c1877328d2215c019892f12221b7480f4775ac6608843ba48618cc6638a42bc95d06ce215a42ec25d30d9215e1b288f50dae249cb8c886110ce217442b86ff10f527d6333940a924f23d4493897d87122222493c8f50dae19ac03583370d221e1c40d84e291eb00cc4fa88b5124e23d4110897d1211249e01988b513ea23941b3836512121bfc4a848f58066239445a82950d8e010485048ed8a1a48c4b8147878dca17f467a4751847248f202dc05b1fae3f6421f8fd484e70fe491d9702844b19ac3729370820f4cc40f7403d854651b2019c78711da3d3c1bb88f504ae183414a89272eba211c915828d215a5b3c96086c7007e00f4019804100861b8c8518ffb21da3e64782895504a209cc0598073026e46ac20880990e221c9c3a88705020e0efc11250ad920a27844fc82391255249e33886751e9e24044f089269e9f23d447682950f0e3d3c33889f90d8e010437190a3044227aa7a7c8ed11ea0ddc3c3975d108e210c1d091bb2c8620944a389f1136f0d944ae48f591ea1e1c459895d8bfa19ac4ae48f58f0e23d4459499185963fea47ac367111a23b41bb88ad24f6210c8dd882506ca2242476c78711c223b447a897d8bfa19b44aec6e30d6d23d63c388e106ce23b63c388e111b2010c47688cb0dc644941e09351118923b63c388e106ca22ec46c888b044217d446098910eeb47843ba47fd86fa1ff2467c673119d22a64f0890c90ff19cc29593b68f0f1e1c454889c8ffb0974c45478791521e1c4cd865f11960a541bb87fd31ca24f419082b530cd1e1e2fc88a9119623d430682570cc60a541bb878726fa568c9d4893d10622464339919b10fe2642467c52b0d81231e33085332ed522a645488c7117a0ddc7a748c7918e2784a0b883910620e848f091ed119e230445d96331115233e8f6860d119e237612e92ba919f251c47696431121231ea0b88312336237446788c691f3408444548cfa49e2174aeb88ce91bb278446e975d10fe19cc47c48dd8c1a1afc43f83772eba4a54339897d136e257481088a090ff21fc338975c90ff575c43f48a99152198446e86050cea0dd4b9a888a915349fc42186f70cc222a4354502f8472628a44ac5ff112940961508ee2a0430f043ec501f8bfe006a80dc32131c93dee37198709ecb4b8494a49af8bfa26ba7abc52730de5f023ecd1c10fb246d23acc0490eb13d2e29098329e730b242464f13878208848564efd87ea4e6a773c04926e53b8e2cd931c9db711c4a73483392120acc4194e9387a645ca48fc661123d3a461e99236915317c42fc88a8850717e41414e7780e602cc72997fa938319949b349b383ea07824d7c6e32ff12636bc486da92fb2704021898d12fa26bc29698551365263673b85310a5e263273bc9c10a6625f2737c66d05665aaa72fc3c123691e463c896329c97014c0288659063d391643a853510e137e6438853310ed3216af7844125e51db6025901f23ea011c7dc876d0192406c06590210096407c642830b07324092642c0471f721db4064901b019640841cb902e8edb011c7dc876d0b1302ac01483dc82e74abc3b59824829319e4bda40958be6547202dc05b22ba11048ab405b889611148aa4015802a01fc02d8095034e3aa204ac07f1d71016e748801580fe016c17783b702e602f400a95511356052477e8ea51cde3c0424e8f030332395471480df295a02545a441b7890652120a4c62b002a16240b980b3017e01fc05882ef0cae19247588e771c963d749338ee71bf23c4ca3982fb036e052472f98c305e2120c76782cb181d06de7ae8e770bba19542f3865703fe07140e181b71eca12fc36a8c851e7137e69338ee71eba39dc2ee86550bce195c0a78df903fe3ce418f81c5036e0bfc7b284bf0daa32161af8499190a0dc409040159c8a05cc05f80b31c9601fc75880b1009e05440378015015539162c48173017a) (q (ReplayFast.packedGroup 6 0x203c9609295043a086c11f84490eaa5592a58c671277e19cc5578881057619ac1b292e8a77f19c460b817115722a8ca588acd06ca4efaa58c6711546055c3188ee910861aac4189297105a2a529dfc66b044a4efc5608a85285736d42939752982f19cc3388c1725060ddc5f74c178ce20ddc51a4757982e1d5c5254c5f8a4e36d436292950fce50aa3abd28318bd028e15982ec8017092ca58871b014600240058756a99302cc98b8e86a8730df4a1c45cb8cea36d43f385270d2e11bc27485c70b961b24c0a88429b6b36d4a64852710922b3c3c7945b319153264ae8db4a8fb190c1a04db58a4e212441d92930d8a4a5431885b90c1a1aa45ec4c7d821e4a2a605c3650a3d2b3e3029882936751f46da852109ca14ccb338e19159e26cc7119283058a302c37497df18fa2df437f8e1e93674a0c1628ddd0cc21ba44d9836b1816183c12e864103ea5ecc6bf85f728264af2a56d6ad2d1d26ce6ee81231366506cb47547da8fa52b24d9c157136551f6290947ca95b36d4290985f158152161b796f29b6b14846da8525152a51f6308970e9b6b149c2928db4a8e75aec96384ef107a18d43554e53ab7601cc729546182160bc28e5d1cb2b755176041809ea89b14942938bda8deb012c37a8ed6a88f199c11096033182636c1cb975f0edd1c7e23c871f04750a2e050839b05160c84117831b03aa0c5aa09c6992ee53e3e7c78faf093a3e9a9d0c4672741502e1b89245108650068dd91958dee1aac31b9194a7fb0dd4a7c47f58fea20729f5c37524f507de0fb81f900dd49564209255249d4f6e30283d30a6a1f429eac0eb2ce148c61bf923085ab0a8c16a4f4da9de46d24cfc0e302b90a061408478906705140df883282c302f4125899f1e99006600c8160a5cb006497253d3803258129e4c019319938ce00c8e3287bf00641ef53c580325bc29dac0192dd14ece00c96288a23006428853978032597a8f2c01923c94dce00c93d2a6e30064b6145d9803217629b3c0192a414d6600c9682a6ab0064b24528580324a129a8c0192ee94d2600c978ca68f0064b765345803259329a1c0192e414cfe00c9660a3e300648f8525d8032497299ec0192c9d4cd600c963ca6630064a92530580324c1202bc01900ad4cbe00c962ca6570064b0752dd80324b72954c01925514c7e00c951ea63b0064abf4175803205d2987c0192a19496e00c925aa5e70064a8252e980324ff2970c01926854b5e00c9344a32f00648cb52c980324d1a959c019267d272e00c89caa21b006488652a580324c3a74fc0191d3d496600c931ea4a7006496b51938032464a902c01924b1464600c9252a1e300648c850eb80324812018c01900613e5e7cb90f1082a43aa925cbc1052a2cb2924d41d072148de6e092358cbe4bd2918c239234d47ee7cf826f214d47b63088390811f023c20451cf8d3e196a8d3d23d24aa5bea8ccc4dd0dd216328aec36105d9456e2cd86670542207a8abc5c10b92609c35451558c1619cc29486c1238a4d7288bc5232a214426332980a8b771a542dd50ad8cca5d5a497c04d125d428634c93b49e9302ec7a44edf809a3b7a179c2b505e5422634a91a6a0731a548cc50358be65b4a3e7c5570f9d407e3329856a03700ac8e74bb78a4e2eda7ecc69930353f5e330976a9fab1984ba449cf8cbe273a16ac5f505a93d3e2f8963e82c71afc0b14f478a8a48d27a2c665300d3c8e2f996b286030de41804ee98cc24f52770c52b2765006e096801a9c570f8c7154ed7849257a223cc0b52b210afe15f8478865f19b41974e838cda4f6a501c66d279127e633694d493e319b4a7142ed8cda0bb23b6c0490ed927ae2a198ac8c8f191c324864b05cd27862ff9500886317fc21849cf8d2a4faa4e3c66128c1266e338977e931b19b474149678cda47ea4a8c6972d0d2536331962a928f1a64b64493d86ea594a3cdc0191dc10406ad7855d262d006e06f8100800710543cd87110132000c006801a926b0eb41e3492f81863d12495c4151115249e09680df09422274aae4925a1020e5488249198dee46ec15194a70b820cfa488d84526bd24363399626921300640b8950d2cbd049e00c866d06620d84b7b832f29aa534ca0081268b9b173c2e6869908de4ed4bc049058cd64922480c065003a027a465c879004621c443e88cb10de0f2422a88730782456a465c8cb11fb100401185ff289923e632584c091eb3e4c8478415211123be1bb885e91b3015402884750981232e2a888cb11b1239681a844120712386033806503fd232e6fc88cb10e123662a889e913ae263c29288cb80aa013c8ba48c5a6d24d5441443118622196a178c66d05e1230603c80b50e461c9498a87390e8a51540af852503dd22f60a295992922530a45dc4c7254922d60b197390a4a2af2459c4a1262122b601a8f22915302d47a348a1816a3ba244ec71d0f3e029400683d49133052c16c8336912b0fa401d80c302761c023f0c4bd0982048c2a845b38b661f842264891863a504c18c488fa2863f442209146911b14d4554488b81765712441cdd90dfe2f9a43dc66704b626344e7839302d1219e4309087072641d2430c399221121761f583c290af2b1452e837b14dd20ce18682f50cda530a3aec1cb2d09123e09981128913123c31a848889df1e3c96387e7107a13bc363c5bf0d59) (ReplayFast.packedGroup 6 0x10f4715564f817e1bcc38293150e2256ec22a8098ac9b489c336831085bf19b416f865aac9342f412590d8ac8f0c34bcb563f837e543ab1ec14721d558b615d92d6ac57294c1bf8a28ac5311bc10e400b84fe002a188c4af0621249e2258926ac2b00441918c428023369c6808bd3060232a2004cf7909060024008828aa71f0cc49c75611a3063ec420a9164ac1f1b3c0e386d0ac0b3f2422090eeac07546c222843f1fbd3e9e7c584411f4d57c612882532145000e1f48002abd3067c4ae51fba3f64382aebce7723ad542e224974a8c6b17e412b869507f2183ca8587eb0fca20e495a863526f9542e31f86332a15539630394e492a314b430585f704b6467c356863912a220e21dad205076a00c2252c471094a5fc2937c4dd24dd574612d85f92ec60cfaae4c46b301156f62c8858d2b5f053c06b806eab575024917943485b719b416d558984f20a3e384828eab0f0dbc96397ceab0317e4c4653f5a7ea49faabfc6732afb14ac36252e5809e4b92ab4c0e307da2abaab2c51f08fe59a40d183ad086d558e06995c8a62704f4989555d81de595aaa9c0df2aa9553e24e80df2905552e0a884e2921b0a8c331890c900f088497e8807280d0de629891b68437086c1bc5549948e29bc50d954582d22afa5bac6bf2a562dd2aa1c2a30552306a5bacb7516c554aea9585270a562d5aa95cb6b0a462d82a90c5fb0ee9331633a86710ce6331282cc55f20b10de61bc8b26aa0b34842918d2aaa03157c8074b4f819601ba554caa9169e2b1288ad075222a157c88954f1a01e3fdc2af9012a9670df451653b580a2014c18e53858fda158a969c67121414756029806ea2ff12bc18d4f4d85420522648c3cb2249316e36785212ff92de633292d28f9f155c3e74b778a1a0f047a64b758a622d625b6cb6d0a4e14ac62c4b6d98c614c462d4b6598e631ac2918c6096b719943348c78969f5dc455a4b43a96646124d2c9f5134a46d220cc2210831220e62b8b551106345a554caa9157a148c5594aa98a56149c5544b338aba156c8bf4b21839206a21bccad706fe2c0210dc21b06f12c3eac0958695f717d49c2417982f214b42958a8c95cb15ec23443c5a60e0f1250ec667054617cc41783c10fee53c48f085cf067d2376293853316811f3e0b18527151d0f161e287cf1c0522ae64882a118510de6589837915d1086e1be837b15a9049e10d8b6d11ba2c840938b77044b0d94112427d8b7e18d4274412796ea2de40938b6511ba2c845a786612a0a2c3c33a93ad1685049e46e8b21115609f45a78a1d0cc2086c5b688dd1642049c5ba8b7907025a74a958b0e920b212437d91d484372d3c5ba8b79024e0dac10d8b6528562ccc46e8b2108de149c6da87e709d2171cc088b770c03180428e8904843723745908b7516f2086c5998ae516ee533c5ad4ae591ba548210dc8dd164222ac10d827d8bb22dda10dc8dd16422dd45bc92790cc220c48cd9501161e2444572412784fa237459093b516ee086c4558663024e2bea13ed3b516ee22ac13e88dd1642086c15d954316ca54165ba950516f1550e287817123260d7a46ed3b516ee2d3c3308b7516f20dc4355883115ca183446e551f9ee60772a8ed4a52a1b463c852427da76a2ddc5b6827d2a3a2c8213ed3b516ee2dd45bc821b1156049c57d827d0d565434418551d96ea2de41b8951f16ea2de4a8e852d168554ae57289111665544615b82268e5742843f1421b961e544457d93b516ee09f45ba8b7929e62c84a888afb06ea22ac3958b6504361484a8f87f88e570a841918b7516f20dd433a89c72a5621143b989d905a251a4c51830304020924111c2230e565252a95cb7516f24dac5a153b5936e4ed45905511aa225bdc50e551196ea2de459093b516ee5444a795521964222ac2ec51cf88ea473a5bac6dd15ca581c50e85492a422dd2a94c46f311d457615a915caa4b02bc013921eaa4325841c38a1c868709741be8342aa3b4a4c5a14b5b96b65474a8fc8430dee505c5a7551d8a5619ccc348ae4aa330a8c19f53b5935e4ed428d8b6ca76b1b8c9868b65143a4ed45bc89af0a4e61bc28e8b4f236e2cca9dac61110365c6c5728b7596ea2c3a406c405276915962b2880d0d592dd65ad89612a322c845a1989916e954661c28a1caa2319845a7550da3365402a82d1af16b64a0c50e5501943a4a0c5ad924f16850e0e1c18888a6a719ac36b9352a9df00bc015847ea9c701b419b50a585660cc4178487b854621ea539c21706420bb23d8d0010596429220cc46f07ea0f04a038a7326ca1ffc2ac87b108314d961e09365280d53561ba8675055224f4b0f88310d5952c633482a30c89422e7ca908b082a42429dfc32105e14eae302940aa6730a8c771528f8a5614c47004e4986e249148de9386982f09bcab84b5d82660f9c24e84d8955f04cc7244793817e57123abc375267260ca224c5c70b865e0a145d5c7082a1e4a11fc0e302bd086e0b8939680ef19cc33880772506086cba38df6843b36d429393aa843719c4339807725060e0460b82bb0c622d749be8839106220f4915919b0f32086c5f7860d251e0a5494a81e905165e1a10dc16500ef19c4a588acd277e28d43068673155e220460b86750c7218c434b9347143e1d5c2fc937d04ae4a3c14a96a1107220c493880bb00ee0e84915919b04ea))) (q (ReplayFast.packedGroup 6 0x18bc21a83b72d9d5e0650389f713ae5dfe2f88fd4ad9f5dfc7108e090cc25b3abbfc665255639cc70752ab88de4aacb81577d9a5634fca0dd41b2e0520b693086ab10624a5c8cd882ca9a70dac985812329a55dd69d787ecaec3048cbb057738cc64e92bb8d1bd18bd5dae23a81670a8a4944c56880d06d1488e1ba85caa2af455c91157639086317abb0c33120d95d5e5348a4114f628b4ba9c5f72c695d2e6778b1d1a4a40846105749a7ae29e480f8a82ae572a1c4768ac8ae4318bcb87c46500dd5c069a79416adfb46f4a1c56f38be2049ab78d847024d4b4e5a38b393046049a6b9cc331ae2359c6b982a30b364b4ab76c60b30014936926850cac27584c03748c79a1e340458f85f9118d5ba6c498aceada75b3c6358b6b0fb23822b67c46f090e1f1c3e49297106e5c0c3af8db0ad9334cc6958d091a2e2c9c29296c38bf23f5ab60d68903555206af794811d0d5a0623a9680a3973fac8bb91830882472ab5bc10123195ace23a84012d0113162628659310e077ab56c4df00d5446e84d8395223559ce028811f03aa4acaa84d8530a3d41d68838bd28baf175c2f4843687b301e404d42db874a0f8c1ec420d8ca60b6c106506787d259ca831c55d03dd3fde7fb9075203a418c83382cb2d7d1bce29295088003001438280010de61c6c3d280a51c563f6ab54c42f2b954d46071955482df05bc9a8569d973e149c5d353c988ea472245ac0252ce1040645a97390f9e2a62001c0bf0005026e06181008067026c0194c8587ca32120e1c1c327915a1e09a9686aa871a64b7e48abaa8622aa446c53311191e561bb8794a0370d8480d4115825a0452b47c4dd2d514f164f593c4883b17cc20e45b38c0e16ca456c0bb1159321605f8c84ad0f02ecb60526d86e649b2997c5eb265d0e36293867127790c461c682bf25660c42a26c67124ad2646851944d13224362a6ed89329b95a161b489f107115a0e53f8a890a4e2a02b36c683298e0b749ea56678a921b3ab32c1dd0966078a8e5cfb1202a3fac82091cb104554ae22590ee9c7b219c71e544da04650ec7fd5107a89a14b42938bd0847f01e411f50d7a7160da25bacb752a562dca839c37706e22ea27c3cf8721ae441c1cb9072acc333c45988d771ae230ccb2fc37102d128ee1c5980d04cd28965278a0b149a28ecac08a24a6db03349b64fe19fc245a2b01c66b0d6d546eb0198af2a35247e48f897eacb302ec04c509f8732446216dc93505b539e6128824d213d2db65b68e78acaf1a3c999531b8e864c6c1b44fe188963f82af3c15309c5576605a80bb1f1513f627e9664a0cf41d480e82fb20cd0eb61d6847eab67220411c8864a6370ce498d556b86461c9c4ba45bb8cc216eaa88c6490cae19549644b6d81822db2a3cc36903591bd610086f4801702dc00548a586462292366c6cd0bd91ae633586b8a71f034403751918cd60d9c9ea508586c64e3c8424e379c6e43d27fecff707323ff2889c5a7247d3e260988f88a1cb020404f5085871241b685282b32f1541a605581dea03313dc28f4ff39ee606a27f8d51d06d1100e20180909fdf17542f284329f7f0e4c8344f918baa179421d42eba41a54441754f338cae19547994f8d81ce5eb27c4c2fb00153c3e15b82f09d373a6c7874f879f0e0e4c1cc90849f0f43941ca906c9efb166c2ce8e1e9eeb005cad9817e9e1f3c3c7f781311fe53db601b8039006a3e327b3c3530cb53d8e12787589ebf176cc284f3381f24642794c0c3009204bcaf395d89d3704d474d4f1da8f205725a1c20d0456169432d4b3396662d0a78ac0372ad53a060618e809e1f04dc09a812d20312d3e0278b4e9d8341247cc892b21d93af6ad9809e9d6f0bec1964e799cf23efc0598f909d6702d49884e9b827604bc7f84e95809e031c0374e81816a3f8a73cc0bb016a3e22730c1fb03fa01ba71ed0d920de0e5487348a99f9241bc7fd88a9209110e62eb85e9087138de88983992121363e0a2830f02512db605b80bd1f0d045606f8114912b03bc09443c38e4a2252003c135010a3c3c39480070f420f0a166c6a10d3a155c75e8b6d059a38f42ad855d1ec63d7c73081a3031a053428f84e31c6e3a542058491096a222c73c871101c61cccaaa42cd96da3db476082cd1b1e3d9c2af868d1ee9363e2ad855d0d1a3d7a166cb6d059a3c742ae8f14859b155c1668d8f1c7b2db47b68ec11ece157c3448f74859b2db475e84911d663d9c2af8f751efa12d47408f3301be04d40d381931c7a3a6c03a811328fe50ec39882cd25b61c9449587932702040a759c4910d421a742ab855b0aba3d8c7af84b51cf2554c39892db1e52069c0c98e371d2a147c05d95e296db3db47608eb30d123ada5b2cb6d16c9516625a93e5828e138a7b8c049006e1bcc751c72f1d46138a7b1c55d1ec53af675e8f6d0d123b0275ecf6d0ca2155c25e8d8f1d7a3d9c2af8f749edb3db4350869f0aae0f147b685572a963dd47be819f28b13db6b2c96570ca262847b685e90bae1a2425e806f23424f94350869d0aae147c7be85591ee15966b958f80acaf19440a18151097d594e69585251a115136a268bfa990f594c643837f1761594e1bd837d173d3e16695836d19a53db67b1819f1e513b067b68ec10aba3e12145c3e9074a0a2ab28c5d50bca10da75bcebd0ab23ada21ec4412b5a) (q (ReplayFast.packedGroup 6 0x5decb41837130de3d5c2748a3d14222a0c2df8774ad0729949c88a70a3a7219c55a91d3132320b4561486790ce2a3c3058163157626445364867af76219c293846f2d061b1c9eb8a64ad0729d47ab8a8690cf131c43351db841a2a9c106970723b6368c6d585fd0dc6131cb86977b083310645449391159510665ad9683149e288c20c8acaae1b14744d751dba3b634cc701970d1c31476e26391daae0f0834120ca99158a2af4b8187e71076505c568420d841a1a8c12084750a8a05ec7b1d8ad069f496ca634241841a0d3c12083651ec636149418d831946149cc1988430dee0dd46da87e71b165b3e356827d0d553d8e941860b1ec63744b108dc3196e14cc33a93b706c2198c6274f638c164a0c2968f631b9232d433a919f16953d8e94184c7105a32ec1b08d278a5a0dd46da86fb306621144ec87730cea182c9fe882d24c215843218c5508b2115c19195a328d20c0c7b182d0848308341b2834f041a0904693566d86ea49fc93d8bfea9cf17ec9364d27a5064fac6d38ca91b52181433883751a4d4faea7394171062466c65685271b3e4fac6534cadb0664abc65654e7995e36841ba85cb06c2311aa6ec5f727510906106834f25065374a738e0116c6332c6ff86610481539e416846f19b24ff633a93fca9bb182c941852d22124fcc6688b691c160dd4c19884724564fdc5fc53f3a82e20c48cd92af3066333a929ccd116d231a433a832312aa2fe2884c82d307619d43388ce2869f08341a78dd31b9644241b28ddea21344246c6524da4da2d521a7c20d06ca0d3c106928306c236dc6588b471892198419193dd17b50d3e1068365041a131c1b0834f249a1d9e70d8d7716e631cc8108e14869f08349589283069e386c7018e1919b62dcc1fc85f924da300a1a7c16506c24ac494186a3098e5b3c33f978116b65e1c1a792d706be196c1b5846b24a6181c3b393f3054231fc6358c790be2539a3b3c767106e505ca6e52539c4638345be85f929cd0d3e1a785ff06c21a8cbc08b5b24a617b430c9853076e5b4cbbe54dd96fe4fdc606420d841a5f34a6e53958d2e19c49ca92aea9bb0834b83972129ba343c6e18dcf06e259b4bdfc6712c424dac423954304b62d32a6ec4c7288e0d9c6c18d8919f630f4a6e8b3aa88f14b44d783670a3a602cbdf83711b6a1bec8d98563185a2caca238d52af7f14b416297bf19d55c86b83820d098e609c6b3966d935e0d9c28e8d471b4a34046218b410bf60dc43ba4d738dc617f4b904d67935e0d9c28e966d06e235cc6318dfd16c654846b34d738c1611bcba694f90fca1f8c31c86711ae65e445b7566d9a46308c678966d0a6661163349380b04f5c1c1069811135e0d9c28e981906e2606c6cf8b3f0f223102c0dc37108de3d5c62f8c2b31262ca2c0cccff058a33a4293944d8c0a5132c08c4c7301b5eecc05c52d135e0d9c28e980b06e24a4c42486fb2366158c6188b2f288e35a2c05c52d058a33bcbdfd7bf255d5c1e1069707300f0d9c4415707841a5c1cc00cd331c0638646d5970d87f21a6c4d783670a3a31cc5b98d7704b638542fd96a715f55c1e10684c723b626bc1b3851d1a962d6c6d88da318922d1c20cc5fb08315c0620f862ea3b726bc1b3851d2e025fecb86970723b62ce4a238d7aaff71a6c7068b6b1ade38243039896ae1b30ec4768c78ae0334ac67c88ed1a710836106976b2e025c34befcd0f1ba25f06b1097998ffa2f82b86d70d1b1633ec6c186c7af520dc42938c5f30de210c27486f70d8d5c36296860b2e1a20b4686837128164a4c318863d2f32210ab86c52d1a2a3724c3792b50c76190ca368be4ae03374c8abcdcb1b1a377c884cb550a4a18d45f3420daed64424106915723a559b6b868cf0a3a736a4680941706e220c48cd927b1b4d455e263915723a659b43309417106e1f2467f97a9090e35141e08d9cacdb36848e9c52723a61a9c9eb884320e6317a8e9c46f1a0e3d5c6a45157898e219c6d08cff282e0dc4418919b24f6367a433c5ff0a4e1fb468397b527791fb6293846f06e261bc6da8c5f09d21bec3e688430b9e0fbc2b091bb08a60cfcc29863723a50836884860b041a1fb47008d230cc20dc4a0586ab0c7a20c48f097cf17e90ffe2ff806f08ca02741ff47ed8a665d34416986f1a610836884860b098e14b410688670fda11546b68cef13231984a0b837122ad219e29697032e0e20b4c378cf6841b4424344820c8fdb14b4b8085611a521fb41b8919b2525083629697bb09be131cbe0868f0bfe091c26f84910c5e1784c2989352c2659b4a6381f3013a47cc06d84b303b6219c1068990af83114c232970113a201babddc52d2e0660ecc3797b58ce20b12926d24d28335c0cb8387e728323602926ce0f1c1235bc9269416a2131a2488457ada3c25e5e1b797ceaefb383c710866525554426bbe8dab2efa137c26397971b4636dc6a591091b615e5e6d18db7131e11bc3309417106e1f2424383b700de17fc232809d086b10d4317577daefa386c6998e032f1338642ce9788af1b1d7c2f88fd910715e2670a875f0be220e47ec8c02aefb5b3c28f96cf048e1a0cbc093b32efa137c1b492d304b65e0c95b978702460accbb092130316077c97298b2af0f339c669977f19c15e0e3c792c70fce20f4b8188031c1d5b3e26f84c72f0217fc0378465013a) (ReplayFast.packedGroup 6 0x1064349846f095a1e3c3f3970325d629e2256d7cf067e096c50442cdae56086e10d89af0a2a0b3220cca6514ce608c53842cd8832086c16686e306ce4e2c25684c506e22a7462f8a4131262852262c4ad06e21314349ca7f156e2864a908a44898b0dc4a158c5f1422624c51e44ad858a18143388a6914ca604c536441984360b3426386e306ce601c9c58a77083238245b58bfb0dfe31aa166c21b2f9a083410d82cd095a13144d7819f09be1b8c5a784c72716064cb32836b288e360c6c48b3b1a82194e1fa962e898b131ca238cfa895b083410d89af033e137c5a781932cca12b4091838a895b083410d89af033e137c3718b4f032659941b58367271612b416684c703be1484262980b1b3e2cfcb748c40898b5eecc0d44ad859a086c37184c727166034c0c42cd84365f3410d9807041a086c16689af033e137c33586e3169e1a741cf81232716064cb3281df0a42484c14f92d304b613141b5833f25aa12b2262d7fb1b4512b68db8489ae06352a1cfc20d135e067c26f8b4f0716064cb3242cd85262c9c5dd825706ce2c9c68b86e318524e2c67c88071a71086e10d82cd06d20d14737981104360b341b4866d068a5aac14f8e6f098e0e7ca0b88312b06466c244979329aa2832244c50114a23d2cb9e439faf0247121a2c8672d050b3610d82cd154e0da433696ab053e2b44a0b883123c229dcbcb8a38859b131c553836915a229dc1c78abd282e20c48f088370f921984237848b144603ec4c4951d14c5086e10682932ed60d1410d8369059a0e7c3638b4b087356045ef439f9a1a2c645d6880306ee1dac62f42cd9b922d4ca698d1517ca149c30692bf2f3e3d944238cbb064248ac159880f045e458a10dc369041a5dac1a282930872505c3ef8831107a1a34316861b0c4a466c8f0879909120dc4c15839f0a4207a4166821a8913505c418919b091233fc5d8852d305912264168c5f06ee2eaa21cc20d2ed60d1421c836929a6131c3ef868d0c4a3d0cbdc986f252a211c421922b237612245b48bf92f3e203cbe78cd1045e1a4a244c7ed28565d346a4443986d2534cbb58d291b6a1f9cba68d06868b455c10698bd041a472c312861b0c5a1a34263836905265b241a285e90ca60b3429084ad0cc2505c41c8837106220ec1d087c9252e1bec2b096dd0bf2096c13c82750126085c17880fb034a12242458439082a11bc6b744ad9c1e30345bf8db706de5e0ca0c97cf30a618dc1db92aa868b35cc10dd34b282e20c48f088370f92198433684c70436484c32d846b095e12b424581e501f60e2c178918f0989086e14f82b3071659940ab936f068a096c10d4d7396fe303412e836f1c1e19b49a58db71ae652b4909865b02ae12bc0ef56c9ad9234fa8e5c20d06d21f7e12398bd09be2d3c3ef91cb2d5b019414e51cb89be19b45a784912d5a4e3cc5984b30962484c16e91ca9ae734fc606836f04b60a7c19f97831b6d1f7e0d281932ec20e2cb32420d841a1a7c8b887df041a137c30886dd10365c74c1b8a9f156a184443c8abf1ae642b4540572b8dba206cc2847df8fbe083434f91718dba2584b0383491e2712aca6346359e262a945168a15153a18d45454f13a2e22adc50c8a451e2629fa8b8d7492e562a5a3efc20d09be60dc36b87df0c22258440d836b14d217f44398aa11ae629ecbbd85f314821dd450a47df841a60dc36b9171041a60dc36b84df098e184440d87df151e21dc55b8d73304629fa3efc6d70c2217f431784530f1214843ef846f2e064bac4388d7314f161562a19606b06f60dc1069851ac0e12acb42c6dd2d0a2582c1bd7ff04195cf623a8369101a5a028d9c6612d952646ad392d52e0508364c8930d2366264410684c72e7a2a7cc13c47514065dcea678aa7154a2a2c5208a7b0a5a5dcab9ed1b3041a5cf454f581194d22a94bf1ca571e9e2a82b9ec20d23662a9c5348aa515160dc42969293108646ec37b95d1142946ce4c8930d2365476e1b88377144d474e93c9435166146ce8e9820d2366476c56186612e7a083454085f724fa2b028edc991299e474c8d9820d14de2b0c560837126762afa8e9d1b3041a2b128d9c99123a6476c23a820d098e5e1c50187f10cc2505c418919b23664abc54a93a525260ddc51451b38a5a29e451f8a1320422a4a3f8ca87152e46cc3f887af0a1a2b22bc3d1c50cc2505c418919b23c25e1cc158a67274a2992bc3c52d14ce29e42fb87fd1455471653a8a87152e0dc429691b3238a4a4a8e9d1db1322083426385ff299e474cbc0ca75152e0dc42969293108646eca668157102e28828e9d41710761bec8e956b395a2505c41c87af299e5aca8edc20d15a2505c41c883b0f5e1bec8ed96b395122a642868acaa3b7264426385ff23a71004b598513299a14840c797e30ac1264610691d323b626441b29721953a2a944168a8a9323474c1b2820d23a6476c4c881639576505c418919b151e058cc1b9292932308348e991db279e264454853cfa79e149c54b86a71086317c1bb8a2aa79f5c0c41687e7279e36d28edcaa706ca09028e9c20d23b6474cb908a9f098e511c5455721953e5a0e54e8a690d8e2a928e9d1db041a131c8e996832e0f5c1c6b38d9aae0f11bc5378ac106e219c4a7c8a90ad0708348ed91d32d0660445475683a3b608348e9852708de1b8c2fe84c72e1a)))) (q (q (ReplayFast.packedGroup 6 0x14ca9e849115ca1a3c74d8000842b26644ed83c112c90006177803b1e3e3d647268f6b1cf20f8c2208000831f058c106818f0a2a0f7a0c7c163135e058c1b2820d0bba195432b864f0baa192426f81a5033e1acc0c981a7031e08541a2821b169e4acc96482bf09660c44b9c8b0f1e7d085626f9607096608549644345834a067c0b186b30326069c0c7820d0caa193c32483650cae137c090821b169e4b2425983110d1e0ed210dc68f1cfd063e0d3819302c61acc0cf81a5041a17742ea84df042a195432b864f0c925994b3992c882c7058c106953d05de179432a821b13ca2664c5089db0a4217c41e0896513063f5c4e2834f30aa144c0c7421b8d1208347bf820d0bba179432a86570c9e175432484df034a064c0d384192d02086c25992c92c161a245a7862e82c70834a9e85e509be131c0b1834f30aa5a04259818f034a144c0c981a7068a0d84bb986890bba195432b864f0baa192410a92c910e221f4c11886e868b54f40c786890689063e95683df031e01944658f9108d10d1609085dd0caa195c32785d50c92131c0d285130326069c10a92c92f0e21ca10acb4f25ca18ba0b1c403042a1b740b142158806083432a83450c9e19241b08b4305de137c2e1821500a2014c02a80652f460054b848ed31dd63ae473e8f551cca092409783e31ee108561a284030b86083432a864f0c920d845a1953d27a61a74b0385210966085431a469d8806058e10681212e424f3c0b145c386c20834a9e85e50baa137c0cf8c0b0326542434e8465284a0a7419b8e7e88071a243ba820d068a1774943812123e20d842638419080625ec4cb8d2712350d1610685c30ed61b741a281208ed71dac3bacf7f04191dae2e1841910ee21c4439876790fa5dfc442469d841a195420c85513141170ebff86890b851896957982b0589170e1068f7f041a067c0c984192f421a3cac2838a88330834a9e85e50baa137c28f970f2a110d3e2a296808437144c1ef42159f223d440d08f32841b0834986821504362a7c10a820d30aa11d420c8a030436533c312834f1586474c3b585c28c4b1d9c6e9434f841a62b41a745c38a424abc560434f841a615420c817108ea1a841a74419842a086c54f821506d219b41068e6f2d560a7c20c821b0c4a29bc2e1869c8c4b34cc5b985c390ae5e4a20cc2151586086e106976b02f61062106c21b06ca083410a821b0b86581c1c195b71436297455f8e69148d170e10a820d156a08541068ac50b86186e4168a908b870854561820d84360854106829325060b341b085c31ba658846e88c4f196e198c1ba832321721aa22e1c21b041a08541b09283052618942e18c631996568c3058d9a8b87189410d821506c24a0c2e18661282e20b441b87730c351a760938b0d16de0dd499d46938cea0dd415089c68c3732a45a08c430c3636922e1c46f041a189410d821506c20b34958928305263364638867506ea0c8cad1839b0b8660543cb462584360b3494182151c36336c5b98661286a20dc3b98e1506c231cc30dc22128d10e7ec0f86a70b8e210c94a421b873e12cc30d821b0aa21b8c4b0836b0d3a464410a90852a91086e30d839f09565a1430d821504362a7a30dc20d0c3626bc0cf84df169e0e7c2a48215032659941b586251b86374c6878dcf2f7e3612312c61b0dc60e7c3358549269a0d9c2908215098e6004b308d671b365ff46d2461b873e152410a861b073e152410dc215043512b6963917c873f0854b0384c7095a0d9c1cf8ac50c4a58846878b4d189e3734a5987748c4b5c1c562439f895a26bc0c9820d033e137c5a7960703be048c1cf44ad842a581c256861bafbe374a262d7991ba112b610a96070437086c2568371098a1984a7994171062466c8f0927b28b637fc6d389b319ad180e33893aa898b38042378e17317636a2256cd23118e34c210dcd331c06386c70c8dab16e6096c2fc97ef2869085610a836504350856263821b042a05c4a678419095a150cc13852108ea280cb5987f1282e20c48cd92af1496287c5638a9516ee2a12256c21b02e211d43518f62883311d435185451ec5085610d86a322e21a2410a4241956e29148108a18842b085420c821b1816102c0d38193034a083410a855123c60ce412087cf20c23fb47d9901700f257bc0708f1c848308541208aa688470e548a844198aa25ada1dac7cf2236454a10ac21b042a0b363089286842b0854c5e820c842b086c0b2820d0d46085433f861b0c4a0b349a59664859b059435183490cb6484c257934b03bd085610d83610d46085434193d4842b086c0b2820d09be08545a79664842b0b3410a820d04360594a2981aa842b086c1a5834906d60d840b2820d25061a8c2638c0b034e17fc11691f5042a100c1da85212426197420c86ab1062466c9498cac8833494c65d8d271b150ed614984df169e077c1da84b50846109c2f6951b0c06328cad18c3c88070d849f5852d22124fcc92942cd8436059416681ab28a60832166c21b06960d2494184df041a0d840b286a3098e302c0d3822d23ea08548ab8b5b059a0edc7898b4f076b100c0ef8051095e12d408f83b4859b5b4cbbe8db68437086c166869f2c0e19ac90986dd0c22599cb8e84b3053e1a7c8c886dd12c20dac842938b083229a450a8a4114f654845504419ac0e148436e896106d6) (q (ReplayFast.packedGroup 6 0x2fbe94a860d0d8a19cc9578bee9d4f04fc09e8ea69de763a4779553d9d6a04cc7354e6d809601247364ec3849e092c761552181724c5a044c08901b554562ee85d508d218baa85c1d92ca953861b898a8a9a741cc5e5836f19f14c5e2209316a99f12dc50154b3a292157c8a654218c2e5082a56c69f0c2217fcb8085ec9e1f616c7878266a4131a84904425384a659221a2c61106894f262a893c90aa51b3635183550d993ea67d4905ca93710ac9124f5387c60fac7a9547d882a0c42a2fc3c7204d505626e9414a20f19acb0180010d21438e7ec878c9e673ccc7d750a9a01a130283fd0a921c609bc7d049598bb625627c4d04121a2446487e8f891fd541ee1f383eb22b141d683a910717ea14cc6015079a0f641e483f43518d460d42a23c64b097d509605c9419888a51529fbc2ef1cca3a64aad8f6ea5e3048c08c83369fc33f8421f84451fb9116e1f6845b25e24f3a9f9c4df00dd3bde1ba86751dee53ea14bc371052d4fae2af9568a79f0fb426c50798ab6156483c53ab870a22229cad2972fe14c3e98796d0a70b48c462950458a96411288dc2a10646446a3d9d35d0f6620a25c0c37706ea2e029b3c38b22a52416482924ea33b467492e4e918cee3a429a5d3af270944b612d869b2d4d41fe896855f20fd1cae39586ae840f1f9c103533986fa12b4be7533188aa592a98fd1932da14c5e1f2870e83cf0e040f3530f82f64c7a8becd2b22fa334a973cbfb1c1a08e466952d5b09214c42998bcea4530ddcba19229101d4b4e2ce860928254b2633b867b19c94b162ce82a104720c8c1b9961ca57f0ddc1ba8b9ea04b19ec81252ad9bd22fa493f8cbea3530dfc12b83f90d324ab431d863f23524daa956c3f90d324ad4a7c87e50c72477a955c3730c124fda943c29504ae09d2939c5f923bd4986401942f165549761bb9272a4a705ec92d9330a47b0dd464146b58bfa1b9c35a50778ce60dc4b7d9077108548ee2ce9394a45f0dc4a5851e78b36479a8fcd30b25cd47c633691f0912b0acc17841e583ca22540f151f1918e1a4214bc377052d472e23691caa2af4c6426c4ef1845e5292277d7a906e213bc778922f22ad11461448450a3a7114cbd751cb8d360a8c334945ea38b1e34bcb519186de5d4a8c3d89917bd46068f0836f2dc25e528bed32917f545ee2cd978c9b0f197c6c3517188e20522404cdff199620245fa5157a8fa5a8a88dc67b04720dcc962923ca223095c881510987f65fca1a1c37d0685440e1fc923b2fe143ce1918954863f090c18f50df8a420dac0f3c17b03ce4d9a86ed1352056126489d507788da41da84ac10f09514246236949aa11f0aa44e750858cc6197c63650778cd21fc2838c67b05522082830c37d2dfa20923d8c7b1220541660f182f503bd4136492911ea02f405c83f41758caa05d21a1d743237a0d0a822c3c52275409e200959482eb195c0ba96ee9f1302dc7c45017a2060e6486f4fcda2220e648794253849a094c85b4fc5abb202cc7e04fbf825a522cc2296bc9f570bbc1db965089fb4c3c28340f781ee13f27c9ca0f06da2832599cb331f253ea682c90449e673e542af8faa96672ccc7994f93966642527b8c07500f23e2a7b1d0450ab641827acc0d723f13d46348864d06353d2eaea802907b53cfe02580471f893cce84d855921213cb607095f72d793c7683b8fbf20e13c4ec4d90e09dd70384afb89749d3708fca8a94549cf349749064e69892a0f9c26c4da78be25c2a525ca4b14dd35ce8c49041093a45da6b3c0e32b3d19f633e865a9a4f1bec9ae4cfb8cc6198462b47758eea3e4a656c66d29c13146241954e9887034c8724c0b998a1b125a1c6610cbe198c6284b3f9b162cfc5f24b418bf25bca041c5ed0106616a59fcdbf197648c46ed4ac795ce2c449fa8b7a88073cbc2014a51866250348c793368fe30a8cb8b47ed8d364ce2282c2b306625e2ca06440392ba100a210c6f724f1100e20193730fe22b1c3f88a51080644c483e813d1e5a059c0d78093084214146f78e1b16e6374c2fc825b286a198423688391c820e8466d827b1c2a085c110940d18e5141659f87ec8843059c82691372e221414a3184211f9a0f6489547ed9bda1fb46d44b3f86e2447429081d92372409ca6a91392b36030c060912b0c5a4372593c605161f17e4c394ac79a3234cc3398d31163e17e46808d0f0a6a182c33093b695232f14ac08b308fdb2dc412d83710d42182cc4096fb18e2211c42191bb2dc2262419f979119b20a7c6ba84010fda5042528c7f114de1fc4525ca1b158a2b0c2fc98730c162a424e3d29f108626ce8dd86f72ba1231e19a806e90cf0cd4b8747f18fe2215e898907d0abe44aa3f8c62722711dae3f8876b0ab615748bd47f1a126425c2ac908e8fdb1a2c309861d05da523c2f647dfab22545411f46238c32188a3bac55f1f511dae8c0855f230d1a7684c91890ab64632311c6230c6b034ca2e45c38c1a3bf2201c3c5080510d69309512885b13247f244198fce36d2201c54b226d0f7e05a931728a90ed6683845519ed0d3e2ae914e868b10b43174311859609bc57742bf8c3259e210dc52708de542a106c4210c4617b20c7d0412132417c7d8812f01c6222c97f811282c717fc21a400182c626bc106818f02c614740278051033e1acc1b397a3002a1694113806500aa) (ReplayFast.packedGroup 6 0xc344879b0031005600180152b5e639a00ac0810c92031400a40f9838a0704a8840c581023a7c00140818006065c04080090cae630c1784091833e000a040c0090006551c0cf819701020bbc1db8fef1e063c647698f611c7651f473240818336000a004ce330007000c344800880ff1a3479a403b81a23af200cc5dd0baa18ba004cf3500061a247bf81a50011000626e80008013002431580188013630c0c9800900061a242d1807f00020f6c01d82ef1d7e3dac76a8e671d3a3c7c12883c32b3901fe00c80030d1213842b48b4f034e0bbc75f8f6b1f06393471f83e9082a46b200cc00900061a2473f40098d1e000e004807f0032062c0014019801201fc00c80030012064cc73954c8033000c00480810cae024490695470d8623ec00c8a468123000c00480810326639c17783b71eba3fbc29c400380120244315800325c5024632480090d2218a4004958f0122000caa680091d4e03e2048c0032a9a06849fb403ba4ce3b92001c03b00060024ac74003834a000c004807fab1e00ee0048649002b18a434840038012639c32480090d22069cc61862900123a9c177807f1d8e00ec09580151d6205dc001401585de0edc00a955f2b160244aab84152b3a3bfc3948713182d00ee004857f06ae01fc7ae82ef076e38b41cc8e571e2e555c2418006802b3b1c7ae82ef076e557cac5800709063bec7144009801200540c58f2f0012063400ac68b1efe002400a81a32ac20694315926705de00ec7958e8d1d0a38bc7648ef51dba0fac137804b02c10056004801503163cbc004818d002b002400a80c52a9a06bc17192271cf603e61778eb91ec23a64bde8e3a818b002406281a52ad9031606286e30102005400481a50cae0bbc1db85e50baa10dc32a86491ef20cc4084851f042a5bbc95980f91d51031604080152a62031432b85d50c921adc004956105de0edc2f284370caa169428f82151ef25bbc1988109243e4acc5ae80f983ae4fe2062c1a500110056345801481233b442af8ece802b00240d18f7e80131a2c7bf868b1caa00243458f7e801300544ae8081002a1acc28a80092c020312004c081002a147400486b30c560d9c0d385150bba193cb05951501220194a7186d1061a5442048c655319654542a587e129c500560048015035210ac00480d3001202042344015801218ac34580091cc6020432a8e671e0e630c04893cb08ca01a400a9551319638e478885dd0b4a03142a6854b0da2090c1c28ec306d20b1c14c8f14818b177406240dd8a9a0e142a540918012630c7838e67034e398c04085e50bce632cb058f111c7202445b680f905de00ec0288e89030a4acc761836901ba1c04163953281f3195c32a808101f23a2ca8a435786ae0bba2bfce5105dd031636783c51f05002604082ef076e3d740048fef2a9a031429cd54905de085471280dd1e023dba062d3f70013031404080092a623aec27b956d05de0edc2f285d52a11002606285390322002229cc193018b03143459530830b179c32b836105ea0d7a095ce351c4d03163458e8f1de501fe03f8eb1018a3a92090c1d90255020609098e70101048609081850baa062417783b70bca02040c6843b02965a4c198931d2aa226ac982834d9d9a23da090c6e9010218ac621857f0366630c2338069002a632c71c8f110b224e7c73181850aae0d341b483350662475429c8f750a82074c77681211d860a5c77c434d869a3cea621c08108c6310c0c2453982e214e429d838b2b063d022bfc185010215fc72ac1931e6923de177895f13260f044dc41858102639c04081850296119c98298cb00d2395447b856b035e39ae17197a291ef013c71888f71cb7077c43a4e55829639522d9c3f10b65061604085570c92061474b8690830b02042ab85dd0bce06141988e6b03564e242b5857f0d9e396a735c185066a020472ac0d308c63af20c2ce630caa0bbc04085570076195c2ea85a52a8e39ac0d5856b0a3615fc3158467319658040348f11002a03e447b8ea1009e061490f8e552bba3dda750d2b320b221d274bc57f27ed39b6069809e9cd7155c9fb81a71de538e67a982ee8103192404086911d2e18a4ac74081810238e40c6868b0b2d38e63748e971e4e0204ab085570b4a16547bc8331243e3a845aece7b1cda3bbc00a8f5d05de00ec2d192a71c721f6c24883db2bb63ad47358b5d1d5d3de69138ea99cf60bbc1db8ea923fe38bc90d8e8c9e4f3a5c04081a31e5d3a867508f8c9ddf3b541248eee9d0b3aa409e8f2a81033a5c2ab808100133d741778f2b1e4e38bc0048e5881033a1417783b71d2e155c0c88fef01013c067bc8e64810302048728e8b01ba3c02742ce970aae3bca728ceb51ca2556c7424f0185de3cac7bc8e589de70bbc7958e592ab63a3272ac2ef1d860d5e78083571ca93b1e77998e9049e3b1a71ccf5d05de00ec71c4e7b9cf654f2776c2ef0076576c75c4ea79d4e3bb475a4e39abba38e475a4f5d85de0fa41f58f5c9cb7396c0904f3b86c24f4c0338336869b195c9e9834d11a5396e1c582971cb53a5e3748f3a9cc7398cabc4e3985de00ec38095dd25b63d7474b892b1c7155261778f6f1ec239940048e3a9e77165c0d285970aae3a3e0d382ef1eee0fac1778f771ed6399c0048e3e82ef0bbc1db81769cb70bbc79d8e5b2ab63a3aa84c6b32a11))) (q (ReplayFast.packedGroup 6 0x2f3475392bf17aa1984354883910621ebc8cd8ca308a61754653927f1931329e3308911199a40d465345d5973e17545e84ca38b2a49bc290929f25592f5695f8ea71a9e32d45a58d8317be19d41f889110c6646aa5e6cea71ade2dac6d183f119a62fec9368e0c89fb1ba428c84fd1afe114c2338bcd08de19845ea8e990c1a0ddcc0785331652324c33a973497ab499493c88390f5e58241e08127314a2f525e6d1f116862f345df8c951656535c6164bcda4ca2f344888ca29aff13f418886e90a32165493785211afe5d149eb93bd0cea325a6bfce7f235e344c6c344fd8a1e146c958851909fa35fc22986610d8638fc726c6c3167235ec6a58bcb07f260e495e4e3f87ea38fc93c88390f5e58241e08c071b623df48ef4e3f824e2d1c81a87af107249e26bfc6c30dd216542908e7a89fb35646c683f51bb24f0427e883886230c44733850f0a323a9c1c886e923ea2a7475286611afe38ec7da8e71028a5a2c71e4d7fa57e3a5a188ce670621002632a8cc5001211bca7c974515190026c218e9f0011195655395ff27ae35fa188c6e90a1e146c95885190622195471f85331c9a3944c528a2a9c7f0e449eb962b22a5195671f86548623146c28c83108bcb3a9c2f28a9d0cc23a5c1ba8a5a8bcb35bc6e58b6b1c12408493c8c6b107250141b08995031a1794a034e679cce1484374850f0a320e448fa8ea11d4a198495f8e971d4f17e42fb8b2e9d2f4ffc93e8e969d4b5b5497390c29d43372c65a8bdf1b8e4afc9f44d7f8cc211bc7be8ca11afe35ec59c86792b561ddc0ab940518753a7e9238c0a9d3b48dc6ec4e678a42143c28d92b10a32195423793d7151258ac7338e9997324ff45de465594f60fd42fb86551d322f9a2e1c5c31ab258ac00445c3945a17dc1fa8e990b8639fa74cccbd249a377274bc675199d3a3e5e18bf715c240845c54e8d8c1a097491c4e8b9a0e4ff46474e899ac6344c6a44e8597be60746dc4e7f9a9a39f65a498a517b90ab615697f29cf74f5c7eb8d4a9ceb0d847414e71a4ee0f749518fb49cdf14849eb4e678c1a603a732c6631481398e97089aa9cb318149bf4e579c8e3e6272ac2210101394e3348375054211bc084937e9ca314cc53c4e4d8a66284a71fc53315151fd63fa882e9c7722345474155863605548ea4e399e921f5a71ac533152d000e00192089c67000ca6746cd80061b32718c003297538be00194209c5b000ca56434580060d121a8c00306a138a600195cc85bf000c16f467d800619f231ac0030c6932b60018cac8107000c04146238006188a106c0030419389e00195b89c4b000ca624d538006593268ec003239d20ce001883298a3000ca2e4c4380064f5245ec003117930d60019490982f000c7374511800614425aec0032d55280e00194c2811b000c04649f18006481a4d5c003140523de00195b69133000ca4c430580060c12173c00305cd204e00195e48fb3000ca9d4715800627c237ac003284503c600180f08dcb000ca6544258006109236ac003298d03ae00180ea8da3000c90945ed800617b232dc0030cb51b0e2fc85f716711ade29986af23b26012359c3772e691a062998d1d0d5d195e418919b10724b0c93d85b506d63bc232aca8b142a295c516860b0bf246a2327c37515a91926bae8a088bcf00a4017840521e1179610b88128bbb000c34f8f668bab182ca7d45c5a9aa60822d2d75d29f62e922d1cab10a622aea2bfc2b3063514e6c238df51082387a27ecdd916aa60e45f344a58c1618145eb44498bee1a547be8e0d1c1231ac5b58bfb25ce08843ec875f0c12095c84e840d24d110ee331865f1869107600182b50d023a0a1e1cf4f19f90d5e3268690869b34e4c238d1686232a245538acb308e2b42183c0030d0a22f200ac3e900290bbe306933885331834914426f89fa4a720b7c65902dd06de0db9106842b024c7e241c38166394a062c131018906de3729414833719cc96441858b0e536a0bbc307113105d6023964e82c3199420e412b81da5592083c13d020d04262e2844881f314bc25240c5849a3ada048c3e72a9d0206332936480ff00e437a4015882a02fc38a95c68013354c99d8d548007000c03f8f2e800700540048003000202042c398a681030054000807f00120154028800305de0edc7f7954b11ee15cc73a407f802a1a240488f34802b002402a805100060bbc71c801500fe06547b78f551cfa3144732407f802a0bbc1db80090bca175421d80c4802b005403f98e6802b000c0cf8657033a066400a800901024834314822901f1020634580158012000c17783b70c921a4404080c51f22066c0ca8014818b014402a8e3106990206324869100ff000c0cf8199002b195c00485a5044e019c02882ef24060bdc7958e59036e39c2004c0c500121a2400a8f34801301fcc73800880ff005403f80030012160400a85dd0c923d640c38199033a070c04096010daa05d41e28f308013031400a800300120544324857d030e06640ce8fab02124b44040817512ba000c2be851e8213000c0ce81990cae169403f920d045603e2004c0151e5e002432486910c52005432b800900060664906819d2a8e03e632b920d1f560bbc1db8ef51cb23b2471791ff06223c32062c0151e5d00664ae851e802b000c00a8151000200642c384e28103193c07c4019802a) (q (ReplayFast.packedGroup 6 0x325c93f8bc08cab2cb48e0883123362f0403b975c8b9730bc6ae8a7d0b961bd467645cb92be1764ba38d5b192e2f0432a83731aca172c6a6489d88de149c9a546f5867222445e0836f12ba19546b286f52b4e0d9c61746558dc61952448cced1782358c6af85f10ffa22366b2881f8dba195632a8a7c8deb4b1c425927b1ac119566a18bc12c0e151c6ad88892e320e1464b8d5f19da09741fc8699256e1e34c1c8b2c8c4b18e49384621a82e353230bc2b3282220fc27145bd907a1e6441c83a104ea29cc1cd445187a6167434d847107f2207cada94f70f6a11442de45e58b3a19dc84888408bab4d6c27445c38a4611c494584c92d7e122a14bd4b5052e1752108c0b9088222720aac3771411036e1b696c6802b01cc00a40098a320554270800903ca036c5a7856904220e040b281e284231ba40aa800901b613842b484dd03ca143c35285c304220d021a6cf9f2d0e400a1a0c68f209908465a0821116861aa441891e12c0e091c1b58b431682185c341868f0c4200ec62181a902ae072c04685e51c5e4c9436a829f06820b1493e834c8bcb099c15e8a3a8423091c65682112819170e12381a506d20acc1988cad05e2084630b8621264a523c2f640db82aa0794004857b0dd22564b3186e902aa15ec270800903ca01bc34786a501b6084499940db8d4a4ccc0d28369034e0acc17880db231e075418d41e5801205542b484e109ba1ba428781e48a7319b47138504842306947f841e5848e1a0c3478e2703ca0aec37a831b29de090a0f2c2470d06389c3479607071e2242004c1550ad2581c26e857b111a1464287821103ca0022224cbcb187635ecb218b3883cb059427084dd08920dac04381e52db65224be9444982ca47d427084dd098e1a545a08b4f03be5b6c015901b044e2d0c3548839106e20c48cd853917de112472693d71d3914e63e48b4316821a546a78f7d318e5f7424384491c9a0f041fa81271b62477c6034449889235ba004d60717aa1a542f280090caa170c9eb962a8423143c28c888d02aa15a4b0384e109ba15ec37482470d2a2564341868f04223894653816530ca07845a1836b168208b4354883910622654961919b23e6353cc6386251c9a20bc29c8db08c4b11243124d4f998a5d0c96a4ca782aa1ba434785692c0e0e4471e40f987a603e2446c1550ad2581c374850f194e0e2c27084dd111a0e2cac1915317ab2f54aff4ca782aa15a4b0386e90d1e0e2c71e4bd5848238ea108d21f042200bc015847f0da922360f28087019657acb6d4241abfe22342988a8c82ab1ba43d694110a32143c5a181552e32209c444836b2eae22241b596070a42209cb8c94112e920902312cd451ad621046ad424196825d2c74786a92c6a20c461891811881055637487ad04821654233910d00de1ba412085950c560d5c233850f0c4a47cc99981a502aa045c08d95fe8c4b1ba42ca862b06ae119c287862523e64ccc0d28155022e046c71d4625a3e614c42999333034a055408b811b15190906290850f0a3250445a182410b3218946ac92f51b8214fc5534625968614845a086a924c620c48cd92af1b1116666e58dc71a9e098e30286710bee4eda120d4111686148428c824104c616649eb96f5167230ec5e58d7b04ae58e4a1a45998a4201dc9de42638a42098c9eb8c3b19f22f2c6bd82a329a65e92131c6ab1062466c8f085210c490906a08850f0a320904a088b430ad6148428785190a7e1664b3182bb0702098c4ac8e8f1d4e090c14986a9062e20e419092c317aa35bc29c8da297ab18341bb8f648b3316646b78c6b1a5646445fd45998b3260c4355459997620b142cc8d248f5b05845ea87ad02c21b8428785190a3616542a08aa50a422aec651ca872ffa2b223d6c1610f5a2f562b596068f87371c6dc8cb51b06461c68647ad82c21b842ca85410a4214f428785190f5a29ec3e18aa1246a2a6a3e1cb411b8e37146dc8d831082197c3e147adae9229fcc238ab68ef70a5412b88068483090453f44fd9cde581a188c77b12dd058628d831109fa2b4428d850f062213f470785190f5a36046ef86e91b6e05848db97f10a4237ec3f8c7f10b2905866ef8ce71b021f943f187af0f922f5469f816506c205847104bd58fd24b1c4c48b7e8f5b146c18884fd1bbe31fc334850f1c1e11bc28c8d8125621ba46db8bd50f5a1f8c8db85210b2a114c81a8e2097ab31fc67394371c4513f6188851b09fa2a94188851b09fa32ec2878dc90dd2362c9fe91291b7e14fc93787f188ce402c03744fd8622146c27e8a610a360c4427e83750cea14643f8846f29f238d46a48e591b651fc627e83110a1e1de628d8aba89fb0c4428785190a3613f46688caf0a665d343f287e7132a21243bc8ce3159e0dacb7b930a8ef3327c60c8b111cbe337a27ecbd508de19d4188850f0a32146c27e81650ef25bdc9a3836b2f72378ca7c937f1a911de628d850f06222f54958846f0cea0dd4a7c8c470cd211bc33a94f917b24b146d944fd8dd211bc33a930b1d1653e46a48779188e36cc302937f0a4213f23bcc46f0cea19a472987f10a42378c3bc8303021e3ed25eac3110a1e146428d8d6d256236841f88b6917f2539c7054b9d86ea0ddc5ce4bcd86e248f21a6c34d19f117565d3836d177513f62ca846723e10c4627e83110dd2143c28d92b10a32) (ReplayFast.packedGroup 6 0x12fe854894b2422023c0d5444d8dd213748cc859100ae3ed20fbc53f03ed0f76b4783af24e907e60a48e6103f214fc0a484dd0dd20f742cb81e50ef10f760fc8521029214f426e80170dd2091c22984670ad647c44d792b107ba12fc85483cd075e38c412a84ff089a38347078e091b46181c2fb91e6889b11346ce87f51b3d11361f8860b089a1edc96592410e9a207470244ff9b8e372c6c186710b6512fe1e592112ea213fc6e443dd82924c140a081f90dd215ac4d78521002e0f2c26e975102924c1437489bb0cba14f400b85991b9107e60a484dd0dd207e4a238e610b2a2a7c08d930483f3052426e86e9048e1a44ade81f908ee39840a484dd0dd2165454f930507ba24520fbc14909ba1ba40fb87f083f3137432d84bf028a0c240348a0303f21eb227fcb430b31052626e80170d922364290853f029110c64e489cd132e5f2c567414990de21cc43b97fd10f9005e37484630a16005c26e926f0a7e1b240fb40178dd2091c28b846309fe10c4474850b123e138426385ff0a3202740fa952307fe005cb0997b3004611fc21985210daa0fbc14f81488bcb1a0c4c54149a5622fbc2f28149130a245c4c3898112f625fc332917082932d043078149137a27b44e688af0b3644420a4c7d1136226e448e89930cca11bc0a447d18b3a183c42083d3100a1f44844846d113d179646d88df1192234446686650bc9247e0fa937a8a1710c427f86e9123e142c9bd8e6103f6014401080552152130411383370cb2259a285c519123e23a421884630bfe1ba42cb858d019e07ec2aa96130a15247e21884630bfe138448f850b013a584a48fc431123e0274952491f91d210c42708e9509ba1ba4231855510e20154a8d48e98dd21844bf2945308611a0e48b89811276247c4bd44ff89fe10c628c843089ff118c2ff85170dd2091c4748c2f00a2008c00f80530a324decbd9868f0d060f1c9da831b08660aec1598c4306d25f1427f4c2f91d2118c374809d0a32272a474cc2f1cc1016e02d88e909063f92617c5190dd2019c61797e5019e118cb099678985f033c14e4bef937e238c503898b13f648c44964be180ba07ba5e2c07901be1d0c3a293150e5e1ce439295911046057400d94950cf6472a5e0ccad056645fa5a6d12f227615748404afb9f8e0bec7dd4a9f8f5a164227fd76f09fe06b253ec2af056258c22c7c7ad0b1d28ee222968693331a54939477b8bf24df4b1b82748d93014494d45d38cb2193434f86d70d9e1b4cbf085d3060a06da2ecc4c506b61764b0384c50a42151c4ae86d727160d9c36497190ef633546fe8bfd1ae25d54994477b8ef630cc59886ff17891dee2cd97fd0be6318c5b18d9b17ea5e5457d46c9976633c46118b1f0ef634b22ecc4c506b629bc2ec86b986ce291c50d97152a89176636b938b15021ae4b0185150ba62afc62d8ab486b71b5c2ec836506b64e2cb018ab51502174c62d8abe8bb30e149f04579ac8615e44fa44c586fe374c2628d0f11120e1454f437f86fe37445a685d9210a2f8430683772e6a29f43398dba86ff2f045f08a9f0bb213146879747196e0dfc30686750d9221144ec8c4f205e373a2eccbc1153e2f8430684c51a1e58844cc866d056a05941b095fb30ca2e7465b8255169a19d4364884710860e84915925f25d24b046dd85d91b8611c45f78c2f1ba2528c51d4c2f852a30b6c5296b88bb32f0454f84c51a1e57ec5ce8be10c1a32dc33a86c910861bdc5a689990bb2200c6e84bef898a343c15a866d153e05944cc836117c257ec65b867517824ba46dd8b9d0c1a1b24421925f2fe12f062908bc11b8614cc6c24a7d97c22a7c2628d0f250632dc93f88430dee05944cc93472c4229f25e0ca9f17c218342628d0f2c4226642ec930f24a6374465b8b9d06c219d4596d085275129f684286a894774bac6a844c5898a374c36e8a3b153d29cea0e94d1282128ee2628dd30c225884b8d9361196e370c6e68d8517c2166c1fc860f043517460a6950c898b5f042628c4f1ef63742228c67708a11316262869b2c4229cc51d85fd1ba62d34c48825b258e5fe46e7859d0c0a4e2c28a85d11aa20fd46e144c5ac4229f46e986e3098929f651d8a73854658846e894a710624784bcb8be094770a8c34d96210dae4e2c5f08d851aa25e5c12e83f10f1a5abc6e7495fac4a144c9e44947834a0bc2446c25d290a18cc31b894723891f4e0bd931e8b871abc7eb87e90b824b1c95b421b8d364fea03ec475101a494201ec9b700fa3dec01e888d0dea19cc4d7851b0a2a30dc6168c331862181493d8aef1b6a5e7c421825b0f9a1f4c8dd85c30c6e0cfa01ec88d0dea52c4339803d177d01f637a8ba900fa3dec60e407d8cd601f4678851b0d6901f6339852b30d2211442192cf24be26bc2958933126e19cc34b851519d633bc23686692516502410d84e900fa038c15291089123055cb14488d8d7e0dd41bb94d306ca28a494c8b988deb18846b187870b9518863108a7c8cab0c8c33195a3073616e49e187968c43188435288908c43172c6468d650c42325cafd8655185d18862e58c8d1aca0dd433a8bc1165a183437a97348b9729f440f8d650b9618847bd8d628c431a945e0889106ee619415a836104aa2cb492585f90b7a188237ac6611a99172e44685cb1122172c6b18c2f165a4704418919b0caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4364a55906f08f2003c87082e12be2428c10290230e361ccc9a8812f016a011c16788a085c30ba491042cf89220fa401c8705099a534487c4253a95641bc23c871b0e66081481187f505ee4e7411ec2e321c1081611d820482ef05dc6c784b71c9e196a102c00f295641bc23c871b0e4e3fec09a96bd058e081471e81452b7d0816a55906f08f23fec09a871b0e4e5af4163800f05ea4364ace92212145080e17d87f4801f52ac837807908f2003c85b820321461c6c3aa8249040208f433c820504771a0c87042058e321cec38d8727295641bc7848f051ff604d407080852d7a56740ae815f08de60541b6968c840752ac83784790e321cec38d872700f2085c1018ffb026a038404296bd02ba0a8c334832306da0e6c3b882ce8407080c17490e084070bdc913902305f64e7486c400fa16e52ac83784790e361d543998ed721461fd481182e10406003c070823b1ff6081412942e1a95641bc23c871b0e661fd481187551dae428c09a813b1ff64364102c2e5244d080ea55906f08f21c6439d80790e361d5485b8ed72146057c0ae87330fea408c96d872702ae0284101836b03c6148471e83951e260cec17092271ff60214b5e846f0cd243f416781a70ede3e6494b92eb1115080ea55906f08f21c6c39987f520461d5485b8ed72146439c18682530e3e080c10290e1295641bc23c87190e764b6c03c815d21fa0cfc0d3878d1f320e8444598612ae10c360a2830d23fa43823fac12f28ad1fc6398873b0a96139411f47d18d1e43623dbc04326651e7600090e0800f102c215842f034643d487697f71ff6030c87480068ef30004999474d87d2558a341c1a521f919768d0877e8c434afcb6a4517895e0b9a1f4d0fd07d2127ea54906e87d30fa4824819321c10fa61f48ffb082f069487043e98a32127c1f4850b0a36155c20b9534893f02ec05a8f9928c63f2220bc4171f32069c870441783de1d0c39c80e1058e03ec0ab81e9012601d431081a887d3146c1f490230aae105c0e49049093e3fec09a80e10a2e069c7cc80bb00ea54d40f782c7263518860ae833906d1145e1f49023082e128e0ea8f12893f0fa4811841703aa11860d28f12882f07a41f4902300a23f2420b904908c2069424f90f50ad615ec0f187ad061a4cca24fc1a31f320fa48119227034a01e424f856921fe026c222813b0386188486c449f9f32155c87c813d0a2e486a230cfc9082e412405a81e90a32155c7fd88a9026a07bc3a1931528aa118487a84452c0a43fcae585692fed11861f4902300a215ac2bd90ff0f5a5fdc22581230c8d105e1f490230326072c78943d9826a0f621f4d4ab21fa0fa487a857b21f215ac87f849920de04bc2ab840f1ff6037caa9872f0e8607bc02e8aae881f06340d18e5720910fa61f490fd03463e641f494ab20de030c09790fd0aae07bc3a187450e5e4b6c20b95c7013243b420595cb21de118487f88b3081d118687e818d0ad241246b390f8882f43f403a840f831a41221f4d4ab20de030c87e812f0aae3c247828ffb01be127c7cc81ef243a1d0c3a28749262a1cbc96d87250f4e5554abb801b08da0bdc33d82a10cd21d3c3ce87c7081e3f2402787ad098e121c1f4841508c1103eaf78e872b7601cc207841723be025a24fcffb01be52ac83780c321fa155c7848f050d0643e42b490ff0e9a56c4a9a87432622566c90e9315093e128c15086690e9e1f1c2438f29064a43640a98e950cb91d363a690fc8d0752ac83790fd0aae1a0c3a6c19120911a0e2638ffb01be030c988921d0922127432397f68cbb50647e44647a38e43ba310c2e523f516ce75187428b33030c05a90f525ca3f2228bc40b082a0f2c87643a987d60f9c87690ef0752521a285cf0b027a04ec097813521f243648118ffb06134fe407396550612191c257865a89ff064487e44fda6661d74789410581be52841658104897f23947dc444daa02404a1a8cfb31f2a156c7d743118cda4d24974836b112109062fe86d92ef507de33981e58df25a544aa416183ca05846468149002e07dc0fcc6211af61d7c41893951a9507de646866102921ba42fb93d724f220e441b87af03ee37d4bf48db083ef1f2429083f508de0f04b8f8f4482c307940fb84fd2c0e1484352816083ef005c54481e5029209049eb41e5802e0794646985d03ee07e46108c41186217dc93c883123022e2a0fcc36b03f249e441891e114da17dcb1a963315c107e66778bc31d4e58d20fbc38330ba0dac6468149002e19840fb881f1bca31645f48cbf0bee19e411c83110d5107de522846d0cc21a5452d81f7106e49e43af8d6883ef0a84b4c8ab883cb198434a8149002e37a4bee8d6f18d617dc3548839106e26543e48e0d2d3238241e08f39280d058600b8a8714fe5d2453d414987ba052400b816103ee29fa0b0c78702c205240fb801715062a1c53c8e51203e29ea0b0c14903ee14f400b8a8882931e1c0a48e610a7a1374374835103ca1654233816083cb0524730835103ee07941ee81f9002e14846518aa4875f11ac8d8416189ba39840b0806f221a046c8548f513162090a1a8c1491cc20f740fb853d09ba005c374844d2742165c1a8862b232e48449994351a3e20da430a861f0c5601bc1238c51075e38c41a8834b0356484471e43afa3e20ebc25f8307244e046c0d593cd1c79) (ReplayFast.packedGroup 6 0x1362007c3e9295641bc0078fc902ee408c02090f9040a3e6405d823721ea028482481d121fa43fc2ad84992c16109c87683eb020d02860078fc9046e43d4a55906f040a3e6405092db07d2222c205960a846f081405092db008243e40bb9023295641bc11b90491d824fac248849d0c8d08de02090f907da52ac837855f040a3e6405d81772046003c7e481d121fe126408340a1814208160078f731f9102863a294ab20de3e6405d80a1008243e4a55906f02ee408c097800f1f9207bc71e855b03b643fa050d4ab20de3e6405d87310e8a010487c8177204604bc0078fc903de156c87f81d103b641248738f130fea01d417b836d0f76267c102873c8083003c7e48041295641bc05090f50aba08da050c0412956003c7e492e5029a054c71e81772046003c7e494ab20de0fa40e7904921fa582c205842b1f32222c1028710808305dc811800f1f92028487a92e5029a054c7fd90d9047e010487382531046076c87784a121fd094e0668588847f52ac837872f0e86438411f80bb03863e6211fc177204652acad8906e814305dc81180a11ff652ac83780c3001e3f2411f81cf21ce0e5486c8153025e0fa42d981ee847f05dc81180a11ff652ac83780c307d24124a9a959b26221244af3832321b108de87f81db21ce0e543e840a1801e3f24a55906f046e41240e780a0846f0534a55906f02ee408c1f482371f3208f6723849129a108de0078e951f9105de0078fc9295607540bb8ffb21fa11848374203892a041a0bbc00f1f92075c87f94ab20de0fa407d8177018602ec87a8f990e9a080c87c97f70ab61312101d4ab20de051c2cc417782ee003c7e494ab20de04d40eb90ff03aa07bc71e855d028a4b9487a4177a95641bc09a80fb001e3f240eb90ff039241243a287470e4a4c64042817721f25fdc2ad90fd1cd243bcae5840b085e486c7cc417787d2051c1ec81768387069c87e4177a95641bc00784a31f91003e007904900864382050c18b1e25011e4118ffa801f02840e1902301c652ac837812f05c2003c03c80b5008e05dc39e873f0e661c749a887f5014a0bdc10190d905ca428c01c823723ea42da101c2f7092252ac19082fb266642dc174921f214600bca5083cf04a505de05094ab0386408c837812f05c202d4023820303de05dcac694552b9e1c6c11e90d926660c9c17482cf214505de0e1902301c601e40ae80a105c205dc11e90d882ef003c30780a1058e070c81180e3295605dc1b582e106424ccc17495f1297a097417d9113256d080e00781c32046038c03c815d04ba0284a55906f025e05dc1b582e1016a011c3a18749262a1cbc05293510fea183c154833b0cf6183c86c877d05ca08dc01c90a28143003c186860f07d252ac83781770386408c0ab80a103be0b6417a80e3025e0dac1708079016a4e7486c8203047e057412e833b0e5e1d0c0f785a70eca0a3417d824d297a569c3c787e72e065fc465945a784ba497c8dd9703256e569c6074203a95641bc097873d0e7e1cec399874526a2080c0f790b7243e47dc01590a32ce2528426690f886771fd41548203247e169cbe7430d87d252ac83781770386408c0ab80a103be0b6417a812f05c202d4023958d28aa573c38d93150e661d0c0f7939d21b2080c19390b7059e47dc85142f585ee0e1c3f887f485b3055c05094ab0386077c290902301c641bc097817706d60b840078079016a12442a2854926a24c44ac697d50e621cec0ae833907160bd407683f90c1e52ac8378f0b061a0b644098778861b1ed4965925f237636d4b8195a718ad0bd6a5582e12dfe1a0c99942d987d243e43f0855f2f5d070e0bb81d921fe0b840738f0b244e19b487e81a503463e6417a94b905b2591c8fd87d92a56070a17ac2e121fa0694a55933282ef0b840078157014252ac78590e703c6077414490b702ee38f216ec2dd0cb505de073817685c3003c03c94ab20de3fec09a80e105c2408c17a872311821ce487f815d03b261f217ac2e120463feca55906f026a003c05a83e92d7a0b1c186945506764c540ec82f50e8643fc99981ef0ab643e40a383d98002138a186d4ab20de3fec09a96bd058e0b84811800f016a0fa418681ef0676076487f844b0ab643bca2c90f8867752ac8738e3d05120514adf90b6861b003c3078ffb295641bc042813502ae5af4170902301c201e40508f050e861d1439c92db02ba057c237830d06d6078c290833b2c0a43d4a7f97f70e9a4ad47cc87e511165e44ab8433b89760f82186d4ab00f23fec07087430e72057c1fc800f02ba09743a292db0c1e0b84811906f07d23c2478290e703b243fc1ec90f521fa526c7cc888b2ae217ec3b4963285c33feca55906f02ae02d40508f05021e07741b582e10e861cbc5e287f485c33fec07094ab20de04d40078079016a07bc102871b0e7a02940ae815f05c21cc4392808513225af2170c00f04ba183c0ab80a12956043c0ee836b01c241bc09a803700f202d402393510fea0aa445289750e5208dc91f95390ec908de2488233046e4a9c00983cf0746094e1ed90ee840b52ac8378ffb026a0fa43938733010a5af49a887f509920c8c24890f92bce4362007c157295641bc0508f091e0a11e438d87190e4e1ccc39d800f045e081481181dd025e4d443fa836b0cf6094c7fd80852d7a54a411f425384a6)) (q (ReplayFast.packedGroup 6 0x105e28988ca87d31b8c1c68055009e01441f489d710ee07d40ef815702ca250c20b96171361105e29a91b8881f013c02881f52fa10fa602a804f0a1e0c321c6c38d0dd2260a1e7c1f510e10e364c5898f071a25ea1d4c80311350e360278051071a25fcba28ee1130207a4be88870871b62b44c3838d13010d6e4bf98ad13010d661b58e4a86a70cc42bf433ba69e1ab2193c5f72fb21ac218ec52525690c367f0917485eb06bcbdb81b285d35f5c35542e5ad7e4a2a170c66d2656196a16cc94705d90b3e33496e2859718444f842878bee182c34a852d26be20e441887af0f72466c8eb922d25261b0473b82870c725de20c1d08303063e82147c25d08a10a361b286ba84a71e34423945a847f14941fc84712fe217543f486372b0d08ee33693892c5a0d8419795fb0d4614e2102cb970a210746a599086838719acb928d1d2eca150c1a985d282ef05dc53781c30d7225720e1c1c30dba05dc5378a3303862b040e88205148e08de336869f1112581c1c483310566504437286d10636174427142059586131415188250f165b94555960730aa57e455f917b15690746519817706de29ba0e1c1771495062e14a82570ef505de262817706b62b0c55f85f114660e0c52e86611582286c95587630d5105de26289b71586062c0e181d1150217dc93c88390742081415d835906ba28cc1b58255143605dc10ac2950b790816a02817683a32b144db818b158621e4519860d25522ad426286610d2e07441bb8a1b282e603cb9a829504ae5a8441c84e70c725e3c3bd41d1936e062c561887925522ad420584c5158a28cc306866106ee286c774882d052a095cb508765051d070e56281710c362ad20c5cac3098a0d8450d943510720e840bbca1b148e2afcb218a32826303bc9ec41158ad2527a088c68f0b2d04260738517025103167e780c5033e3faa062cfcf018a3f2c7e08131021239ac7db410980a23eec06f8037025e042417b96bf02220b1c08a8734821303147e580551fbe01447dd8067066e0b1ca1d849d021104c606096ad000d04560298fc70042045412481c2822b01547ef80511f7604b40628fcb000a4a9c1f38108818b014c0288fbb15f603140e88131022a3eda098c2051f1600d402a8fdf004608dc10a813107c60f1c7ed4131818a014c0288fc71f7604c40bb80e31f7a062c7e7423783323faa102c1a11f9d031606281d1858e0084bd18fb70596070e1158fc2818b070c0e880511f76014c7e381c3040a1e0c062420580aa3f7c7f183e500a6014457d884f1f7612847f6849d1fce3f1c1268131000a24bc9538fc10ae6248c22c891683a33f8c02a8fdf00a2014c190831d1f7612847f6849d1fce3f1c1268131018a0c6c3c182b3109a24bc7e08573038e23820e1c0551fbe01447dd849d1fce019c24884a11d563fb208ad43d022905de12682fb1dcd04263478fe6819f00048f440a79c9e06a2003d0fd000e127a021c0cf2e11001e87080070086412202ed5971aa656a2023c82b014d001e87081c3000d003e22b92a6800f08ec007800721f20fa402e95e6801f43647fd80e11f3201d4007850b021200d41029023008e074487682372b8a0ef411f873d02be1c6c1e081571d8243d41f4805d157e2ab40bb852321fd08fe02480e10e4e1ccc3828975064a044211bc711046e1ccc3fa420582ae001c87c81e907d2051c10241d19f32055c00390f903d2003c1f48f0b03a2408c0a38085040b138c00081a883a3038c00390f9076e0424023800f0a160fa402e95e729a243647fd839503a2081408882372b8a102c1e54237aad61c42102c0e300ea1cc439792db0e4a1cec3a195c502be07bc2918fbe83a3038c03a811328fe50ec398846f0cd24b6c39d84872ae20574baf87c680bb001c3ce90f8808f003c02390fd082e0172042d65527f2489c2578cac80bb003c2858ffb01c2021490e805d21fe23042ae8fc926ae43d202ec1e91ff6038404287230e7243f400390f903a2017403a80791f323f24063804f034e4b74999405d801e0fa402e41d1800e43e424884b30ea6408a0bbc521000e003c229856126ae1fbc7e4925f237601e4052847902ba057c95a836f0c865f3a003c00721c1042605d8f99001e02d47218fc8800f070c003405daaea057a003cf990086412403a8007001e0fa487e81a51ff6038402e855f21ea042404287230e5a1cbc39c87dd02be13940bb84910a9905de003800f0a16135c08983a92045042626392ed2fed0286a60945480bb3fec07080750176001c29084c7001e142c7848f05243a54d40f7921b2ab2028424284810e861d1c2fd90ef0e724c641f3815d02be136412d82a307ea126c08494f6800f003c003849121fe12648119655092a43bc2ad84c703d201747cc80a1209255743db405da1fe156c007850b000e124424a90ef00ba07bc3a287250932408cb2a8ffb098e13fc82480852fee5aa487e405d801e030c05a90f51e963f22003d0ff0ab6003c00390ef07ce041c023c0bb016a3e64a3b8fc8800f43fc2ad800f21fa142c0f48041008e408c0039049032613f2003c4171ff6131c07080a11f32001c02e80c3264e43d43a697f6800f131c20b80a11f323fec0708107243a017cbfb80072b9502867fd80e1001e142c05d921b243a102cae597f6808f103c02340418e6e1cbc3ee874317c2) (q (ReplayFast.packedGroup 6 0x3fe417f90312292430c8a290072156450405c83e501be04b41008249074a1c1c0308701262e1bbc3d4840d0782104c03d83d72eb627da17fc98b11120bfc19ec37711910bfe033806511ce0dcc1b7893112a65d1c443428580aa016c007804f018a08fc1c6833d05fe0a2414288e310be22fc4db971906a50cf602780c500aa014419e4285801e016c142433d8a0640da142c285071a013c0628055047e0a2442f8889071a013c0628055047e0a24a8d833d03ea5e840b2835391ce0dc4461433d809e01442a5816703ba07a446888e711ae3b844664285871a013c0628055047e0a24a8d885f0a7e25841c6804f018a015411f82892a36151447388d711aa1b1c1ba88c3250622fa11fd1490882451210dc59b0b3a27b20e3c59b043506ee029805106a5005612b92d2801f016c02a804f001e1484a8d9607131e00544c185270a560d6a00ac5212c0e263c0a4897f1c8a14c42078980801f016c0078015131617f4bbd88f3130a26dc49d887b1135005602d81bb001e071c3088065002a17fc14e862e802b016c007836b002a25c44b488970bfa5dec4db88f102d224e200ac06700ca3af401183c90042089c02d838d001e015400f9611002a45b4858915f047e3da44f989ed0bfa5dec28a85b1133a043447f92f7201e0b24395423f8782227c032829d316d005602780c500aa110422a8fa7002a45620e3c05b140e263c4d6938b136e1e1c4fb89ff12f2254c4f485f30c0e22e434d825b08aa479a007c1bb00ce01940078887001e016c02780c506d621c41c681c710fa17c432f823f31ca0c8419c836b00a601441c4885f06360a7cbd3423f84fe217a0e3c38d10d2209cad9885e801f0dac02d800f2c0e206c2a38c8d2e320e140e3891712762324b208984838f0e340e382c51292243a0e3c23f0b3617c43af81c7107224847ec88be847f019c03289b913b64bdc11f88da838f0aa42f8875f0cbe59049d188371062234446a833d11bd003e0dd898f00b60e3402780552a36071c8468e8103a627fc42980c5008a01444738235050a08e420b903722da415c09787f52b36003c39a441793fe181c02780c5088e40e44fb438d809e031402a80532192110486541bb86d6016c02a804f0376546c1d488471086265437b8985071a1d7c4c5438da716255c417897a83771afc02d81bb2716005c1c686bf002e11421acc98106b2262a0ddc0550d7e0dac02883a91086497c0dd8417071a25744db89af0a2a10b42a58001098211ac21889572e9a258a218d2eb0861105e0dd8787131605240dd878723d625c41b5805b0046105c28789010792584220bc60b13a24dfc4d441bb86d60ea442186f724be016c03380650376105c3af92f7130a5d344ce437f80aa0dfa20bc14900aa0dac1d488430dee143c1bfc75f22ee26e498189ec8377016c35f86a506fe013c06280550046152ca8b84910a3e0f2482f9177230610f48b2405b80b61ba420b86dd037611461bf836b0a420c361f4830d10860ea69579293130d0c3637b830d1006227a186c6f70cc21a9c186437f86fe144c47e437f86d61484033806506fe0ea42a988d9098e221c439866110de4a349d28986875314842a284510752261c4de89a112da1f2c4f64451931e270c4d689790f9627da1d4d2af267621244ce8969130a349c4dc437f93d227742628da70cc249f20ddc05b082e1b740dd845684c70aec46941bb80b61ba420b86dd08a2019c03281ff0a4215140dd8263130e4abc42186f70751098e22c883123364abc92789bc8377016c03386e900ca105c36e845103fe1514272826303760154029804f00a227fc4e1898f07a6223c86390331fba45a482a828901721f7a131c06700ca07fc0f4852108ae1514289826313d225e44c78b2313ed098e131837f12f6264c482895a84c7198423089dd04c62592230cee112fe172c59189b888af148422b846107d3275c1f4898e88c34abc42186f708b31d7c401812688af27344c389a12d8622ba228c52108a2019c032888711024abc42186f71006216a228c5212f42055c0b3816508a227fc8dc82c488a3055c290843513ae254ca3988e6886b46e495787f3128510b64d6895b134224fc44f8653132d081600e80231c96081220bc6e900b61b8c36e838d9352281c4fd867113ca14841c689bf085a262cc1d89d10a8a105a216c52113f64abc42387af12e227cc286898a871b4abc42292cf09923a444c543598d4e25ea186d37d114d016eb0386e3071a016c18686e906b210b421a974506fd10b629789e90922019c02a804f09c610b44d643598dd21b8c02d830d071a0d644f4852507d326b480f89f686b31b8c02d830d071a11444c993ad0ce226f2186c38d0dd226a450389e5061a5c0cc1d89bf0fce19d4c508db506b224b2186cd13140d016e37183e913a20e3402a804f1352115c4f2805b0619115e207888487d30fa422b98ad132d115e1f486e308ae13144cb840f10e5115e1c68055009e0c342ab806700aa013c02889ad132e264c271852d0a263f9425f895b093a45aa1f4c6e3071a019c02a804f07d2155c186805b13ae14b422889b109c610b2228c6890d91016e0118513079262b402d852d0a52270a02dc0670aae138c02a804f00a23f9402d84c90332063472d43e98dc60e341f489e9138a62b44da924f10861bdc93c89652e22) (ReplayFast.packedGroup 6 0x8c01c805b0042277448686c7137a3d1c4e640218046007402d82a30cc6008202dc603120500e600e802310c6198c1518881004319c4b13401d8376007401085e10bbe38c40074021803a00e40118021129e243c461927f008f210c02388928043008433a82a928da53544714021925a248c45f86c70ffa24842fb89f11225007601c801d0042099a023c6f7100500e6005803927e20dac032836100461afc007846912be5894a6692990a420ea45f788430dee2d0435888cd123626844bd9231132500e600580230d7e013c02880390a423d0c6fc907503be07a43ca88dd114d00e6011800b27e20dac1b086bf0752210c92f944506b211ac18692b513a1002e005807b007214ec0234039801601ec0ab8023007221dc0b2853f1302250c4d8837130fe016a01cc00f001601ec2b8856b0aea14840ab802300ce019401c8f750d46018443a88712c461f9c0c19429044a22120c1c05500a223e41b58375040a219201cc00f001601ec2b5857503a6059429f80230072008c1b8915080f7060c0b28167001614840ab8023032606e403d89432372274203dc52100f6253c21a82c480f70dc46da87e700f506e64e2894509de27920c9c9af032625720c1c00b00461afc2a880478a42055c01184f702e221a48dc89af1109002e007806700ca0154028800b03d206040c38047030606e40c281ff0986162c0308874830701540278051030640148a7902d22863f4403980b301be04b4250844b28ca0292023c02311de059435f804586ee0d4a01cc93b1a262502005c023001623bc00580230d7e00e443b8171008e0e3c0224047801e0194287851308d1011602a804f229e450c7e8844b10e100e60058157004600e40bb962910e500e602a80510072585c43a4039804619cc23894f910e1002e011805500a259ac0b3816506d6002c280894309862504339847129f224ea005d66b02ce055c005819312ba0dac011800f00aa0144023821b0af6130c0228038808f0dac4e888d5068618c431e936e801759ac011800b135e08a410d89c513a2011c8dc4229935e4b1c41e878f0fce008c007846300f62744a17896280f7588c03d40478a5a2602005d66b06d6008c0078053009e014402d8047043609241348229219e40fc7f49097025e002c31690fa845308a401142698492008c007866f04d2149c9c388fa84d3014c0278051219e40fc7f49097025e002c31590fa8493008c33a82a9068e173c27682298a66149c4c1421b86d613bc4f296291351016e40b88a6808f155c02d8023009e01440629099231a410405a8533025e07bc3a19315008e57f203dc4ef1315016e011800f00aa01442c284c3008a205c45140458ce6206201cc4ef137d008e01186e9001e016c4ff803913d2008c032898f08d21b8c503807b315a144c022407b931e275c29283e88073016c45c8065001e008c02d89ff0dc6281c234898f0a4227a422985f90676131c01c851311b2011202dc6dd0047008c03d805a816f42fc17d910480f7323469a853d001e118c3c3888510e2220443b885f10b621bc43a86950c0e167412b85fb2205016e0118787001e008c03d85710ad6016c03089c280f7281c03d89ad0046019c0328055009e01440628887081e077c4eb815729da25e428c898f22ee112c8c6407b8046019c03281f5110d016e03380650a7e221a022c9ad13d201544e198a707a613248b74023801e114c032805b0d3e011423486110bfe144c20f851d0bda095403d881b10ee086c34c8023135226844bd899d0ebe181c1fc85f124d1008e30886cf0a4202dc229807b10361d9c01140b793ca08a44c1407b8c221b3c2908889314e153406e97190bca01ec05b8229938a276c80f84c4816f02dc114901f0de613244dc4229932626844ce893f123611c433b908e816f01544cb89cd136226042648e92808b01144d7898b110a01ee4fd805500a65c6440d89bf07a6007c8644045808a01ec40d817680f7015402289b513ba62d44c14045801e01ec11498a713264624269805522ee46241f3805321a226f42d7859d10a21a5402780c5008a25fc3158447000e26e41bf80b704fe092c38185f12fda09a441c422993d64a8440d852110ee21c4439901f10f901ee24898a700c301540288d7280b726b44f4805b13ae018450389f70ebe20c494b9703131d0186007806500c214742344061804219bc45c822b121627dc11090b280b7003c033806508d2221c28989e92776270c4d698a72599007e00f88e28073281c4d6898f1fae275a011c54910e1007e4fd82391259003e0078285003e222419e898e803f003c4448285131e0a14007805b00aa008c02780c5229245141f2801f200e0184205807b0792450200fc039058e003c02d914900aa45141f2804f018a02e402990c300a240c400f828500ce01940228037124e04b400d91530e461ca498a87a7254e515422f845d049241445db91512fda13dc97b4039801e016c8a4801f050a00e2030c0b908ba1ef43df931525b65154af7905103123e8a01cc023045242ac01c83c7228100e602990c3049200e402a9145009e03140289031008a0e9403097a3200d01ee20a915103463e8a030c3e5017204b43ac8061262e19843d4928d07ad007e142800f00b6019c02a8053008a007c011804f00a203144c585fd2ef622240868229078e)))) (q (q (ReplayFast.packedGroup 6 0x2ea45d686dd282e4e2c5dc4501a6c2289a27fcc9b0a5a324a27ec66526c6121a277c03d1aed0c2e18580a289db470c6da44e78a4e14cc6a342a788de167433892af24ae21144218933126e3074850925f054a0a9ca048c2509d1135e3368e2689a71154305801e899f1a5cb7644c18286536225fc37106ee2eb2255c16700f9127e0b38f4689031204308849f14f61b74b8d449f89021b746aa8c95177e12043088d41093e207cb338a7a893f1d4440586fd25562caa240cbbf1ab2120424f8d5489430d8419e449f8c1219c41bb8d57248a210c37b8803165512065df8d591aaa19c437185fd09021bd40db832112aa2caa240c491007911e633682b50376619221cc25b0ef5062e23c818b0872372a0c5c479031612046268dc91a1a22241b58dc50be258d45ef4481890211e46e4818b1a1a1b746e2865f16965b2c65a849bae3208da240c4811b9611e421ccdc91696062c21c8d0c88f3062c686849b1b960dc423c8367189a2d2cb1992c7109649ec6e3449b893e2a7223cc4a10316343423c8b4b090210e46e5448189362a7223ccb4b031634342fc84ab08f21b7424044ab8ebe371223cc4791b9512864ae8dc8890325746e48dc50cbe581c0c58d0d30ee5b2c6268cb50e2a29cc2559410831712044ae8b4b1b92062c2508bdf052a0ad42fc82570902372c1bb84a38b7a200a0c5cc4d09463724331818b17bd128e1108dc489435c1454e448197be12846e5860d06ca0d846e48c4d16960a54ad18cb509022a72250c889070a2a7224dc6e10935127e30886d910365c6c24d9607111203743e1449b8c225c6c40d85410da60e143e144998c6e18c4a7544858cc65372240d1c11062466c8f098911a1a4a0c74244798ffa2f7a230c2a305dd116638485bf04f1115e154833e88a30a54ac4444d8ade0022182c7092581070e36b8aa330e229040e18a571e4228b2170c0eb2dfd070e52086d703862a2c54e85250dae070c54e8a8b0cd61a7c44485fd05c206dc3c783050fce11ac95a42e1af0a29a4ad38a2c8017002c170423b801608ea188c00b0621111e005858e8883002c54f443580161f4a03ec00b00f910c60058e62885b002c3d640098016002220bc00b0bcd103e0058e78881b002c8f84403801656ba1ffc00b27e50fa6005925284df002c13743d78016219a1e7c00b118d0ea60058402874b002cb87438d80160ffa0b7c00b02dd0e26005938e86ff002c730435b801624221acc00b10190d4e00593b2869f002c9cb43478016479219ec00b26e50c36005937085ff002c9ac42fb80164d52179c00b25090b460059346850b002c9a2426980164d0a133c00b267d098e005933c8493002c99a422980164c12112c00b265d01ae005806a8447002c179421b8016496a102c00b25e507fe00592e88377002c96b41b98016272a0c1c00b2219031600592a480f7002c3cd406f80164962033c00b23250196005920480c3002c8784031801600c202dc00b00dd014687b9092808f1b74023404fa28e0d3c841404786c2002c15a866d058e1a7c0278047092214f440d92a112c238cc97485210da25a2c968862b07fe06340bb805100a9014e029903c80a30144a1d805280ab11347fa4053a03a157c81d4051a02650ec81e404f8c2217fcbf2862f08ca002c15a866d0d3e581c44489ab23e21b4497980dc808f002c4448385002e581c4d592f30a9a581a022c4cf03d6158a011c36f06da2e6a00ec6110bd9003ebba85608017011400e800b00a6003c01181f510e9008e02780511cb5003e007800b003a01140298047137e264c011804f00a214842bb88750a7607744d8836b12fe182cc074053808e0074011800f00b6014c29085710a7e15ac29b887310ee21c444283f9303e3e040c14053809e003c00e805b018a01142ab800b00aa014426185870af6417c84c8eb32081011e00e800f00a6011c02dc5850aea1b22029c01d008a002c0078047009e01442c585751cb5011e2fe8cf500390116007801d008a008c0238535003a003c02d98ab00a5016e0118047003a0144005804f00b6077c92788430dee21cc00786e708c6221493c886e80b7008c0238535003a003c2c3858b00a70154028918b208645e2023c01d0016011c1e7804f00a2077c4384047803a003c022c5750ae215ac03040399cda06aa00fd1dd0d81007600f801c804357a44d7401f801e0194b868468803b0074010801f13f6011401c8022808b008444240398ce2241c471975d108646ecad3805b129d007e0108023125a0dd400e890713f649ec42289d9003e628a010c01d0042008c01c890311d60dd499d88fe8073008c00e802100720114007800b08a601943318047125218143388469122e14b441693b7124216fc289921929d22472023c0230cea0dd432a8053008e53ec3058986808f0c8c1508663108a210c3b989d90dee51a4168830312de4704a0b875f008d014e1ba865506460a8433a86630c0a49ec99d97351dee2114421877313b21bdca3482d112de505c023c24f0402088a022c8fb1246277446b966d1d9640ba01cc021004600e433188650cea0dd444086052e6a216a01cc01d10c50086010803900461afc029805b008a011c93d405b8702098a029c023004200e4338802300a6014443482bb0636217c190895510b500e6162826307022202010c01d0016) (q (ReplayFast.packedGroup 6 0x4fe209fc1d7220a44d409f83e7006a013418992a70e52049482780a70382522c801965509220c1a189c1d706150c1e89a83e7009a00d4882813f28610a2e7cf8289833a44e20ebc0a703823cdc1834145851219b4743871b0eaa3b5c11690a6824b15ac0534121a24a5cdc14540a7a102029c09281d726820c4c090911f028a1682189d105210204940eb934105030e6431590e083af051c0928557014e138a092c125224e029c1f041cd8732001a092c281220a04940e6904f03ae400c8408135028e167c0f78743262a53fc89795ad00b60e647e780cb21c10a06347812483af029ca858340824b029c8409135027a04940a096552a163e34ad081d7223e413c7e788a1051242fc1878924824b44d41f39081009a029c2cf8125024244e4840859f226a04f40539895209e07bc3a19315223e0c4c0eb8fcf2b5a0a0422e912e8627029c0bb850f30ba1552092c12506174414128858e824b44d48018037210204f4aed40a7a102167c24884b3097644d4893813d009a0f9c0929003006e029c882830b0b4e3e7c2d8839921c244e42d985d1062613543eb83292acd17461e597368b1f163c85345b3a00644d41f3840b0b665cdc213912f190a478c7e745b3827a38e426a45b1a68216be31593328b4f049480184b3226a12ec89383e70922169c2ab93412272064482780e12906558cb9b45a7a00644d41f384912272169cb9b842f07950c2e053830a8b4f4c9c0708191209d125e0c89138814f3cdc18380a7096644d425d912707ce4204248859f0a7e041c89c949b2681029e25991350976449c1f390810922167c05381d9223e041c1cb934108bb117487040a789663cdc45e84972682029c0a290810eba447c2d0c39700d6438224bd081096644d40928f9f027a06a43ae938d2706447c1878fcf092e42fa092c4b71e6e039c17381248b3f02ec05a8f9f2bc23f3a092c14101ce12dc79b830b024a1666656922686170764826402b848647d48c7802b061659c2101c55b07ce080a2c7d105049a162e8c790be8b13471c893458584a2576a06ac5732a9501ee8978f9f029e03543d090eb2c2601ec8939125226a10542d090030aff066489c4575ab763f3a2b7d04f0ad7061c89c45518bc6314229cc5872a9514de0a880d700b513f603c86ea892f0a24a64445d81b201a2221c0c320c504c60da81308143112c05040ff81fe37621dfc52d003e18c49d243a7865607ac1ce4311a48a437c36042d5856a0c42152c47d00610a361b8825b28e109de04a801704e70254b8680ff04e609dc6248db723822d1a13bc0ff04e61d7c1fc80ff08de166c34c8e1b063a1f945bf85f523be3032139c46f10624a5c1398e1b063a36da139c273168e20c494b970316e509ce41892971072166c13983f92e062664601427390720e84624964317b5087e34c827281ff087c07f8d1718ae199c2f882a317ce0dbcbd340ff81fe315a12cc0752fe5004e0099572843f03f46ef40ff96aa26dc6ef91c110720e84b218be6812b14dc04a80ff1bbe0ccc5aa40ff812a03f64db8882812b03f404a853709ca03fc0b08d8081ff17f4373828d043d03f604a853701fa03fc2418e731b0226dc10fcb3910f633e207fc537043e26dc59c82d519f103f604a82591aee14dc4b9897708de199c59c85f504421b6c27e87f70ffe20041df83bb252e1bec3e687612e0613a424585cf07fa03fc07e85630ac2030c22e870f0f821efc37892db054a167cae3824b04ed09666bb85251a95087e6c097ed04422ce2010c6e3135e257401081a52fe9025623785370cce166c34c83f5078217cc79197fd105e270404a87f70ffe0fb42ac92970f9a59f47a2855100ea03f410f89e704b21f6c39f84d9092e63640ae421f8a6e20bc3ff87cd1e8a03f479187f7252e59f403a83c108de199c2a887a3106e5ff44e083f5012a156422983ed098e148405f80350be6166c34c821f0886470429c8a0504b21c5c39f83a68a731b9c9cc4443905e1ffc3e68f230fee4a5cb3e846f0cce15444e083f5012a0fb405f80352ade1c4445b8704843f0f0429b821f045a0f2c37490ae874f4a5cb3e83f50d3215aa12cc0bf006a1e9c389845f012e110c21f9271074e096400945378b361a6461d8c5707ea17cc5ad846f0a6e155c29c8f23105e270404a80bf0fee1ffc1f692970f9a59f47a2855100ea0384b5e87230e521ce43d38713012e117c2b5c44302ba096c938455188de0f047a28139090d14e6bfe8c568a6f30ec62b8c7311da31221c9c25b05460f0472f8807134a1fdc1c9975e8a2f19d4879421d86d60872288c52702ed142e53a96070dba15042a497190a8e34c41538d291a0e347c64782c504724bea281c56f0ad210b2280d3d714d10a9e5d68503175e142c5d98a270a022eec2888bb92f9a1b8c5d88527054d14462808bbb144e140c5d78bab0a222ea49dd882d176114462858bb3064e0f045da45038a221b8c5dc8bad0a162ecc2808bbb0a0614ac418919b3151144656b850b176614045dd852b054e2ee42858bb30a022eec2958673306a467a153c50117764e2c4d798710a2a0b145d68bb10c0a0a9a285c50b0f0e2ee2285ca270a0205245d78bab1776493c42186f7175a5d1493c8bb12a462ea2281c66126fa2b5a280cbab0a022ecc6468a268a0314045d88bad2e061f9c41d8bb511da) (ReplayFast.packedGroup 6 0x4872053c0a7000a028405a809b01e6165426240f38136001405380cd01e6164428c94632c3606a2079c0b501421312077c00501cf02a4840409b8d1e0014840910502760e648708147000a4204053913b00d62d3c1c4912f1f9e3e7c039809a816b00340029081014e02d489d40a1801a001484080a72276028405ac55d0ab644bc89c9135028e524a050c0a1226a001484080a9028e1a3c882813b073207bc8708743169e0e2498a80f31f3d02860029081027a131c0068059014e44ec05a97372272471c89383e7092a39a43ea87db0f4a1e9c1ea83a3291a028489740b59f1a01e6a089226801b3cdc03c800d224e12e407780b52e6e489c073866d02130b9c34840b5814e44ec002908100f244d42ad80b5098903ce02c857481df003489384b9014e44ec002908100f244d42ad849100b23cdc079840b021244bc2148427035e06cc07782e70cb9042609e80c308b503ce098800d800a420403c9135027a029c89d855b092201641f384d90faa1f5c3d292db1c560f5489283a3001a03cc89783c92102102c21496591f3d03ce248805900f244d41f38005210204f4053913b0ab613643ed87a70143030c22f4079800a4204053913b00f202842ae912f028e0014840868f00d64cb203cc00521023cdc09d813500f24414801812306110286079912f028e016400290810212413c1ef80a0821302d40bb8059000a42040e48fcf227206340c8834c81e7124425a8109224d02d6002908101e6400c09a80a7016a165425a9127225e155c248810987ca01640029081014e44ec221874b0e86102c3d295ed2b8644941d183c881e702d489780a7000a165425a912707ca013425790810186164c2ab8f3701ce021417392270346048c88282df1f3e01e485380350b0902d600280a7020e110408d822880f3051c00290811e6e04ec09a91050212400a02cc0a7227601e405a8059024a050425a857b026e449c2258fcf039203ca0a0c005210202a403c8059092202d42ab80a7226a4deca7a91252e6e0fac989413780f2049402c80b5014e44ec25a857b224e112c7e7947726da06c2092c059016a0014053913b225e165421f84b5224d016605a8005014e44ec02c81372cde0494016912f07b610fc89341378b22143cc2f8bd4824b01e40028059016a56a42bd81ac80b3029c89d805903923f3c22583e1224d041e2bd913880b302d42ab8005210201e480180a72276413c070805901524874079857b2e6e06a428c91c728c6449c2258fce81e700140d64059800a02d4053913b1e6e44bc2ca843f088a449c7e783db00b207541d8911f02ea249205ac0792006001484080a7227602d408380f3209e06a40d680e1293644bc061843f088a48748938fcf238e031cb1e973681e702d407980a70396059c3699044820f02d40029081014e44ec2ad93e5226903ce05a8079000a4204053913b02ee15742ad912f227244d4a4d95a9035102d60029081014e44ec05a80f3226a156c0bb40f3816a029c89d84b5224e10fc225912f26ae3f3a05ac079000a4204053913b024602d42ae855b225e44e489a949b024a2c847e740b58246046403c80a72276131405a84b5024a449c7e7843f25ca44ba05ad7372272468489d9127097a10fc23b948d225d02a605d80b51f3e3dcc7e740a581860fb408340798282039c0029081014e44ec79b92270cda01e489a94111f1a1a4417384b9224e080c058805a80f3489c0a080a722763cdc03c9127087e112c89780a1a5ca3f3a03cc4b507b601641d88cac808706f405640058afe010c03c80a7000a15bc89a90030272124489783ed2276156426c87d725b6038489c9327033a5cdc7cf8793081653d203cc043226a035c03c80a1209e44e405481992006075c09c80e1098a040c39380a5026d02a603c84c0814b029c89d81bd030a3f3a050c079036a1302002c143000a01e62c09138800b050c0219135014259548018139006e50fc17b950f01e6397482780a722763cdc897858d07da02a40028fcf00f202e422280a50e361c140ce830b1f3e20cc61a830f223e051485f40a98142543c054943e828702840219135014e44ec0a1912f0ab205da0a1c4c1014339748278043226a029c89d81bd037e3f3c88f857f227207d4050912f01ae075c80180e1226a04e4081872705123e7c0c2814283af5274b9b418580f21c6c39e95bb0a4a057a0a1c0b32006038403c81430e361cf4ac8836f02b9050e89a900302721c9c98c81032e6e109c7348131ab96449a050c55907da02e422294550e421f1422f40438086015e2be91388087015c0218131209e050c25a91270922029c89d912f07ca06140de8fcf017256b421e80a10e3244941d192db227206747cf95e30791061602193211e6e03c209bc19d1f3d010e0a181230086050c0918185028612bc25a912702463e7c2b5904f03ae400c0bb83e500ea3cdc09b81758d0e30d209bc035220a0c2c09b81752b823f3a0c2c185225d075e0a181231e6e0212054c0c90151050e0a184e2824b029c89d844b00b2449a053c0a7024a15cc259954a824b029c0e0812503ae3e7c05f912f0aee1302092c1251f3e075e14480a6824b029c0a181c1024a449cafa802d290d04fe8e39736824b04948278075006a075c8829135014e050c0e095991e6e0c4c76f87110132102c09f85d10b32))) (q (ReplayFast.packedGroup 6 0x2cc6f391290ce62fe4c348847108a26543e4941118d2381c3338ee30782501c1648eac816702a4287851b0a7e2aea054c6bf0a1e02a40a485548153113428d85190a4214fc74480a91b7e46dc3f3884930522fc2054c3f52f724e6a053c369000901862798060814362e42cb8176813741ec8b083e322e502665a0973f0d59024634d907080f71a8c20e4071867247e2031c6190419017e2ed855080bb072c02e4059a82e498202bc6992205012671082771c1d01062ff8432806f30e467b9061179100d68a1914b205a401489e8483012100b6293984a80330004348400d83560b8c0d740058032039c0168005001a437401b8fcf038a577c01a4037803202cc145403580323e7c05f9357225d003600c80b1005a0014815800d20061d4c89c9737033a3e7c05f912f0b02527200cc02d226a0014815800d2006037c00c80571f9e01648979341227200d42648187033a413c7cf848f0e621cd496d871d0f261154add4035800a40ac006900301be04b4081802d226a00148158059225e0fb40069003025a00dc0248729254e00d48828105049a162c8534035800a40ac024800d200600dc096802d226a016489783ed0e524a9c391872f008212748938491003244e49a08035000e092c85f8ed90489016602f912700b212441f0405f805a44d4002902b093a0166020802d226a00348019737090644e42138c9080af00b489a801900ae44ec2ac912f019a156c840800521ba40ac006900301be04b401b8049091e1cc439a872500b2018c9534059805a44d4002902b001a400c06f812d09a2040a02bc019005a44d40069003000a40ac02b84cd09a21d4a02bc019005a015c8938059225e4d040e280c9005a44d4002902b001a400cbb69477005201c47cf812100be018e185814f00b5017e01b96192ba501660169135000a40ac24e80cd0aae00b40069003000a017c81540578032155c016800d20060014815805700b24d04066805f88d244e421397370ea501660e280ac80af155c0169135000a40ac006900301be04b424884c9238e449408187290e261e8402b912f2682577c0e2976d1f3e01c4ae34057819a0f6c23483a30816217200cc02d226a015c89383e7001a400c00c80052056037c5574057805a44d400690030032010489c9737000a40acae5840b084e10bc8978f9f07da015c02c904f00be1c44af7984f1f9d017e0169135000a40ac0069003025a455a02cc0df2b8a4bfc2474057801a00b40209737226a44e4ae58427225e02948404041800a40ac0068753200500660169135000a40ac006900301be04b40248491093a449c02081030e52015cac9801880af0014815800d2006037c096804102061cb43ee802d226a017c26d4041805a44d4002902b093a449c248800d027d00b6002902b001a400c096802d0aae015c84080a900b207bc3a187450e5e1c94abb801b064a010202cc02d00ae42040548557000a40ac0069003025a00dc02495db00b2041c8974059805a015c84080a90aae0014815800d200604b41f2912703de1d0c39788232aee124402c405780ae00b2020c68f220900d60ce807a805b0014815800d200600b4aa584910d1e50ec163800d045a018a016d139006a413c016912f210206447cf804109ee1a3c4929333223e3c940e98fcf0a9a0014815800d2006037c09684910962044c893873507ca0842020c02d225e0014815800d200604b489d855d088605dc51d87431f9e1cbc0e788232aee447c24882f9008100d60068157035242040069003005a44bc06180052056037c09680350922044c98887350aba1c7489d84b1224e56b47e780c707fd00d68f495e7053a4cca016c00d005a44e401a81e900f3526c0d44041abce441201ac537210100b62b5802d0922420401a8041092e3e7a020c40b000a40ac006900301be04b4089873125b602ecaf780991f9e01c4a4b4035805a1244002902b001a400c06f812d02261cd438e873125b6420424b8f9f017600d4b058fce806b01cc7438097052a11a406c90e0805b44e40c395e70b5d00362bf800c8033471c892400d808200148159081001a413c00c85570152566c17b85032271006684080410a4201e4006904f2272068c7cf8035226a4d04002902b1e6e0064248849d224e0f6c01683b105ce0a04882401980ea0014815812f26a251fc39884e525b6222c2058018806b01d405d8035000a40ac0719135025e0124262921b296e391cacd81ef0926132c04d87432bb6449439c84110772057c0ae86eb09d2096c15482310432081a04dd135000a40ac248849d0b1101e602080790ad244e203cc0052056420403c9139031a068c827823d1f3d01e689c814d09c64204002902b031a413c0718041029a045489384c70a4204bc24893510e621cd40d192db0e761e7c7cf8075111655c4a3f815d081617ec12d83cb224a38ac16d892b2a865faa020d081000a40ac89d80410aae15742ad912f227244d40c6814d09c6413c248946726a2068c7e787311f3e033496d888b08162b92020d0812276010489c80052056063482781a31f3e02ec72388b32b361244893805985ee0014815868f048a02da020c00521ba44d48408005205604bc0209351209e00360c69138800b00340028f8d013601e2002c0ef20060014840809b226a04f405a80a100b2029c7e797670dda) (q (ReplayFast.packedGroup 6 0x1aaa0d8c5f906de09744019291107220c441e81eb074247843cc827904ea5aecbcb8989073601d4158825102be0cb43c28740835f1674c3d414f833a03dc0a78789135e148467982c50bf60a9c28a859d0c12095c6888d25282659da0a7c6d7029d067636b82c70672067486b9352833b096c36b89af0f122224290836b2a3214543c787e7033a5c640508323035e0c046bc8dd5236e38120d7cbc717c646dc5fb419d956e2a0c8db8aa083131674303821e830b1b8c2fe92f1036d05fec3a884682fb0dec96f91bd0ff105d62ce8605282505b634b919b27be1d3a0b5d75d054d057694c8abc829f0d94002414b8b9a1e2ca8c414586e20ddc15341439f36442a0a0c6ff17f504fec328390826f0dc43c841358dd202da098c2b305b104be33b80f8825b1a541f8926924f100fe1fa846f0cc200fc3548157107220dc3d787c908365bac24540f58cb20af407a82fa824b3c74880839721a9048633682dc81c7476c071411b824e09dc5b54111982e135a083c46d010103a6295852d179d02ce20380308143007c66f80a1198602cc67086110db2599c52f40b394be028466180b302923352059c01f19be028466197cd199a149c371938b19ba3274a268cb8803f02cc67080a11986052400f40b394be0284bff8cc2803f007c66a40a18166337c05080e9003e3382074ccb90166337c33080a1099203a452f8cab274a3274b898ccd1682445a074c0a10a5232aa059ccdd0cee16744d786e30bfa0284bbd85150a3a26dc65c8c15199a3274645866905464e4a050ccd514be02842a08ce1195614ec6898ccc814333540508ccd14be02cc6468ce0816702cc3c38cde81675d1465c40a199aa297c28797112d6232ac64e864b0d6a34d466f8ce101425e6a00fccab003e20b4666401f995602cc64585570d7e05c405080e9193a007c4af40e98a5a4d7cbcd88311986466c949836b05e6297a059c0e9193a028405940e994be007c3638ccc8167025465540a18cc232e204ac951050d007e0b384012e22144c9dd93cb197232ac2908cc308d6198430586730992039c243801f0bfe5a7a047c6130c3a17b202ec5fb235500ae0159657010a00ac02e862f0bfe0ad44ac835d27c602dc0b281710a3e028202ec08500560ad44ac835d242e0174a08816523d901760428959242e0ad41ae86110d461a3c74182ed02ca0174083402b823600ac15a93e3010a1a8c047835d297e176c2f58265053a0344a4782ed0d1e38a405b8125035d023e08d802b010a0ad40b2810b031a0624059808f0a0a0e4490b952d291e0bb434781110129023e08d802b02e203a433686a3111217741aa847f076638ba015c2b50cda1a8c5ae865b037607fc23b802b008e023c717402b844619b415a81ff0d460594090839100560cc45e04061856a05f433686a306ba52fc2f580610cb50496030812a8237046c30881250d9e011ca2993e30366015c80c4125856a4804a47835c8237046ca2981a882370ad4900811b291e485a090d4110721046e0b29248822b147c02b985e822709940184085810a041619a810b1d0502363139410810b0ad433686a3010a06ec0ff8b5d0cb611dc1d286a302da10247184085820a581c11483a512ba021415a811306620454a6c808d2ce9045608981052c0e08a41d2895d010a0fa428f84030751044e082960704520e944ae8085056a3a0c176805b01ae0ea408983e90a3d044eb2a81078a0a089c1c8952c820b08a415a866d0d46040c102865a8207152c06e8888810b0ad4042868f2419021608186a3056a021433680eb0cb60414083938902e2044c47b96070a0a0e42089d6691c61041e15a814d0cda09941aa81bb020e14e4a4984631cda06ba082c14d242e54b413284310452138a081c105056a0594083810301a607cc0d44107829a0b4427141058d46161c2bd846330ca05940d785db0bc618d2081c3cf241903de36b938a81e711b441483d3099247ba077c837108a4ec2073c7c70f92466c41b93b081c75b7c53b40df8d1e000a064c165035d02560c6816d08620ea2046c3a902e2147a00ec69f003901a62d18ad0806b02546bd40038006053c0fe805a80071ba405b8467030610b400b80df0c2a187c12380c90dd202dc2338183002e1a1430a861f08820f3c1238149011a226401a806902fe03dc0018e2880d305c42aa89610d9a4c942ee40358dd202dc00b8467030610b406f83cb00d205241f08441191a074c01a8165052d037e374814b01be08a405b40df8dd2052c0cc93a100b5032631a81aa800705ac0b882130005031e1e580d12c21030e11f8fd281771e1c05d40bf852e4d9a05dc57d001215a4b0384c7002e02fc28780bb1c1e377c6c093911c4102ee0a48017098e15f400480bf0a1e030c26386730176062c6ed80f91b1502ee89484c701764f6c6a48daf27223682061cde70dea36fc9c88df2817f02fc2be80090292143c6f140bf8afa00242b49607029237ec28792f91c1d02ee7058e1d272235f205bc59700ae165205ac67308e24ebc41886ad0b7216fc9cd40a985460b3a02bc56d0a06146428d850f089a02a4682853d15762a1c30894270a162b242cd85f3146e2a5c12e860f00ae2ac2059d655285a06a2054c44d0152146c2b685690a06143ca0880488153113428780a903161a5c28185690a3614642b685211ada) (ReplayFast.packedGroup 6 0x19845834169801e2c4c588882d160905560078b13162219cc0b48155162505a65859817160d007e582800f16122c445a0801f0cbe445c5859361141905565828b07001e2c4492788490df6210c37b88450f9214ac33091550d624734c018b030bde114c1db840126ed053e0078b11050e4eec581414bb01e2c1a053c00f014d03f60078ad081e71bd45948ad9166a2c0c9188b38807b33242918cd2802b3e340ee400fae1a00f400786d7002a206c0938a11002a285401e8015261a42b450c400f802a003c9868b57007a1b645a4938b024e42b437a403d81e600540078f7b15ea00f43c3930d16ea25741b28211163503ce01e8015261a1e1c33580f316c626bc4db895d0dc6147458e8367000200645b38b2f03160dc457b812707960c8436583c122c2157c50e40f786565a42079c03d002a03cc7bd8787098a11bc34b8af90cd226bc4db851d163e2dbc0938b3105461674338967a81e700f4079852701ee00547bd80fd0c022c641068af281fb120400a89b712ba06140008b5116323d5c1b883ae81e703dc01e801501e603f4941814508de149c6da8c5f0fce210cb8184e92376173c9418af12a322c5a07ec46f0a4e005407e83711b6a317c3f3884309d246ec2e7951908ae2baa07ec01501fa50ac0a586011602488c576414b9606488c57740fd802a0ddc32740f3807a005407e94a301e62c54594837102371064b8140fd86c60b5207bc015142a00549868a19007a00543c3817701ee28440aa942a81ef1e1c28894a30c02282c5078461141100f600a930d1ef6046a00acf7b002a00f407b80fc81f3438cbcb40f7802a003c4db80f71a1622241208dbd06d605a462540f7802a1e1c26286d71036070a01ec015007a4c340c585271ef603dc986818b06e25dc41b8825b261a062c19f8643135e3d5c28e848081ef26dc60f82c51a2205fc95740a984b60dc47ab8c5f0c8651aa01ec0150f0e131200ad70d002900861f983f714f9005600a800f136e1b8c98685fd2ef626bc1e5895d034a064c01e8c31184229146338c5918ca17ec1e0825b1036000463583712eb60084829900907ee3baa01ec03d10f64c340ce8e09026e381201ed30d19de34941e08221045a42ba00ac9b7002a02a4079803d1ef609dc69c803d1ef609dc05480150bf6096c70f81891b6103ce0a2942a8153005401e878701523dec6118d2d1cbe20043b0820681530fd423786991ef608c41b8825b0bf61e1c0548c6d18de166c41786050e1502a612d866902d20a8c4cd8e10807b00540078f7b215a03e436b90ad18ba206c52440158f0e005401e8f7b186500f64db801508de02a401e85271ef6307412d837130de094cb8184e9074248ac2df85c708a22e0a054c015001e1e1c2e586d71ef6206c51e403d802a3dec61d403582ae087200ac9b70cd20b1c2378015054600f407980350152597c6bc40f38ff60dac11f40a98a4e48ea01ec7871ae221ec00ac2c50f0e33c400a814f19f219c4c1d8ce8802b25ac153400f8152003c01e869908e203cc111823d0db203dc4db888906d6052c10c8169002a3204b8c8a64802b4da400a87e4829726dc054800f007a03cc111823d01ee199c0a5848116a206bc58c414b8152003c079823d11120dac4db803d044603dc23885232ffa2cd458a867705461fb40a5423d84460b1c13b803c8447088c07c970d1af5088e1118126835f0a8c0d74223829e088a00ac5fb058a00541534223807a1a649b487e31c3e26dc69c82a3059e376210cc59b043103e60a7812681e73dec079970d0152003c07c803c828309dc63c40f98992050461b867701f230aa0a0c4c90a464e4463a88c5188903ce054800f007a5c342408f7b26d21f943dc8c3d1052314a01ed30d007a528c07980f718d503ce986860127161b5c5b58e09028234aa01ec6e3007a088c986960730e2319c2908c31031619dc0798c40844700f498689b711120dac0c5822319de2cbc0b48d68844711b426482230d360a8c11e823f82d2053a11ec46d09924c340938b670cee204201ed30d30e231ac9868d6f261a2dac1638e09136e34ac1c98882801f26dc00780a90ce600f40b58f7b1086497c2958491261a08f4610403d801e02a4339852b09220dc4362884324be00f411ec47125d608f201ec6730a560dc436288450f9219ac248930d0bfa1b8c9a6977b007a31949ba818a801f02a4007823f136e4c340c5852b08e24bac3f381451b6908fe248823c801f1244007823dae1a00f2007d22f08da1324339852b044619a49c8889d27025d6492b800f275e049c1cb8413082a17249404223936e4c3458e8e551a4902a6248930d0f0e19ac2628f7b04461b8c4db934d09de08f40548b631bfa0e4c69140a989221e1c2628f7b044608c44db866b0dc64d34277823d0d2e14c41bc97fd0fc634b40548e10847b4c343c38c6318da2d94bfe4231a61a1e1c70182771c29088e3c385d8843319ec10c421f8bf6005210cc6670eed084e36d80a0824b3c7409283950732436a108c46115bd08362308adc840f590c1534203856629420ffcb55168e2d843d98b7c83fb0b5c1ab41ef89f20d620ebd14d22a6156c84341cf828e3892048c46d0cca0242089c2c102260d7a0ddc36b2e46048c0dd96f7052d07266438f848377047c08c810c836f115430583be836746ec37b97970c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c02147d19d305102462cd8090816b14c405a40e78cc2039c245427d8c664fb213dc06d09be103212fc60d037e502c41886310d5507ae994888d05d21e3c3f3827c83972464421945b257246fa0dfc25d06fa183495d4013aa320e7412f81eb002506ee88d82c4836b497c37b96ce831f3f5450a415d8c12198c151828e827f0a744ac402b86c200aa099d37d052a42e2072ca65027e039467c813302ba5ec4678852d19d1057609980e502ba33e2099c18f01ca33e4bda8132831f047c16e413385ba039467c81330d82210c37b86aa82bb1bd429a8ce8827f039467c8cef027e14c437a8527029233c209fccef09020b740728cf920e60e7a099c0e5306a33e208fc6610901039653280e526c233ba072c2dd2ffe1bd42388ce92c0e1504678831d0fce20ec3af8cf281af04fc3748e03069a047c635818b0cc2505c41b88310f9247840ae8cd305660cc406b836b157a490c6f4944101f6547206bce09026634ac1a6818b023e31ac5b59793055e190ca0b883123c2205c072825b107205746698331056620dc3e483a1132a19844e989d5031e085c85282d901f612341e080d71add063e2fc866104f660fcc3c85ad00ea57141dd870c82bb04cc17b917c827f04cc695813f19a60aa40e4834d16d65e4c0c5413f96d65be408f8c6b05660d3400280070662382432f875f131a20e40d2818b132a04cc695825b0c5620bcb5a8d6e826704cc08f8c6b06c20572099c621023e31ac1b08bfb056a2dac14a834d0bf204fc12a85bd286a062a08fcb6b026620e41d0811f16d504ce8e0834c823f2fecb218e08821b0a84b6240d7869a38248be82b306620e34085898c80e700040399188814b132c1fb40979e7a0e5478d40738aae0294099810d03d262e434e80a5092218ac00380c101ae03340698feb1f6201cc1cb915103a6417c4fe87310e6a4b6c38e8097052a564206bc0071f020294248840d08d2102c08f80d7213d047e0f4810f202a1d4cba896a52ac6074c0c7410d86a6426205ec24f0179035e34282e0814b029406b90410232047c84c81b5223204342119041092207640e5865d07d506d605292f12081029606b9041024604648c49099027a0294206806b01a603340038fb11fd60e5c8a881d90d3a532413f91f521a1029684c9189092262e4052918281af410408f8119038206d40df81bd01ae12448c4918d20be45447f591830ab2509438d81bb2632405409c93ce81af124406b840d021a100c32584bd23420fae8c4905f202a03848b2975107d6520a201c4030d21157e0708d3d2d7904fe09f940288ff196423f960d2401156e50a80db142d0ea62a38545075115561b082fe854b059c006400b8d420a9400543478a760d1a2a8c07b040a0bfa2a6d4d5194913ee27d835880d34fbca0b8b86801f003c0344115801e0452024c00f009100de00780368a73003c2d24537801e5f0a28fc00f26111476007965c80e3003c03843b5801e0ed228dc00f158d14560078b3e8a23003c512450b801e51e2095c00f0255140e007928e89f3003cbf344f7801e5ee2277c00f221d136e00792ee89b3003c93544d7801e47aa26ac00f1eb513460078f42899b003c95844cb801e4312260c00f241512ee007930a8973003c6f144b5801e384a259c00f140912c60078e20895f003c500449d801e269a24bc00f19c512560078c8e8927003c668448f801e331a243c00f17f1120e0078c0888ef003c5c94463801e2ac222fc00f17e111760078d0688b7003c6cb4451801e2a5a226c00f188d112e0078a36888b003c5304443801e3802220c00f13c510fe00789de887b003c68f442f801e309a214c00f157510860078d28883b003c6f3441b801e382a20cc00f1bbd104e0078aa48823003c5f24409801e3362203c00f18e110160078e1687ef003c70d43f3801e2e921f6c00f195d0f9e0078ce687cb003c69843e3801e37b21efc00f14e90f6e0078acc87ab003c6ba43bf801e36a21dcc00f18010ece0078db28763003c5ec43af801e30321c8c00f1bed0e260078dfa86f3003c69f4369801e388a1b3c00f1b6d0d960078d8086c7003c5bf435d801e22c21aac00f1b410d360078e0e8683003c1b4432b801e3062194c00f18fd0c960078a4c8627003c634430b801e2bf2184c00f18f50c1e007851e8603003c6a442fb801e2f2217cc00f150d0bce0078d6c85cf003c64f42df801e30e216ec00f19ed0b6e0078d7c85af003c59b42d5801e2b9a15ec00f16d10a2e0078b5e8513003c5a24281801e2882137c00f16e1094e0078b2484a3003c5bd424b801e381a122c00f159109060078c04847f003c6d7423d801e31da118c00f1be5088e0078d36843b003c4f74219801e3872108c00f197508360078dd68413003c6ed4207801e36fa0eec00f18a9070e0078b52835f003c68a419d801e362a0c9c00f13450626a718468817b02f4991418580ce0b04137835f080a101c161803082ff4d7450b40b99fa602e48a44169871e4852059c3b308fa02ca0aac2bd0411053e035859282970fe48e08839106262244cc401f960a003c56a814f16260ddc588860d003e2c34506814b1616052458496fb2a46210c5818421160d052e007814f16262c44299814a829f007c5868c8d1419007e0a7801f2ffe28320a7ca0d001e2c4c0aa8b0902d22c2c5828b11029e) (q (ReplayFast.packedGroup 6 0x1044278848708ea602412083b116ee0bea278c3230542149cc1984ef908a1dcc4fa8240897b1dd47d6448d948a2adc191848c89372fd45e997f117d50ea629d83a8868b1a7c1a241e383ea078a247c1710aa903d607a816e8087010c79f405d87ea183494a884324be13a431f863b00b907de29581f6809b0134a9043458bfe0d12246c2a113e9115e34a88451086208437b93ec84fb03bc34a816d104220c413e4305860a5a82172d7972b4e18f4172445190624a5c18e801c872f16e49ff431593560b4423584f085870acc656833108d6425418d41e38a76078a094c2c3025100560c6801483c7059c0f1430f9a46332c7628dfe83ab0ad417641bd872e4f1a057c571015b525c0f14043815e010c3b680ad061e5492056c043015e478c3b69525015a0c547c340af80861db4057830f03aa06f4a248f86815f47d4021c76d0086012c3b69065015e075422890c0815f012c83291e3015e42d4012839700961db486095f3073242ea228c397289242d2139c4cd01ae012407f846f04e605045a18ce1180e3d3470f44398c9a310c1ab442d870a25820a7c1f5029d0e46258836307ee0ca41b2836716ee1062145c45f0712123c33a860d0a72211c915828b25560e421cacbed2a262fda0aeccd7199610246098cc119522e840ae8c88859705ec0c241b98a3e0a9c1bb837881fb02f407e405980b20a02092c1250d1600120a7c0bb085901ae2fc8439250e18dcbd6875a80770dfc3748005059600ec06f81788077005c3748005059600ec2409417107a1e64418919b052601ac190800302a60e6c0a7836b0a4222245149829151101ae00b81490dd20014165803b0dea1204a0b88392586265484c886d10d6155c88c813b037201ac5a783cb15062a148c18e8122ca60f4420906683731ba403681b88597067c004403b8dd2037c0bc803b00da07ec0dcc62b037100ee37480df02f2005c035803b079658420bcc6e92232001c1cc837f213105ce21480ddae06007205ec173017a03741ef8395048a0c9422586ff050105ce4be80dd82f205cc192804705f2104c06e84292ffa09120bcc5212c0d05ce1c182450896111419182a10af20a0206ec0dd017a05dcc2a838308c6091400e844b088a104c3e582f9008e0c9488d83da81bb05cc23184130c2203744f8825507be1a6c2778179064a0a8ca8c878b059e0f6a0bcc6dd017a08da0b9d72701bb0be4c2a8413017a05dc23182450f96007205ecd350852581c00b8413048a1484bfe82f8803b02f422880dd1516108c1f58a991062615444486dd2c0e4a5c54780050a4246941a5974907de17fc00e40dd9516115c06e8a9902f2114454981731529037622b817708a22a2c54680bd07d620dc3e488890dba581c549800501ba4dd41a582cb14f102f6533845708a202f454c8a8b0cc228ac1b782e9129a29541ca8a3e891751fc18140138646004c08640bd94ce0dc42288457151602f4a0b8a8d02f220c4339957a88af2a2c00b8a7908a2611c5494423829202f21ded829146102f60bb80bd07d620c494b919b0f9e60a45168a312e0628aa05ec3bd07d620c48cd847502e202f42fc8423255e60a451a4423a3361a5c29095270a12183412b975d07de18921f5d417100628521dec17707d6210c37b83bd282e29a4363818b182e5f8a1f5c17723b65f1c533825f14550ef637b941714d229041b88918877706d4bb143aba3d20a7202fc6a32cc6033c02f426380b20eac00b83ba839f07d43748247029214ec0b396b104c616442c9864b004e073c2339068875701640fa83bd0292005c37480091682049c356883123360fac5ab86f50a76059c1d5937916910fae339924f2eba2b6a1dec82d07d620c48cd83bd0c1a468c0a48b3c87d71d7c09343bd829202d456f43bb991a2d54b788b38875b32b4053439d86c2001217ac83d109646fa07bc7e9107a5b3a02cca1501ee285c05e8a2300b219845a086a910624a5cb668a1281ef2d0450980bd144614f407b8176831f197c1818753021903de0c78058817b03dc05e8a1081ef284c17a80f702ee4b641ce40f78d7e03dc1cec82d14310bd61ce8a1105ea285a1ceca17142a1984bcd8a1285eb1afc17a8a1901ee005c0bb42f5ae8a28520bfc171280903de51180f714220bd4bd5852102fd0bd65118a170a5605fe50f92af10861bdca0b8a1481ef288c05ec0bd0ce2287a05ec5f70d5a20c48cd864880b30bd41ce83bb0aae01641d683eb003e01641dd885510b2283c7c982a902fe11d4bbb8a110bee50bc41c8837106220f43d7877323c21e649f3845702ae09849e28a0b142a284c331832328d203dc19383bd23ae02f41cd43eb8a8605fe00f80590ab6283a02cc06114160e0c00f832300c205c41dd85571426184402c806713e2284422a86dd2306062488c40598776144c02c8a11142a20ec37d985502fd01860b884a106c201821ddcd3502ed0eb636e8395014d0e7e33084c4873b4d8417ac2f514320e1c44443958dba0e0c24d42f585ea286436e93ab014d0bd600f82f5163a2b84b20812685eb5c1450c4225860e0bd2082c5ff010a04143518cad066250744fc8395297e0b44112812b075a10ca1cac18d07190cbe00f837306ea2ba2016c02d2ca50446350832f02210df65c28b8b08ee20b45ca42e1835210ac0d642dd9a1200b468040298052) (ReplayFast.packedGroup 6 0xd84002858300110446027800f14da1404072410581c60384163804f001e05dc0828a6b14da06d43f7804507d629a441b88310cc21f2494b94412a7e2054086c3fd0abd04161b08005060e011c2a78085020a50140c681871cea1a3483c40e38a1e144c0bb8061001e0fac41b87c9009e29ac07280e314d10386290810d01c2067c0c38199000a0444345840e82230434070819f000a160c183410d809e144c28c81771552011cc3140e18a42013c0078059100620dc3e480e1091e143c53580e514d205dc071d37514e103860078009060d03061b8852d039502f68f092b704c2503c3cb836d06464744086946907360304070824f02be0a6c3a040978ce614ac1cb8d2e80d7003c3308e64809f0164088800f00ba05dc19c804f2b0626cc4218097084601ac33097932d9618f4abe8a58812f003c55391b314c501ae0078aa715360dc429589c6809f0444007805d02ee0ce4071804f00d62a9cac08a2c80d7003c4d9884304b617e419c9417106262148f0851100d628e4517852b305501ae0079417106e1f2433085f90ffa02f455980fb2881013e19c8111071e038c007805d02ee096c2fc8423154e28e433094172f266214948829500d65a84099829f149e07a410b8093064216f490a80bd05b241fc04b8121096e4544316804e8223044402e833902c31b7411b4111867203f636e80a6817b096c14a806b042e20f43cc883123c20cfc1cd829f277d017601d800f82c20ce405e834100ba003c60b817b294a463cb7340bd82c20ce402e800f017a03f41928331022205a207ec161000a03f4374817708961184296801c82f7058419c80bd071d05861ef8245001e01740b98161064905ce0b8823a82c30a044b5844a80bb112c1408161029205dc07e837709b660a4306884724564b041d084291b6a1f9c02e8257052a104c237970308b213a20b0c0fd0852118c689801c8227096c2fa975a80bb03f421484db00b9003e07e84450cea02f41ba82450b36104c332817308c6058417c81130852003cbac411382fe09142098445022605cc231846d02f60c34192417f888a044c122859b082619940b9846302c20be4236817b02fe0c920b0c46d01fa0dd433a869702c221149678821002e05dc264852b094e0bf41ed91a7003905ce2098113088a061433682b502c2210c92f81cf02ee2d740b941cf802e052417c8113030a104c222817f81fa0dd405e8177285605fc214418588260914089844501fa0dd4192817b08d611bc21494fd02ee4f4417c801d0be65f6c91997c682f703f433a869722b6210c0b0c0fd06ea19d4ba1844a822711141ef82a901fa19d4a36844a80a3099c9d5804b00a201a460196f706d62ffc99d8bfc80d31ba41ce405184ce4eac0288ae910064eac028804b00d205ec03e8bf310761bec1348bcb17b64d745f34069809611e49d5805117f6099c57485f917e63b6c5ed405184ce044c028882d016a01a49418bce82270184025405184ce012c9d595fb00a101a629381b5108601a2028c557173e2b844018831233641d4c19404b84ce012c263811300a1047629383ba822707d400181350012032e315817880d3149c41698331735017e5f584c52e8a2fd2028c05104ce01a441c804b059a4a0c02f9875171a2e1c2648b8880bf2ff45f184c917d90146028826304cd0146025828704ce4a0c1318ae315ba132456f404b84ce032c941816100d220c48cd804b15be493c56d404b8196099c0b282bb070262fc16096630bb6073c034883b0df620c494b8839132a05842f5928325324eac02580510a2654bc83a837d093615841ca845330b246d2028c1652756061483a849b0a96158c0f496d68097032c133816505760e04c5f82c1039e01a4418919b02c201dc0258307094a0c42025c0cb0702059415d82c1063e047408983a3244e099c2fc98bf2cc6073c03488390742095441f928325320ce402582010356017c028420183e6016a025c29307565a24115824304f209d4866901120b63db4100804b01c209620e7c6e903ea005c004831f2d4a489cb604161a756099c5ca8ae917ce470441c883707421f2416a8c03039e058216ad3ab172a2f9c9418bf315d2598c12a8381180e09dc97e937501ae5bd41ad98088197032c166828785aa2b4c1668ae3059a0a1c1af852715c10d7e9d5826715c20cbc1dd428784ce4eac1af866315b6007c1978287252619d41508ad92b92115a1afc52d15b50b569d58ae8859b099c9d582d5172a2e9c33191c1106e1dcc166946885ab099c2fc82d517022e445c7927c85ab099c2fc93ab238220c48cd82d52e9e0dd45d186050ce24abc188969c85ab099c331927d17fe5f1c5eb42cd980e08845ca4129800a001c00083aa819705942ab86e903ea005c0a7905f231242643478179223204ec4508feb019602ac45a969a816f256405b965b06be051c09442cbb0ca00ac0f9813e84cf0b5413396f7070a0ebc1b582cd090613e4a28426784ce4eac1d74267859a117c339826707720b2c243841130760ec2165c4f1059a117c23b8267077214ac33982cb086a0dac1f986c505420c8c27744f1859a117c13383b90762493c6898849090e1bec28982fb26ba1042133c01705f6073c24384710a624bac3f3884909e1073e2878267039d13c692783b0859b4a0c16683f3075e11e423b81490772))) (q (ReplayFast.packedGroup 6 0x16ec240415782ae025c01b80f31aee0ce4a698bcb030a35bc2918199036603dc4188765258e4a5cbcb88152fe22ce4b7a86370b8e513cb504185806e025c0798d7717960ce4a6984e5129a2ce4b7a81b082af06140cc883123c21bd4079800f067200dc04b94d317965aec4a68157187601f418341858dea003c01b8097090203cc6bb97691ade505c4189297091103ce0078097006e00e46b7814903f1025e240866101ce03843558831252e222404b800f070e324c64c97031935025e36e88892c0e025c37a8549001d025e1b584812d8e0394216800e806f003c35f818510861bdc04b81b50702059401b818f06c26194a5f82650862200c079418f830a210c37b818f006d017602e82ca8333505c2404185812e06d41c0836b00a2066493f81850dea052427f41b5836a025c028860d02ca53ecc14975d0a4219cc1a786f5250632640a484e6836b00dc04b816527e2210c37b818f8876063a0ccc097283e01420c7c6ab006d061e1bb8050812f003c04b818702921bd20c3c0970072039401b84812e8a097c5e1409781ca0dc404b411f8cc219cc236852b04f9025e04b80e5006e0bd4963982b232a210a04bc0970dea047c0728037030e149c2968d45177a305c4a68c2a830f03945488036812f039401b80970a562a4204bc0370902198407286730d8a210c4d980971661047e0728037030e007c08f94f2830f03940c3837b006e0aa4bc98480830f00dc2fc80e50ffa2e620c2c52b0a62326c0378c98806f0b5c0c282e7006e03940c7979e806f061c01b83d5030a0b9c0cc98330a42149c24782f28333211c91582fb030a0b9c95582da830f0b7c17d818505ce0dd433a9743108a276481782da830b003c01b83d5030e1bd40c280e505760e0416b81f705f506160c386f5030a0b7c9178480830f061416f803707aa4a0c07282fb060214b42304185806e0acc1ea833105ae061460b81730dea0394240852b0ce60dc43628845259e4a2c087831b045e1be417d4185806e0f541798527030a0d84072986f05e600dc1ea84812e060c020c2c03707aa0bcc2938307001e080c89b4037801e0b5c01c82f305f6061c07281490dea14c4339818505ce50e437c8037108a08bc96782b306621ba418d88bb2821061e0a486f50ce6061417382bb001e00e41c082f305f60b5c29881e4830b0bdc33a8375030e1bd41ee82f3031e003c0fa83010a6606149b5418f8c160c020c3c00f00720bcc29881f505ee0dd433a83010c164dac0c286f51086497cbf88300830b21144ec88470f720b9c1ba867509ba061416f8303021e0c041fc81870a7e003a0c3c44723a6130a0c2c843060246ec92f82e707f20c54072898905ad05fe255800e82f7015c18341778bfe107c2f6416d811e1a420b5c6110dba583a0b4c2970716075a0b0cca119ca33244148cb082bf523c71741338cda07f432d40398a7600e2090c67d0daa165a08bcd17225a3772037c0390a76003a01cc37f07ba00e4142802700de525cbe8800e807300e4037c50f0dd2164a01cc50f00de003c1a38591004e525c0f1800f0dbe00e408b822880730e2c7c68285004e143c0b897410071045637b81b5282e062a088c4c5203e3402080cc9b19824bd466540e7991a003a070d6070a8e003a06ec387001d02160b3800e80d738446f588411b4901a6045949680c30144007405d86c2021202cc1e1001d013e0b2800e808f0d8c13781c3057a50ac16b403baf3e102200ec213003d003e02780dd01c2003c00e806114d5003e07080dd001e00ec0bb80471482290ca0b846d099219cc29588371062039c967919b094e60ccb5f401d81c2037402e801d008e01ac007803b02ee038c00783eb1062466c41b87c910720e8402c8b4100d221fc339852b253e17243068a2d08da51040de816d059209d2071c17112bd038606e805d003a003c01d8177009e29dc5538ab3099205c456593a712be2a2206ec01d001e011c2118a4f154e505c41c83a114722b2cb21805880bb0074007803b02ee0fac418929700ba2a9c06e80d680bb003c01d817707d620c48cd801d008e01ac2118aa9305228bca8983bc803b011c36e80a7001e1b7400288890c2200ec0bb838306960174b8e89f1003a0fac41c883710760e8437d80e301c20162071c00f007605dc1f5883b0df6011c5208a4326ba28f2070c06901c22a84b218a2c81c3003c34a935d08da294c8128a8280d3003c37a8aad20422a6a02ed6070a42003c444803b02ee0fac418929700ba20dc3b9838306d6011c00e8103092201a452d848d00b101a600783eb10624a5c41b89d90ee65c0c18e8a57154218ec0c7405d808e290452286af0039011e027804700ba29dc0078061084629aa030c0611062466c027867302d50186007804f282e29a202ec04700ba0582023c00f00760d8400286dd06c20214002817700c20ad435180470cda01a442b80e1226e44ac2ae907c81c31b442a7406986c20ad4034823b2ce901a60c0868b1ce90186250804781c60184007806901c6038402383eb08462a9c168883101ae11bc0ab9297020213aa023c2b50cda011c68e811481c70384088897d01c50446070806901c605dc027800f0e2a305c2358a6d08a20faa082c6090609038e027800f084629da034c0e100d2013c00784230a7a29da070c00f01c2038c08285190222) (q (ReplayFast.packedGroup 6 0xc840458513006e02dc10b84b52c8604c4203408b801a0fdc1dc837704ba1834a3a826f052a0e6c92e813b247200ec21f844100be1a84045863d05620a8cba183430532101c4238845045e093460b922b259e0cb41f1809d055e0b0c96084050f020f4427e409d801a0292045c00d00be0fdc1dc83390c1a00ec045826f09320a54262825d06ee1914bcb83e32d2e5da41c7408b853e03d429082ee80bf0034045805f001e02741fb83b901ba3a3420440dd801a0fdc20286710772097419c972f24f6210c8dd81cb06620acc8b1822f053209ba062c1230cda0cc400c8504813b003404e8e03001a5e246d5409d84be2fd44168bd2811700340078181011634ccb978d2307ca1834262800d301e20b416e408b801a017c00784792506022c5b9826f16c62be400f86930989022e006805f001e11e49418181052a022c1fb840708121834ad1408b801a017c0078479250606040458c73313a336a045c29504ae18340a2808b210a19d43bd80a10442304a02fc00f01ba017c04e826f16b202d45b1405f801a003c06e83392e5e031412f805e818b110c1f18503077219cc238943904ba41844228843080e4b3c8dd92b7067e102414f833104de1be4117831b080a043c25483d3077d027606e81810c1a051404e84431bc217e4339839f2751027606e814503021314006979d01ba0274a1a83e30ce653e4062409d8c1a20e441883a124564a5c8cd92c12e9a03841f185030139038614a82570bf230b206ec00d07ee380c26281850bf250d406e8d3300a2095c14a8e1504ee5bdc15a836106d616f206ec00d06725cbc00684c507ee061470194351bde386412d8831252e5fc441c922b074217e46018295043e1824ac440b1a456087c082409d959e1012006c6dd001a206c007404784a6011c1b8836280d712d425882230152092a02ac145001d014e11e823f044608c483b84b08037414c804947b1f49003600688888023155c00d95e70022006c006838a80370cf401440118aae0044035829722390046175810b09c5003606e960700d6003c0ec81db03a6003436e960701ce03848f491f50022102c0bd805b0d1e5a2c7c440118dba039c8fa91e902d64eac308869f006e17fc07880f9053a0404317817708560f3ca4780ec801b581c00781d303b205ac36e806b0cda0b1c008852101ce0384206869100da02c41f0800d0816119404e838d1f52014c0758055003650ec39487132b8a3e3a006c17b3172489400640ed800e3fdc0e69537217a3e7413f948080d7039cb0380e1020603f2008d6070a42037407380e106d6003c9d581d30022057403584c501da2fac06d83b881db1314bce815d00d64ca43c5878f0fce03b495a961481db37840488dfc80d734641538c2303763402008c0e12756581c29080e70022348c1f281111a5900460b593ab2c0e039c07080ed006e03c436e80e101ce581c07680370cda1484262979d01f20404084829307561a44190801100d6126c357830e80d71f943f487e725864b1c41d806b2dc21d7c332826f036a0f8a084c6dd2c0e148407380e11c5a256412a948f07ae0bc414f833f0f1a1e3c96392c30fce20f403588090d5e1d7c1df41018bfe1b7407380330356027420683ab2bce3c3c1a240f9834a042c1c640f182d61b74308869f01e206a40d682e1013a04fc21240f182160e34085866d00b603ae34f80eb0bfe1b7407380e108ca47a4095810881db148420580ed020203c425a8da517fa369c32080f8820318dc1548101081103c62f9859b01e20efc07c83b881e3197c14192f516b103b62058d9b088637f46658bf507e2183c6d381c681a30d8c14a83ae818b36446cd8dab2e8a0efa05bc5fb250d00a60078025075600a2057d1671f6610548c240258dd20092014d3ab2bce0f1408181650d4647a4271954b028e47cc80b8f8703be19fc1a480ab0052196a045cb411659009602e8165002e07d40128381317e0aec160831f244e022c05d80af2d8202da045c00304860c5a012c1f5002e0594351814f004a3e340d5808b026a187c30a8634811703c4b6d402583ea053c02e81650d4600949d0846729c6022c21c967101da0482045c1ab01a25cca012c1f5029e005c02e81650d460314a3180ab03560094132808b2ce238c409a40c5829e07d40628003026a18ac8fa8f88839f5fb470241cb880e54641f241bd905e00da01dc03b04dd06e6237852709d906d672084088367171c2e782a306e212b419f419989720d9c1c4852f01ad061e2308410830b098c5b94145830e051201fc453007d060602882a682af19641ac850681e73d8c82e40e5a50606e204bc18110ad00de0078037012e0d9407297ff0de903960078097006e0d9407993ab01c903ce04b803706ca1b7404b8301006e0d94b8c82e705f6626416d4097812e00dc0798c3b1672470441c83a1006e025c22480f382ae03940798171012e00dc1b082b52e524e2459c86c32dea0dac12a84a281e703cc04b8037033220e41d08185001e06ccb6c4185812e00dc0cc883907420614650800f0367025c01b815701ca57ec2244185812e00dc0cc883d0f32061437a81b318760c8c1cd8097006e5bd20d9c15701ca013e02782d0830b025c01b8d771ade055c4b9897710624a5caa0881507f60ff40c2818f85560ab20c2c67b012e00dc6bb8d6f0a46) (ReplayFast.packedGroup 6 0x4ac93682392cfe0ff40c79046809f0424090812f009e04b2097c145009204fc4c4878f001e1f9c09784ab022104be0a4803b2e060492083c0370992041a084c1cb0212012409f82a102420c8c2bc813a823305740214049828a012408c806f007504660978131024a046401b87cb039504be08c8049182e0f7411b4123b012003a08cc049002e00ec00793bb30125c44098846b024a148426494e502550346289843501c5012602481190262052401d8331001e048c06280d1025e0004314808d20da0d4c0d2906a825f048c2824119823200ec24881990222005c01b97fd0395046608884c9024a04bc09540f9819203f4b8180f881e7051c11580ea816f2f743fe8d0a815b470459d409d8282053a04dcb430d55021e02a820280e312ec038812c80d3155c345868f008662e41a981d280b3049c1e080c8808f0fb422685170511010e043803b016e01645998043001e3ed4091811902d2059402e83370efe0e9441a8306808700ec05b80591666003c0238165008662fc1c080ac8087003c023805d00a2059401d80b700b22ccc043806903ca0274205842b084e47d41f08351008608b484d918b013603cc8698cc5027a01544568099046608d424b409d808e01a40f2800f00ba00ec05b80591666062404e4069801e011c02e805102ca00ec05b80591666021c272971107d206240d381a5201a58ec315806916da00ec00382950489008e1b8836d004614a40a9424586a2001c079947b1ff9011e01d80b700b22ccc0b4808d014d0036006804680d700340354053801a014a068c00d01a1090e0068cfa833300340cc40e5801a03920b4c00d02d105860068160822f003408b40e3801a038a11dc00d051508de0068390845b003413940d7801a035a01ec00d007907fe00681fe828300340a041c9801a0722016c00d00590126006804881ff003407f422b801a09da112c00d12bd066e006819a8427003428f4203801a1472038c00d00e108060068f7c83fb003414b41f9801a22aa0f2c00d0789078e006950483c3003444141df801a631a0edc00d0999075e006930683a700342a941cd801a12ca0e5c00d0961071e00684ae837f003465e41bb801a306a0dac00d174d06b60068d20835300346cc419f801a2fca0c8c00d18c106160068cb0830700345ed4177801a34220b5c00d071d0576006854a82a70034664414f801a31aa0a3c00d1b4505160068418827f00341f3413b801a0eba098c00d071104b60068378825700341b44125801a0d9a090c00d06c50446006834c821300341944105801a3122081c00d185104060068afe81fb00345a340f9801a2daa07ac00d16c103c60068d3881db00346fa40eb801a36c2073c00d180d03860068c7881bb003470f40d9801a315a067c00d1bb103260068b54817f003468b40af801a3632055c00d1b8101de0068be680b3003402c807900520f14055807680f300040024059816e003c04382470076059c02c800100fa11d436a868f169a10e403c4059801a003cb888167082e0f2401b80ab016e021c01d91e90d1e34ec02d8147029a5f4402c8ff3034e47d41c5848f2d1608b40578e370aba3fda055c0b7001e02fc0b3816f01921a3c02d81472fa20c6c05580270485032624f91e8817f02dc04380bf23d200ec000830708ca2d3205fc3ff016e003c04380bf03225cc40a3805a817f003401483c505ee021c05f81832926051c0a6906d045a0d0481490010f625afa05fc029010e016c18382472d16058c49a83ac816f021c052c19f0009027631591f2810f003c006809d2e22029405b80bf03e2054c0a384df078a00a48f9800d0716021a05fc0a507b2001205bc03b016e62cc315800d013a00ec05b98b308ca060cb8880bf20160f148f940bf813a029401d80b7316611940c183d9266502de052954b2506031405340a5813a00ec34e81f107190276006803b013a0294912846903e6036434e8d3b019e032411280c507160492052c0a50075027601d9769295e192c04e80a586a662ca04ec03b1a76100c34e408b801a0e2a03bc00d017d0186820943b2029017e31581cc807700ec02f8061001a386403b82c52b022dba03bc07716de003470c83770c1a0e7cb9a4077801a386433a807719ad0186006803b00c20a9c6018ae32e762c3a02fc00f001a017c601803b03022c9c571405f801a167401d869500be1824045800f02ce127c9dd9251006e0fbc26285f724f220e43f58257065e003433085f724fa2dca045c00f001a00ec34a805f01165cbc04e80a51a6637bc63982a32b4e1e2c16784c4814b19c430480a4813b182404e8671014b491442186f7282e131204ec00d011634cc6f78dab04ba626466d800d056637bc1e986770c1216742628331030a17e409680372e224cdc11785b7101d022e00686090b3a022cb94826930ca0dac01b8255098a17dc330812d24fa36aa045c00d0c12022c6398af90ce20ddc8429734811700343048663011637bc5ac86710d65022e26286770cc618242ce869508da3d3404e83770cc61214b9a80370116007a04ec00d1b56336c0c2843504ae17e4289812d006d022e2898434807700341fb83b906ee017c01d83e5080a49ec423922b074209bc12b8295255610240b9840725fa12d201dc00d077209741fb83770c1a017c137803b037e51d414a875b0736)))) (q (q (ReplayFast.packedGroup 6 0x40078545098e006429080150076013e2fb840b067650bc22a88391062013c3dc919b29c205841b6817680c30064045404f907220c43dc919b1816058405781a901b605da00cc04900860004007854528220cc48f480188093029c000800f009e012401b404f82ce1a840364049801e014402180010a8a148400a803b285e20c48cd982903fe095c2fb869504025de40758105204202ba00dc12703fe006c1e092af16a100ae659902118210066159933700b6463ca30400180320004007802b0076005402181190a4203145a186ab106201548cd91e1023a5f1cc158cfe80330004015803b002a010c29080910092321c94a88430dee50044018b1c800300ac0538001001e031408c4001802a00ec06b800f0056001412380430232148400080f70f32029c3368133003207f449a832100e60e6c0d3830705260f5c0b1402b801e00141b08339030200ac00a80d70086148411580eb01c2052c093402b8672060401d8015000a0d841bb811d00861484c14884316821bdc354875f289500560078061009e00ac00a803b0232025c0588025007602a40ee819d04220834be3860b06460a8477b8667108a1d4c3b982d30442070a058c02506260d5424997c7108a276420d902f090d02a601281b907f2113491183ec812f4a0c035802509aa025c03c80a3830e077204bc025011f0c4c230848680f300940dc86b703661132035c02508ba108408d81ae80c3005424881188057003c035802b0cda0b1c00a803b048e023c051849104f6031402180790d2200141718133096e01840bd83a5012d01e603c80a3802a046204bc08b03a1023e007806b00560dac03880c50c2d01ae1a9800e802b003c01d8025002a099c1bb80430a42507c42389950a8a059c3508025009a01ac01b806d8bfe144c200984100ce17b449a8e312cf101ae012882f033a081c9988208802b029c00a806b2822022a032c0250512019422e406b808600540ec85450d1e47a4035805b021641b2035c08b0029019696f83ec802b0094021854509ae059c01d84e50c2e01c429b905110921bec00a84c70d1e0f840328861025101962908567210e114c0e281c101723f4c0618e9b2061005602185450c2e01c40b39051058e1394206803b00da07cc84381d1019a0e9491291511ee200547759006809f0154012404d843208c492a823e8093182c3028d9e805f028c0d08894803b0e6447a400d8d160074006802501ae00bcbf6821722ba39cc1db875f106220e44ca865f0be2012401b83f5308e016408b80ae80931a2c313861d009a0adc15c806513c2614c0278436805f007400680d701ba003c0128b410d5a20c48f088392456049c01795fb01e2096cb9680e72f2e0dbc31b80b0805f028495580e6803b003401286e90076035c12186ab10624a5c07f970301e5004e07895a701cd003600986e900761a2c3448627001a007415e802f084239d41b08048805f106c302824b0bea5e7c24c95a509261fdc15985ab042e01340de818a803b062ca0b8831233647840178361003a0acc32b8e05058a2634c158197034a14843b5402f8316505c418919b05d600bc00e804983aa59140c68096803b171400e402f8146195c10b81ce803b0724667933b014100360178227003a1ba401d809100261a2c0ed800d009a0a7c1598049003e094c0938b790385012626c852700920dc412d817d067e125c10880a10f1619c42379432809b518416c838c80930b140d786710d021172006c03b0a4e00dc00680a900d65ff40d7402f803a1ba401d809100261a2c34486290c4e0adc017946105e20b64176819703420e3483584bd006e0034026827104d602a43f28175058900be00e86e900760244009918f005e0daca528070805f082c00982b7005e0074374803b01221a2c313861d1b6a1f9c024867d0bd20f1c02685d730a610cc027c1a305d5013601d8527006e003405491b7035d0126374803b003a194404783ef037200d60d782090386044c106401d80261ba401d868b056a0d844d582ed08d6089cb2280352a59004e374803b0d1618a431380490a4e024426c804f0ce24abc42392c30b6a041c00981090a4e4abc42389950db6087496185b5045e207442587992456181402a824125820e9c9fa8235051e087c026801d1f9a0aec99b800e82130244117851b05760c5c03fc381001d004e29392af108e4b0c2da920f10961e6442191bb132a2114338860500fe1b6c009906104a501fe1118137024d004e3b986670db6094c1ae8371054639243f690a12c3e056c0ac84730b56004c03f4107861608f42fa805508ee46ac1fc844c809f0244184804f0123015408e404f84a208644b58482809301245a08055009e319c702833316cd013e338860527524ceca2540498626092c15e896b090d00e6c0481d2804b042409081cb0b36012409f8025064200e4088804f026211c4048812d1c8219940a2409186c2075400781652c8900e600780250642042409081cb009204fc01c8167007601f40988107025a26243c580910289041e1b081d504d2051410b8106804b04240e581210bea166c024813f009e04c40a2866508da3904096901b06c200941248269007600dc3e58124804b01240968361026211b409f81cd038e076c0888029001e0594c328025297e04ec10182650076487c01884c90746) (q (ReplayFast.packedGroup 6 0xbeabf803a8057117422d922f0899009e01d91552f8e211c42187af0dee143493c82308047001401d80710cc249e42fb883910761ebc37d8bcd26ba5f6c04a8d1a803b19fc32d4013801e00ec9e88037000e0014028860d001619842fb891110fe0284015801e8017001401d823b22aa011a003c0010d42001c00582b50cf9002e3508007195a00ec002800b0a5a14ac265854d3099002e3508007195a006401b801d0076006401b86a1000e32b433285f3078216a473998230fee47840324007800e006401b800b0a4213cc2508013003b00ec002801d099208c468d8d930cc20252009c00b09e612840038019277200dc1e0984700e2022c89e400b800e00649dc8037091e002c01180130782611c038913e8047028401d800500260074264823129aa346a00ec005014219d401d801b009e08fa00dc4d30075002e247808b000f000432c846b0076006401b866d0d161a84002800b05b207bc10b918f044e082ca52816d06d6131c0408007036e45541184007847e001c6d6400b8036000400c93b9006e1a2c01d800b0046023431481431f2e009c852940d032e0072013c08d08fa19b4350918f04160554a52816d2c7e13ec3b540238d120002005c01b000211ec32c868b001602cc11390a5281a51840cb86890cda1a2c350808d02da18a4044805a803700040b9847d0cb2006434586a10c4600bc04b918f294a0c6cb1f82270cb200ec013809f02d647a499b876a8033000434586a10bfe144c2008269003632b423d945f126a0064017401b8246144c13480010cb211eca2f808b126a010c7c68085032a547c1124013800a00ec296852b099633f46ca8023000f19849464005800a00f4022801b002600ec0b982c7009603d40d684e5004a001c0cf404b82e60acc16384e50002009401d9417106e1f243309441300603ec1db8043006e4dd402c80f1000e039a009c01b008a009401d803d282e20ec37d883123c220dc3e48661000a012c2649441001e03ec0b3805d00264dd401b83410a265c4489880d50a15004e00980e080bb00ec068803726ba4dd4075404b807a0114012941710720e840c880ed033e590c07a401b808a00f400280d70096009400d803b282e20c48f08837259e1f2433082f7035205dc0eb944105ca060a025c00f004a00f406b801b000a57ec0794049801a0002022c001001a001424f800e807b032401e80ab000a01dc000829504ae011406c8c170019011601286630ef60884067403d804a00f406491c110720e84067964300ed00f6012803b019217e401e80d71db602ba01ec0050192003c27280d92bf602fc012803b00ee001e14a81b0800b003c00280250076001c3309417107220dc1d087c9259e01140a984c908da51040509375006e012416396bf00961484b88803c8097066c25340498376007cb2181b4808b00940038661000a01140248165009601740c8832327ba03d202ec373004a00eca0b88370f92198423694410cf603ec02e82a1013a0384080937525225a8401b81e90126144c0d5405d804a1a54100882080930094a0b88370ee620c4330869503f2012406d846d020640940784049a3c200940c881ad06da5b2c9b795a7017a08ac0764045804a001ca0b8661000a011402481ad05d2067a024c02530ca0ad4b7b8361033e03d412a836b0bf20852022c001004a00eca0b88370f92198406d94410cf603ec022816506c2406c03d855108fd0116000803b004a505c41b87c90cc2600c1db944101f611b4163883b0df620c494b80f126ea273c01b829f008600ec06b81e3102a5504022810c808717fc350868b0a261004178902700330afc0414007837e001c01280191006032200cc0250032197c0674019906247840df8019042e032441891e110720e840df80250bf24a1c4c48180803300940648989017e4574028832127b9001e06c82a10646001c06789f50191001e06c80250ee620dc9f74005800a035c003800f004a00ec23c804b04861aac41c883107424a5c07c85f92d424a1c136829101e5001e012803b000a035c0038525003606fc00c80be8037506c01d4019804a07ac2e18076800f0094057818502ee19841748182800b003c0b393bb00fa00dc00a8025285e20c48f088390f5e00ec0f08005000e1434078898901410056000800f02ce151423a86a1043619f2003c0250bee03f402c86bc800b05dc07e898903090006007804900ba006402180010092003c2a281670a42139400a803b00c201b402f800700e601d40348453000a00dc2fb82e3285e159441c883110761ee48cd91e10df607b400d80a502c226240bb81ad26ba02fa052d4e1181501d602480610002003c0b3806d079501ce0248061000e0004021805f0076003c00a81670a8a01b401b80190a42139403980a5058e3ea47998075000a0b8ca78804f02723cb2039c06100be01a60d38004800f0004021805f09ea003c0b3804900da00dc350803b06ae0b641e5835300d2445404b807302be001a04bc1a3034e4832039c399211501a600086a1291e38c202fc03b001e01a488c83533172017c84c406980860004007804902ce00ec03481570d4238a2034c54509e64034206806903e6034c152406d8a264724806833507190186024866d00860004007854502ce018403680370a26138c0f8810b1376547c0d5406d8086) (ReplayFast.packedGroup 5 0x6dca8184c7079a541a003c049000a1a5c003800b006e004419c826901a24f44ba080e3030211ac2908b9d283e211442185150dee004c00c8c4b270a303a00cd1c10cc6007ca1b8b50802702b461e4011801600dc28980130022138c0a8814d001e059c00c850a802700e4bbb40118802144c000868b0d42192c23d816d0c4e0f1c7af400b8022002c2fb8007285e20c48cd8005016e12fc0174011801600140088173013620c48cd800f03ce014429098288023003c00585f7000e00140288b9d288600bc93f8cb28017001c1038007000a002c00881730a290046002800709ca070c24e81af03260dc401788432376537c40b80210069002e0058005007614ac00380a3035d002e0028007001e002c02881c303ba145c108400b80a2001401d82bb070207dc0e1400780021a2c002803b000e002c008801d006e004c013802300562114467860d04ce003a015c2bb000a00ec2958673259e4a2c087807f0631009e002803b0a5619cc33085f7023e4ffc077829f06d64b3c63e83188047001c1a08010803b03441a04013800a00ec0098033046219849af8831233660a45f64013810a002c002801308b600ec01384cf06e2095421e965b001d004e0098005304a20c4007919b23c260acc148180802700ec00580050a42003c26581e7309a097c0744011810a000400580070d16001401d8011002600dc00e80230a4214b429582ff309a30fc1c98b3c80470004345800b010a00440098037003a00ec01184c908da2702011c0010d16002c0428011002600dc00e83c1007600140079289004660941938831305e33f2011c0010d16002c0428013006e001422d843d0426009a00ec03b000a0214000801100661a2c0058013006e001c00e81d32512014ca0b8831233647840119155023e340c1518c44804760ac68d401d807600140428001004600cc00580070d4205bc17f801d00a644cca0b84c9106260bc68d402380021a2c00580850022004c01b8005007600ac17f8031004600ce296852b1b2500c600298470782132c891402b80021a2c00580850022004c01b852109e6081489083c10047001c0028053282e20c48cd92af058a37c44868c7480271a8400085ff0a2610049e59625057e00cc32c847b08fa17b40e98031041e4cda008c085079624d49e5400b810a003c003800b002624d401d8341002200dc005800700460012008c51308025654b1280111ffe06541d4400b801e004c0008935005600dc1ad836b000e01440028cc50132002a015c1710d42144c20095950082019c0314013800e0014009800f301200dc011c023004e00ac93c8831233600bc6c983c31949))) (q (ReplayFast.packedGroup 4 0x4d4001801500de18ac02b80070021005600081350006032a009c47109d100460cc91f2801b000423380df0dd2005c0038179018e00da005c0170001001e000837f0011001610382312ffa1072000c001001a001400a8006800b0014003817f00910016002801306e2004c008800b000a00ec2688019003601e40ee401b803200440058013007600142688079030d006600280110016134404780138076002c008806b0016003c00380e5010d0046005800f000e1244002800100761394345849f2776059c2a2989f00e200dc1f78011085e12541da845d0cea0c8c150852d0c16006c82587571dee113c09e97d48023001401d84c100221134195852d051a115433a893d05de113cb0f87ab2bad0046002946f0076004442388451086212c3d787b913b246ec3cc93872c660cfc2e085c904c2004c296922d23ae5f2473b4013800e1244002803b07da0e9c33a848a8023001401d97c724f60eca005c00f000e001401d80110026127c9dd8545006e53542fb942f0ffa20e43dc800b1735004e008800500760dc43638013188214b4be381151085004e002803b00220304363825f17a10046002803b002202440168cff0c1604544218055252900460078007000a00ec24f93bb0a8a00dca17883910621ee48cd800b0b8a320a005c52d0c16) (q (ReplayFast.packedGroup 2 0x45440458cad00b611ac4e0800d009900160048025001600dc0cc84f71dfa0012004c0010022002c01b93d70a4217dc001800f03ea1ba400380090b26131c01f40118002004400b80368023004405a8e7c802350bc418929707ea02ac0ef8012800f0004114800106fe04d2001c00109c200040fd86e90292) (ReplayFast.packedGroup 1 0x806f0002052400080050316035c00186e9002e091c0038037098e00a405d80a700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38501 : (runProg 6 (evenMask 217) (s38501,get4 s38501 0) p38501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h96 h103 h106 h116 h120 h123 h124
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2710 116) 120) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R Z7134 u30 30),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4729,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),(R Z5296 u87 87),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z5821,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4104 u15 15) u115 115),(R (R Z7452 u30 30) u64 64),(R u65 Z206 65)⟩,⟨Z1137,(R Z4995 u15 15),Z1137,Z1137⟩,⟨Z2140,Z5419,Z2140,Z2140⟩,⟨(R u124 Z3091 124),Z6224,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4294 u115 115),(R Z7688 u30 30),(R Z461 u14 14)⟩,⟨Z1363,(R Z5088 u86 86),Z1363,Z1363⟩,⟨Z2342,(R Z5535 u103 103),Z2342,Z2342⟩,⟨Z3351,Z6474,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z679 78),(R Z4524 u103 103),(R Z7837 u46 46),(R u78 Z679 78)⟩,⟨Z1591,(R Z5193 u87 87),Z1591,Z1591⟩,⟨Z2495,Z5707,Z2495,Z2495⟩,⟨Z3581,(R (R Z6700 u46 46) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,Z7235,(R u65 Z26 65)⟩,⟨Z882,(R (R Z4919 u15 15) u86 86),Z882,Z882⟩,⟨Z1954,Z5332,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z5862 u114 114),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨Z281,(R Z4154 u86 86),(R Z7502 u30 30),Z281⟩,⟨(R u57 Z1239 57),(R (R (R Z5015 u15 15) u106 106) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5453,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6294,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z535,Z4340,(R (R Z7744 u30 30) u46 46),Z535⟩,⟨Z1394,(R (R Z5109 u86 86) u114 114),Z1394,Z1394⟩,⟨Z2401,Z5558,Z2401,Z2401⟩,⟨Z3390,(R Z6532 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4572 u106 106) u115 115),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5215 u87 87),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5730 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3637,(R Z6852 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R (R Z7289 u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4942 u15 15) u106 106),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1984,(R Z5365 u103 103),Z1984,Z1984⟩,⟨(R u57 Z2927 57),(R Z6028 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4198 u87 87),Z7602,(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R Z5037 u15 15) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u123 123),Z5474,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3232 u64 64),(R Z6348 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4388,(R Z7775 u64 64),(R u68 Z574 68)⟩,⟨(R Z1470 u30 30),(R (R Z5141 u86 86) u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,(R (R Z5653 u103 103) u106 106),Z2437,Z2437⟩,⟨Z3447,(R Z6598 u64 64),Z3447,Z3447⟩⟩,⟨⟨Z738,Z4618,Z738,Z738⟩,⟨Z1729,(R Z5249 u87 87),Z1729,Z1729⟩,⟨(R u53 Z2725 53),(R Z5760 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R Z6945 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4058 u15 15),(R Z7396 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4964 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2056 u56 56),Z5389,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2952 57),Z6148,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4246 u87 87),(R (R Z7651 u30 30) u64 64),(R u1 Z392 1)⟩,⟨Z1325,(R (R Z5065 u86 86) u87 87),Z1325,Z1325⟩,⟨(R u124 Z2287 124),(R Z5498 u114 114),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u120 Z3298 120),Z6416,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u78 Z626 78),Z4482,(R Z7811 u64 64),(R u78 Z626 78)⟩,⟨(R u78 Z1532 78),(R Z5164 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5675 u115 115),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,(R Z6658 u46 46),Z3534,Z3534⟩⟩,⟨⟨Z754,Z4666,Z754,Z754⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R Z5270 u87 87) u106 106),(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨(R u117 Z2744 117),Z5789,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3735,(R Z7023 u46 46),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R Z7151 u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u103 103),(R (R Z5305 u87 87) u115 115),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2819 53),(R Z5827 u114 114),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4120 u15 15),(R Z7464 u46 46),(R u65 Z213 65)⟩,⟨Z1146,(R Z5001 u15 15),Z1146,Z1146⟩,⟨(R Z2158 u46 46),Z5424,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u116 Z3095 116) 124),Z6246,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4310,(R Z7704 u64 64),(R u78 Z472 78)⟩,⟨Z1370,(R Z5093 u86 86),Z1370,Z1370⟩,⟨Z2347,(R Z5541 u103 103),Z2347,Z2347⟩,⟨Z3357,(R Z6491 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z683 78),(R Z4546 u103 103),(R (R Z7845 u46 46) u64 64),(R u78 Z683 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5199 u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2499,(R (R (R Z5712 u103 103) u106 106) u115 115),Z2499,Z2499⟩,⟨Z3591,Z6719,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7254 u30 30),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z4925 u15 15) u87 87),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1963,Z5339,Z1963,Z1963⟩,⟨(R u120 (R u116 Z2903 116) 120),Z5974,(R u120 (R u116 Z2903 116) 120),(R u120 (R u116 Z2903 116) 120)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4166 u86 86) u114 114),(R Z7535 u46 46),(R Z329 u103 103)⟩,⟨(R u57 Z1248 57),(R Z5021 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z5457 u103 103),Z2215,Z2215⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6310 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z543,(R Z4352 u115 115),(R Z7754 u30 30),Z543⟩,⟨(R u32 Z1405 32),(R (R Z5127 u86 86) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2406,Z5564,Z2406,Z2406⟩,⟨Z3417,(R Z6548 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z699 78),(R Z4584 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1689 65),(R Z5223 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u52 52),(R Z5736 u103 103),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,(R Z6870 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R Z7342 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4946 u15 15) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1992,(R Z5372 u103 103),Z1992,Z1992⟩,⟨(R u121 Z2932 121),Z6070,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4212 u87 87) u103 103),(R Z7617 u64 64),(R u68 Z365 68)⟩,⟨Z1296,(R (R Z5045 u15 15) u114 114),Z1296,Z1296⟩,⟨Z2243,Z5480,Z2243,Z2243⟩,⟨Z3237,(R Z6362 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z583 68),(R Z4400 u114 114),(R Z7786 u64 64),(R u68 Z583 68)⟩,⟨Z1474,(R (R Z5148 u86 86) u106 106),Z1474,Z1474⟩,⟨Z2446,(R Z5661 u103 103),Z2446,Z2446⟩,⟨Z3472,Z6610,Z3472,Z3472⟩⟩,⟨⟨Z742,(R Z4628 u114 114),Z742,Z742⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5256 u87 87),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2729 53),(R Z5766 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,(R Z6981 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4068 u15 15),(R Z7424 u30 30),(R u68 Z164 68)⟩,⟨Z1077,(R (R Z4969 u15 15) u106 106),Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u103 103),Z5395,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z2956 57),(R Z6168 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4254,Z7662,(R u65 Z418 65)⟩,⟨Z1331,(R (R Z5072 u86 86) u87 87),Z1331,Z1331⟩,⟨(R Z2316 u46 46),(R Z5521 u103 103),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6430,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4492 u114 114),(R Z7819 u46 46),(R u78 Z631 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5170 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2481,(R Z5681 u114 114),Z2481,Z2481⟩,⟨Z3540,(R Z6669 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨(R u4 Z1831 4),(R Z5277 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z5795,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3741,(R Z7031 u46 46),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R Z7163 u46 46),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4909 u15 15) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5318,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z5838 u114 114) u115 115),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z225,(R Z4134 u86 86),(R Z7478 u64 64),Z225⟩,⟨Z1154,(R (R Z5005 u15 15) u103 103),Z1154,Z1154⟩,⟨Z2189,Z5430,Z2189,Z2189⟩,⟨(R u124 (R Z3101 u123 123) 124),Z6262,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4322,Z7720,(R Z514 u15 15)⟩,⟨Z1379,(R Z5100 u86 86),Z1379,Z1379⟩,⟨Z2382,(R (R Z5545 u106 106) u114 114),Z2382,Z2382⟩,⟨Z3375,Z6502,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z687 78),(R Z4554 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5203 u87 87) u115 115),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2503,(R Z5718 u103 103),Z2503,Z2503⟩,⟨Z3596,Z6781,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7264 u64 64),(R u65 Z34 65)⟩,⟨Z919,(R (R Z4929 u15 15) u87 87),Z919,Z919⟩,⟨Z1970,Z5355,Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z5998,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z334,(R Z4181 u86 86),(R Z7556 u64 64),Z334⟩,⟨(R u57 Z1254 57),(R Z5027 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,(R Z5463 u103 103),Z2220,Z2220⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6326,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4368,(R (R Z7759 u30 30) u46 46),(R u4 Z554 4)⟩,⟨(R u124 Z1424 124),(R Z5131 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2413,Z5570,Z2413,Z2413⟩,⟨Z3424,(R Z6558 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z703 78),Z4592,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1700 65),(R Z5227 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R (R Z5742 u103 103) u114 114),Z2633,Z2633⟩,⟨Z3677,(R (R Z6880 u46 46) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3938,(R Z7369 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4952 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2003,(R (R Z5376 u106 106) u114 114),Z2003,Z2003⟩,⟨(R u121 Z2940 121),Z6110,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4220 u87 87),(R (R Z7629 u46 46) u64 64),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),(R Z5056 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2253,Z5486,Z2253,Z2253⟩,⟨(R Z3259 u123 123),Z6382,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u68 Z590 68),Z4418,(R (R Z7793 u46 46) u64 64),(R u68 Z590 68)⟩,⟨Z1481,(R (R (R Z5152 u86 86) u106 106) u115 115),Z1481,Z1481⟩,⟨(R Z2451 u103 103),(R Z5665 u106 106),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3491,Z6630,Z3491,Z3491⟩⟩,⟨⟨Z746,Z4644,Z746,Z746⟩,⟨Z1779,(R (R Z5260 u87 87) u103 103),Z1779,Z1779⟩,⟨(R u53 Z2736 53),(R Z5772 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3721,(R Z7005 u46 46),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4080 u15 15) u103 103),(R Z7434 u30 30),Z175⟩,⟨Z1092,(R (R Z4973 u15 15) u114 114),Z1092,Z1092⟩,⟨(R u57 Z2095 57),Z5401,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),(R Z6194 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4268,(R Z7674 u46 46),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5077 u86 86) u103 103),Z1338,Z1338⟩,⟨Z2321,Z5525,Z2321,Z2321⟩,⟨Z3321,(R Z6448 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z635 78),Z4508,Z7824,(R u78 Z635 78)⟩,⟨(R u32 Z1557 32),(R Z5176 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2485,(R Z5687 u114 114),Z2485,Z2485⟩,⟨Z3564,(R Z6676 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z785 78),(R Z4686 u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u53 Z1874 53),(R Z5283 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R (R Z5802 u114 114) u115 115),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3761,Z7042,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7191,(R u65 Z22 65)⟩,⟨Z865,(R (R Z4913 u15 15) u86 86),Z865,Z865⟩,⟨(R Z1945 u46 46),Z5325,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2893 120),(R Z5846 u115 115),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4146 u86 86) u103 103),(R (R Z7485 u46 46) u64 64),(R Z250 u14 14)⟩,⟨(R u32 Z1190 32),(R (R Z5011 u15 15) u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2196,Z5446,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6278 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z526,(R Z4330 u106 106),(R (R Z7729 u46 46) u64 64),Z526⟩,⟨(R Z1390 u123 123),(R (R Z5105 u86 86) u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u78 Z2389 78),Z5552,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3384,(R Z6518 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z691 78),(R Z4564 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1623 32),(R Z5210 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2507,(R Z5724 u103 103),Z2507,Z2507⟩,⟨Z3619,(R Z6828 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,Z7280,(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,(R (R Z4936 u15 15) u87 87),Z935,Z935⟩,⟨Z1974,Z5361,Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z6010,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4188 u86 86),Z7579,(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z5031 u15 15) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R (R Z5467 u106 106) u114 114),Z2230,Z2230⟩,⟨Z3207,(R Z6334 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z561 4),Z4376,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u4 Z561 4)⟩,⟨Z1447,(R Z5137 u86 86),Z1447,Z1447⟩,⟨Z2430,(R Z5576 u114 114),Z2430,Z2430⟩,⟨Z3441,Z6578,Z3441,Z3441⟩⟩,⟨⟨Z734,(R Z4600 u114 114),Z734,Z734⟩,⟨Z1717,(R Z5233 u87 87),Z1717,Z1717⟩,⟨(R u53 Z2721 53),(R Z5753 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,Z6914,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4051 u15 15) u86 86),(R Z7387 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1030 53),(R Z4957 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2039,Z5382,Z2039,Z2039⟩,⟨(R u121 Z2944 121),(R Z6130 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4230 u87 87) u114 114),(R Z7642 u64 64),(R u68 Z379 68)⟩,⟨Z1317,(R (R Z5061 u86 86) u87 87),Z1317,Z1317⟩,⟨(R Z2267 u60 60),Z5492,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u120 Z3292 120),Z6402,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z618,(R Z4474 u106 106),(R Z7802 u64 64),Z618⟩,⟨Z1496,(R Z5158 u86 86),Z1496,Z1496⟩,⟨Z2459,(R Z5671 u106 106),Z2459,Z2459⟩,⟨Z3505,(R Z6650 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z750,(R Z4649 u114 114),Z750,Z750⟩,⟨Z1789,(R (R Z5266 u87 87) u103 103),Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R (R Z5778 u106 106) u114 114),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,Z7013,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4096 u15 15),(R Z7447 u30 30),(R u1 Z186 1)⟩,⟨(R Z1100 u30 30),(R (R Z4991 u15 15) u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5407 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z6212,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z436,Z4278,(R Z7681 u64 64),Z436⟩,⟨Z1347,(R Z5081 u86 86),Z1347,Z1347⟩,⟨Z2326,Z5531,Z2326,Z2326⟩,⟨Z3335,Z6458,Z3335,Z3335⟩⟩,⟨⟨Z640,Z4512,(R Z7831 u64 64),Z640⟩,⟨Z1564,(R (R Z5182 u86 86) u114 114),Z1564,Z1564⟩,⟨Z2490,(R (R Z5693 u114 114) u115 115),Z2490,Z2490⟩,⟨Z3574,(R Z6688 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z793,(R Z4702 u115 115),Z793,Z793⟩,⟨(R u53 Z1885 53),(R Z5290 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z5810 u115 115),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3776,Z7087,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R (R Z7136 u30 30) u64 64),(R u1 Z8 1)⟩,⟨(R u1 Z823 1),Z4730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1907 117),(R Z5297 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z5822,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R Z4114 u15 15),(R Z7457 u46 46),(R u65 Z207 65)⟩,⟨Z1139,(R (R Z4996 u15 15) u114 114),Z1139,Z1139⟩,⟨Z2151,(R Z5420 u103 103),Z2151,Z2151⟩,⟨(R u124 (R u116 Z3092 116) 124),(R Z6232 u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4296 u115 115),(R Z7694 u30 30),(R Z462 u14 14)⟩,⟨Z1364,(R Z5090 u86 86),Z1364,Z1364⟩,⟨Z2344,(R (R Z5536 u103 103) u114 114),Z2344,Z2344⟩,⟨Z3352,(R Z6478 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z680 78),(R Z4528 u103 103),(R (R Z7839 u46 46) u64 64),(R u78 Z680 78)⟩,⟨Z1592,(R Z5196 u87 87),Z1592,Z1592⟩,⟨Z2496,(R (R Z5709 u103 103) u106 106),Z2496,Z2496⟩,⟨Z3585,(R Z6706 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R Z7237 u64 64),(R u65 Z27 65)⟩,⟨Z887,(R (R Z4920 u15 15) u86 86),Z887,Z887⟩,⟨Z1955,Z5333,Z1955,Z1955⟩,⟨(R u120 Z2899 120),(R Z5868 u115 115),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4156 u86 86),(R Z7511 u64 64),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R (R (R Z5016 u15 15) u106 106) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,(R (R Z5454 u103 103) u106 106),Z2208,Z2208⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6298,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z538,Z4344,(R Z7745 u30 30),Z538⟩,⟨(R u32 Z1395 32),(R (R Z5110 u86 86) u115 115),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2402,Z5559,Z2402,Z2402⟩,⟨Z3412,(R Z6534 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z696 78),(R Z4581 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,(R (R Z5217 u87 87) u115 115),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5731 u103 103),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3641,(R Z6855 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R Z7291 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z4943 u15 15),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z1985,(R Z5366 u103 103),Z1985,Z1985⟩,⟨(R u57 Z2928 57),Z6050,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4200 u87 87),(R Z7604 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5040 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u123 123),(R Z5475 u114 114),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3233 u64 64),Z6350,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4392,(R Z7778 u46 46),(R u68 Z577 68)⟩,⟨(R Z1471 u30 30),(R (R (R Z5142 u86 86) u103 103) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2439,(R Z5654 u103 103),Z2439,Z2439⟩,⟨Z3469,(R Z6600 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z739,Z4620,Z739,Z739⟩,⟨Z1734,(R Z5250 u87 87),Z1734,Z1734⟩,⟨(R u53 Z2726 53),(R Z5761 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,(R Z6958 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4060 u15 15),(R Z7410 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R Z4965 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2070 120),Z5390,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2953 57),Z6150,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4248 u87 87),(R Z7656 u46 46),(R u1 Z398 1)⟩,⟨Z1326,(R (R Z5066 u86 86) u87 87),Z1326,Z1326⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5501 u115 115),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6418,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4484,(R Z7812 u46 46),(R u78 Z627 78)⟩,⟨Z1533,(R Z5165 u86 86),Z1533,Z1533⟩,⟨(R (R Z2477 u46 46) u64 64),Z5678,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3536,(R Z6660 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z755,Z4667,Z755,Z755⟩,⟨(R u4 Z1822 4),(R (R (R Z5271 u87 87) u106 106) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z5790 u114 114),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3737,(R Z7026 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3792,Z7155,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4905 u15 15) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z5306 u87 87) u115 115),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z5830 u115 115),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4122 u86 86) u87 87),(R Z7467 u64 64),(R u65 Z214 65)⟩,⟨Z1150,(R (R (R Z5002 u15 15) u103 103) u106 106),Z1150,Z1150⟩,⟨(R Z2159 u46 46),(R Z5425 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u116 Z3096 116) 124),Z6250,(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4312,(R Z7708 u46 46),(R u78 Z478 78)⟩,⟨Z1372,(R Z5094 u86 86),Z1372,Z1372⟩,⟨Z2376,(R Z5542 u106 106),Z2376,Z2376⟩,⟨Z3359,(R Z6492 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z684 78),(R Z4548 u103 103),(R Z7847 u64 64),(R u78 Z684 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5200 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2500,(R (R Z5715 u103 103) u106 106),Z2500,Z2500⟩,⟨Z3593,(R Z6730 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R (R Z7256 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R (R Z4926 u15 15) u87 87) u103 103),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1965,(R Z5352 u103 103),Z1965,Z1965⟩,⟨(R u120 (R u116 Z2904 116) 120),Z5982,(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4168 u86 86) u114 114),(R Z7538 u64 64),(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1250 57),(R Z5022 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2216,(R (R Z5458 u103 103) u114 114),Z2216,Z2216⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6314,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z544,Z4362,(R (R Z7755 u30 30) u46 46),Z544⟩,⟨(R u32 Z1406 32),(R (R Z5128 u86 86) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2407,Z5565,Z2407,Z2407⟩,⟨Z3418,(R Z6550 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z700 78),(R Z4586 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1692 65),(R (R Z5224 u87 87) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u52 52),(R Z5737 u103 103),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3671,(R Z6873 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,Z7350,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4947 u15 15) u115 115),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1995,(R Z5373 u106 106),Z1995,Z1995⟩,⟨(R u121 Z2933 121),Z6078,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4214 u87 87) u106 106),(R Z7622 u64 64),(R u68 Z366 68)⟩,⟨Z1302,(R (R Z5046 u15 15) u114 114),Z1302,Z1302⟩,⟨Z2244,Z5481,Z2244,Z2244⟩,⟨Z3247,(R Z6364 u30 30),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z586 68),(R Z4402 u115 115),(R Z7787 u46 46),(R u68 Z586 68)⟩,⟨Z1475,(R (R Z5149 u86 86) u106 106),Z1475,Z1475⟩,⟨(R Z2448 u103 103),(R Z5662 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3475,(R Z6614 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z743,(R Z4630 u115 115),Z743,Z743⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5257 u87 87),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u53 Z2731 53),(R Z5767 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3712,(R Z6991 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4073 u15 15),(R Z7430 u46 46),(R u68 Z165 68)⟩,⟨Z1079,(R Z4970 u15 15),Z1079,Z1079⟩,⟨Z2083,Z5396,Z2083,Z2083⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6174,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4256,(R Z7663 u46 46),(R u65 Z421 65)⟩,⟨Z1335,(R Z5073 u86 86),Z1335,Z1335⟩,⟨(R Z2318 u46 46),(R Z5522 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3317,(R Z6434 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),(R Z4494 u115 115),Z7820,(R u78 Z632 78)⟩,⟨Z1553,(R Z5171 u86 86),Z1553,Z1553⟩,⟨Z2482,(R Z5682 u115 115),Z2482,Z2482⟩,⟨Z3543,(R Z6670 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4674 u114 114) u115 115),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1833 4),(R Z5278 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z5796 u114 114),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R (R Z7033 u46 46) u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R Z7166 u64 64),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1936,Z5320,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2890 116) 120),(R Z5841 u114 114),(R u120 (R u116 Z2890 116) 120),(R u120 (R u116 Z2890 116) 120)⟩⟩,⟨⟨Z228,(R Z4136 u86 86),(R Z7479 u46 46),Z228⟩,⟨Z1182,(R (R (R Z5006 u15 15) u103 103) u114 114),Z1182,Z1182⟩,⟨Z2193,(R Z5443 u103 103),Z2193,Z2193⟩,⟨Z3105,Z6270,Z3105,Z3105⟩⟩,⟨⟨(R Z515 u15 15),Z4324,(R Z7722 u64 64),(R Z515 u15 15)⟩,⟨Z1381,(R Z5101 u86 86),Z1381,Z1381⟩,⟨(R u78 Z2383 78),(R (R Z5546 u106 106) u115 115),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3376,Z6510,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z688 78),(R Z4556 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1611 32),(R Z5206 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2504,(R (R Z5719 u103 103) u114 114),Z2504,Z2504⟩,⟨Z3613,(R Z6789 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7274 u46 46),Z35⟩,⟨Z922,(R (R Z4930 u15 15) u87 87),Z922,Z922⟩,⟨Z1971,Z5356,Z1971,Z1971⟩,⟨(R u57 Z2916 57),Z6002,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4182 u86 86),(R (R Z7563 u46 46) u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R Z5028 u15 15),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,(R Z5464 u106 106),Z2222,Z2222⟩,⟨Z3200,Z6328,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z555 4),Z4373,(R Z7760 u30 30),(R u4 Z555 4)⟩,⟨(R u124 Z1430 124),(R (R Z5132 u86 86) u114 114),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2415,Z5571,Z2415,Z2415⟩,⟨Z3425,(R Z6560 u30 30),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z704 78),Z4594,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1703 65),(R Z5228 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R (R Z5745 u103 103) u115 115),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3680,(R Z6882 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3970,(R Z7376 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z4954 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,(R (R Z5377 u106 106) u115 115),Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z6118,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4222 u87 87),(R Z7631 u64 64),(R u68 Z373 68)⟩,⟨Z1312,(R (R Z5057 u86 86) u87 87),Z1312,Z1312⟩,⟨Z2255,Z5487,Z2255,Z2255⟩,⟨(R Z3260 u123 123),(R Z6386 u46 46),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u68 Z592 68),Z4420,(R Z7795 u64 64),(R u68 Z592 68)⟩,⟨Z1485,(R (R Z5155 u86 86) u106 106),Z1485,Z1485⟩,⟨(R Z2452 u103 103),(R (R Z5666 u106 106) u114 114),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3495,Z6634,Z3495,Z3495⟩⟩,⟨⟨Z747,Z4645,Z747,Z747⟩,⟨Z1782,(R (R Z5261 u87 87) u103 103),Z1782,Z1782⟩,⟨(R u117 Z2737 117),(R Z5773 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,(R Z7008 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4084 u15 15) u106 106),Z7441,(R u1 Z176 1)⟩,⟨Z1095,(R (R Z4974 u15 15) u115 115),Z1095,Z1095⟩,⟨(R u57 Z2100 57),Z5402,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),Z6202,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4272 u103 103),Z7675,(R u65 Z428 65)⟩,⟨Z1339,(R (R Z5078 u86 86) u106 106),Z1339,Z1339⟩,⟨Z2322,(R Z5526 u114 114),Z2322,Z2322⟩,⟨Z3323,Z6450,Z3323,Z3323⟩⟩,⟨⟨Z637,Z4509,(R Z7826 u64 64),Z637⟩,⟨(R u32 Z1558 32),(R Z5177 u86 86),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2487,(R Z5688 u115 115),Z2487,Z2487⟩,⟨Z3566,Z6678,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z786 78),(R Z4688 u114 114),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u53 Z1877 53),(R Z5284 u87 87),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2759 53),(R Z5805 u114 114),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3762,Z7071,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7199,(R u65 Z23 65)⟩,⟨Z869,(R (R Z4914 u15 15) u86 86),Z869,Z869⟩,⟨(R Z1948 u46 46),Z5326,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2894 120),Z5852,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4148 u86 86) u103 103),(R Z7487 u64 64),(R u78 Z263 78)⟩,⟨(R Z1205 u56 56),(R (R Z5012 u15 15) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2197,Z5447,Z2197,Z2197⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6284,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z529,(R Z4332 u106 106),(R Z7731 u64 64),Z529⟩,⟨(R Z1391 u123 123),(R Z5106 u86 86),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u78 Z2390 78),(R Z5553 u114 114),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3385,(R Z6520 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4566 u106 106) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5211 u87 87) u103 103),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5725 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3620,(R Z6835 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R Z7282 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,(R Z4938 u15 15),Z938,Z938⟩,⟨Z1975,Z5362,Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z6014 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4190 u87 87),Z7585,(R u4 Z345 4)⟩,⟨(R u121 Z1274 121),(R Z5034 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,(R Z5471 u106 106),Z2233,Z2233⟩,⟨Z3208,Z6338,Z3208,Z3208⟩⟩,⟨⟨(R u4 Z563 4),(R Z4380 u103 103),(R (R Z7767 u30 30) u64 64),(R u4 Z563 4)⟩,⟨Z1459,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1459,Z1459⟩,⟨Z2431,(R Z5579 u115 115),Z2431,Z2431⟩,⟨Z3443,Z6582,Z3443,Z3443⟩⟩,⟨⟨Z735,(R Z4602 u115 115),Z735,Z735⟩,⟨Z1720,(R Z5234 u87 87),Z1720,Z1720⟩,⟨(R u53 Z2722 53),(R Z5754 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,(R Z6916 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4052 u15 15) u86 86),(R Z7388 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4958 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2052,Z5383,Z2052,Z2052⟩,⟨(R (R u121 Z2945 121) u123 123),Z6134,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z384,(R (R Z4232 u87 87) u114 114),(R Z7643 u30 30),Z384⟩,⟨Z1319,(R (R (R Z5062 u86 86) u87 87) u103 103),Z1319,Z1319⟩,⟨(R Z2268 u60 60),Z5493,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3293,Z6406,Z3293,Z3293⟩⟩,⟨⟨Z619,(R Z4476 u106 106),(R Z7804 u46 46),Z619⟩,⟨Z1497,(R (R Z5159 u86 86) u114 114),Z1497,Z1497⟩,⟨Z2461,Z5672,Z2461,Z2461⟩,⟨Z3527,(R Z6652 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z751,(R Z4652 u114 114),Z751,Z751⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5267 u87 87) u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u117 Z2741 117),(R (R Z5781 u106 106) u115 115),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,(R Z7015 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z4098 u15 15) u114 114),(R Z7448 u30 30),(R u1 Z187 1)⟩,⟨(R Z1101 u30 30),(R (R Z4992 u15 15) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5410 u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),Z6214,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z440,Z4288,(R Z7682 u46 46),Z440⟩,⟨Z1349,(R (R Z5082 u86 86) u114 114),Z1349,Z1349⟩,⟨Z2332,(R (R Z5532 u103 103) u106 106),Z2332,Z2332⟩,⟨Z3337,Z6462,Z3337,Z3337⟩⟩,⟨⟨Z641,(R (R Z4516 u103 103) u106 106),(R Z7833 u46 46),Z641⟩,⟨Z1566,(R (R Z5185 u86 86) u115 115),Z1566,Z1566⟩,⟨Z2491,(R Z5697 u114 114),Z2491,Z2491⟩,⟨Z3575,(R Z6690 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z797 78),(R Z4704 u115 115),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1888 53),(R Z5291 u87 87),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),Z5816,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,(R Z7117 u64 64),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R Z7141 u46 46),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),Z4731,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1914 117),(R (R Z5301 u87 87) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),(R (R Z5823 u114 114) u115 115),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4116 u15 15),Z7458,(R u65 Z208 65)⟩,⟨Z1141,(R (R Z4997 u15 15) u115 115),Z1141,Z1141⟩,⟨Z2152,Z5422,Z2152,Z2152⟩,⟨(R u124 (R u116 Z3093 116) 124),Z6234,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨Z464,Z4306,(R (R Z7696 u30 30) u64 64),Z464⟩,⟨Z1368,(R (R Z5091 u86 86) u103 103),Z1368,Z1368⟩,⟨Z2345,(R (R Z5537 u103 103) u115 115),Z2345,Z2345⟩,⟨Z3353,(R Z6489 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4532 u103 103) u114 114),(R Z7841 u64 64),(R u78 Z681 78)⟩,⟨Z1595,(R (R Z5197 u87 87) u103 103),Z1595,Z1595⟩,⟨Z2497,(R (R Z5710 u103 103) u106 106),Z2497,Z2497⟩,⟨Z3586,(R Z6708 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,Z7245,(R u65 Z28 65)⟩,⟨Z888,(R (R Z4921 u15 15) u87 87),Z888,Z888⟩,⟨Z1959,(R Z5335 u115 115),Z1959,Z1959⟩,⟨(R u120 Z2900 120),Z5903,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4158 u86 86),(R Z7528 u30 30),(R Z303 u15 15)⟩,⟨(R u57 Z1244 57),(R (R Z5019 u15 15) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z5455 u103 103),Z2210,Z2210⟩,⟨Z3158,Z6302,Z3158,Z3158⟩⟩,⟨⟨Z540,(R Z4346 u114 114),(R (R Z7747 u30 30) u64 64),Z540⟩,⟨Z1396,(R Z5113 u86 86),Z1396,Z1396⟩,⟨Z2403,(R Z5560 u114 114),Z2403,Z2403⟩,⟨Z3413,(R Z6538 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z697 78),(R Z4582 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u1 Z1663 1),(R Z5220 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5732 u103 103) u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,(R Z6862 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7306 u64 64),Z88⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4944 u15 15),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1986,(R (R Z5367 u103 103) u114 114),Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z6054,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4206 u87 87),(R Z7611 u64 64),(R u4 Z353 4)⟩,⟨Z1282,(R Z5041 u15 15),Z1282,Z1282⟩,⟨(R Z2241 u123 123),(R Z5476 u115 115),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3234 u64 64),Z6354,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4396,(R Z7781 u64 64),(R u68 Z580 68)⟩,⟨(R Z1472 u30 30),(R (R Z5146 u86 86) u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2440,(R Z5655 u103 103),Z2440,Z2440⟩,⟨Z3470,Z6602,Z3470,Z3470⟩⟩,⟨⟨Z740,Z4624,Z740,Z740⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5251 u87 87),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u53 Z2727 53),(R (R Z5762 u106 106) u114 114),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3696,Z6968,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4064 u15 15),Z7420,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z4967 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2072 120),(R Z5391 u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2954 57),(R Z6154 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4250 u87 87),Z7657,(R u1 Z404 1)⟩,⟨Z1328,(R (R (R Z5067 u86 86) u87 87) u114 114),Z1328,Z1328⟩,⟨Z2295,(R Z5502 u115 115),Z2295,Z2295⟩,⟨(R u124 Z3302 124),Z6422,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4488,(R (R Z7814 u46 46) u64 64),(R u78 Z628 78)⟩,⟨(R u78 Z1536 78),(R (R Z5166 u86 86) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5679,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3538,Z6662,Z3538,Z3538⟩⟩,⟨⟨Z756,Z4668,Z756,Z756⟩,⟨(R u4 Z1825 4),(R (R Z5275 u87 87) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z5791 u115 115),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3738,Z7028,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7160,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4906 u15 15) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5312 u87 87),Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R Z5831 u115 115),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4126 u86 86),(R Z7473 u64 64),(R u65 Z218 65)⟩,⟨Z1151,(R (R Z5003 u15 15) u103 103),Z1151,Z1151⟩,⟨(R Z2161 u46 46),(R Z5426 u115 115),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3097 124),(R Z6254 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4314,(R Z7717 u64 64),(R Z490 u106 106)⟩,⟨Z1373,(R Z5095 u86 86),Z1373,Z1373⟩,⟨Z2377,(R Z5543 u106 106),Z2377,Z2377⟩,⟨Z3372,(R Z6494 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z685 78),(R Z4550 u103 103),(R (R Z7850 u46 46) u64 64),(R u78 Z685 78)⟩,⟨(R Z1602 u96 96),(R Z5201 u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2501,(R (R Z5716 u103 103) u106 106),Z2501,Z2501⟩,⟨Z3594,Z6734,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7261 u46 46),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z4927 u15 15) u87 87) u106 106),(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z916 u84 84) u86 86) u114 114)⟩,⟨Z1966,(R Z5353 u106 106),Z1966,Z1966⟩,⟨(R u120 Z2905 120),Z5986,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z4170 u86 86) u115 115),(R Z7542 u46 46),(R (R Z332 u87 87) u103 103)⟩,⟨(R u57 Z1251 57),(R (R Z5023 u15 15) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,(R (R Z5459 u103 103) u115 115),Z2217,Z2217⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6318,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4364,(R Z7756 u30 30),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),(R Z5129 u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2409,(R Z5566 u114 114),Z2409,Z2409⟩,⟨Z3420,(R (R Z6553 u30 30) u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z701 78),(R Z4588 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1694 65),(R (R Z5225 u87 87) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R (R (R Z5738 u103 103) u114 114) u115 115),Z2585,Z2585⟩,⟨Z3674,(R Z6874 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3910,(R (R Z7358 u30 30) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R Z4950 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1998,(R Z5374 u106 106),Z1998,Z1998⟩,⟨(R u121 Z2934 121),(R Z6098 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4216 u87 87) u106 106),(R Z7623 u46 46),(R u68 Z367 68)⟩,⟨Z1304,(R (R Z5049 u15 15) u115 115),Z1304,Z1304⟩,⟨Z2247,(R Z5482 u114 114),Z2247,Z2247⟩,⟨Z3257,Z6370,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z587 68),Z4414,(R Z7790 u64 64),(R u68 Z587 68)⟩,⟨Z1476,(R (R Z5150 u86 86) u106 106),Z1476,Z1476⟩,⟨(R Z2449 u103 103),(R Z5663 u106 106),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3477,(R Z6626 u64 64),Z3477,Z3477⟩⟩,⟨⟨Z744,(R Z4632 u115 115),Z744,Z744⟩,⟨Z1765,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R (R Z5768 u106 106) u114 114),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,(R (R Z6997 u30 30) u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4075 u15 15),Z7431,(R u68 Z168 68)⟩,⟨Z1082,(R Z4971 u15 15),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5397 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6182,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4258,(R Z7666 u64 64),(R u65 Z422 65)⟩,⟨Z1336,(R Z5074 u86 86),Z1336,Z1336⟩,⟨(R Z2319 u46 46),Z5523,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3318,Z6438,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z633 78),(R Z4496 u115 115),(R Z7822 u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1554 32),(R (R Z5172 u86 86) u114 114),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2483,Z5685,Z2483,Z2483⟩,⟨Z3550,(R Z6672 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4676 u114 114) u115 115),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1836 4),(R (R Z5279 u87 87) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z5800,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,(R Z7035 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R (R Z7169 u46 46) u64 64),(R u65 Z20 65)⟩,⟨Z859,(R (R (R Z4911 u15 15) u86 86) u106 106),Z859,Z859⟩,⟨Z1937,(R Z5321 u114 114),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2891 116) 120),(R Z5842 u114 114),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z244,(R Z4142 u86 86),(R Z7482 u64 64),Z244⟩,⟨(R u32 Z1184 32),(R (R (R Z5007 u15 15) u103 103) u115 115),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2194,(R Z5444 u106 106),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6272,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z517,(R Z4326 u103 103),(R Z7726 u64 64),Z517⟩,⟨Z1384,(R Z5103 u86 86),Z1384,Z1384⟩,⟨(R u78 Z2384 78),(R Z5549 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3380,Z6512,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),(R Z4558 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1612 32),(R Z5207 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2505,(R (R Z5720 u103 103) u115 115),Z2505,Z2505⟩,⟨Z3614,(R Z6792 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,Z7275,(R u4 (R u1 Z36 1) 4)⟩,⟨Z924,(R (R (R Z4932 u15 15) u87 87) u115 115),Z924,Z924⟩,⟨Z1972,(R Z5357 u114 114),Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z6006,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4186 u86 86),Z7575,(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z5029 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z5465 u106 106),Z2224,Z2224⟩,⟨Z3205,Z6330,Z3205,Z3205⟩⟩,⟨⟨(R u4 Z557 4),Z4374,(R (R Z7762 u30 30) u64 64),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),(R (R Z5133 u86 86) u115 115),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2418,(R (R Z5572 u114 114) u115 115),Z2418,Z2418⟩,⟨Z3427,(R (R Z6566 u30 30) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z732,Z4596,Z732,Z732⟩,⟨Z1706,(R (R Z5229 u87 87) u114 114),Z1706,Z1706⟩,⟨(R Z2635 u52 52),(R (R Z5746 u103 103) u115 115),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3682,Z6898,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4049 u15 15) u86 86),(R Z7379 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4955 u15 15) u103 103),Z1023,Z1023⟩,⟨Z2032,(R Z5380 u106 106),Z2032,Z2032⟩,⟨(R u121 Z2942 121),Z6122,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4224 u87 87),(R Z7633 u30 30),(R u68 Z377 68)⟩,⟨(R Z1313 u30 30),(R (R Z5058 u86 86) u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2264,(R Z5488 u114 114),Z2264,Z2264⟩,⟨(R Z3263 u123 123),(R Z6398 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z595,(R Z4470 u103 103),Z7797,Z595⟩,⟨Z1487,(R (R Z5156 u86 86) u106 106),Z1487,Z1487⟩,⟨(R Z2453 u103 103),(R (R Z5667 u106 106) u115 115),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3501,(R Z6638 u46 46),Z3501,Z3501⟩⟩,⟨⟨Z748,Z4647,Z748,Z748⟩,⟨Z1787,(R (R (R Z5262 u87 87) u103 103) u114 114),Z1787,Z1787⟩,⟨(R u117 Z2738 117),(R (R (R Z5774 u106 106) u114 114) u115 115),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,Z7009,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4088 u15 15),(R Z7443 u64 64),(R u1 Z180 1)⟩,⟨(R Z1098 u30 30),(R Z4977 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2121 121),(R (R Z5403 u114 114) u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),Z6206,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4274 u106 106),(R Z7677 u64 64),(R u65 Z430 65)⟩,⟨Z1340,(R Z5079 u86 86),Z1340,Z1340⟩,⟨Z2323,(R Z5527 u115 115),Z2323,Z2323⟩,⟨Z3325,(R Z6454 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z638,Z4510,(R Z7827 u46 46),Z638⟩,⟨(R u32 Z1560 32),(R (R (R Z5178 u86 86) u114 114) u115 115),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2488,Z5691,Z2488,Z2488⟩,⟨Z3568,Z6680,Z3568,Z3568⟩⟩,⟨⟨(R u78 Z788 78),(R Z4690 u114 114),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u53 Z1879 53),(R Z5285 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z5806 u114 114),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3763,Z7079,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R Z7201 u64 64),(R u65 Z24 65)⟩,⟨Z875,(R (R (R Z4915 u15 15) u86 86) u114 114),Z875,Z875⟩,⟨(R Z1949 u46 46),Z5328,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R (R Z5855 u114 114) u115 115),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4150 u86 86) u106 106),Z7495,(R u78 Z269 78)⟩,⟨(R (R (R (R Z1229 u84 84) u86 86) u87 87) u96 96),(R (R Z5013 u15 15) u106 106),(R (R (R (R Z1229 u84 84) u86 86) u87 87) u96 96),(R (R (R (R Z1229 u84 84) u86 86) u87 87) u96 96)⟩,⟨Z2198,(R Z5448 u114 114),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6290 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z531,Z4336,(R (R Z7737 u30 30) u46 46),Z531⟩,⟨(R Z1392 u123 123),(R Z5107 u86 86),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u78 Z2394 78),(R Z5554 u115 115),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3386,Z6524,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4568 u106 106) u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5212 u87 87) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5726 u103 103) u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3629,(R Z6838 u64 64),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R Z7286 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,(R Z4940 u15 15),Z940,Z940⟩,⟨Z1976,(R (R Z5363 u103 103) u106 106),Z1976,Z1976⟩,⟨(R u57 Z2922 57),Z6020,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4194 u87 87),(R Z7587 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R Z5035 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u123 123),(R Z5472 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3209,Z6340,Z3209,Z3209⟩⟩,⟨⟨(R u4 Z564 4),(R Z4382 u106 106),(R Z7772 u46 46),(R u4 Z564 4)⟩,⟨Z1464,(R (R Z5139 u86 86) u103 103),Z1464,Z1464⟩,⟨Z2433,(R Z5580 u115 115),Z2433,Z2433⟩,⟨Z3445,(R Z6588 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z736,(R Z4604 u115 115),Z736,Z736⟩,⟨Z1723,(R (R Z5247 u87 87) u103 103),Z1723,Z1723⟩,⟨(R u53 Z2723 53),(R (R Z5755 u106 106) u114 114),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3689,(R Z6931 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4054 u15 15) u87 87),(R Z7391 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z4959 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2053 u56 56),(R Z5384 u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2946,Z6138,Z2946,Z2946⟩⟩,⟨⟨Z387,(R (R Z4234 u87 87) u115 115),(R (R Z7648 u30 30) u46 46),Z387⟩,⟨Z1320,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1320,Z1320⟩,⟨(R u124 Z2274 124),(R (R Z5494 u114 114) u115 115),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6410 u30 30),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4478,Z7805,(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,(R (R Z5160 u86 86) u115 115),Z1498,Z1498⟩,⟨Z2463,Z5673,Z2463,Z2463⟩,⟨Z3530,Z6654,Z3530,Z3530⟩⟩,⟨⟨Z752,(R Z4656 u115 115),Z752,Z752⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R Z5268 u87 87) u106 106),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u117 Z2742 117),(R (R Z5782 u106 106) u115 115),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,(R Z7018 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4100 u15 15) u114 114),(R (R Z7449 u30 30) u46 46),(R u1 Z193 1)⟩,⟨Z1132,(R Z4993 u15 15),Z1132,Z1132⟩,⟨(R u121 Z2128 121),(R Z5411 u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z6218 u46 46),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨Z450,(R Z4290 u114 114),(R (R Z7684 u46 46) u64 64),Z450⟩,⟨Z1355,(R Z5086 u86 86),Z1355,Z1355⟩,⟨Z2334,(R Z5533 u103 103),Z2334,Z2334⟩,⟨Z3339,Z6466,Z3339,Z3339⟩⟩,⟨⟨Z645,(R Z4518 u103 103),Z7834,Z645⟩,⟨Z1568,(R (R Z5186 u86 86) u115 115),Z1568,Z1568⟩,⟨Z2493,(R Z5700 u115 115),Z2493,Z2493⟩,⟨Z3577,(R Z6692 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z799 78),(R Z4706 u115 115),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1891 53),(R (R Z5292 u87 87) u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5817 u114 114),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3780,(R Z7127 u64 64),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R Z7144 u64 64),(R u1 Z11 1)⟩,⟨Z833,Z4732,Z833,Z833⟩,⟨(R u117 Z1917 117),(R (R Z5302 u87 87) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),(R Z5826 u114 114),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4118 u15 15),(R Z7460 u64 64),(R u65 Z212 65)⟩,⟨Z1143,(R Z5000 u15 15),Z1143,Z1143⟩,⟨(R Z2157 u46 46),Z5423,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3094 124),Z6242,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4308,Z7702,(R Z466 u14 14)⟩,⟨Z1369,(R (R Z5092 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2346,(R Z5540 u103 103),Z2346,Z2346⟩,⟨Z3355,(R Z6490 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4536 u103 103) u115 115),(R Z7843 u46 46),(R u78 Z682 78)⟩,⟨Z1598,(R (R Z5198 u87 87) u106 106),Z1598,Z1598⟩,⟨Z2498,(R (R (R Z5711 u103 103) u106 106) u114 114),Z2498,Z2498⟩,⟨Z3589,Z6716,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R (R Z7253 u30 30) u46 46),(R u65 Z29 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z4923 u15 15) u87 87),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1961,Z5338,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2902 116) 120),Z5970,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4160 u86 86),(R (R Z7530 u30 30) u64 64),(R Z306 u15 15)⟩,⟨(R u57 Z1245 57),(R (R Z5020 u15 15) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,(R Z5456 u103 103),Z2212,Z2212⟩,⟨(R (R Z3179 u46 46) u64 64),Z6306,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z541,(R Z4350 u115 115),(R (R Z7753 u30 30) u64 64),Z541⟩,⟨(R u32 Z1399 32),(R Z5114 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2404,(R Z5561 u115 115),Z2404,Z2404⟩,⟨Z3415,(R Z6546 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z698 78),(R Z4583 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1680,(R Z5221 u87 87),Z1680,Z1680⟩,⟨Z2580,(R (R Z5733 u103 103) u115 115),Z2580,Z2580⟩,⟨Z3647,(R Z6868 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,Z7327,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z4945 u15 15),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨Z1990,(R Z5371 u103 103),Z1990,Z1990⟩,⟨(R u121 Z2931 121),Z6066,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4210 u87 87) u103 103),(R Z7614 u46 46),(R u68 Z361 68)⟩,⟨Z1288,(R (R (R Z5042 u15 15) u114 114) u115 115),Z1288,Z1288⟩,⟨Z2242,Z5479,Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z6358,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4398 u114 114),(R Z7783 u46 46),(R u68 Z581 68)⟩,⟨Z1473,(R (R Z5147 u86 86) u103 103),Z1473,Z1473⟩,⟨Z2443,(R Z5656 u103 103),Z2443,Z2443⟩,⟨Z3471,Z6606,Z3471,Z3471⟩⟩,⟨⟨Z741,(R Z4626 u114 114),Z741,Z741⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z5252 u87 87) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u53 Z2728 53),(R (R Z5763 u106 106) u115 115),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3707,(R Z6970 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4066 u15 15),(R Z7422 u64 64),(R u68 Z161 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4968 u15 15) u103 103),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u120 Z2076 120),(R Z5392 u115 115),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2955 57),(R Z6166 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4252 u87 87),(R Z7659 u64 64),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z5071 u86 86) u87 87),Z1330,Z1330⟩,⟨Z2310,Z5508,Z2310,Z2310⟩,⟨(R u120 Z3304 120),Z6426,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4490 u114 114),(R Z7816 u64 64),(R u78 Z629 78)⟩,⟨(R u78 Z1545 78),(R (R Z5167 u86 86) u115 115),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2479 u64 64),Z5680,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3539,Z6664,Z3539,Z3539⟩⟩,⟨⟨Z757,Z4671,Z757,Z757⟩,⟨(R u4 Z1827 4),(R (R Z5276 u87 87) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z5794,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3739,(R Z7030 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7162 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4907 u15 15) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5317 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2822 53),Z5837,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4130 u86 86),(R Z7475 u46 46),(R u65 Z219 65)⟩,⟨Z1153,(R (R Z5004 u15 15) u103 103),Z1153,Z1153⟩,⟨(R Z2162 u46 46),Z5429,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z6258,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨Z493,Z4316,(R Z7719 u46 46),Z493⟩,⟨Z1375,(R (R Z5096 u86 86) u114 114),Z1375,Z1375⟩,⟨(R u78 Z2378 78),(R Z5544 u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3373,Z6498,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z686 78),(R Z4552 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5202 u87 87) u114 114),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2502,(R Z5717 u103 103),Z2502,Z2502⟩,⟨Z3595,(R Z6763 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7262,(R u65 Z33 65)⟩,⟨Z917,(R (R Z4928 u15 15) u87 87),Z917,Z917⟩,⟨Z1968,Z5354,Z1968,Z1968⟩,⟨(R u120 Z2909 120),(R Z5990 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R Z4172 u86 86) u115 115),(R Z7545 u64 64),(R (R Z333 u87 87) u103 103)⟩,⟨(R u57 Z1253 57),(R (R Z5024 u15 15) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2219,(R Z5462 u103 103),Z2219,Z2219⟩,⟨(R (R Z3183 u30 30) u46 46),Z6322,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z551 4),Z4366,(R (R Z7758 u30 30) u64 64),(R u4 Z551 4)⟩,⟨Z1423,(R Z5130 u86 86),Z1423,Z1423⟩,⟨Z2412,(R Z5567 u115 115),Z2412,Z2412⟩,⟨Z3422,(R (R Z6554 u30 30) u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z702 78),Z4590,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1698 65),(R Z5226 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R (R Z5741 u103 103) u114 114),Z2632,Z2632⟩,⟨Z3675,(R Z6877 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3914,(R (R Z7361 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4951 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2001,(R Z5375 u106 106),Z2001,Z2001⟩,⟨(R u121 Z2939 121),(R Z6100 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4218 u87 87),(R Z7627 u46 46),(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),(R (R Z5050 u15 15) u115 115),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2249,(R Z5483 u115 115),Z2249,Z2249⟩,⟨(R Z3258 u123 123),Z6378,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u68 Z589 68),Z4416,(R Z7791 u46 46),(R u68 Z589 68)⟩,⟨Z1478,(R (R (R Z5151 u86 86) u106 106) u114 114),Z1478,Z1478⟩,⟨Z2450,(R Z5664 u106 106),Z2450,Z2450⟩,⟨Z3485,(R Z6628 u64 64),Z3485,Z3485⟩⟩,⟨⟨Z745,Z4642,Z745,Z745⟩,⟨Z1770,(R (R Z5259 u87 87) u103 103),Z1770,Z1770⟩,⟨(R u53 Z2735 53),(R (R Z5769 u106 106) u115 115),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,(R (R Z7000 u30 30) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u84 84) u100 100),(R Z4076 u15 15),(R Z7433 u64 64),(R (R (R u68 Z174 68) u84 84) u100 100)⟩,⟨Z1088,(R Z4972 u15 15),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5398 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),Z6186,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4266,(R Z7672 u64 64),(R u65 Z424 65)⟩,⟨Z1337,(R Z5076 u86 86),Z1337,Z1337⟩,⟨(R Z2320 u46 46),Z5524,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,(R Z6446 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z634 78),Z4506,(R Z7823 u46 46),(R u78 Z634 78)⟩,⟨(R u32 Z1555 32),(R (R Z5173 u86 86) u115 115),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2484,Z5686,Z2484,Z2484⟩,⟨Z3563,(R Z6674 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4685 u114 114),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1871,(R (R Z5280 u87 87) u115 115),Z1871,Z1871⟩,⟨Z2753,Z5801,Z2753,Z2753⟩,⟨Z3759,Z7038,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R Z7171 u64 64),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4912 u15 15) u86 86),Z864,Z864⟩,⟨Z1940,(R Z5322 u115 115),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2892 116) 120),(R Z5845 u115 115),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4144 u86 86),(R Z7483 u46 46),(R Z249 u14 14)⟩,⟨(R u32 Z1187 32),(R (R Z5010 u15 15) u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2195,Z5445,Z2195,Z2195⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6274,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z525,(R Z4328 u103 103),(R Z7727 u46 46),Z525⟩,⟨(R Z1389 u123 123),(R (R Z5104 u86 86) u103 103),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2388,(R Z5550 u106 106),Z2388,Z2388⟩,⟨Z3382,Z6514,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z690 78),(R Z4560 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1614 32),(R Z5208 u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2506,(R Z5723 u103 103),Z2506,Z2506⟩,⟨Z3615,(R Z6825 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R Z7277 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z928,(R (R Z4935 u15 15) u87 87),Z928,Z928⟩,⟨Z1973,(R Z5358 u115 115),Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z6008,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4187 u86 86),(R Z7577 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z5030 u15 15) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,(R Z5466 u106 106),Z2228,Z2228⟩,⟨Z3206,Z6332,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z560 4),Z4375,(R (R Z7763 u30 30) u46 46),(R u4 Z560 4)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5136 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2428,(R Z5575 u114 114),Z2428,Z2428⟩,⟨Z3430,(R (R Z6568 u30 30) u64 64),Z3430,Z3430⟩⟩,⟨⟨Z733,(R Z4598 u114 114),Z733,Z733⟩,⟨Z1712,(R (R Z5230 u87 87) u115 115),Z1712,Z1712⟩,⟨Z2639,(R Z5752 u103 103),Z2639,Z2639⟩,⟨Z3683,(R Z6900 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4050 u15 15) u86 86),(R Z7382 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R (R Z4956 u15 15) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2035,(R Z5381 u106 106),Z2035,Z2035⟩,⟨(R u121 Z2943 121),Z6126,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4228 u87 87),Z7640,(R u68 Z378 68)⟩,⟨Z1315,(R (R Z5059 u86 86) u87 87),Z1315,Z1315⟩,⟨(R Z2266 u60 60),(R Z5489 u115 115),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3291 124),(R Z6400 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z599,(R Z4472 u103 103),Z7800,Z599⟩,⟨Z1495,(R Z5157 u86 86),Z1495,Z1495⟩,⟨Z2454,(R Z5670 u106 106),Z2454,Z2454⟩,⟨Z3503,Z6642,Z3503,Z3503⟩⟩,⟨⟨Z749,Z4648,Z749,Z749⟩,⟨Z1788,(R (R (R Z5263 u87 87) u103 103) u115 115),Z1788,Z1788⟩,⟨(R u117 Z2739 117),(R (R Z5777 u106 106) u114 114),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,Z7010,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4092 u15 15),(R Z7444 u30 30),(R u1 Z182 1)⟩,⟨Z1099,(R Z4978 u15 15),Z1099,Z1099⟩,⟨(R u121 Z2123 121),(R Z5406 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z6210,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4275 u106 106),(R Z7678 u46 46),(R u65 Z431 65)⟩,⟨Z1341,(R Z5080 u86 86),Z1341,Z1341⟩,⟨Z2325,Z5530,Z2325,Z2325⟩,⟨Z3331,(R Z6456 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z639,Z4511,(R (R Z7829 u46 46) u64 64),Z639⟩,⟨(R u32 Z1562 32),(R (R Z5181 u86 86) u114 114),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2489,Z5692,Z2489,Z2489⟩,⟨Z3570,(R Z6686 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z791,(R Z4692 u114 114),Z791,Z791⟩,⟨(R u53 Z1881 53),(R (R Z5286 u87 87) u114 114),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2761 53),(R Z5809 u115 115),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3775,(R Z7081 u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,Z7224,(R u65 Z25 65)⟩,⟨Z879,(R (R (R Z4916 u15 15) u86 86) u115 115),Z879,Z879⟩,⟨Z1952,(R Z5330 u106 106),Z1952,Z1952⟩,⟨(R u120 (R u116 Z2897 116) 120),(R (R Z5856 u114 114) u115 115),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4152 u86 86) u106 106),(R Z7500 u64 64),(R Z277 u86 86)⟩,⟨Z1235,(R (R Z5014 u15 15) u106 106),Z1235,Z1235⟩,⟨Z2202,Z5452,Z2202,Z2202⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6292 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z532,Z4338,(R (R Z7740 u30 30) u64 64),Z532⟩,⟨(R Z1393 u123 123),(R Z5108 u86 86),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2395 u106 106),Z5557,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3388,(R Z6530 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4570 u106 106) u115 115),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5214 u87 87),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5727 u103 103) u115 115),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3635,(R (R Z6847 u30 30) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R Z7287 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z941,(R (R Z4941 u15 15) u103 103),Z941,Z941⟩,⟨Z1982,(R Z5364 u103 103),Z1982,Z1982⟩,⟨(R u57 Z2926 57),(R Z6026 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4196 u87 87),(R (R Z7596 u30 30) u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R (R Z5036 u15 15) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u123 123),Z5473,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3211,(R Z6346 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),(R Z4384 u106 106),Z7773,(R u4 Z566 4)⟩,⟨(R Z1469 u30 30),(R (R Z5140 u86 86) u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2434,Z5586,Z2434,Z2434⟩,⟨Z3446,Z6590,Z3446,Z3446⟩⟩,⟨⟨Z737,Z4616,Z737,Z737⟩,⟨Z1726,(R (R Z5248 u87 87) u106 106),Z1726,Z1726⟩,⟨(R u53 Z2724 53),(R Z5759 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,Z6934,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4056 u15 15) u87 87),(R (R Z7394 u46 46) u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R (R Z4960 u15 15) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2055 u56 56),(R Z5385 u115 115),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2951 57),Z6146,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4236 u87 87) u115 115),(R Z7649 u30 30),(R u1 Z389 1)⟩,⟨Z1322,(R (R Z5064 u86 86) u87 87),Z1322,Z1322⟩,⟨(R u124 Z2278 124),(R Z5497 u114 114),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3296 124),Z6414,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4480,(R Z7807 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,(R Z5163 u86 86),Z1499,Z1499⟩,⟨Z2472,(R Z5674 u114 114),Z2472,Z2472⟩,⟨Z3531,Z6656,Z3531,Z3531⟩⟩,⟨⟨Z753,Z4665,Z753,Z753⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5269 u87 87) u106 106),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u117 Z2743 117),(R Z5788 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3733,(R Z7021 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4102 u15 15) u115 115),(R Z7450 u30 30),(R u65 Z202 65)⟩,⟨Z1135,(R Z4994 u15 15),Z1135,Z1135⟩,⟨(R Z2131 u106 106),Z5417,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3090 124),Z6222,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z456,(R Z4292 u114 114),(R Z7686 u64 64),Z456⟩,⟨Z1358,(R Z5087 u86 86),Z1358,Z1358⟩,⟨Z2336,(R Z5534 u103 103),Z2336,Z2336⟩,⟨Z3341,Z6470,Z3341,Z3341⟩⟩,⟨⟨Z651,(R Z4520 u103 103),(R Z7836 u64 64),Z651⟩,⟨Z1571,(R Z5192 u86 86),Z1571,Z1571⟩,⟨Z2494,(R Z5701 u115 115),Z2494,Z2494⟩,⟨Z3579,(R (R Z6698 u46 46) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R Z809 u96 96),(R Z4708 u115 115),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z5293 u87 87) u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z5818 u115 115),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3782,(R (R Z7133 u30 30) u46 46),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38501 ok38501)
