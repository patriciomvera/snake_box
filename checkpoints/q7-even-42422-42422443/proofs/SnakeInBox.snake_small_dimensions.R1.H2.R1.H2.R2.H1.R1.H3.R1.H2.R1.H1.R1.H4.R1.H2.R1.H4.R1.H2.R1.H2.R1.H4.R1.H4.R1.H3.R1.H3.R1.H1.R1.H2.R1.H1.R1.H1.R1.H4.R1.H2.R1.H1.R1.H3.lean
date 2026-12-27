import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s22435 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136347495546908) (lf 155653) (lf 155653)) (node (lf 93091568025198314593337380) (lf 1022399588717477908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711884953) (lf 14765654096) (lf 16711884953) (lf 16711884953)) (lf 1139548161054703836)) (node (node (lf 81000833945388945089052676) (lf 1144013269855060020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308705) (lf 1044959922079203408) (lf 12819308705) (lf 12819308705)) (lf 108203214782563847118798886) (lf 3506491)) (node (node (lf 5973155865) (lf 1080966172667134010) (lf 5973155865) (lf 5973155865)) (node (lf 13758980291) (lf 999883789603913748) (lf 13758980291) (lf 13758980291)) (lf 8389501005) (lf 3506545)) (node (node (lf 10773132748219717271556) (lf 1144046255204073550) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14430134419) (lf 120957016965152) (lf 14430134419) (lf 14430134419)) (lf 8389566565) (lf 131948912263175))) (node (node (node (lf 7158066364012550996100) (lf 139646433181724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 16845553686) (lf 65424633159703) (lf 65424633159703)) (lf 15034212566) (lf 3416479)) (node (node (lf 3288604689) (lf 1080966172666970166) (lf 3288604689) (lf 3288604689)) (node (lf 11953940559313576148996) (lf 999881590043754508) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66528037642341) (lf 3391821)) (node (node (lf 50031738707987) (lf 8855446063959214129210) (lf 50031738707987) (lf 50031738707987)) (node (lf 121510062301325) (lf 999883789738131478) (lf 121510062301325) (lf 121510062301325)) (lf 7449927759) (lf 3506557)) (node (node (lf 7046766631) (lf 1117018059967332442) (lf 7046766631) (lf 7046766631)) (node (lf 1098999269854691524) (lf 11140562982) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8121147479) (lf 918833285130780700))) (node (node (node (lf 1630343) (lf 1117024657037197340) (lf 1630343) (lf 1630343)) (node (lf 16711622837) (lf 16845586458) (lf 16711622837) (lf 16711622837)) (lf 123709890961569) (lf 3277077)) (node (node (lf 10403111059) (lf 1117010363385823286) (lf 10403111059) (lf 10403111059)) (node (lf 127008023060679) (lf 990910674673270796) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579048063176) (lf 3293529)) (node (node (lf 33537050976269) (lf 1135019264605536332) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750412365) (lf 118757322850326) (lf 53331750412365) (lf 53331750412365)) (lf 132507124990184) (lf 6040027141)) (node (node (lf 1343628) (lf 9372063005305799114848) (lf 1343628) (lf 1343628)) (node (lf 122609976631495) (lf 12348522552) (lf 122609976631495) (lf 122609976631495)) (lf 13872496543863466164312) (lf 123151745204252))) (node (node (node (lf 1384601) (lf 8855274923874838855732) (lf 1384601) (lf 1384601)) (node (lf 137451504287898) (lf 1022425979412856888) (lf 137451504287898) (lf 137451504287898)) (lf 1876069) (lf 3211569)) (node (node (lf 5838921751) (lf 1135039055815114806) (lf 5838921751) (lf 5838921751)) (node (lf 7047159881) (lf 101164599672846) (lf 7047159881) (lf 7047159881)) (lf 109412288176133264657432618) (lf 3424613)) (node (node (lf 1288063580033433614) (lf 9298185946023162839116) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 132505178579089) (lf 120956614311962) (lf 132505178579089) (lf 132505178579089)) (lf 2007219) (lf 1116991672560844852)) (node (node (lf 1369155862660448272) (lf 1022401787203895308) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12691792317210438467608) (lf 1818684) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1024123) (lf 1144016568389681180)))) (node (node (node (node (lf 548883) (lf 1008923970718318620) (lf 548883) (lf 548883)) (node (lf 101716973740181) (lf 1022418280415428628) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558312547387064394) (lf 127557845188696) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1720444884832141374)) (node (node (lf 918813498284261508) (lf 8855473082258443518004) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1556640) (lf 1044959922616074328) (lf 1556640) (lf 1556640)) (lf 135805324288199) (lf 3350935)) (node (node (lf 14563877015) (lf 8265105217603160948794) (lf 14563877015) (lf 14563877015)) (node (lf 44535388872717) (lf 87970862596116) (lf 44535388872717) (lf 44535388872717)) (lf 1974509) (lf 3252619)) (node (node (lf 12148088997) (lf 1135024762163773526) (lf 12148088997) (lf 12148088997)) (node (lf 14832787653) (lf 990900780410650656) (lf 14832787653) (lf 14832787653)) (lf 16712114405) (lf 138547525812314))) (node (node (node (lf 565253) (lf 1117015860944044060) (lf 565253) (lf 565253)) (node (lf 93696104730988573316399126) (lf 1022418280818081818) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1843297) (lf 3178761)) (node (node (lf 10805715087) (lf 963882476215304246) (lf 10805715087) (lf 10805715087)) (node (lf 15369576645) (lf 999883789067042828) (lf 15369576645) (lf 15369576645)) (lf 66528037642281) (lf 3440975)) (node (node (lf 12483518602) (lf 8855464078357723643962) (lf 12483518602) (lf 12483518602)) (node (lf 130306960629901) (lf 87970996813846) (lf 130306960629901) (lf 130306960629901)) (lf 1974511) (lf 3408255)) (node (node (lf 3825606697) (lf 1117024657037197402) (lf 3825606697) (lf 3825606697)) (node (lf 1098999269451923604) (lf 14898659376) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8523800631) (lf 1008905279020367900))) (node (node (node (lf 335889) (lf 1144050653250650140) (lf 335889) (lf 335889)) (node (lf 1531963) (lf 15235022880) (lf 1531963) (lf 1531963)) (lf 1013431976714764448) (lf 3211543)) (node (node (lf 14161240211) (lf 138546787336246) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 14899314700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579047833768) (lf 3440987)) (node (node (lf 2214813719) (lf 8486466156383682871372) (lf 2214813719) (lf 2214813719)) (node (lf 53331750412305) (lf 127553416003606) (lf 53331750412305) (lf 53331750412305)) (lf 132506990739664) (lf 123151744991239)) (node (node (lf 15839035532) (lf 9298240002412830916708) (lf 15839035532) (lf 15839035532)) (node (lf 135804653068439) (lf 14765457464) (lf 135804653068439) (lf 135804653068439)) (lf 136905775456441) (lf 138546787041308))) (node (node (node (lf 1138699) (lf 918833286070501428) (lf 1138699) (lf 1138699)) (node (lf 68723570810909) (lf 15235219512) (lf 68723570810909) (lf 68723570810909)) (lf 107598678076771388835266596) (lf 3424565)) (node (node (lf 117657945956486) (lf 918836583800078394) (lf 117657945956486) (lf 117657945956486)) (node (lf 15638012103) (lf 107761669537806) (lf 15638012103) (lf 15638012103)) (lf 1941707) (lf 3408231)) (node (node (lf 6509830173) (lf 9372026965513663807564) (lf 6509830173) (lf 6509830173)) (node (lf 1008921229187940496) (lf 990896381961420826) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023603) (lf 123154362794038)) (node (node (lf 3959857203) (lf 124803965485068) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 118760007204926) (lf 15101272279) (lf 15101272279)) (lf 2072827) (lf 1008918473160097820)))) (node (node (node (node (lf 1204359) (lf 1135024762163740700) (lf 1204359) (lf 1204359)) (node (lf 828761849185206420) (lf 1044959918052671508) (lf 828761849185206420) (lf 828761849185206420)) (lf 12765696388194831515674) (lf 140203773386943)) (node (node (lf 1187857) (lf 9372026952319524274228) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 1859806) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394310) (lf 3293509)) (node (node (lf 12416458905) (lf 9298122885732774887482) (lf 12416458905) (lf 12416458905)) (node (lf 12249124496039062568972) (lf 9932603412) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16980484301) (lf 3449251)) (node (node (lf 1368103) (lf 9150666042126304673878) (lf 1368103) (lf 1368103)) (node (lf 16443482329) (lf 14765260832) (lf 16443482329) (lf 16443482329)) (lf 2072821) (lf 1117018059967332357))) (node (node (node (lf 1613957) (lf 1080989262411497500) (lf 1613957) (lf 1613957)) (node (lf 66524279136297) (lf 1022425977399590938) (lf 66524279136297) (lf 66524279136297)) (lf 193520556703776) (lf 3293449)) (node (node (lf 14027071633) (lf 1135019264605519926) (lf 14027071633) (lf 14027071633)) (node (lf 47834058006599) (lf 87970325725196) (lf 47834058006599) (lf 47834058006599)) (lf 128108608659657) (lf 3342673)) (node (node (lf 18143888236557) (lf 9371981919621785370682) (lf 18143888236557) (lf 18143888236557)) (node (lf 8707854109071898132620) (lf 7969849206241004863510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385) (lf 3539327)) (node (node (lf 12416524455) (lf 1144052852273938522) (lf 12416524455) (lf 12416524455)) (node (lf 48934106488855) (lf 120959567183920) (lf 48934106488855) (lf 48934106488855)) (lf 17114800375) (lf 1116991671687872540))) (node (node (node (lf 1187975) (lf 1080962874132054068) (lf 1187975) (lf 1187975)) (node (lf 94905178124558541550665754) (lf 1022418281623388198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 827491) (lf 3490079)) (node (node (lf 10182728842672787832836) (lf 1117015860944044086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4899528773) (lf 82472901722126) (lf 4899528773) (lf 4899528773)) (lf 893003) (lf 3318163)) (node (node (lf 4228128791) (lf 9371909871923351961676) (lf 4228128791) (lf 4228128791)) (node (lf 62127843418129) (lf 87971265249306) (lf 62127843418129) (lf 62127843418129)) (lf 974931) (lf 136347495137287)) (node (node (lf 16040583311) (lf 9298240003512342544486) (lf 16040583311) (lf 16040583311)) (node (lf 9076798002144061571222) (lf 13288128572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641107641) (lf 963872580610506780))) (node (node (node (lf 10403029131) (lf 1080962874132250676) (lf 10403029131) (lf 10403029131)) (node (lf 4228341815) (lf 16845881406) (lf 4228341815) (lf 4228341815)) (lf 130307497435301) (lf 3522871)) (node (node (lf 2214797335) (lf 8412634134196832010298) (lf 2214797335) (lf 2214797335)) (node (lf 14564335817) (lf 14765113358) (lf 14564335817) (lf 14564335817)) (lf 2056395) (lf 3539303)) (node (node (lf 15100813465) (lf 1080981565829988430) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 108861986488346) (lf 1728595) (lf 1728595)) (lf 1859795) (lf 131950455947318)) (node (node (lf 12148170899) (lf 138003474382860) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 114362363281476) (lf 123709622509769) (lf 123709622509769)) (lf 1711436586065756268) (lf 1117004865827602460)))) (node (node (node (node (lf 1597579) (lf 126450683035676) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 1130504671606538262) (lf 31339772796967) (lf 31339772796967)) (lf 16980353229) (lf 1148555359906676926)) (node (node (lf 5435957263) (lf 918836583665713206) (lf 5435957263) (lf 5435957263)) (node (lf 14161600707) (lf 5682263784414951669772) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 3227975)) (node (node (lf 3959660571) (lf 1116994970223067194) (lf 3959660571) (lf 3959660571)) (node (lf 121509793849485) (lf 14765162516) (lf 121509793849485) (lf 121509793849485)) (lf 7584211047) (lf 3391869)) (node (node (lf 1384489) (lf 1080987063388209242) (lf 1384489) (lf 1384489)) (node (lf 16443449493) (lf 11006345252) (lf 16443449493) (lf 16443449493)) (lf 2007221) (lf 1135043453861691397))) (node (node (node (lf 581639) (lf 1080990361923141660) (lf 581639) (lf 581639)) (node (lf 11511308765289750265880) (lf 138003474497562) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 123710025179345) (lf 3260685)) (node (node (lf 10134659219) (lf 138546787237942) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 999900281741705228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136905372803301) (lf 3178841)) (node (node (lf 33537051025421) (lf 9298276008120105762874) (lf 33537051025421) (lf 33537051025421)) (node (lf 12322920481182758551622) (lf 107762206408726) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 13577312605488510795824) (lf 9060139036)) (node (node (lf 15637881001) (lf 8855473106447699329120) (lf 15637881001) (lf 15637881001)) (node (lf 122610110881991) (lf 1802288) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959) (lf 112155286749212))) (node (node (node (lf 1646725) (lf 837768491972378676) (lf 1646725) (lf 1646725)) (node (lf 105015911276699) (lf 124808529051696) (lf 105015911276699) (lf 105015911276699)) (lf 1876195) (lf 3277089)) (node (node (lf 12147925139) (lf 1135032458745249846) (lf 12147925139) (lf 12147925139)) (node (lf 5436416069) (lf 87970459942926) (lf 5436416069) (lf 5436416069)) (lf 909355) (lf 3490145)) (node (node (lf 4228079631) (lf 1144026463994593356) (lf 4228079631) (lf 4228079631)) (node (lf 123709085556937) (lf 7969822186842263846938) (lf 123709085556937) (lf 123709085556937)) (lf 2023669) (lf 138547525812252)) (node (node (lf 15973466254) (lf 9372081028500401651824) (lf 15973466254) (lf 15973466254)) (node (lf 66526963769431) (lf 14496235580) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521802424) (lf 1035930175722176540))) (node (node (node (lf 13624369291) (lf 9150548929844295155764) (lf 13624369291) (lf 13624369291)) (node (lf 1564859) (lf 1044959921408114758) (lf 1564859) (lf 1564859)) (lf 9003074083391570215076) (lf 3309881)) (node (node (lf 3825410069) (lf 9298077849736501100602) (lf 3825410069) (lf 3825410069)) (node (lf 1663051) (lf 7969669061156398088212) (lf 1663051) (lf 1663051)) (lf 8389533805) (lf 3375473)) (node (node (lf 11208532131) (lf 139646433181774) (lf 11208532131) (lf 11208532131)) (node (lf 6107586579) (lf 14765211674) (lf 6107586579) (lf 6107586579)) (lf 2007157) (lf 963882476215304199)) (node (node (lf 1482805) (lf 1022431474152505358) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 14899789894) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675347516) (lf 6040436764))))) (node (node (node (node (node (lf 548869) (lf 138546787237916) (lf 548869) (lf 548869)) (node (lf 93091568007182266614972436) (lf 1022401787740766228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136904298930377) (lf 14899871824) (lf 136904298930377) (lf 136904298930377)) (lf 2089087)) (node (node (lf 9887797112474236461060) (lf 9150593965840568942644) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12752191648) (lf 15235416144) (lf 12752191648) (lf 12752191648)) (lf 108203214782563297027211302) (lf 3522875)) (node (node (lf 10268893333) (lf 1116994970222968890) (lf 10268893333) (lf 10268893333)) (node (lf 13758980235) (lf 84672327663636) (lf 13758980235) (lf 13758980235)) (lf 16175177957) (lf 3391859)) (node (node (lf 12148056227) (lf 1135043453861691470) (lf 12148056227) (lf 12148056227)) (node (lf 14832836819) (lf 10737909792) (lf 14832836819) (lf 14832836819)) (lf 8389566517) (lf 138546787336197))) (node (node (node (lf 106501) (lf 1026943867054456860) (lf 106501) (lf 106501)) (node (lf 93696104730989123407855654) (lf 1022405086678351898) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 139653010940118) (lf 3449251)) (node (node (lf 5436088337) (lf 1116994970222805046) (lf 5436088337) (lf 5436088337)) (node (lf 13758931139) (lf 82472767504396) (lf 13758931139) (lf 13758931139)) (lf 66527500738633) (lf 3457357)) (node (node (lf 50031738707979) (lf 9150593969139103825978) (lf 50031738707979) (lf 50031738707979)) (node (lf 130306155323533) (lf 84672461881366) (lf 130306155323533) (lf 130306155323533)) (lf 8523735119) (lf 3539325)) (node (node (lf 3288670245) (lf 1135032458745249882) (lf 3288670245) (lf 3288670245)) (node (lf 990910679371776148) (lf 122060555993126) (lf 990910679371776148) (lf 990910679371776148)) (lf 8121147447) (lf 98961281417244))) (node (node (node (lf 204807) (lf 1135039055815114780) (lf 204807) (lf 204807)) (node (lf 16711622825) (lf 137999447097376) (lf 16711622825) (lf 16711622825)) (lf 123709890896033) (lf 3293461)) (node (node (lf 12013723795) (lf 1135024762163740726) (lf 12013723795) (lf 12013723795)) (node (lf 127008023044291) (lf 122060555780108) (lf 127008023044291) (lf 127008023044291)) (lf 9150666052579048063144) (lf 3342681)) (node (node (lf 10477894764999764770828) (lf 1144026463994495052) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 62127843434573) (lf 122060555862038) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919587536) (lf 6040027143)) (node (node (lf 1933476) (lf 8855473108646722584676) (lf 1933476) (lf 1933476)) (node (lf 118211661586583) (lf 990900782021263416) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164280) (lf 125351036895260))) (node (node (node (lf 1646745) (lf 9150422829054728552500) (lf 1646745) (lf 1646745)) (node (lf 33539064504349) (lf 1022431476971077688) (lf 33539064504349) (lf 33539064504349)) (lf 57731139018789) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 1144046255204073526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13490512069) (lf 9529950222) (lf 13490512069) (lf 13490512069)) (lf 1958125) (lf 3457381)) (node (node (lf 1318945) (lf 8855473095452583051340) (lf 1318945) (lf 1318945)) (node (lf 132506252353737) (lf 122056125939738) (lf 132506252353737) (lf 132506252353737)) (lf 2056439) (lf 1116991671687872519)) (node (node (lf 1369155862660448272) (lf 1022405085738827788) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12691900403601495359512) (lf 15570108476) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1040507) (lf 112155421147164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945568885194780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517816152213) (lf 1022425976996937748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547387064346) (lf 1818844) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 1720444884832075838)) (node (node (lf 1171471) (lf 9150620987438333214772) (lf 1171471) (lf 1171471)) (node (lf 12752191648) (lf 15235481688) (lf 12752191648) (lf 12752191648)) (lf 128108608413863) (lf 3547567)) (node (node (lf 10805780629) (lf 8486466146488078221370) (lf 10805780629) (lf 10805780629)) (node (lf 12249124497688531386436) (lf 122055723188244) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980484325) (lf 3375481)) (node (node (lf 15369314469) (lf 1144031961552732246) (lf 15369314469) (lf 15369314469)) (node (lf 14832787605) (lf 108862389141536) (lf 14832787605) (lf 14832787605)) (lf 2040053) (lf 1026943867054456837))) (node (node (node (lf 1155205) (lf 1135030259721961500) (lf 1155205) (lf 1155205)) (node (lf 1515577) (lf 1130504671874973722) (lf 1515577) (lf 1515577)) (lf 53332287299617) (lf 3211529)) (node (node (lf 14026940559) (lf 112156226453558) (lf 14026940559) (lf 14026940559)) (node (lf 15369609413) (lf 84671790792716) (lf 15369609413) (lf 15369609413)) (lf 108807751456828358694338600) (lf 3457359)) (node (node (lf 102264984453258) (lf 8855473085556978401338) (lf 102264984453258) (lf 102264984453258)) (node (lf 8707854109071898132676) (lf 10066722838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439) (lf 3441023)) (node (node (lf 7046832169) (lf 1135039055815114842) (lf 7046832169) (lf 7046832169)) (node (lf 1098999269854576788) (lf 491568) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986798679) (lf 1026919677798285340))) (node (node (node (lf 335897) (lf 1144052852273938460) (lf 335897) (lf 335897)) (node (lf 34638710399003) (lf 16845635616) (lf 34638710399003) (lf 34638710399003)) (lf 1013431976446263456) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 139646433181750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035945575462789254) (lf 127552744914956) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9150666052578913616040) (lf 3473755)) (node (node (lf 2214813711) (lf 8855401037858544992332) (lf 2214813711) (lf 2214813711)) (node (lf 62127843434513) (lf 720660606801412122) (lf 62127843434513) (lf 62127843434513)) (lf 974965) (lf 125353386082332)) (node (node (lf 15839035532) (lf 9372026978707803340900) (lf 15839035532) (lf 15839035532)) (node (lf 135804116066455) (lf 14899675192) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369) (lf 139646432886812))) (node (node (node (lf 1006739467) (lf 9150503893848021368884) (lf 1006739467) (lf 1006739467)) (node (lf 1423171021246464028) (lf 16846127164) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 130307766132933) (lf 3522869)) (node (node (lf 117657878806662) (lf 7896125300132025040954) (lf 117657878806662) (lf 117657878806662)) (node (lf 14027399365) (lf 108861181181966) (lf 14027399365) (lf 14027399365)) (lf 1958115) (lf 3424615)) (node (node (lf 6509830169) (lf 9298276018015710412876) (lf 6509830169) (lf 6509830169)) (node (lf 1080978823225868432) (lf 999903581216161818) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056419) (lf 131948911968261)) (node (node (lf 3959873587) (lf 1022425976460066828) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 14765506622) (lf 14564384969) (lf 14564384969)) (lf 2089211) (lf 1026932871938015260)))) (node (node (node (node (lf 1335431) (lf 1144031961552699420) (lf 1335431) (lf 1335431)) (node (lf 1098979476296319140) (lf 1022401787874983958) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101305037) (lf 1148555360443678942)) (node (node (lf 1140973581) (lf 9298276004821570879540) (lf 1140973581) (lf 1140973581)) (node (lf 5570601027) (lf 2056414) (lf 5570601027) (lf 5570601027)) (lf 9076870068535266394278) (lf 3342661)) (node (node (lf 14563942553) (lf 1008908577555562554) (lf 14563942553) (lf 14563942553)) (node (lf 114912724082885) (lf 104463537258516) (lf 114912724082885) (lf 114912724082885)) (lf 2072813) (lf 3187075)) (node (node (lf 10846928731713944436742) (lf 9298239994716249522262) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14832836757) (lf 14899478560) (lf 14832836757) (lf 14832836757)) (lf 16980549813) (lf 1117018059967332359))) (node (node (node (lf 122887) (lf 1117018059967332380) (lf 122887) (lf 122887)) (node (lf 66524279136281) (lf 1022431474957811738) (lf 66524279136281) (lf 66524279136281)) (lf 123710025212121) (lf 3326217)) (node (node (lf 1204243) (lf 6040436790) (lf 1204243) (lf 1204243)) (node (lf 56630151028807) (lf 122055186317324) (lf 56630151028807) (lf 56630151028807)) (lf 136905372803303) (lf 3408215)) (node (node (lf 33537319477275) (lf 9150666026733141884986) (lf 33537319477275) (lf 33537319477275)) (node (lf 8707854107422429315212) (lf 990896381692985366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129454063665) (lf 9060139013)) (node (node (lf 15637749927) (lf 8486529217773582450784) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419557713788998) (lf 13288128560) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16712130791) (lf 1135006070465789980))) (node (node (node (lf 1253511) (lf 1116991671687888948) (lf 1253511) (lf 1253511)) (node (lf 94905178124558541550600218) (lf 1022425978204897318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 843875) (lf 3522847)) (node (node (lf 10182836929063844724740) (lf 1035953265466703926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5436416071) (lf 999883789201260558) (lf 5436416071) (lf 5436416071)) (lf 892971) (lf 3375457)) (node (node (lf 4228128783) (lf 1080976068271882316) (lf 4228128783) (lf 4228128783)) (node (lf 62128917192777) (lf 999890387076431898) (lf 62128917192777) (lf 62128917192777)) (lf 974899) (lf 136348502523932)) (node (node (lf 12752044174) (lf 9372026979807314968678) (lf 12752044174) (lf 12752044174)) (node (lf 9076770979996205891734) (lf 120960238354492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273) (lf 102260621656092))) (node (node (node (lf 13624254603) (lf 1116991671688085556) (lf 13624254603) (lf 13624254603)) (node (lf 69823216705591) (lf 15235317828) (lf 69823216705591) (lf 69823216705591)) (lf 9003074085041039229124) (lf 3211577)) (node (node (lf 3825410071) (lf 8486421110491804434490) (lf 3825410071) (lf 3825410071)) (node (lf 15638077641) (lf 14899331086) (lf 15638077641) (lf 15638077641)) (lf 1126030764565872842) (lf 3260777)) (node (node (lf 15100813457) (lf 131948912263246) (lf 15100813457) (lf 15100813457)) (node (lf 6107619411) (lf 114359544709146) (lf 6107619411) (lf 6107619411)) (lf 1859763) (lf 963872580610506757)) (node (node (lf 12550824099) (lf 1044959917515800588) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 14899773508) (lf 136904298930391) (lf 136904298930391)) (lf 14020088513050675347516) (lf 1135019264605519900)))) (node (node (node (node (lf 1335443) (lf 131948912263196) (lf 1335443) (lf 1335443)) (node (lf 34638441930775) (lf 1022431474689376278) (lf 34638441930775) (lf 34638441930775)) (lf 138553499295948) (lf 9408965512754617893054)) (node (node (lf 2214731789) (lf 102260621656118) (lf 2214731789) (lf 2214731789)) (node (lf 8338874188302428700867) (lf 666609714691473420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129454243941) (lf 3260743)) (node (node (lf 6107144219) (lf 1135009369000984634) (lf 6107144219) (lf 6107144219)) (node (lf 121510062301381) (lf 14899380244) (lf 121510062301381) (lf 121510062301381)) (lf 8523751535) (lf 3416479)) (node (node (lf 2751782949) (lf 1117015860944044122) (lf 2751782949) (lf 2751782949)) (node (lf 16443482309) (lf 104464611000356) (lf 16443482309) (lf 16443482309)) (lf 2023543) (lf 1135043453861691399))) (node (node (node (lf 1171591) (lf 1117019159478976540) (lf 1171591) (lf 1171591)) (node (lf 11511308765289616048152) (lf 138003608715290) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 123710025179297) (lf 3326221)) (node (node (lf 10403094675) (lf 117653784674358) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 120955674787852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835899593) (lf 3211609)) (node (node (lf 18143888187405) (lf 9372080998813587701818) (lf 18143888187405) (lf 18143888187405)) (node (lf 12322920481182758551566) (lf 990900779739562006) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 132507192074449) (lf 102263641554972)) (node (node (lf 3959775267) (lf 9150666047623862812768) (lf 3959775267) (lf 3959775267)) (node (lf 122610110881943) (lf 1818672) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975) (lf 5234933788))) (node (node (node (lf 1253521) (lf 837768492777685044) (lf 1253521) (lf 1253521)) (node (lf 137451705688242) (lf 127558583386160) (lf 137451705688242) (lf 137451705688242)) (lf 1892579) (lf 3195173)) (node (node (lf 12147957909) (lf 1144039658134208566) (lf 12147957909) (lf 12147957909)) (node (lf 5973286981) (lf 90169483231246) (lf 5973286981) (lf 5973286981)) (lf 811083) (lf 3514795)) (node (node (lf 4228046863) (lf 8855446073854818779212) (lf 4228046863) (lf 4228046863)) (node (lf 132505178579145) (lf 990893083426488346) (lf 132505178579145) (lf 132505178579145)) (lf 2056437) (lf 139646432673797)) (node (node (lf 130854635749518) (lf 9372081032898448162936) (lf 130854635749518) (lf 130854635749518)) (node (lf 53332287348761) (lf 14899970108) (lf 53332287348761) (lf 53332287348761)) (lf 9187586568371679461560) (lf 1080966172666970140))) (node (node (node (lf 909811796654784651) (lf 1080962874132348980) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 17114325179) (lf 15235334214) (lf 17114325179) (lf 17114325179)) (lf 1892455) (lf 3359035)) (node (node (lf 5972893717) (lf 9371864826031473524794) (lf 5972893717) (lf 5972893717)) (node (lf 5302231115) (lf 82473304375316) (lf 5302231115) (lf 5302231115)) (lf 7584194637) (lf 3408241)) (node (node (lf 12013838499) (lf 1117015860944044110) (lf 12013838499) (lf 12013838499)) (node (lf 1761491) (lf 14899429402) (lf 1761491) (lf 1761491)) (lf 8389599349) (lf 1026932871938015237)) (node (node (lf 33538930286613) (lf 1022435872199081998) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272265) (lf 127556637229126) (lf 15101272265) (lf 15101272265)) (lf 1139548161054703836) (lf 123151745400860))))) (node (node (node (node (node (lf 155655) (lf 139646433083420) (lf 155655) (lf 155655)) (node (lf 93091568025196665124454420) (lf 1130488178797658132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930329) (lf 14765719640) (lf 136904298930329) (lf 136904298930329)) (lf 1720444884832141422)) (node (node (lf 13758472331) (lf 9298167918430513791028) (lf 13758472331) (lf 13758472331)) (node (lf 1556664) (lf 16846028880) (lf 1556664) (lf 1556664)) (lf 135805726957799) (lf 3244349)) (node (node (lf 10805780631) (lf 1135009369000886330) (lf 10805780631) (lf 10805780631)) (node (lf 112163810721930) (lf 720657308266528788) (lf 112163810721930) (lf 112163810721930)) (lf 16980517101) (lf 3424627)) (node (node (lf 15369281699) (lf 1144052852273938510) (lf 15369281699) (lf 15369281699)) (node (lf 14564352197) (lf 999903581618815008) (lf 14564352197) (lf 14564352197)) (lf 7852564533) (lf 138547391594586))) (node (node (node (lf 172037) (lf 1035951066443415580) (lf 172037) (lf 172037)) (node (lf 93696104730989123407855638) (lf 1130491477735243802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17047486687) (lf 3514795)) (node (node (lf 5436219409) (lf 1135009369000722486) (lf 5436219409) (lf 5436219409)) (node (lf 13758963909) (lf 693631312455745548) (lf 13758963909) (lf 13758963909)) (lf 66527500738601) (lf 3359055)) (node (node (lf 10403070090) (lf 9298167921729048674362) (lf 10403070090) (lf 10403070090)) (node (lf 130306960629957) (lf 7969714098252183502870) (lf 130306960629957) (lf 130306960629957)) (lf 16175194343) (lf 3359103)) (node (node (lf 3825541157) (lf 1080990361923141722) (lf 3825541157) (lf 3825541157)) (node (lf 1098999269854691476) (lf 14765309990) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8523800679) (lf 963869282075574300))) (node (node (node (lf 335879) (lf 1144046255204073500) (lf 335879) (lf 335879)) (node (lf 16711622809) (lf 124805307662368) (lf 16711622809) (lf 16711622809)) (lf 123709622460577) (lf 3326229)) (node (node (lf 14161207443) (lf 125351037190198) (lf 14161207443) (lf 14161207443)) (node (lf 963880284776317062) (lf 1044956069225103372) (lf 963880284776317062) (lf 963880284776317062)) (lf 8855486620552901755048) (lf 3359067)) (node (node (lf 10478020867438799962132) (lf 963882476483821644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 44535523155985) (lf 14765178902) (lf 44535523155985) (lf 44535523155985)) (lf 132507124990160) (lf 9060433948)) (node (node (lf 15839035532) (lf 9298194966416557129828) (lf 15839035532) (lf 15839035532)) (node (lf 135804653068487) (lf 108863999754296) (lf 135804653068487) (lf 135804653068487)) (lf 13872496543863466033208) (lf 131948911968284))) (node (node (node (lf 1646761) (lf 9371783757939645825076) (lf 1646761) (lf 1646761)) (node (lf 68723570860085) (lf 1022435875017654328) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076773038304280644) (lf 3260721)) (node (node (lf 83573018345606) (lf 1135043453861691446) (lf 83573018345606) (lf 83573018345606)) (node (lf 14027399367) (lf 999903580410855438) (lf 14027399367) (lf 14027399367)) (lf 1941731) (lf 3506533)) (node (node (lf 2214830105) (lf 9150621000632472748108) (lf 2214830105) (lf 2214830105)) (node (lf 132506252353681) (lf 10335256602) (lf 132506252353681) (lf 132506252353681)) (lf 2023651) (lf 1116991672695062580)) (node (node (lf 1466419) (lf 1022407284762116108) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 108864402407486) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1007707) (lf 963882476215304220)))) (node (node (node (node (lf 1204357) (lf 1080981565829988380) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 1022431474555158548) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547386998810) (lf 15571058792) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 14093884496544902529086)) (node (node (lf 5301739535) (lf 9150666023434607001652) (lf 5301739535) (lf 5301739535)) (node (lf 1507488) (lf 1859804) (lf 1507488) (lf 1507488)) (lf 131407143297191) (lf 3195205)) (node (node (lf 12416393365) (lf 8855401027962940342330) (lf 12416393365) (lf 12416393365)) (node (lf 100344827885064449117683724) (lf 9932505108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906676941) (lf 3408249)) (node (node (lf 15369412773) (lf 8855446079352376918102) (lf 15369412773) (lf 15369412773)) (node (lf 14161584277) (lf 114359947362336) (lf 14161584277) (lf 14161584277)) (lf 16712114357) (lf 1117015861816655968))) (node (node (node (lf 1220741) (lf 1144037459110920220) (lf 1220741) (lf 1220741)) (node (lf 31339772813353) (lf 124804905009178) (lf 31339772813353) (lf 31339772813353)) (lf 193520556769360) (lf 3227913)) (node (node (lf 10805715085) (lf 1026932871938015286) (lf 10805715085) (lf 10805715085)) (node (lf 8412634141899923931268) (lf 720652910220017676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789404901) (lf 3490127)) (node (node (lf 102264984453258) (lf 9150620990736868098106) (lf 102264984453258) (lf 102264984453258)) (node (lf 8117504253868195217548) (lf 122055857504278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958119) (lf 3473791)) (node (node (lf 7046897705) (lf 1144046255204073562) (lf 7046897705) (lf 7046897705)) (node (lf 1761367) (lf 12751192112) (lf 1761367) (lf 1761367)) (lf 7986798647) (lf 1035926877187244060))) (node (node (node (lf 598057) (lf 98962086740020) (lf 598057) (lf 598057)) (node (lf 33539064422427) (lf 15235055652) (lf 33539064422427) (lf 33539064422427)) (lf 1013430876934635680) (lf 3391773)) (node (node (lf 1220629) (lf 1026943867054456886) (lf 1220629) (lf 1220629)) (node (lf 1035945575395639430) (lf 81373390077966) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 909421) (lf 3490139)) (node (node (lf 4228128795) (lf 9150548943038434689100) (lf 4228128795) (lf 4228128795)) (node (lf 62128917192781) (lf 990879889286758426) (lf 62128917192781) (lf 62128917192781)) (lf 958547) (lf 131950321729564)) (node (node (lf 12819161231) (lf 9372063007504822370404) (lf 12819161231) (lf 12819161231)) (node (lf 9076798002144061571270) (lf 12751192124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745) (lf 918836583665713180))) (node (node (node (lf 1812045835) (lf 9371864822732938641460) (lf 1812045835) (lf 1812045835)) (node (lf 1423205656064065564) (lf 16846143548) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 134705812644005) (lf 3408183)) (node (node (lf 1253401) (lf 918836584605384762) (lf 1253401) (lf 1253401)) (node (lf 14564270277) (lf 114358739402766) (lf 14564270277) (lf 14564270277)) (lf 2056431) (lf 3457383)) (node (node (lf 6509830161) (lf 9372062994310682837068) (lf 6509830161) (lf 6509830161)) (node (lf 1080987069898653840) (lf 104463939911706) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2056403) (lf 131950321729590)) (node (node (lf 12550840499) (lf 1022431474018287628) (lf 12550840499) (lf 12550840499)) (node (lf 16711885015) (lf 14899724350) (lf 16711885015) (lf 16711885015)) (lf 2056379) (lf 1035940071326973980)))) (node (node (node (node (lf 1204363) (lf 123151745499164) (lf 1204363) (lf 1204363)) (node (lf 1098979476296319124) (lf 137998776008726) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16980386013) (lf 1148555360443678910)) (node (node (lf 2214731791) (lf 9372062981116543303732) (lf 2214731791) (lf 2214731791)) (node (lf 13356277955) (lf 15571116136) (lf 13356277955) (lf 13356277955)) (lf 9076843046387410583718) (lf 3162439)) (node (node (lf 14564139161) (lf 1035930175722438714) (lf 14564139161) (lf 14564139161)) (node (lf 121510062301387) (lf 114359142055956) (lf 121510062301387) (lf 121510062301387)) (lf 1941709) (lf 3219847)) (node (node (lf 15503515811) (lf 9372026971011221946454) (lf 15503515811) (lf 15503515811)) (node (lf 16443449541) (lf 127554087092256) (lf 16443449541) (lf 16443449541)) (lf 2007269) (lf 1117019159478976517))) (node (node (node (lf 188423) (lf 1135032458745249820) (lf 188423) (lf 188423)) (node (lf 11511025036863824265240) (lf 1130517866014703642) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123710025212113) (lf 3195149)) (node (node (lf 1543675923) (lf 125351037091894) (lf 1543675923) (lf 1543675923)) (node (lf 56630151012419) (lf 9395634188) (lf 56630151012419) (lf 56630151012419)) (lf 136904835915977) (lf 3424599)) (node (node (lf 15944730714125) (lf 9298239979323086733370) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707854109071898083468) (lf 999903580947726358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992464) (lf 136348368306183)) (node (node (lf 12416524453) (lf 8855464099248444571744) (lf 12416524453) (lf 12416524453)) (node (lf 12618104419557713788950) (lf 13959299120) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16712130775) (lf 1144013269854748700))) (node (node (node (lf 1384583) (lf 1144013269854765108) (lf 1384583) (lf 1384583)) (node (lf 94905178115550791936065562) (lf 1022431475763118118) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 811075) (lf 3211553)) (node (node (lf 10182836931263069331460) (lf 1080989262411497526) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 5973286983) (lf 84671925010446) (lf 5973286983) (lf 5973286983)) (lf 909411) (lf 3408225)) (node (node (lf 1812127759) (lf 1117004865827717196) (lf 1812127759) (lf 1812127759)) (node (lf 101553310987325458780586000) (lf 120956614213658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 679987) (lf 138546786828293)) (node (node (lf 15973466278) (lf 9298276037806919712880) (lf 15973466278) (lf 15973466278)) (node (lf 9076798002144061472918) (lf 13959299132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531563521933528) (lf 1008908577555300380))) (node (node (node (lf 10403045515) (lf 1135006070466002996) (lf 10403045515) (lf 10403045515)) (node (lf 8523341883) (lf 1022431477910601798) (lf 8523341883) (lf 8523341883)) (lf 9003074085041039229092) (lf 3227961)) (node (node (lf 5972893719) (lf 8855355991966666555450) (lf 5972893719) (lf 5972893719)) (node (lf 15638143177) (lf 127552879132686) (lf 15638143177) (lf 15638143177)) (lf 1941613) (lf 3391851)) (node (node (lf 123156108083344) (lf 136347495645262) (lf 123156108083344) (lf 123156108083344)) (node (lf 5839151123) (lf 118757591285786) (lf 5839151123) (lf 5839151123)) (lf 1728691) (lf 963872580610506759)) (node (node (lf 12550824083) (lf 15234859020) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 118760544075846) (lf 123709622509721) (lf 123709622509721)) (lf 1711436586065756220) (lf 1144026463994478620)))) (node (node (node (node (lf 1597587) (lf 136347495645212) (lf 1597587) (lf 1597587)) (node (lf 31339772698647) (lf 1022435872735952918) (lf 31339772698647) (lf 31339772698647)) (lf 140202833862871) (lf 3162371)) (node (node (lf 3288473613) (lf 1026922976333217846) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 990873291277369356) (lf 1613893) (lf 1613893)) (lf 66527500755045) (lf 3342663)) (node (node (lf 50031738724379) (lf 1144016568389943354) (lf 50031738724379) (lf 50031738724379)) (node (lf 130306155323589) (lf 127553281785876) (lf 130306155323589) (lf 130306155323589)) (lf 7584211023) (lf 3441021)) (node (node (lf 3288670247) (lf 1135030259721961562) (lf 3288670247) (lf 3288670247)) (node (lf 14832672917) (lf 11140464678) (lf 14832672917) (lf 14832672917)) (lf 8523817079) (lf 98959670804508))) (node (node (node (lf 1237127) (lf 1135033558256893980) (lf 1237127) (lf 1237127)) (node (lf 12416622761) (lf 1044959918455324698) (lf 12416622761) (lf 12416622761)) (lf 123710025113761) (lf 3178773)) (node (node (lf 12013707411) (lf 1026938369496236086) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 9395732492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136905372803273) (lf 3227993)) (node (node (lf 33537319477269) (lf 963882476215320652) (lf 33537319477269) (lf 33537319477269)) (node (lf 12322920480632667160590) (lf 108861718052886) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507057856721) (lf 117653515763717)) (node (node (lf 3959775243) (lf 9298240000213807661152) (lf 3959775243) (lf 3959775243)) (node (lf 119311441649815) (lf 15570108464) (lf 119311441649815) (lf 119311441649815)) (lf 2039929) (lf 117653515976732))) (node (node (node (lf 1384593) (lf 8264979113515059462196) (lf 1384593) (lf 1384593)) (node (lf 1126004372998078618) (lf 1859632) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1859779) (lf 3227941)) (node (node (lf 810731505810817156) (lf 1080990361923141686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5973352521) (lf 91268994875406) (lf 5973352521) (lf 5973352521)) (lf 811051) (lf 3375461)) (node (node (lf 1288063580436119574) (lf 9150593979034708475980) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 132506252353741) (lf 999900282681229338) (lf 132506252353741) (lf 132506252353741)) (lf 2007267) (lf 139646432673799)) (node (node (lf 167129056083984) (lf 1022398488668962828) (lf 167129056083984) (lf 167129056083984)) (node (lf 66526963769417) (lf 127558113624124) (lf 66526963769417) (lf 66526963769417)) (lf 1121531562716496056) (lf 1116994970222805020))) (node (node (node (lf 1155085) (lf 1116991671688183860) (lf 1155085) (lf 1155085)) (node (lf 2089151) (lf 1022435876628267088) (lf 2089151) (lf 2089151)) (lf 57731273252903) (lf 3391803)) (node (node (lf 3825475609) (lf 102260621819962) (lf 3825475609) (lf 3825475609)) (node (lf 6107537483) (lf 693635710502256660) (lf 6107537483) (lf 6107537483)) (lf 8389501029) (lf 3457393)) (node (node (lf 12013854883) (lf 1117024657037197390) (lf 12013854883) (lf 12013854883)) (node (lf 1728707) (lf 127553684439066) (lf 1728707) (lf 1728707)) (lf 8121131109) (lf 1135019264605519877)) (node (node (lf 31339638464533) (lf 15234875406) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950553) (lf 118761215164496) (lf 16711950553) (lf 16711950553)) (lf 139105000128748) (lf 125351037091868))))) (node (node (node (node (node (lf 155659) (lf 117653784674332) (lf 155659) (lf 155659)) (node (lf 101716973740197) (lf 124804502257684) (lf 101716973740197) (lf 101716973740197)) (node (lf 9150593986187843141784) (lf 14899937368) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14093884496544902529086)) (node (node (lf 13758505101) (lf 9150611980239078457396) (lf 13758505101) (lf 13758505101)) (node (lf 12752191648) (lf 124809469689944) (lf 12752191648) (lf 12752191648)) (lf 131407277777095) (lf 3309885)) (node (node (lf 12416393367) (lf 963872580879171642) (lf 12416393367) (lf 12416393367)) (node (lf 1679437) (lf 7969714097152671875092) (lf 1679437) (lf 1679437)) (lf 16175177933) (lf 3506547)) (node (node (lf 125906229436579) (lf 1080981565830021206) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564352149) (lf 104464342564896) (lf 14564352149) (lf 14564352149)) (lf 16980582645) (lf 138546787336199))) (node (node (node (lf 303109) (lf 1080987063388209180) (lf 303109) (lf 303109)) (node (lf 93696104703966975552176150) (lf 137999044444186) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 17047478486) (lf 3383707)) (node (node (lf 9731956877) (lf 1144016568389681206) (lf 9731956877) (lf 9731956877)) (node (lf 125907840344261) (lf 990876589812301836) (lf 125907840344261) (lf 125907840344261)) (lf 66528037642313) (lf 3408207)) (node (node (lf 12483518610) (lf 8486529196882861523002) (lf 12483518610) (lf 12483518610)) (node (lf 121509793800333) (lf 999887088273063958) (lf 121509793800333) (lf 121509793800333)) (lf 17114734831) (lf 3383707)) (node (node (lf 7046766629) (lf 1135033558256894042) (lf 7046766629) (lf 7046766629)) (node (lf 1098997070428668052) (lf 12348489776) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8523800663) (lf 98962086723612))) (node (node (node (lf 598023) (lf 1135043453861691420) (lf 598023) (lf 598023)) (node (lf 1116994424494424216) (lf 1022431475360464928) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1013431976714764496) (lf 3162391)) (node (node (lf 12013756563) (lf 131948912263222) (lf 12013756563) (lf 12013756563)) (node (lf 1035937878814244998) (lf 14765096972) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9150634525732254580904) (lf 3391835)) (node (node (lf 10478020867438799962124) (lf 8412679180088710447180) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 62128917192783) (lf 14899396630) (lf 62128917192783) (lf 62128917192783)) (lf 132507124957392) (lf 123151744991237)) (node (node (lf 1933452) (lf 9150666049822886068324) (lf 1933452) (lf 1933452)) (node (lf 122609976533143) (lf 122060556140600) (lf 122609976533143) (lf 122609976533143)) (lf 136905775456473) (lf 136347495350300))) (node (node (node (lf 7379454317793767374980) (lf 7896125296833490157620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 68723570860061) (lf 1044959920468590648) (lf 68723570860061) (lf 68723570860061)) (lf 107598678076773038304280612) (lf 3309873)) (node (node (lf 963853893275631750) (lf 1144052852273938486) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14564270279) (lf 104463134605326) (lf 14564270279) (lf 14564270279)) (lf 2056429) (lf 3359079)) (node (node (lf 2214830097) (lf 9150666036628746534988) (lf 2214830097) (lf 2214830097)) (node (lf 1080987069898653896) (lf 7969849208440028119066) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2023635) (lf 9060335670)) (node (node (lf 3691421747) (lf 1022418279878557708) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 114361960628286) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1007675) (lf 112156226453532)))) (node (node (node (node (lf 1138823) (lf 1117010363385823260) (lf 1138823) (lf 1138823)) (node (lf 134702322458773) (lf 1022435872601735188) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 15571075176) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 140204310257855)) (node (node (lf 79174434898054) (lf 9298239976024551850036) (lf 79174434898054) (lf 79174434898054)) (node (lf 1597507) (lf 2056412) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 3260741)) (node (node (lf 14563877013) (lf 9150548933142830039098) (lf 14563877013) (lf 14563877013)) (node (lf 12249124497688531386380) (lf 999900282278576148) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1941733) (lf 3424633)) (node (node (lf 8412526037914533249156) (lf 8855473100950141190230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832836805) (lf 118757993938976) (lf 14832836805) (lf 14832836805)) (lf 16980549861) (lf 1117015861950873696))) (node (node (node (lf 1351813) (lf 1035953265466703900) (lf 1351813) (lf 1351813)) (node (lf 66524279136309) (lf 137999044542490) (lf 66524279136309) (lf 66524279136309)) (lf 193520556769312) (lf 3260681)) (node (node (lf 14026940557) (lf 1080976068271767606) (lf 14026940557) (lf 14026940557)) (node (lf 1630279) (lf 990879888347234316) (lf 1630279) (lf 1630279)) (lf 136904835916005) (lf 3244369)) (node (node (lf 18143888236565) (lf 9298194943326812946490) (lf 18143888236565) (lf 18143888236565)) (node (lf 8707800064226900869260) (lf 10066821142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2089199) (lf 3506559)) (node (node (lf 11342766245) (lf 1135043453861691482) (lf 11342766245) (lf 11342766245)) (node (lf 48934106587207) (lf 13153894448) (lf 48934106587207) (lf 48934106587207)) (lf 7986667575) (lf 1080962874132037660))) (node (node (node (lf 79791760605869320014184452) (lf 1026919677798301748) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 94905178124558541550665770) (lf 124805710217254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1859683) (lf 3490077)) (node (node (lf 83417800140907063963435012) (lf 1080987063388209206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1646665) (lf 999881590177972238) (lf 1646665) (lf 1646665)) (lf 893027) (lf 3539291)) (node (node (lf 2214780943) (lf 9298122895628379537484) (lf 2214780943) (lf 2214780943)) (node (lf 53331750395921) (lf 999887088541499418) (lf 53331750395921) (lf 53331750395921)) (lf 958515) (lf 131950455947292)) (node (node (lf 16040386703) (lf 9150666050922397696102) (lf 16040386703) (lf 16040386703)) (node (lf 8191327264458147414166) (lf 13153894460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641238713) (lf 102259816349724))) (node (node (node (lf 9597722763) (lf 98962086936628) (lf 9597722763) (lf 9597722763)) (node (lf 1564735) (lf 2056252) (lf 1564735) (lf 1564735)) (lf 128108474179749) (lf 3424567)) (node (node (lf 1677910037) (lf 8265060181606887161914) (lf 1677910037) (lf 1677910037)) (node (lf 15638012101) (lf 118756785979406) (lf 15638012101) (lf 15638012101)) (lf 1958091) (lf 3506535)) (node (node (lf 10625756950164750401552) (lf 9372081008709192351820) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1080987069898621072) (lf 107762474844186) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056371) (lf 131948911968263)) (node (node (lf 12148170915) (lf 1022435872064864268) (lf 12148170915) (lf 12148170915)) (node (lf 14564384921) (lf 127556100358206) (lf 14564384921) (lf 14564384921)) (lf 2072701) (lf 1080976068271767580)))) (node (node (node (node (lf 1335435) (lf 125351037190172) (lf 1335435) (lf 1335435)) (node (lf 1098979476296204436) (lf 1022418280549646358) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 139103322218701) (lf 1148555360443547838)) (node (node (lf 3288473615) (lf 9372080995515052818484) (lf 3288473615) (lf 3288473615)) (node (lf 13624729795) (lf 78074720927756) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 3211591)) (node (node (lf 1269787) (lf 1080966172667232314) (lf 1269787) (lf 1269787)) (node (lf 114912724082829) (lf 122060555845652) (lf 114912724082829) (lf 114912724082829)) (lf 1957999) (lf 3375485)) (node (node (lf 1035920284480454790) (lf 9372081014206750490710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564237461) (lf 11006246948) (lf 14564237461) (lf 14564237461)) (lf 16443547829) (lf 1117019159478976519))) (node (node (node (lf 319495) (lf 1144039658134208540) (lf 319495) (lf 319495)) (node (lf 94300641405253634983526424) (lf 1022435873004388378) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 123710025212065) (lf 3244301)) (node (node (lf 1812111379) (lf 131948912164918) (lf 1812111379) (lf 1812111379)) (node (lf 56630687948871) (lf 990893082486964236) (lf 56630687948871) (lf 56630687948871)) (lf 136904835915945) (lf 3490135)) (node (node (lf 33537051025429) (lf 9372026955618059157562) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535523106831) (lf 104463671476246) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992432) (lf 98965106622492)) (node (node (lf 15637749925) (lf 9150612004428334268512) (lf 15637749925) (lf 15637749925)) (node (lf 12618104419007622332438) (lf 14496235568) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114783975) (lf 102258474139676))) (node (node (node (lf 1646727) (lf 7527109350565335220276) (lf 1646727) (lf 1646727)) (node (lf 94905178124557991190806554) (lf 1044959919260631078) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 811043) (lf 3244321)) (node (node (lf 10268876947) (lf 1117018059967332406) (lf 10268876947) (lf 10268876947)) (node (lf 7047028807) (lf 999887087736193038) (lf 7047028807) (lf 7047028807)) (lf 909387) (lf 3473761)) (node (node (lf 4228079639) (lf 1135019264605634636) (lf 4228079639) (lf 4228079639)) (node (lf 101553901350691461164236816) (lf 10335158298) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 111830139851395718072385586) (lf 138546786828295)) (node (node (lf 15973269646) (lf 9372063014101892137072) (lf 15973269646) (lf 15973269646)) (node (lf 1777753) (lf 120960775290940) (lf 1777753) (lf 1777753)) (lf 1121531563521933496) (lf 1026922976333217820))) (node (node (node (lf 13624270987) (lf 8855401024664405458996) (lf 13624270987) (lf 13624270987)) (node (lf 8523341879) (lf 1022435875957178438) (lf 8523341879) (lf 8523341879)) (lf 9003056068993060733092) (lf 3277113)) (node (node (lf 2214797333) (lf 9150503897146556252218) (lf 2214797333) (lf 2214797333)) (node (lf 8560262142083443769540) (lf 5903633724897170210836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584194661) (lf 3285391)) (node (node (lf 2617548835) (lf 138546787336270) (lf 2617548835) (lf 2617548835)) (node (lf 6107586627) (lf 122060555894810) (lf 6107586627) (lf 6107586627)) (lf 9224480056518695862450) (lf 963882476215304197)) (node (node (lf 837768498751226002) (lf 1022398488803180558) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043081) (lf 122060556255302) (lf 136903762043081) (lf 136903762043081)) (lf 1711436586065690684) (lf 117653516173340)))) (node (node (node (node (lf 1597603) (lf 138546787336220) (lf 1597603) (lf 1597603)) (node (lf 34638307581975) (lf 1044959918186889238) (lf 34638307581975) (lf 34638307581975)) (lf 139653010940118) (lf 3326211)) (node (node (lf 5435957261) (lf 1035930175722176566) (lf 5435957261) (lf 5435957261)) (node (lf 11953832472922519257092) (lf 81373255860236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66528037642343) (lf 3375437)) (node (node (lf 6107389979) (lf 8486511182484352008250) (lf 6107389979) (lf 6107389979)) (node (lf 114912724033677) (lf 7010456384819777716246) (lf 114912724033677) (lf 114912724033677)) (lf 8523735143) (lf 3473789)) (node (node (lf 3825541159) (lf 1080989262411497562) (lf 3825541159) (lf 3825541159)) (node (lf 16443285653) (lf 101166210285606) (lf 16443285653) (lf 16443285653)) (lf 8121147495) (lf 837768490630152220))) (node (node (node (lf 1368199) (lf 1144040757645852700) (lf 1368199) (lf 1368199)) (node (lf 12416622745) (lf 15234973722) (lf 12416622745) (lf 12416622745)) (lf 123709890961617) (lf 3195157)) (node (node (lf 14161191059) (lf 1080981565829988406) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768226848774) (lf 104463000387596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 136905372803241) (lf 3277145)) (node (node (lf 33537319477261) (lf 1080976068271784012) (lf 33537319477261) (lf 33537319477261)) (node (lf 1712209) (lf 114359276273686) (lf 1712209) (lf 1712209)) (lf 1085498367919587536) (lf 117653515763719)) (node (node (lf 15906152589) (lf 9298276029010826690656) (lf 15906152589) (lf 15906152589)) (node (lf 135804250415255) (lf 120958627577912) (lf 135804250415255) (lf 135804250415255)) (lf 66527500640313) (lf 6040240156))) (node (node (node (lf 1646737) (lf 8486340042399976734772) (lf 1646737) (lf 1646737)) (node (lf 137451705688218) (lf 2056240) (lf 137451705688218) (lf 137451705688218)) (lf 1859747) (lf 3309863)) (node (node (lf 1237015) (lf 1117024657037197366) (lf 1237015) (lf 1237015)) (node (lf 7047094345) (lf 9529851918) (lf 7047094345) (lf 7047094345)) (lf 614443) (lf 3391845)) (node (node (lf 1288063580436119566) (lf 8486529206778466173004) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 123709085556881) (lf 855768595756974106) (lf 123709085556881) (lf 123709085556881)) (lf 2007251) (lf 1026919677798285319)) (node (node (lf 167133284016168) (lf 1022399588180606988) (lf 167133284016168) (lf 167133284016168)) (node (lf 66526963769369) (lf 1802300) (lf 66526963769369) (lf 66526963769369)) (lf 1121530463204868280) (lf 1135009369000722460))) (node (node (node (lf 9887580933094851559428) (lf 1135006070466101300) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 17114325179) (lf 124809469624400) (lf 17114325179) (lf 17114325179)) (lf 108203214782563847118798918) (lf 3440955)) (node (node (lf 5972959257) (lf 1035930175722340410) (lf 5972959257) (lf 5972959257)) (node (lf 6107553867) (lf 990876590349172756) (lf 6107553867) (lf 6107553867)) (lf 7315693645) (lf 3482023)) (node (node (lf 1351717) (lf 1135039055815114830) (lf 1351717) (lf 1351717)) (node (lf 1728659) (lf 10737811488) (lf 1728659) (lf 1728659)) (lf 8121131061) (lf 131948912263173)) (node (node (lf 33538661720085) (lf 16845488142) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885001) (lf 122060556337232) (lf 16711885001) (lf 16711885001)) (lf 139105000063196) (lf 131948912164892))))))
set_option maxRecDepth 524288 in
private def p22435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21f417e8c8e8ddb1bfc3764c8b8bce09cc6454cab989a1c5a443c5e709ea17c42c0850f110d32962f38c8f823e1032352c7270d4918862298c8e832b32ac0ca86c70c421ca46524195832a3302672c85319c7178c13b8cac9967169428f8604994b178c6594c4781c208a212fc2b708fd065608b8195112621f40edc6d9194906562f6827904be096c2b081f50bfa22340ca8c4709c6076c670c0750249311e2f68279188e096a2fec5050bf9337e177806699bb0fa41d04cdb86e6102266cc62f009d19d6384867499af06dc26446798da219e266ac373076932fe1f48cbe99a717b413f86188c0f146c3034cd18ad2096a667c51b0c09333620a8c0a999714a42a24cc98a4e184a663c0e1168d33162dc861299870adc5fc47198c421c62646c3430a71189e2f287250e52189c31087170d8e323426885f69937179417e8501193533062f6827904bd181e2f286d90c0e329265fc37b07a132f62b08575074932ee1eb83a48c0f1b1430286270a96181a65cc7270d8932962f2840d0816135c6524cb782d22e4a305c5e30c1532d602f806302e932ce65688529963148c3054caf98921a92656c5a90c111b662f087250e52189c31087170d8e32b2312c6250db132b6206840b09a215342f84cab84ee214a654c0c101d5328628d8c4e993b0df41bf802087ab07d42bb43cf87aa159c1e7448388a6120a611c27f0c29138627086048ec3189436646078e2e17c2300c501089f178c17c85f1060b1c5c31386c50e4a30f217cc2ff0a46178c2a5854d0c0a0db420442618e361b1a0cac3051126065422781af02f21d84648851b0eca09840fa88530b52328c435887d09f2146c64e860484c30be42f185ed04c2328439486210d8e308c43e4305889e06bc0bc87610a1e065464885ed0eca163c3008873060a181c0fa84fb10d6328e18183010041181e22781af032a32442c7850f0bda180417c851b0bc6214c2d48ca304be09bc30381c70e4a01f418c862710d61a7c1a1830e99470be42f1811710fa1034302836d86da1b1a182c5ed04c201e40e38319060a306e00e8124889f21cc28d85e3089e21ac27d82fb10fa328c31387171836224c64d86050a9617c260dc5130385113e43e887305fe145428d85e30bda06540c887650ec2113c27983030602328439486210d8e306c0be81f50041306e2f68c1a9847045c206444f8a36113c22c845b110e222c2d2849b1845329e311872a994b154430246a38b4e18122ffc6ff0d45105e20b85110bfd328e3928ca1989e214a37dc7190e361bea64fcc190df131c628a8c70993b0bf42f18c9b8e52188436387250c4e1c5c2f8854d0811326628d8c978bc6181a64ac7171927189c3928604992311642878c7098ff31fc3924c8989c6070a641c4ed04b506560ca84e318e9188e38886ea832b06446448179032a14a429786231129308e64184808c47223444585a508a6145c302872b0c461bac240849b110e16546114c8f856e120a646c5e5081215342fa4c8b83d6093a611c4eb09c6308a302c5e30c09308e23a8c2308f132263b28c7c9907178c6414c17882a305a643c409061e321636287270d3d320e37586230e561812640c6c518ff1c9c38b4c7d8a5a065a63dc52d18b908e611c804f0cee18be37b862e842f0a5416341af805e06bc0bc818e842308442b08216817f02fc05e857698f307b412d4c77805a04340334c73808231ca63ac1af038531ce14b82c498e317b42794c6b807e31aa637c0bb01b931b605d810d01b931ae0cb801f059131a61e283c10aed319e172836e98cb14b40eb4c6380820ba40334c61972a14cc5c64c5f811214540e1465b8e2a196a62ec1af007e05e40cb46958e261a5262dc5eb0b62315262cc35900cd17e631387170bf1315e2f0867b0d02189c31287170d9a102c206854d09a217e262ac52f04fa1852629c5e90a16163c2fe4c51848609140334c4f8bc616a413b860c8cff1c14388867e989b1c9c33d4c4b938610b2624c7270da50db6310872886cf0d9c02f836c988f15842fe4c458bda097a33ec5e30cfa1a0431086250e521b3430284d70819310e28981c6988317a428985910bf930fe22c8472987b178c29182ff0c0a15442044c3b8482085261cc11f04ad270e60c86d28deb1bd44e789d313862744619c587184317a46104c2981c20572610c5130bf9270e2f18c2913861c5c31387251865270e2f18c210bea17dc2bc85830b0213d428088891386258c61bc18d184b11641558478984330942c089c30a1e308261ac5ed04c130962f18c250be130ce30485a911b930c62f186090c16152c26685f2984f178c08c8c270c4e1c5c2fa854b0a9e18241288c2f8e5230ae38d867c984f178c33d872504a2154c3044c158bd217f237ac9d31852274c2ce85e30c12309c4e885e90b2230ac37a8c1513491bd639486210d8e10644b186f5134930b62f48c2b8a261802613c9d30b3a178c61387170c4e1c943048c2984ee2372613c57b13a6178c2f885f5184b13d427e8c211385308e17784c8984320e41348889031a070a60fc5e30d8a1b1c31386210e2e1ca42f884cd0c09307628885e9083217fa60dc40d022e098237ac2fd0819138627087290e361bd260cc7270e49305e2c88600982b046c41c4c138c4a1cba608c2970599130e17d82b70671130626080650985) (q (ReplayFast.packedGroup 6 0xd042614d5f91c2357628588869ab7237c46e88d5098212746074d598af6355e2808d451aab32042f84d53919e237c45f840707b2301a288c511083217ea6a8c0b102e9353e0a584309a9b0ee42034d4b91c2352628988869a8f18942164d4586e6350e17e84089a832dec0a48b469a7f0d046004d3d95b205445684d3985fe1022695c0c101c933e62fd84190f8a231c4578ceb8236336e17e840c99a31654656c2ab187d321e5dd8c03014a078a62fc3cf079a0e040724c398b121312613c3d90b812ab60a78b928e4f046c3e2471b979616fc6034715852a0b22389c59118291c46695841a8bc7178c67c43ab8bce0eaa270c5e309c11c3e2f28c868e1309c467541298bce04a2383c02b18bd097e2d5825e8dff17ac66846fd84ce309a37bc5e71871130e29084c28d5b114c356467b827a19ea32dc4530cb5072e28481ca8de7178c55646e78bca336a0d1c02703451b862f18cac8dbf0a045bf42538bce094a232c45108c9033e01280ce88ff114c23f429f80520a7a150c029054101fe011807e8103008c04040838046020a071c03501c5034e01280d2832700dc0c940d5804a0352068c02501a10aee01c82ba857b00e415e42b980720ae215fc039057d18262f186088903114c240464d8e361932350c71b0d411b6e38d86de8da31c9c373468f8dee1a3a31cc6f70c711a6e37b86f28ccb1bdc33246998dee1a6a345c7090d3119c634586708cd71a2c33546538d16194a35bc6db0d6d194636d86508c9f1b6c32746c38dfe1bf2358c7110e1d19a638886688d271c4437046898d121a4a34ec6890d851a3634486b08d0f1a2434e46678da21a1a32fc6d10ccd18ce368865e8c631c54346461d8e2618722abc7070aad013e319804e8c5718c402746298c56013a30fc629009d002e30f800a8d8f09d408f82510aaa178c12984df0aa6136464b87290e361b1c2074cb18bc632c2127c5e7049d095e2f3825684a3179c12842558bce09522f8c5e10be117de2f085f6881b179420644098bca1022205c5e50815103e2f2840e88cf1144233446988a211a214bc041052d34d601d8d349a0300f46804d118bd634421b0c5e906c117f62f485fc999317ac6644cd38a5e334a662c5eb198931f601f8c7c842f010410b4ca9807a32a220bc5e9082d31e629186a298db17b463c402d805a31b2637c02d18dd31562f58c54832f00fc0cb42c980820b22166c04105990b1e02082c6858b010416242cb80820b2a608c0411821185e2f586168c2b17ac30a46198bd61862309c5eb0c25186e2f5861a811300ac044429b88ba0a6a06ec02d01b9125e22d849681cf00f407340eb807a03aa074c03d01d1023e01d808e81cb00f4072447588b211d223bc45908ed125622d84948927116c249449188b612420c7c02f031d0ab601882ac84b717b412d425d8bda097223cc45908f117ee2f485fa9a6700ec69c4d218bc234ca316c02f1a4111ce28184728c3b187400541e3809e18b4384866303c501de03b84f29a772ef45db85bf174d304e5c18bd508562f62356c51f090118362f185230676183460986ac9a7302ac69a4297852e0b1a69bc55d0aca175269ac077011d34ce2f285e313610a6614c8041079d34c617d8341067534be2c584010bb134b62da858b07da176214cc5b5079e0f4414c82c69a570c9c694c37b074d341615685df8b1634122eec5dd0ab2177a679c44d080633ca693c12f02762a9a692c109020e1762691c58b071215da690c0550026063a68fc00f0022049268ec58b07fe17522fcc5e10bf11c963938725189d08e607c82389a37160427e85f38bc217ca68cc5b11845345e5cc8b1103fa2f022fac5e10be934565848ab1026a2d425a5c4b30a4a1502556c37308151aae37f86aa954b19ec5568135169519ee097813b154917e62fc867a9a2707dc2bb467f8cfe155a688c5270c29343e2da83f30ba91bae294854088e7116423946a98dd61c4435444738b1212e4239436186c200ac01781c49a1b0fb41e646e38dfe1b8a682c3fd074d196e28f847e89db1c24316804e86c313b41b085448303013c32d818099ef1b84388871c99eb041c03346478e26191a679c40500cd1c0e38d87030aad0d8667b8cf506c2158c2ad8cf30bb234146284d098d7618fe38a863e86c30d941b08d089a1719840f14d0988362a3a35ec6bd0e12341e32b816e99e7341c1b283ed0bd633ca683c4bf0802019c682c4ed1a0700ec01f81d69a0304240724cff86ca019a337c7110cdd33f62c287058e221c142ab4cfb8e121af267cc5a50a3e0f4c157860d194e11fa31ac7150c6933de276854099eb158c276855b097a14fc17885d499e7107c549465b8cb618aa366c3e70c5f013c31786be8d071af438486ae8cbb1c2432e41298b4e0dcc20586cd0db61a04397825309b21832093c129002a049a208c52903b10eae12986830821068e0d1818087470e8c2af83aa99e305a42184cef85320a541d04ced83ea07cc6514c238bd614bc6114ceb8bca07ac08f8c3908161a0e341868b0d9d33a62f585b70a561852624c5e704e632b2623c4310d8b31243624c178b5e311a443c5e9182d06564438863032a225427384e304f6334666886148d6b1c4435a4887910e144c4494ce78db61ab2270c51b0b4e1382647c68b0d05221e28a886b0bce221c38b87270d8a) (ReplayFast.packedGroup 6 0x64c16184270a5616dc2f588c7117e0dcc65988b705fe161c46f88dd11c215ec1be88d509fa17c438b8cb9081e047c61188a086fb22fc6ac88af116e0bfc20985a106e6116c3b8876d0a1a196c1558499096211e45c583a106fa0dfc162849702f2328c2794b8b8af60f5c2e08b8b0e19237665984151859197e29585b7092e12440d984ca8b0f0b0c62d8426858732cc45b88c7083a238c29182c311be1674302872904c2197c46a88dd1a950b0e659841d11c6064c2dd88c7116e0fcc2c385d5096a0b0a2c3c5870b12238446e88d4858732cc1f988b7083a238c0c985bb118e116c2ea85d9095e235416188dd89fa113a161c8e10bd232dc16183c111ba31a26a9c37b074133e60a48b36996f17a40c985bb08b60dec17b4cb3884a064c656c27d19d130e639085f091bb144415683a7021a142e05f820901b90bde2bb83d301861dba0c9c8b7118e064c46e8c3911be0bdc45f8cf90a16238217bc8c705ee30e46ad819311ba35bc4718cb306da197a61cc8c705fe064c46e8d53117e0dcc65688e31966233e5c587288d5b09a42f94193919e0bdc0c9806300be1f140ba8cb689eb0a7c344804e85ef30e427a88bf05ee238446e88b70d5a237c463850b856e14842d58453178a142c12f46ad91ba30e427a8d5f117d13d617b88e1032623743b68d67083a0fc44718cb30e5a1b8c6ae88d506f6164444384150d5a13d41d08d7711bd35ce2be846485ef0bdc45f8d73116e237c46e88c719f30adc29085ab08a633e45e2825e9ae7237417b88bf1872357e6bc842685ef30e40c988dd0eda10741f888b711c6231c2d28cb30c021cb439488af0dda09841ac865f11aa1ab415288df098212746b982f69873359c6af8c389adb1b443854d679ac210926afc4211aa7064c3b6871b8b6a0fdc032806300be162c1bd8d1d18c60bbc38d42a78a1a0a9c61f46ad8b6a100c032806300be0dec68e8c6305de0f4c35685de9a5f08ac10945578ec2155a38dc3a707a61ab605c80e483bf1c64386419391ba1c6c0c981df1ab635b46b788e30d5a32ca62fc413088d2fee060876f820e039214cc5b50532041c0728c5f003a0b1a0c9c1df0326233c38d88df0ede238c6b788bf1aa60f6408a8c068e37077c6b681df032635bc38d88e297eb22bc46788b706ce0d0460141df832634bc0ef88dd0456237c5fa88bf1ace231c45b82cb056e2fec24e88d51abe33e66ac8cf897eb167c20e88b711c6231c659872b0e521ac413088510cbe23520efcd2f032623745fa88bf1af2238c65988c70e52098447181df117d35ee0b98c509af3231c65688b697eb237420e85b507e622dc47188c719661ca4130865f17ea358e0dc84c49a5f064c6b188e30ede1c6c211476f91ba32cc39487190e561ac42d2822b11be214446a876f0af635a469748518afa12742e1471b918e16d446e8cb304862144470858718a61c6a428c7290e32326c42888ae9acf06e42644d639ac2108269dcc4111c134be67c85c290a3090442885830be213d43b8876d18a2021c0e34cad8b6232b2668c3fd0ba932b629084530b560adc5e2825f093230261fe8bf58b1617525e2c2ff06e61ba4377826119ce1adc207833d02aa0eda285c887093a142c46a4b8b84c210225b8c6b50d911dae08680dc8e370fb426285d48cb7143465643f588b20aac1d382b5817e03720c9c2b50ed6064c0308d6d0d820fd446f84c9080b1c6c60742b58ed6064c02d806111ba22dc20288df09920ad445f82cb056e2f145fd85bf17ea044c0848b8b167a053c0a48b70856b237446f859f01da0fd420e88e3118e32cc39687290dc61bb4130865f11aa30242be849d0cb60ad41598cd11af62382668c8c7083a238c1d684290c0213f41f084650d7618c414f44058ed6064c20280610bba13142c485d90b621b04213476b8ed635b43b58cd1187322fc4638373119e237c1ec8c3899f3359c4574cd18ed6108c0c985b11a5d30e63e286c582d2046c362476f98a623823b5c8dd0326018436088df099235844718cb30e520984463876b11c216442898cf88ed71ca438c857b0be2326c27a84fd115e334446a46c18b6a01841fc85dd187217620c9c1931ada358c0c98d2d1ad6238c46e8cb31ab61ab6463872904c222dc32fc65f1af2238232fc601115e18ce20982ab06f60fa42ca83a0832723744638d7f11c6064c45f8cb30e5209840efc7270de5064e46e8d7f11c6231c6b18d2d11be22dc1d68cb30e52098439586b10e5a1bb437185a508521dc43b5876f0eda35ec470857b0c0222bc1f48d670cb61ab42e185c10566067c08083e10d821afc319865f19b2064c048817700ce077c5cb81b71a7535fe6b188dd083a22dc16580e9117e0adc59e827d17ca0a2c0ad815702e62dc65758b711afb01d40474d7b86f60fa444384150b2235e41d084f511aa35de14e857d093a11926b8c3fd0bb9358e46e8d631ae2354c6ad8d6f11c632cc39482611af235dc4704d798b2a142c67c4d719ac635c26bbc8c71aeb1c9c36c4d73855e196a6b8cd2d1ad935be2978cc49adb22dc46e88bf19870b2c6614d6b84fa186629786189813237c46e88d50982127460446c588161b142174d639ac610926b4c5010be1359e24c849d11aa35962868cd09ac722dc46788dd1ac222fc16582b718b6237c20383d917e935862dc8c548987))) (q (ReplayFast.packedGroup 6 0x1ad439783b7189e0abc26c85170a3e1c244e889351322223c0f38dbf182e15fc0c889d50b66125a2d6c9cf0de50bde19e822705ee10cc0c985ad135a261c13b85a90e4a26a42bd86090e521c646d685f08e4b206c377c0e10b5209dc377887b03ce238433782250456104c2c589530bb214042d986ad134a1c5c28f872491c31c7439586ad099a313a377c27711c2269428f8c4f0e5230ac4c8891703d6099c6c045ad844e0cf469082f7086e064c37785ac892b162424a46ef8b5209dc3778db691c316cc2c646ef84ee16a46d9880d06e61bbc3d7897311c22102377c37303ce160c6df8d4508261fba2d6c99506e616bc422811b08161b243678761191e1c842d686ef12e6275c2bd84131aae25a24b9c24104f20a1a19ec22705ee10cc0c9833d135a26ac4b985570e521c646d5881a9b5f09e41444dab9b5636b6280841312a536ae356887b16e226a46aec57b0be12dc62da858c8d5b160c356433d844e064c19e89d913a725fc2ab82ff0e52098420689cf8236210a19ec22703260cf46da89cf13021ffc480826718ae1b1a4e7cdb505fe10343678761191e1cbc2ab88450ddf36b449b4483853a0c4219ec2f7044e10cc0c9848306e215342a88555067a273c17f89910dde1d844e949cf8ffe273c08d86d893a7103408d8845082618043f7433d8b6a16343778ce70ec20cf43ff811b082636bc206433d8b6a0bfc206811b108a09dc2ab85231a5a1cac115866f044a037c0aa83d3055e0cf2377c7210e5e1bbc6278557099a1ffc35688708ddf21144488269082617cc2808968890734840c98dc90d921d84390872f09061bbc4e78557132216b24e7c6ef130209dc304499184f231b2378c37b07a51bbe2d485a313ad120e2da858d090616b4627855709aa21c40f385830e0916b6422889103ce160c1348dcb0e09155e2918c4e8907152c2d485ad108a22444e982690be613f44e585891ab9089e17b84370326107411389ab132625fc07085af06e60bfc20486c90cde1ad41db82af056e27442db8ce90a56125c137827b032224d40f58228844f064c2ab8987044e120a338c5b10b19120e48b82711036049c08c827d16d9089e2d780e112e609ec67489a50a420adc4c884830dde1bc435b8671076e1554113822b050d264613d898f832224ae29781d48aaf064c62d8dbd1b6a104c5b886c90d9e1ad4647827d19d2155c2aa8373101a24341388daa8aaf24ac2f085570af626444be8dc7139d24ae2d785a31321155e4c78557120224346e3892a9b7b09ec6de854d06e62034209811b12962dc428087610e4217cc636826910ed36f613d8ce91b9231b46de4dcb899e17ca2c6c58d048217626e4c40908160bfc08d87fe9b7b263c2f086c90ec21ad43908dc903ce160c3828dbd099e1ab441c4dc9931e21c443b88891b8f038415b83b6931f16b42d7898e9b8b040c07242f785ee10926e1c6cf0ec2323c39786f709b2313a6e0c18d08e936fe2d486c90ec21c1439784d5189d36f622985ad0e0936ee13889369b7316a46dbc71b1b6b047c08d87da9b67046c38dc6d90c11016602c871a9b63137c20643b58b4603841b983d9076a35125b8c40d08160bf41b9894a876b2dc41da4daf85fe0bf449f4c378b2a30da6d6c27103d636ae13382509b5309a46d3c5830be9369635885c49b473244676825a8aaf047c0f585569b4307ac60b4d9d8af635a22abc709081613742ab4c3b8b1a30ea22bc4570c39363e07085af19a90bde0c982f7103609f46c78917024e09c408c8b6c9b3709c45afc1eb04a1248662b825085ef106c6c88127032609f417b8d9d0236366c4de892104e2099c5af4d9b8236064c62a85b916da09c46cd89329b3f04240744d9d8fb6365e138811f16d90bde6cb82f69b3724341b983d90d893666056832e90c32184447826312692186134826710c1365e1208d2d0841365602e806102e9364e24c847485ef33a42f585b10b16185427584211a5a0dec1f6824504860bdc2ea83f505d2131237fc4e30dfd320e2ac8561190618526c8c27b1b1f14bc37f4d8d8222362e0ba805d048d362602f82ac9b0f16541564d8586f60e926c1cc810819360608c82509aff07b410a4d5f820a0392698c52319620d046af8d309af318fc3144d77831a143c23c4d7584f631b26b3c2750df9357e0a984309a97134c12b4ccd83da15da659c4590aed2fd63b0872f0c1123862ce8cb2915f1ca43b6c7190be1144627e85810be1064e0c988c68587060c0e14193858614440c98ccd11c1064e45b851103260b0c6ad88e30c0222bc2098c0a8e4f16cc3b6451183260b0c6ad88e30a22231c2c588df0e4e352a288c8c703260b0c6ad88e3116e2fd4291851111c235d4227860509fa167446a88df0cb712bc32d4d5d895e17526adc5b70a56184a6a5c59111c1351e13c825a996f0dcc2d38cb38af6325660f840909a2135c64a85f0995709042eb47278b3a15ec60f872703b531a61ec842e97171b543698719183217c4266860491bb12642ea48bf89320abc248476d895e1db2450c3d70b811dc663f85f28edb14b424844958b6612bc2ea85d707ae090c1d982af092212542718c7d02f211d22c3c295058915e66b483411a8e1c821bec5f319560942161c8b7118e0bfc16188bf06e60df42bc859111c2165446a84fd0be21c5c65c840886fb) (q (ReplayFast.packedGroup 6 0xdc56e8c5d15b600e4575806500c2123457783bd05920074073448d806e2b740d88ae103662bd4030804307ae16fc2ee876303fa2b34104c0b901b9010e01c8aeb1cc600dc56e803915d6010c1048107021231ac5708aef091616fc57a404383f20014021820901b60f2c56686bb0c7e034a104c2090b3200dc56e803915d627fc4fe87348797010c023810502122b64577848d07cd0b0601c8aeb0086011c1d683bd07c62bba104c20900722bac17382e300c616641d3837b06fe039a104c0630b3200e457589ff13fa02e41608ae104120f2a160c03915d60b9c032806300be16641604e5d8b7e118c3c9468f87c20a8434786be8ebf07f4231875e8e6b039c00e8e01091e0b22160c03715ba00e457589ff13fa0b040cb801b02fa0f2e1e180e685832bbc01b8add00722bac01e89ff13fa122c2478e5d15ea38042df80e70e6a0b0403343c387860f2c2bb4e63878e2bca635c06300c231aa730c1b1032d397e05c810301cd3976245848f0ba9123601b8add00722bac214842b15da2bcc1728dcb078e0b2c00e848b091a039c02d8c6706d2141c2a04e5b8206041c56681fd15c10ece1b983b29cb307cc12d4e5788f206dc61f4e558a2a072270bc57d1c2d36660588d989ca70dcc2074da59b4a1caa728cc5100ce12fc2ee4e4f87d2112a726c5a9192d324e649870a9c970fb45b84e4988b616ec4704e47874e0c9c1d24e318a4e38c2470c37b11c11c4e28287128d131dc4302454986e632022a3c54909c6151a005c6890015097e229825e9c8b09ec6888e438ad2096a640c5f1190234e2720c5a107b238fe2f881df83be17026a7c34705fe147427c85f10e3e1c5c39086ab1972189419d8d4f081938f63b084f9187138ee08380e88da31b4438b4e398e3e1b0c29a4e3786ce300a19ec27b0679341e2768d069c6b143c0e34e3389421702718c27b0c292cf615b8b3c88cb0a742324c258b2a3092717c63700fd198604e81dd00fe18d43304e2d8a4e3312715c41d1ab538a63b585d89c4f0bbc1564e25856e31e439686ab0671388e14e830a9c43146c27d834d0a69387e15584729c0b146c2ce84a11c0930b62c88c2c9c0b381464b4e1d8aea30d261bc515186d30a613b8c289a5f1cb439586e30d62119c2e1817f1a5d386e27c85f69c2338443964e19831a143c0e14dc39b861caa70ac4a108ce38542e14e178942119270ac6db0e19224637188909c27306464b4e118d8614da707c4f90be138362c182650be5327e64f86049c1713e4704c5830be1381e15583a89b83143c6e04e05993e14d2062c0c3018a17362e685c70aed174608385d10b96380e0738e01818a030c2bb4dff816a034a19ac4e309de0cba196c33509d20cb26fec1f3186937ee168829101a2377c14f4df9820e06c41234df788d60c741564df58136008c01a80b50c5218fc6f9c13b01a11af605b812f01a10126026804b00921af41f04ddb85de141c6ed4df18a06131a6f7c43f0a8937b6148829e9bd714ac30d4de98856301a31dc29f0d1218ea6f3c2e9059537962ac85670749378e27184ef0661378628a84f29bbf1a243224ddd8226101a607c533181d0c8e16b84ec862f0c5c19184f2834b0694013803501e633621cac385072a15da6edc46b0559376606385769baf02d4068446d84160372107c1b7003602fc107846d031d375623784ca9ba7033c6e8c00700fd373e1de80e69b9b02dc09a80d09b970f1c1624dc980e202226e3c06f014e023a66fcc97185e093a018c03119bd370e35885c2876716841ec83b29b7f166464e83a69b7b133464b45538aa6093a6dcc2dd15011c5617187149b6f16a430949c38c16270c2184db59842158461a4dad820a03a26d5cbcd05022f02682c0710249334612e81f501d532ce13f8c230ad20972643c57b0be9320e31c8640939f33644e74c178b3a18224e9c72f19c5273e35f83e2934b14042fb49958182039a4b9c55109ae10224adc1e7044924862ce861291c316642bb42279882089a392c6cf0ec2323c3978724912305fc233478183ce1c123bfc72918561bda392c2750c16182426c855304ad1bfe13d8c830dfe3052384c59f0e091bbe13382650f5d19d626985f28cc7047c12a45ad8b62334228fc1eb04e2370a14cc2791982096c0fa812500ea0762113c299044e35ac4ec82990326274c4d54299844e0a6428f89171036049c08c8b7a8477198c33a823a8a3f064c14c82271036334c4d682770b521dfc3c085ad1332104c4a985010a3e26a42bd86138be231fc304451f8532089c3c0877f1036064c66989ad0b5209dc2d6899907fa147c37789868b5b05a43048bed17261cbc140862517962eec678842f0352040419f82dd190d0a660c982990b5a09dc6dc45ad83260a64113827704f22fb228fc3fd0826162c2f6837b0b6a34b41e685d507a2091417480e5003a00340fa80b9196634121eac3f316e10a660c9829907aa24dc13881eb023e2484133884487ab0a641ea899111210f5614c8845023636a438b8cb9081a0bfc4c040598b1617b41bd85b51a5a0fb402c83d1048a116c1ea80e4892f136c2044299844e125c14c45178a02256a14ccdb5024e2dea02ccd2d07da016414c4497844e334a19ec5b10c2d0bde2978612844f064c1138d21067a0bdc4d589d9132609dc2d480e106e616b436487610cde) (ReplayFast.packedGroup 6 0x222195c4e309de0caa60dc01918353bfe24c817f08e93bf66be81d29df7071c05381d29df3071c05381d89def00640474ef59cae132461f4d6d8b3e146424f84811ada170a467c6a306e6233a2c9c59318412246250857d09ee07f439688910385040e71d80e9020608525afc1eb023e0dcc33f8b5e9adf10746b74ef38a5214242a081c31de312640bf8eef89fa16042334eed85fa360c2884c5986be3162775c11f0e353ba608d81da9dcf14240e14ee59dae37f2771c4a11b87370c0fe4e118a3613dc0fe84a11c213b862d886149dbf142427943ab823e182c30484d909ae15441d54edd85d20b1276dc58509423b4a76cc515038d3b5e00b801b02491dc63b88c9699ff0d8c67f4ed583d2098c6c04ed3845e168c2e1400581ee00121fac59507e9178e22985e2915f13e44574ed18ac2096a74dc0fb1d350ae601c82b88e1f0bf438746898b3a1a226fac0f11be9371605c8dc49c4b148c71246c180c61b02726c51b1c993af61708ebc8ba314242e84df381ee37ca6f6c2d51bd93ade07a8dfe90a3167c428439f836e0e7a237c1b708dd37de1798df681b30ba475b400d81b20032103c1b5040d37560db8dd49ce70bbc7394e1789ee385a6f5c4e5038d097e290825e9b970b946e5465b8b12196a021c033008535de2db8dea8b2f165c6bb429785ca0a5a1b0c4e706c1085e1718216915f22bc72641ef83e207ba6d1c52f04fe368a54cc0fb15313b3e64787230be933262d88cc89d9b04742064ecb8ec21032764c40d1d8f0db464b4cdf899a134c66f4ec585ba029430f44778b2a11da263c2e505950e7e17784c6871b0e341cf8576839f073c03b4ec3815635f2237c46f031d3b0608084ec9d7f14242a14ebd820216fc1f34ebb815e0c846e44eb98cbe130232cc6650cb101e603c84f29d6f121c1634e99815e3a620f7c1ef00413ad628384f2999b17b46664eb385f60c2a758c55f0ace1762757c1b50381141628288869d5b04146954eab815235f2614cce3185219443974ea984c60942753c4f91c191a262bd86889d4b159c2af85d49baf03bc6eb4ea3878e039a1f2ccd90d7e0f926ecc0c91bb13a860358ea0984b14346124ea18126020274fc317011139e60548e789d3b00e46834e9b81a234241f14e99863e022274bc437024e09ec2114181815e06026dfc0ab011d003600a8011001a006c6df4e9583f2034a347c1131cdd131e23784c6809b11ec0cb404b809a012c3474e93826a3a1a748c2c9031d3a3e19380889d1b02b40444e8b8a5e33a473081d49d13027c18480809d0f01b40404e858372019a33cc6790c953a0e1848dfa9d0312e428185409cff0b9c1624e7d8caa05ba053c06f014e022273dc0710e0d0c8e01c83229cf30034008806683ef05ec0fb4dd38c6a374a73bc0dd0b1602fa103c207031d39d60dc84c68d7b03dc35e407380e613ca084c3bb02110016012816f0caa195c31f84ed000a0342739c46f055928b60128a2c9ce314242a2410982122652737c02b015a019a736c29f0d2f18c434b4dd585de3752735c43702e939a608483bb01cd399e3158af58cf208d254cc0d11a120f8234cc37b07da162c1d342b98d32336400182b88b0f0b8c2c34a1f80520b6c66c467b8cf62a640998a9a8b1f164c2c7818e93d3144c57a49e193d204fc09989e08dd30ec450f46db8db61ba2732ca37085628ca4fcc09513f1398e2b8855d053a0e9a041c309013e020a72ec1fb01f2033a72dc0ff01ee283a516ccd90c8203424f4ca2d026227a203fc06d00fd0606190808882ef05dc0c04e058136028c4f649b9937220a26e9c63f1ba5373e0078051011137060e18c6b841a27fa57ac55d18292a1e540842b1511296e63a8196949f293c52d819d14ad293e0d581a1149d29fe53f842b150d2a2e507842b1419291e523812f1465280650583b1140129a62558a948ec713dc70244ab88b2116c2558763105f127c250882e8413040c10449ff88b2117c1de49b988b2116c412849d104526ce4ff89b3094226e24ffc49d093e26d24fec015011120e654a8a8b0b7e29a23b1c45908b620e424e88308ebf137c207473586e6102a34dc31b0c5f0bac15645d183721502255c45908b6123e4198841093620ea246c19703a90f2e0d781d4878702bc1b443bd836a063a1cac6cf191e0942160c2ff081907f628d859d192d05f62cb8dc0808700d40218ad0808f18bc1f0404589c60762021c9ff13fa00e401b8aeb15ba05f4245848f072a010c2ea85d7077a1742021c9fd13fe00dc56e803915d605f424783951c02010c2468aee808707f42308043006e2b746fc8ae113fa27fc01c8aeb02fa123c1ca8e0109162bd423d8047008a16fc255869b0d7e0b041e580e683fb010c01b8add1bf22b844fe89ff00722bac0be848f072a38042458af5035e2b6c1e18aef0b7e1d8c72d81fd01ba2b321e1c03715ba27f44ff803915d605f424783951c0212321cac03915d600dc56e817d09162bd4247804313fe27f42b0858b0b2a37e40d78ae115b61cd4577839507322ba43af8acc8593143c61f417d806e2b7401c8aeb13fe27f41648197003605f46e783c318d6039a6e7c03915d600dc56e82c9032e006c2468aef18ba2b6c021858b0b2a37e4570873515ea0ba426347358b2a162c72e85bf15d21d8c1cf81fd159912360848dce8593)))) (q (q (ReplayFast.packedGroup 6 0x9cc2d18c37049a09b440b84fd06b50dd624c846486b730dc40b87450a2a0b0c01785290386071c0bf8189010e021464e835b0dba3064624435b8b32119c2348499053a3afc149c3a906b63b32136c2730b463baa126c83109fa184a114cf6304ca099c3d087a71ec60994133857b04e6168c3098c95037613f41b881a30f5506ee386870b0e3230646de41a38b2a3594155849911420e82091c57b04e63cfa090c037006a08a2005c2730016128c149800b18820dd43ab8755034604843d981231c3220d2091c27303fa1cac358872d0dc6168c0f585e708a215f47088ee30ec6385c7198705014a08cc11882db06e6011a090c12102461d543ab827303fa1cac358866f0cd2168c0f5822f0afe3b6c76982250b8a20d424c84a70b2a143c6b284750fe605fc27d82fd0406080454c8dd7049a138431e845508ad068e13981fd0e5230ac39686e3188207ac128825709a606ec30e87b304da386434288350cba15f470884a10346119a30ec1eb04e607f43948c2b04ae137439586b10cde14c42d185e7045e15fc76987810446323424c83730322124c40842a58b320e841d282a51d990dd61398f70852709cc00584a31882207c08c800b0dee09cc0fe872918561cac358872d0dc631042d181eb0bce095c26e81bd03761e1c3c18e19134615f47088ee30ec6385c7198705014a08cc118829305b6011c76283750c391bde62086ef04e607f440f872918563b52377cc4110fd128e2bd8f3e83070474754400b8f0a3d8c133800b104e002c0c1878486f30b5c68341839ec6099c2bd82730b4607ac2f3874f0e9a1bbc2cc8e191062114427e881b1eea1fbc20985150386071c0bf8183010a3274624872d0e561b8c382846906e60a7466e880c80171e143c4873103d6168c139857b1eea3d8c13282670bce1ea43a487470fd2142461b882308a213f40e1817f18921cb439587290dc61c14615846708d20de41bb86f709460a7c0de81bb00151cc62d182730af63dd47b1826504ce14246658f4706ba05c439887a08f131e143c48f6304ce20523c4c5290a123d1c73881c3038e018402d817106ba371c044828d03ae005c11f8c5d09aa063a3c2c785188226ac13985a303d61e24421478598821e144ce8f6d105526762d1850904e607ac2948f47199631240e3817106ba1cac053828d0cde3d3c0eb4789823a31243948c2b1d911e16620899d1882168c3c2887f045e1e223c2c2490f0a3d527bac5010c253dce2bf8ed29ee307f43948c2b0b4607ac08e8ec89edf1ca461582731da93db613985a31ed13dae13981fd0e5a1b8c39585a303d6179c228857d1c223b8c3b18e170e0a0294119823106a60a4c27a4f6983d619f608e867d1d913d9e70b8e33053a0f5c1d04e338afa38ca645c2ed07510db61b68c8a9d93095c26c84df1d913b3606d806689ff15f427f84668e6308fc14646c785fe3b321d5c6c7185e0eaa26bcc8f0e621a043b08373192e135c2074f5986ba3d621e7c37b07d20f3c1e885590b763d9610b83a69ec7168c2bd87709ec3127c12f4cbb8b8a033465d4f5f869a1d8a66fc5090dd5322e2918c968ee307ac1398cdf0be6322c3b84f5d89d213bc2a04dc3814e075a249c5bb0a5a124a646c5bd108632346e14f5b80ba016c1234f598a0e332a7abc13915613d1e01785090a52332c37581c31a0606dc67f4c7586ba151a3c4c27303d614a428481c712ee371c2ab81d70e5606447a34785903e1e243c2817102e6049c08c8a3f148214a473885091dbe33fc69a8c7503ad3d563c48785051a08fc11e8cff1ea714a47384f4f84563d3a4adc22f12b51dc666f877099171c5c26c8c4d19153d4608d8b78895b14942dd84ad0921384e66f877109b2384a79ec0c301d53cd628485409c2717e412744d58a4a3cd2267cf3d099e135470985f09e9f06441114f4d8a5e07627a5c11102e93d2608e840a8ba306d464485d09e8f19bc11148bf85f614d445f83389e8b140c3754f439c0203aa3b6c76d0e193cd62818f349e830bcc1b44f3f8a3622ba3afc75f04ad125e38e87170e0a32e424b467f89be136c33f86f69e7b178438187050e521c746de4f0b84e207ac08f8f0a9e77167466746a38a361a8a79cc45b09822a5279bc0711d193cd625685409b7b36f42f84f338a461812798c509038d3cbe0e38dc703b12f4e1a18bd29e5b02a40474f2b97b22f8c2df8bc09df316e42bb4b8f823e1c942054b758a123be25a0cb8f168205245ba4e139c261c5a794c51110450db61b68d389e4f14a42794edf8a523b7a782c5eb0a5e13ca03cc0791e0914ae29584909e4b144c4f484f28daf1b0c36b47098b720f32229c4530e1119ae335872287cb0b841f24f23823e04644104f218a1a0cba240c5b309210d4628c849f0b3e1202187c351013614e426b830e9e3f02dc0674f1d893e167c2e14f0f88a63c3a78dc05b13f9344e00e801f1a253c661a18eb284a7103c26f82529e2f1474789412b80e204aa78ac4f7094214d2789c3430a693c4677d8ef918f6070a787c5ab0e09271624f89c49e1b12640be4f0b8bce1b243678705191e137412b4f09856e2f1412f402f805e00ac0e04f078232047c40f412d803200740964f059bb204b23c0c5a30f013c0e0f68c34991b210c423849f1079274628e8c8c9393272424e89d09c2b13dc70a4f0180e6) (q (ReplayFast.packedGroup 6 0x136637088de89af0dcc26b81bb04ae1ca426c8c968b57103417f897c851709f414545858b4e325a0c1c183133510662d585848307060c4df8c1d0ce9060e20c89230dca220c132858303d220a408e8ecf0832248c12a84df030517e62fc825483073b2c0c146758cea2572372c8290832248c08e82670bde049c5b0841b186e26dc27e85810be61c5c62682c911a119d617e81830ec210646528922862b09cc72641838832248c0c189bf11e6060c4df831513761c8420c89231a363a9c4db8e191105060e41481830b26220a0c1c6750d02106449186e50306266a372c4191392248a33ac419124607ac46844cf89f217ca18ac7210832248c4cd8315136e314c4df8e19110607a413285830cea1a0420c89230dfe095218ac4cf09d2332c37582f30dca26fc6168c43062a0f0a372c6e51de5133e29487210832248c26789bf105213f42c0899c8dff047441446218372091a2fdcb2f029e2b8a2c2c5210c41106620c89b70b0a314c4df458591a210644db850f0f1e1e342c2826f04ee27046d18f108b0b20a44cd811b11a226444418585137639144e085a90e35161627c86ad0e2e32e408d8c39081910664cd82790dfe2704468825b188a158408b8585137e144c2fd84190ec2274a2c2cc45022e1614776895c8dff161413d825b0ad238c437f89bf1322220c414826912ba26ec20d897b06ce2f4a2c2cc49138223442d488291322220c60e89bf04d213f42c285f30e2e3064799897a989314543c7878d04f6096c2b98ced1e0930e617f897a984f01c40104bf597ea103220cc40d05fa10644ae49d184ea325a4e4c27111a105de01b81768cc7047c3318555081527161b9811f081d268e0bf85ac933b099c2f949618b42309a496c51d125924c624c82af08e924be0b48c68925b128478949279236002c464491f801622c248ac00b0f91242e38c851091ff169c40748f384ce20a22a9c60b0c1213642a948a1822e3c0a44fc51b0c15224624d825e90bf16ac78447718b521dc2428c27d1a211f6628384dc8c2b14bc30a46d189f20d4436885f08f1303cc73346f39d8e1bca3c2c3fd0efb162c2ec47498a4e3a021dac3b512291b6614e83a0876b0ed449886d9125a1674620892f0af6307c3a446e783c606a40d585c28db31b643738c330ef91e0628085510a9635546a143b598b624b436c88f30dce358448f890b076a227a3bec7d908361c423afc5831a9d1d3e1f684208db31f6408d86d90ec21c843a78c1d125d1d3e6d4851110be30dc49346d9881a0bfc47f41db8db2076c38d860b0ec2152c2668c388e9b03845a247499dd21f62373c9150dce1c443ec47318b2a0aac1968e5718b11b9e3738731125e104c21b8127122a1f64479811b0a020bf42068eed16a21d8449387210bee1ab409e885f16060e742cb474785e63a1236ec1270db91d16579814f168d1cc620a87d9122a1c460938f508e170bf446746f78b3a1812373c915024e1f6436ec11b16f5066e1bd83ed07a105de0cd81768d0b03a407285b51c0119f60858c6e8cbb07d412e464d87b215e230ec3731a7116b67778cf70a21158e2948dc3038d14ae05a8a2c89ff12647b943ab84ea0eaa270c4591e7113762f68f26899f17a479242078b1616b20bdc17b040d129e2be8d2e89470174265449381ee28b2248c41d1989120e13e828488eb16dc29544698d921b3c3828c8f09ba09521adc06306b511961ae84578a4e39c2187c0a1061d115613086e687530d04759435b80b60daa164c1eb04e23602149c51d068e14d2136c4a1106d093620e8e2c845313ec4e842238a3a0d1c78a4203852a0ab20ddcc2b04c21d7a0a1c5950591048e1a385388243146c29a400b989207ac2d182731882048c0dd824d0afa11442f3872b04521ac4101870506e2002c28a889104da14a46818515038606240e38087005e16641ad82a507ae170424c8ebf063e0a4a005c1eb0b4609cc620800b024606ec126872b0cde04841d4826d0a12070c0bf85e70afa114438283710452080c39786250e521934615872d0bfe1b8c2cc822309fe050c3f943a98246002c62082731ebe1df47b5424d934619f441a42238b46071c053852903ae0644111822b038631740c48dcf0b3200bc24c824d1d7e158c2b780af092208541728ecc84db26ac33e8842849b071c05381c30b461264126826d08b614b463280730322022411180ad04560a32136c9c9112227120a1c1c7038601f40bf814312c215f423381191a95050e0b48119028610bc12b80cd07ae134c26f8483074d093605385290a86075c0578c5d0112116c03942298afe08bc0dd81230016310413985a303d61cac33786b104463b4c2e2819109320f647b78811106a124c428883c8377048c62082730b4607ac70c81bb040721fc33e87b28377143c0e1817f038e048c0058c410b4607ac11781bb0e5631220ddc57f085219a4358820304021714066826307ae0f64408859506f61c4433486b11976080a091c1eb04e6168c2bd8229099e0dc40dd81231ec6099c00584291882106c1368c37049a0d6e28a82c3005e16642948d030386071c0c48087010a0c9c19083190a8612642e083d7001a0e9c01080db18c60a6a136c26504ce09cc77587a6845315ec13985a31eea08a47b182670af6168c13682730c2613f470c87ea84db048c7b182670af6) (ReplayFast.packedGroup 6 0x126c1d68a3f06aa04ec4f583b1132a277a1aac5bd0955039e5468a730d362704002803308ba11640018307073a0c8c156806300be00dc63280ff1892029c044801506aa009424d804714620eb41d880e714250d56501814b13ed0c8e539869b18ca258c0538e04800729cc546869b18ca01bc5468a730d362704002802b0066000c01b8c6501fe08ac19183550572013c346869b073a28341ab8533140d0d56539869b073a0c9c5068a0b066e029c4fb4323951a29cc34d89c1000a00ac019803718ca03fc012804f09da1a3432b832313ea0c9c02386cd0a8616f41ab8531093e257a191cc65027605ba15dc1311d0d0ae60128027004627944ee4037937e00da001cc6501fe29cc34d84590572117c2a183550d5e33ec1f38a7b0d160c8c00182bb093a1e2c209877a8a870eb463280ff14e61a6c53a80390762286c08389951466126c1ce8a0c893704bc3a8445f94e61a6c632806f8122258c702806f1d1d0ae607f82b90146028452c42b987c21afc34182b914e900ce6348a72805729cc22d821718ca03fc5398a8d0d362a1c01589f31502028c4e08a790072008c314863f000a0e740238a11075a1ba46f981070166039a015ca79007231945398a8d0d362a040518a8701fe27041ce8a11004a00aa002ca73151a1a6c4e08c6508b211744b2845f000a00cc5448a8113e62a1c051839d064e2844156802505c629e401c802b808e18a4374863f00561af451e403394e62a3422f800518ca259434d89c108b211741ce803314ca298c4f38a090856028c1938025055a0b8c5308039008e18a41d8863f142e1af40158a28806729cc546869b073a126c22f80050aca15742ed8c6512ca27040198a8d14e60e7434d8c650a8629f450789ef0146312438a86291cca18fc35e4543951a29cc1ce869b18ca058c2df854308562a2c4f683271892029c5238e6512c61d4605b8a2c8a872a34539839d0d36319438a81830146258c20980a713d9126e2b2855d0bb613ac22c84e508b6009450785bf0a861e42019ca73151a117c00285650aba176c34d84eb08b2139422d80330ea216fc3c987970a7e126a3a8c9ef197627ea38aca8d18ca29cc314804f0c7e1a7475e8a0f13de1af46248a3688bf139422d845f0e2a06b40d08a5b14a11c560cc845b08be299c0cf819714ad001638a8c65013629cc546869b13821d443ca839d000a28423cacc6514e604ec1ce8a108ea32a346328a730ea21e5409d839d14111e565398a8d0d361d4438a8c650136008c2b2855d0bb625944e087951d3a29823a8c71518ca15942ae85db12ca29cc546869b13821d444bd839d141d25ee632809b004629cc22c845d0b7e060c4bd839d0d9a00e450547518e2a319404d80230aca15742ed896514e62a3434d89c102761e544dc85bf0ea2341a4dcca5314ed1e5622c845d05c60ab420989b88e2b31944b28a73151a1a6c4e0845b14fe2a1c52e8a8b0f2a29940d68a5314ee1c541e38df51439294e0d68c650276026c0118039064618a431b863f1ba237ca3cacc6514e62a3434d8a8714ba2a2c53f84290136008c4b289c10856298c2df81ad0f2a29d401c804f0d3a0f8c4fcc3ad08411e566328a7308b61c541e38df514351e463ca849b0f2100c60dc803093cb279463589e68d070b741aa868307c119660b7865903b900de01c803714a5259607f80fd14c9258e05189f88dd32a243748a7892bf116422d896312ca12844af4cc58f7a002c3e84cbb864e029a632cc65149131de0dc8c7698cb32ec6328a9099772a3421b8a90992b11146164c8d815a309a632c56518aa10924d9c9b3030525ee171897a895731942554a958f3a002c3cf452b81de14aa541c2d51d8120e641c84d912cf2a544b38a8298d3116c10b4c6589d6139429f4c638bb213ac22c84e508b615142604c4988b2117403883271b123a3a015c03d018200aa61cc439185b02c4613c11302e92f4e056817494bb29cc1ce8a8c94ab00f402083d2949b0bc420349b388b2116c4d949fd815205d2015c45f08ba00ac613449b893a126c26c49d78a6e1bec26749d5836e070a4e9c7e1023624724e4c9c7112e219413387b4938f271c13482631275271e42582650fc111f623e8a749383270417082df14f927066dc8a888d37116422e869a88fb2a0423e8a54937f116c22f8e6088c72a545398463149926ee3b5841313f926de27281c29353116422d899b9336358a4cec0150ed5266e27584e50a8925f62b2855d0bb125ee20982ac898b116422d805f00ba13124b3c53314b9001e0038df292bb212441b849d107d185e20e86168dcb1b94394493389f2113a495cb91180a10ac600492387da1752479c5010af6127c71c8d6891bf12f425f806691a30bec71246f78a461bda446c269099d19ae1348da90cd60812441c01d058921066e283d08f1f0ec45a34675815216ae7ad828289b326a4620878f13aa16ac49984d90ec21c844208da918da22322d5c4d90ec21c8442082670ce9136626c8883126609ec41485aa91072104363897c8f1f09f426cc88313ae210426c872904c223444ea811b0f1d234644189d709b21ca41308ee91081220e4eb827711bd20a608b8c448f1f103417e8c1d12cd1e3608d82c08e3709f449546758bee19d42fa46ff84e23682372c261058119d62c1888d0b02271c2808c3712cd))) (q (ReplayFast.packedGroup 6 0x2a6e2b48614951707b42b487b704ee31543f04a89940231c2019c11f00652a1e22484471507044405887469503116428784f294ff0dec1f583a694fb02ec68242c581523bdc162402b855a0c1c015445f8296117a2c2ced5185e161253dc12f163521560f481eb10a90f9e16e83e694f32c24581814915f529de53b87d50236244a53bc119023e205253acac316ee04d458b4a73963604bc5c94a67872638a2532c8dd0241298e13c812694c337a46014a5d869a0d043ff4a5b904e1fa41a187fa94b310dc5f0419b8b6a066a52bcb5716e614cc5be4357823a0dcc1ab4a5388120bf4205811b0f99229e45381e710c9282e69984f28ee3160c132877083b709d408f81da8c4732a459b402f82e605c4311802f088a151a311c17302e2282c017857d86c6151a229c57707420a7400143af8b42188c358845308fe0ebc2e04467869a2942109c57d0d261ac423385c302fe08ac1094a51823605a4623840c949f08bc2d185c4948f22bc6964a3f967e0c245514a3d8b02355a51bc68b0d4528ce64583a494630fb41f4818292e702d472e48b9815e01cc74f46d78046027466c424f84ca093a31dc51d068e1b5a305ce89061218ea266c4cd0c12182c3b0897283c706ac0f1471384f207622f8c5b3096a3472266c5f1186613322f8c4cd0e5e227c60b871309b109462aa8250899b1cbc3908a3119621824305854b099a17c445c4a318e5e1b8236bc42d0dae14d2180c301053528a60c28333074128762c583fd143716c42ec417d897205f250bc0af06d5284e175836a861b008c01482fb09f60d0c1864a1184be329c63c4a09856e1c8a46fc24504862824507844c8cd7160c0f4866a805f00bc46f4731805e1cc2152c02f0549283e0178c58941b00bc67f41ef805e07ba505c02f1ca128260178d7a940f00bc6794a03805e33b2500c02f194527ee0178c9c804300bc0104067805e019a4fbc5ed024d27d62f58ef893e715c42b3856d0abe3d0a2c7c58f182927be69e815b02a62ca2187c4fb061d001e01c80068f2b044c3ca44d780722a0a0bbc5a709ad009e0138176925b13dc49646f38b4e1bca2b1c5090ac51c8e1a1872293db04140ba49eb820a39aa446c5831119274629189d090bf148442f46d18af61b424cdc57d1335033e07780ce917f02dc45f46178b72185a4f3c27d1e9927962cc8d7e93bf166466642158b3208521a2c37b0689277601a8b469383179c5af44a78b32129a24bc5e5092d26fe13a8eea8207166408149b98afa38524cdc59d1dc5265627d8f18819f02d4067497b81763382003c0a3000d093e38c8c2b03d23834269824e8593099c1644333805e0aac1bf8c9d194602141994965968a0554578472582922d122a8c11f171e1c946d885508ef70dec1f6877a868b010401e83ed0b6a0f4a046c2fb068a023419d496395e62ab45a3495f98fe1a8a491cc5d0966337a45fc1371cb90f261dd8d9e820f041c07280e9079238023bfcce70e01154613a85510aaa1dfc30448af805e31423cbcd3306de0da42948eb48e8f00bc3a34795996a101a150c29105a20a820c0ce9903020e8a3c9c37b0b6a34323c8c5ed03da39223c5c2b707651aa62d0851d056e127c23f86a906711dee2c583a48ea3147436186ab068622fa391c2fb0a3a0ce238ac5b50b16248a37bc1d903a631ec6444681962204ec55e42138b32084a207c681191e1d84391840f09a217da374c02f007a33d20e4c4e303911afe2808e088d7b383c2a58cce8d5f0d34600469b8202011a346cccf0d1731fc70746878a3609dc4574553989a306413a85528cc7166465545378a3614da295c0350a55195e2d985438966175227fc5811ad1080611781e7040113b637b8c7f1b3912ae38b8c191e75126e2288cfc88fb329426f866288bf055459343958aea0e9a1c3c11f06af0e5420542e395362c140988afc85bf15ec720420385c6080a0f1c53305be078a1aac387073215da191c915108d0aee15d835506461f842c587dd0b3a182413b87b686ab1ca438c8595064f14443eb432386461f6c2cc879f0b2a162c2c887d70fba1f7c288871d0d623b6c3db43238a4e1edc2cc879f0b2a162c2c887d70fba1f7c288871d0a121ac427f8540857716443ef42b98f9e113c3e940e79ee61eda06ac01101b901be089844102e9013e7318002806f042c0ba40338b5207ac26b400394e6000c1c78a8c8057026c35e8c830575001e1698cd8800b035431f8e7c800729cc00182ef151a1a6c22c845b133629cc546869b000615942ae8c628007001400189bf149d000e5398a8d073a000c5078c651cb60014019803714e62a3434d8a7d0146270424d8a37000e31244f74007800631945398a8d0d36270472d8a0f14fa028c0028033006e0094314863f1bea37cc50e80b30edd000e5398a8d0d3631940378c65000610ac0028a73151a1a6c4e08033006e03fc22c845d00560094314804f0c6a18fc343869d000e0ab402f854309360f8c73285bd01ce37244f640e794ea04ec6f98df501aa002450d81f9057a37e423e400794e62a3434d8c6508560c1c19389ed0276001c040402b98ca000c5398a8d0d360e745454003800a29cc546869b138200cc01b802b18ca03fc115845908ba000c18382ad073a0c8c07382b9008e0eb41aa8e3b14010d5601b80ff04560ae4366804700c6) (q (ReplayFast.packedGroup 6 0x103420584df0aaa17e2197c515037e0cba651c5690bb11d462d9852d0dd713ec3a8417783d205da234c5e708d1106620c825f032212640ea86ea88a715942294c3f8a523a025c2c57b0d163cea0efc57b03be321a382c5af03d61c125b5cb11170604bc5b241dd83520772539ca7316f52d8666b8bde966b0e4c5ef4b0796c22eb257fcb35187e2e12567c1e304762c1a2b9c0251af222fa176c19f03522e72049c2ed01262b62105cdeb04160702229c55d0ae615c4229436f80c6016c1b7412d93ca04b457f4a8196d62b940ab8ace87972a041e5466183521982530ca61172531a66518b9296d705645724b35987e33e2572cae516d6055459a4c3f98d230fc590451789f2145a2e4c5cf0b9215da67fcb5115b205645c34c69829a052459a42838bda09e46a382830382297452d8a8102f519660d48658894f1cac358872d0dc6128425385751ecd22162c1868690bb31a44428c6904ce09a442e44798a1e11e267ecd891b9133ee2118c0a99f32d3c0ab8b2699eb162c68e8cf38ace0e82676c27704ea1eda673c063048d2e465c8813f158d335e5c8813d16313316662880e999b333466b489784c62412432c9c710ca099c44b4cdd90c21ebc42182650fb5128e02f84a299af36ec0c94ccd84ee064a65dc2790821324e2c685691875248613a82771149247e47c891f12d524563ef8915108d170e2bd892089df167464985c289d313a427785448dc31b8426c4079991e0cd403c46e18fb61b843e24cb196f62b2409a8b1a8537021414d4cab80161efa256c1af095a317248ac9151095329e3e0800b0fa91e5e0558796924f26bc49389b0860b16742bf8ce3045e369217cc2f9060a17d261ecc19187932966528b9294f729ec68a4ca5963604ec5644ca3829a2fb2303c4f90c0d327e64f8ca302ae05645684ca395aa056c5914c9f95ce2cdc0aa8b6c991f139c278832e982b201440087cf00161eea53dca7b16f5303e14882d105790a8e1518b0c97df030468248a797d62d140ad8af0806709cc019485590aa229a5cfc4f905252e560778dfe95f303bc57c4aa582162f4a0f1c0f71549029605281e291e714644794b6196c22f9a5becb4517d6055c5bc4b4d813e2e7a59ccc03181e2eea271c5951c0d075627181d48473009411c4b1d993e14e2565c0170e0d2a7e6a08b92953709041464925816e2c8a23cc18508f122164928263110900ae0158d6a947f11ac2604681813a027c5da465f8d022e0a2fdca3f1671123e27c84fb0fe5123609f813d153d117e21f8366865b2de458c8135158d053e22f814f153504262fd8b82805700ac0938421087609ec01581091dae0cb44f74391965605445d6432d99d235f402e852f09190bb604a809b152d0a8e09d8ab480570e44210843b087210cc0158397065a371c72f8b5e8057108421d802b1b8e367c5af402b8722108421c843308760cb42c382ed0a620ff415182ab0cbe3ae454e848f15962e5458e802b16f92d26097813d16c92aee55d8a57169a04bc60a4b3f826a04dc55e453396922cac2998b3e96c314cc5f7439196c210cc1c88c2108352d865b0843b191d32763f983431005323e13e828892cb25945bc4c8b97222f7c0998b789653322c5a88b2902ae2e1a645cc8b16da05445914c8b829a33e258acb0d163a14cc58a4c6582962b9a630cdc716bd2d865b0879518c930366008bb90a6630325afcb5f18c2053a632cd9f0e49053e56a814f164531860a5814915a11c963928b90982b2c342998b1c870f0dcc1c34bdd982a2d5a392c72516f12d861fe8420958b2b145bf4a9d953a2e425a6ca57157604bc58a44b7896e019a562cb0d025e2d5a55dcc6116fd0c0e562813917b901ee181807a955f2abc5a68abb02622d825a6c13316992bf6632808e8cbf161c155865e8537280457e829a970315ec2a44aff83de085254ecd2715fe04c454e4233846634525a6c13f154d2abe5c08aaf02722d32634c7a9105609943ea4355838237ac1aa446d802e063a1aac10f017e11b41aa4a5d89d2071a52dc4e3038d123e298848e905f14c452d8a5d068e1f8a247c82f091d0b9e17382ca98cb005c24641bf837e13ca14dc02113f60a6a631ce910b2a063a62cc583099d314617a8cd6989304540da8246988f0b9c6a6445d858e11746894c3f829205445b5465981421962617cadf16ae05545954c1796fe2b7c0a78b2a982b2dfc0a48b2a93df27bc5738b87029e2cda592c0a316492e7e32086391d252e3e0c4823d042108de10e823696bf2d4456c815516512c9604a8aec800b03dc00249c18b5e2702582c2f5080d275e27c857b13ad12be1778295040612bc1634ad796e62e340a48b3e847703dc56b407780ee075a0eec23b03b90c7e18f8e7284d709241354af9816a038a56bc0fb01de2c92552c0f101fe2be233dc3c701d513d62878589187d00a601484f48c170b64148860a8417166410585768cf32e7c0ce8ba68b8b377c150432386461f7a11ac67904690b8e1ec8d8e84670b8c09f867a844b08cc11280f50b890b8e55282e288bf2a6c22f8149159d2a6e5a7845f15ad0cde56f833717651b86005884483db07b437085930fbd1b860f68a8b0f6e2a6c3f086e10e521c6470c832695fb0a8c0104afb8b02184a54dc27d15352a8e38e8e0e95172a2c5518275155b09c43e54aa384de) (ReplayFast.packedGroup 6 0x343c2da8d2d021a27dc5258a4102923714510450b868628d2086c003021a142c2e442b5800617b44ef82b48b5b248408d85ad05fa1bcc20688c30a3e24422d6c94f116209dc3794133824e1c1c2d681328adb03842fd44eb903e0f9e3f9870b1021078e001858b09d6112c2ef85670ada1e14083837f0b7a10a40f1812719c209e44f741e383c62b5c5a083e70d7618fc53c80d11bae2492275c44b0bbe159c2b6858b0f0a1754275837f0cb319646828ab08e0f386c38b8c19199e1a8c2d488a908c622ea32cc2330b5b029c5af45ab932233b2141c279132216ac14144a1894216b22e7c53f14f517065908aa102622c9a2c2c59d11fd04be119812f014e05322b8c2330a83029c2a0456b955a1f822b2c51b0a461ffa2aec561194514fe053853f029d15065af853f81d23c6c07544eb8006173c08344e58f2634b20a6c26f0299138628a85c0898b045c540445b8826116a081cf3d02050bc61788a7e812701f4049423781e608da231cc9b0f02333a112c5a30449116e286873088b3075477d445384e22702222c0fd0cb108de0cf8236815f09d42c2404f994e060a001ca8d1522000c027810b015d013e00184e51b820a32001c04f0006044c057cdeb015a39aa001c453015e000c27584e50a8213842224453809e000c22c845b05ea39d41464445800613ac272854114d102be0578435152102be229804f09ca370400184eb08b2139422d8545098220e2001c7070ae2000c22280af00a601440ba40af800615c438381130ad602c4178806709ca15942ae89d50bad000e54687070ae2110400181130aca13ac272855d0bae151426281748007174c27584e50a7e02bc001829d08b2259c418824113fe118a383c55d0aca278a06ac05301a915c6146856b848227fc4db445388662a4211dc6290c620a82057ca91015e288c3a740af8aca15742ec89a90aca15742ec804f015e090401640af92fa27842b58453009e04342b2855d0baa02bc6358003053a13ac2b884e5048208ec38340af864202bc6e787469353291402f80b1135234da522ca230aca15747a585d894472a442b2855d151a10cc4f1c5d9009e31ac4db470789d613942a284c50e0d27864f08a4513c604e451149b398da049a270ca4909c205a44d9438d8a4e0e3256aceb71bbe37b2567c5010b8519e617e8bf488ab15ec22a421b84362d12281c5030a0e376c3178546837f06fc5678db5050f2b3c1438679154a08246304679959e06fc1438b09090602b46138c350ac215d472342ed85da19e20a6ccff02a6053456a4b0988362b3c1438405154a322a567c287037e109413d825b018e341248fca7d16c10a1e14381bf123e36546fe8acb94b6070452e8c91031d2aee13d8e42923f0d44143c2871b1a247c1424287961e0a1c48fc1bf0c2309ec21244cb8162319a241cb6b159e2b2c584412f970e2c4c0978b6c87870c841e1438d8a8e37c42a2420f923e25ba0dfc38d041e06fc0938d8d04650e36107810d1b1606fc093835182660d42107c1bf024e310c1c6841b065a120c02d805d037e109406e85eb050a183c1074483837e310c1c6841b024e0cb40df8c43071a106c0938037155d0e3676c81bf9882120c0df8329815a3d2a0dfc483071a109409382891916184420d8f5b010a06fc4ff8706837f322c19483210a8a0c642f581bf184a132c55d4483890610921c6caa5084a17ac093828d05121dac307801506fe3d6c044851519160e4c08683f516b9083e05e801b1bd607041c6820f18c516fe2df84d8847700543b5823a96bb1dac00d83bd03851e4e0cd87150f260ba437449e99d5e091a039c9e90a2632240394abb957621845b54b518d3212bc3c94b49805a3292587c02d1561132e0dc8ce709952c0e723841a95732ae45ae8135161d04ce0998f5716a104ce099813f15550e7e1cf854695ef3aec5584acf969204dc5a84ab18cbe12362468ab102822c2253fc37b05ca0bac1e6855914fd2b2e0998b02956f0aac2ca83a688bb0dbc06e440596322de409b8bde878b2ce420243c1878a0f0422e496186f6258244bc58b1c8d21d614882d11cda0af22adcbbf16b604e455b423b809e0e9c2ad807283c7078c11d425384a6225c43a423b84762b3c07a8af6949f31ec0ec43e583560f921fbc3f907ee019a25bc4b5096d16ae2d58dc8948b27845224a2982f22b2a4ebc37b1eca1c224b0c20907260f42460c2dd008d1176174845c90eb094c43a485982160ad2386c52916e91b561a384310daa1b4c1308c3c8df71874476469b87b2293a22ac49f1c1e1bec5cf42df92c20b7c38684d108a91a3624c82af08ea0ed2326c57b0c9917e620d86ae85cf0a246228f371e610b3617382cc892f0dcc24b45898b3a15fc346447f88fe245a25dcee5031d0a9e2c484bb054d101620284d8875f169c1d745f38af6160c43c42cd99de0b32198c35d0a0e0cc22e0c58b07fa104c61282ab1451120629684808b3f14b40ec44cf8af622542c189da88ff002c46343af8b3a16a4460435197062af40988b6486972b1c5ef81411631068e61281a3030a0cca159c4f90af6127c2cf84cf13ae1c7c38e86ed0d861ac41a8847f0a6a3c742e0819d05660d2c34d41438932050a199c5150665094e134826710b10946133885a823b0474128825284333c7410c83ae89bf17cc38b8cb9023a))))) (q (q (q (ReplayFast.packedGroup 6 0x200c24a884285070d8414187e710361fe424ac34315090a0e14187ef091e177a204c1270fea1f844028f230a162112141c463044d04a600680a7092a04a2025c463009504a62b68129053a200c3f987c90aae1cb42ff8995081104a62b68129050515b641081290acb212c10c8844881304a442143898b0a10241c48729199d0a0e141822689a3159424d84d109f2233c406449b889e177c3ff4495889600342f68132891b3484409884b0fea20843e587b50b5e0dcc6a2858303ce1b2478786b5093620fc24a88368813206c26c8843196e20321cfc59d0b521f1a1c4c71904c210246ce81e286af04bc1ab881b00961fba1abc607095104be421881f025e211a188c4a910350a0e10c84a8815f204c42587f51042356442440a7815e029c107c41d0895029e006820f05060034057839d04f615b40538c448507000c00680af0b6217ac69181f5143a38ec1ce865884b70a0c660413387120e6c09940af9ea602ba107c127073a15c2099c555084d04a67388ee70a4a0e7a057c00d0622112c6d7851f07360e241ce829d015e083c0948921124e096c246412993b226c44c28133190a2652057c51f024e324c0578555144a281409e8a2e815f0d5c49080af0a3626ac49a899310c204a2057c5ad1312246c057887e86af239c49d8855136221944cb827106ad155600185b51a5a1c5408384af07a50c46188800c8a8332e439a4311873a089c27c83110a8215544ac89550a3615b4344826910d1155614e822709f2155438f85ff132a1c5c60c89791e7625d22b6cab10906306c70c8cfc8aab1ab42888d690af6268470c887c8a830e742a089591156324c343858310d115061ce829d1926150438f85ff132a21bc4bc88851165150627c829d0d5a2204426851b189e1cb42ff899510dd0c4611384f9073a046c30381330d961d842ff87210d5a15041888d5d12d90c4627c829d05fa0c422a0c607073a1504649886c8a8313e41ce829d05fa103436585ff06230c4403e8ab08a3f046c783891a8a333c1c37289d083c7078c3f3447f8ff21fdc6ac87e288131fc440e8d45101d0f96280837984ee170a1bbc59d0af6307c774400d9ea60032112c47f1359078e3fa8cb70fc9023620e8d591019012e42286010ffd003611381e3001a0f9440f884700961fcc17e844b083a200c64e88110d5232b441e404b903e211c4258f3b0e5a146c3f982fd0e52098420483770aaa153439586b10cde1b0c35585ff119e1f2413b82250eaa1d5c3f9848f0852200c64e892d132a1c8c0468f17171a2ff402583788453107411443e5891e0f9440e87e70af6383c38f86ab0dda1b0c2548821089610743fc88071ec21c8c78b8931103112a640e857b0d0e1efa1f2c219089610741f2857b1c1e1c5c65c82290fc618743f242298af6383c38b8cb90e3e1aac17e8d59081a08a43fb43e58fe220044078d450d961aac39182b7195a20ea1d7c2fd0af6360c7074219843215ec707871f0e2e1aac65c8c191e761fd417e840d100a08a628e8343171a052c19d42198fe2118c42441fd81c232a459341678af6383c38e86b10bc2146424f82190da1059608d87350582103417e893c8267046c160840d05fa250a097cf3b0e520984160840d05fa2502006c1e30852112c00681330f06255c4d7878709f604bc1d6841d136225dc79d83430e5a2e345fe8bf10d8605940b382db008e12a478b412f826626bc4ab898903fa249c13c812e83fb25dc1a182fb0d5232b44d34133889610a4099841d075a046c11483af024e2dcc2b683e505820d0c3b0896f0e5e07f21f2c9851282096e2ce86788453046c4ed896b0f361e644c182c109f60d0c3658b8d17fa1b0c0b2816704520f940904133889604cc213412f8b2e04bc654812f0cb2031e063825a899f397c2b8448d9272276c4c186c70a3e2392006c44b03c613e4267800d083a0ebc093848d0a8215b61378b291b8a04ba2a0c5c30dfa2462246c127091a24747918b72875f09e41d78ed11a5112364ac834312f10ebe6e286f2801b0034099c133024e09f42cb812e826709ec636827b0b2e04bc053cca913de19d46be400d801a029c09385711cbe04ca053c12712b224747918b7316de0c242a08aaa801b00341d7856d0b2e04bc654870713de029c24645979cbe1bca2b6c4f904de170c383826910f90ebe27c8c6d075e09bc2e186130b02165c4d0400d801a220413485c90ae2262c654856c8b93262c72f856d91960384597400d92b2262c00681031e06232c53e856c899f133c26fc11b0c0d133e22581e30be6107426f873105fa17242678e0f0e2e32e42fd473192da250c2bd811b1c7a0b022e4c8a10b9117ce0f187310e8e17cc09384828e9f3d2452945f384f631b42f9811b0e9e1c5c65c8735058224f23a7ce0f111a15ec4354747823600342678e0f0e2e32e439a8ceb12a1003600681030cb11cc62258e5f084e1cc40938b5f014e0d42398ce5f04f61bce4f7897b165117ce13d8ce905fa17cc414840c8be71b2c3b086ab0e42383c446857b0be621cc504888a89bf046c26f886504ce172447d45fb823610322e4c2fd081a3bb43b087211c1e15ec2cb89cc83c7078c1c585d50b91177e22784630fc5137e27c8e1b0e2e32e4206840b05fa153426f88fa8bab162c2f585b1040e043450e45c983c60e2c2c5844b084e) (q (ReplayFast.packedGroup 6 0x5cc0b88066838b0fcc2da81c51a1e157c52a85dd0a8e0d8c1b288ae838b30cc1f9834506620d84017800d06ca14f429d86850cb2075c49181c4866331d423283310b6a171c1ae842718bd0cc61f283fd06f60cc21f2c41306ba0ff42238465084d0cc61988c7506c2162c3c2810d1c8d0f3e01e8b5e86630d7420984e906610036006844c875f14b410b43ab95ba0874568439f883630021c4c3f3083a11220ddc1bb0d650df60df8b7a86b715c4680433d87e600aa18ec0af08910c4605f8a6685cf349433c4005886e10cc00242b38ae203aa143c287056635244a742b385ce23ac15982670fc90ace17388eb115207ac138833d129a15ec15987e506fa046c4a242b3856613f470c894685670c444a882b318b62532159c31d129624f428e82e711d6219c132831112a20a1c21487790eee0acc6568948863b0c444a881538bd609f40a942e78622254418e894b04f60b9a18ec31d0622254413d8ce912920cf44a688a906b608bc636886686b7263c6b6433d8622316c4a8431d862225442c18d7510cd0c463f2831111d6099c1d58944862732ec6658d3309b90c46188894b04f20b9a188c8a90fca328439482611dd22512143c7e51882251420d811b050e049c2108b76850f310420d8c0b0fca3104188831313220a1a189c42106790c46620841b19f50c3e13a82650aa6093c38b872918610bc6005879c857b1d8431286b70e6a10bc0a48cd48523161440985a110910a0e18e831309e508ce2bd8e3e8453049c5bd82199e46274a0fec433015d078e0d88efc834f069c5cc41b987fa02ba0a9cf530b9234cc20841318b46256a08bc3110f9902be20a800481032bdc241404b86f61c22002c00d086a35ac0258005103e0034040843506be0c845c98ac90262123a040c08102a6045c0258005001a10d419f895712ee0bec0dc89af0b3a249c05788c882a70034040843508260a42040c00d000a012c4c48435119203840a984130101054e0708ebb195207f4550813f1659045e02580051361012e0a9800d022e0d741b2800503c610d4025821883c7054c0068117086a078c53982259b8a2a7a0f1c28d04522fec01683ce82a7054c0068117000a0d740f182198fce208440e83e50f7d078e1468e3b06ba0d9421a822503c614fc0a78233133a023a0f1cebb1691054e0068153022d04ce4688818822f104c0f18117000a003421a82910265083e17d85ff1c45078e0068435022e06e61ad81b9153e37141788a17046506e67618d2b12c5045e20981b9022e00141c488071036257c40d8e0b15361e9a0dcc117000a2082099c81b09522082097cc1919421a8c3de4117801a10d408b8ebb1952258c03a81250176329208bc4cf153d020629f85cf1cbe1702025c7151a5a06e42724005857a012c425800d067e104c3f982fd000a0d941b188030102291c423859d0a321f7c3e480af84ee18340458cba8103200c29184ea800b104c15e804b1096003421a842901020a44423859d10861fcc097811718d22e4c79d8a9f04de0524396872b1b8a1f242ff86c30cde2c6c187895b00090206421851b07cd012e15e800d086a10a4025830706be0c845c98c07159203fc04d816f0caa18d40408ea100d2023c579404b815e0af4006843503c604cc025836506c6291c60a839f19da0bfc2918c970e520984206811f092a1f72025c2910095078e09984d103c6054c2c282828267049c3f0811f16f502be15e800d086a02bc1b28363026608a47738f31051a26ec0da844a82670cfc09981530b0a078c400880f06e608620f1c1e30c0211fa099c7f5102614041b9820f0e1d02be09980af00b2126c3fa884510920ebc13c8c68815f04cc24d80af15361232001c00311711a260018858865f000c1974079800601e2342c0031e0119e60018e028ceb000c5444077800601da32cc0031415041e00181068bf7000c3ec45f380061e5a2f0c00313e9177e001868489bb000c26e45cd80063c122e4c0031dbd073e00181ce8b87000c4ef45ad800639da2cbc0031bb115de00188e08ae3000c700456d80063782062c0030189159600185cc862f000c18b40bf800602fa2a0c00318e113ce00184f28a17000c2bb448f96f62e4c6528d7d1b8a1d1222bc5691a8d048627c812088971ba41e742bd9b5e003421a86dc8523066c38a8dc516a108a61468225847a08fc506421986da09bc173420f80fa3cc20a9c36506c622bc146400d88260032094c22509b1029e14882bc811b1c5c08d8540801b04a4107800d0252029c0a9848f053a112c04687f3103e20443ef8f0710061cd436585ff132a115c421408d824e0a7422b8133043213643f7808d103508662b282290a3a15c41a18219171a052c5b9448f98b604a20a9c50b001a04a4053829d0b0e054c22b822682a7054c3f9881f1022200c4ca8c850c39054e247844b0aca08a42b681530ae31f9c5c087f082a714741a1821902a62e32114c8070fca08a4407456d84f633a45f28be7056e0d0c3f645658ff2200411487e28a173464094421985f626541a1869f0d4a0cea099c4f90a021fba094c0a7025204cc10c4495959e1f321abccab10390c463dc800b0fe1012e1ab83110096102608f87cc843310247a983230622012c10c87ee881320847a98564850726fc3ee413382520034053844b02660d8420482830fe6) (ReplayFast.packedGroup 6 0x21040bc43cb84ea227a1dfc0e116790eae15d8c210fbd0e5e22081b887231bdc6e3808286b70ff42d985f105461e121a2c5b5068a1c521a8c599094d0d26028856c86170c1c1a6830b08361b6216fc57b05bd0d161bd858b1a5a04343bd4337886e06e207cc0ff139d000600080f880630004018431d80020c720d1c00103450cce0008344800b000400240af800202ba0dcc00103710c860008a828627000425b42ed80020fda168c00109c10a6e000829a857f000433a42a580022a1a017c001005d0a8e00088de853f0004199426b80021a3a125c00118ed08de000845a83df000415241a18002283a0cfc0011419049600081ee8103000473740678002281a029c001140501460008a00807b00044fd40218002008201dc00100cd004600088ae801f02045b040019a3e014c028800102ea067a000c1a1000210dc008800f007600f409289648003003c0088125000108d60ad8b20844310ec2208c0a843f146c58e41fd980e1e3c5fc41ed989618120d6c59d1c25069627e8d72800300ec01e8001168e05545bd41a19a3e067e01d83ce832b2e7c3bf87228247147409141799bca36141d183cd0b2a080a09fc5a303bd04f60f685768277143477a412d8256224c0ca812d110e060a096c12d024e218c3d8811908520df2095c87d0256225409688631ac209f44298879023e09c4070862316d904ae3d8812d10c6099c095412d9882224c3d8812d037e334c44a8ce50e520984774887c825b31040ca8765025a09ec30b8ce910e621e444582b71ad632cc2e680051822214c65480e1167504b662088930f62065444a887d0236181c18984d88257189c67240f9886e07f207bc52f01e709f479740d5970e31945b640cf815200da049cb4f16c604f409f8b01155237146e3814e80af357c6d685b90ae101561ad83bf1b3d01061f6802a807f136c72940318b160ffc51983a31d4a00c47584027820a004e6e280e503e20852004c55919e5001e2e280d080030004570803d15a20144008800f001202240098ae3000e2b64078813d159a2bc43b58057004d004e571805300aa0144004800f0112145401f8add007a2b4400880130082037439b8acd03fe2b6c2c7875904ca1cec39c821f04f22b9a020c00900022b8401f8add007a2b4400881f90e72087c5738281009a2b6405080f1004e2b34067864316be199c135812a804f07e40008ae100822bac01f8add041a03540138ada80af0c845924009800e2b6454b80530022002406e8acd02761cdc57181ff15b638d4316400980022b8412081f9007a2b440038ad901e22a5c049803f15ba2b8c09f87390ea60884026819d038205fc0c6820d0e962b344dc8dd31a15001e0008ae1007e0a040e9400180ae0004566803d15a2001c01f83ab15f203cc56e819f0469000607c8007007e00f41d58add033e2b44079804115d60144007804301120354183812d0c961a440718001001218ac14f80f715d22b6474c8b24825b015c01f803d07562b740cf8ad101e62bd207cc057007e00f41d58add033e2b440208aeb00862a5c01180d50f12027402640d585a20b54574839715dd015e02b80f8800f001c06a80f9959a07ec57140d5800e015e0fc80d4800f00f4568804115d62bcc1d88aef075a00fc56e805300ae03e40038677046e16f4203843315e1001e0208aeb15da0b4c01f803d07561ccc5688af307622bbc56e819f01e6010c0038cd915b210ec3b483490ecd03e601f803d15a201045758af307622bbc1d68add00a610e452685bd046e19cc31f8b95159a0e4c57840f7821602b40ba841315e101d620487e680b7371c1a8404d80b62dfc0268b2b00ea03dc6178b5702ae2eb41408ba701e602a401a8a5f196a00dc6138dc70be62eac5868bb7156a2ed434082dd089615ca07bc05b16fe01345958eab15be056c5318bac817302e43b7404d80ea01345da80b113d901367568b571b8a2c34082816300ea2eac09686df174e03e445f863d0d2a03946d6801b075a2eec1e383bb17662edc01c82d51b2a05d465a8091015203dc2b982bf009a0bb2096c28517563ab45ab810514be0394061825d025a041c5dd412d975a092c6e28b0d026e0aea07bc33717763a8c1e388828107070452d8a5d079501d603a805b16fd01d65dd84371771016e0b1805b17ba305c03a8dc712f60a8a03acbb902c6016c60b848d00b62cac0b18bdd182e2eec4bd8b0d016a0e447618bb5082a01d41f3803501062ef409684928107016c0b18bdd182e25ec586808302c6016c60b8bdd16562eec7618bb500ea0f9c07b80b51bae18fc32a816f085210ac5db81150ba6311c1c78bb31d062eba096c1a1039a2e72041c05b02c6305c247847f174e058c02d8bdd182e123c5958bbb1d862ed420a807507ce00ec01a80f70856371c5db8ab517720e4c586812d175625cc3208639034a33645cb82ed035a05e45de846f01062eba247c023091b371c55a447f80b62cac5dd8163182e2f7403a83e701ee3b0c5da8415006a0e44683844b839a0bb220ac2dd05a60b645db8bb3175e0ee61dc858680b7016c0b1808f8ede0a3202dc0c116ae052c56f816301722b1458680b3002a10545db808f00b602ac5da842b05ba03a41d68a98882b0f245dd43e78122023a07bc0f101ee2cac6e28b0c818f0494063812687cb09cc2d48f68868b))) (q (ReplayFast.packedGroup 6 0x4ba099c7a9076e013c41381211882217462c8717189a1f543e08d9b024229da097ce191e5104864c885ed04f20e42027c04f02a620b2027c04f01e61f52027c249009e16f413a83b7024220242d386090e5a1ca4371824f0f5205f477988228243060c2da83610b160dec5188d2d0e2a195c1228499104a177c2f140f38a520a6205cc6b10d2616647b38575042501161a1833d1882029c05c8045060e03cc300881d0f7e002c3e985ed132209e412d8cc11e6e020a079c343067a310405380b9008a03cc4244045909613ec42382fb06461f242ce851d1e6609dc39687630c1a09e43618835011614d42ca81d3008a293c6c940f38af6147427d8e0f0e3e17fc3618eb3125a14d414e8143106d02e61a183070a6203cc1df80f3060e14c405c83fd0892111c0b983cc8173029c05c80f307fa162c183842706f6354c2aa85ed13ee086451c40b981e60ff42c58343060e14c409083bf0ef6354c2da83fd0b16343c69684af01721bc2090c0f307fa162c620833d068613ec090881118f22344396883d0d8616cc5324121867a18040798343024216cc09988068243180440383fd0b1631e439686c311ba0482079c0a7067a14741a1816b01e60f5c1f6812f02ca202463c88d10e5a1d44412416583da152c2bc412f89f620b44098165032a18ec41f82af09321202079c16b014e310419e8343025e20b40ca82af043e204c2da86f116e213ec18387b50412382c079820f0e3d065617d851d0672065435384990d421c644ca84ff053a13d441b421f855e0adc41f821f0e3e13fc3938836843f16cc2c5851d09f61b0c46e8534825f05ac19e82fb0a3a0d0c0978c7911a21cb435586c3067204841578499043e1204412421f89f6169c10f8c790e5a1b0c09081ab05f61474355833b012e0ce415880390bfe0c34394871903da13fc4ca83db047504be0b5830b0e7e1cf40978808861705ac2c5837b067a310430082fb09f61d0c3a0881506160d342ff8c190e3e1af20b5cc41014e0cf41a1884b076e1d543ab85bd05f6147427d83411c4214e424c81ab0f9216a4650827703da1cb44e182e10d5605b40b58339139e0abc4688481107903ce20d83a2814f316c0538c411ad60cf41a1853106ce203c1cf86a704c203ca1cfc52f05f6147419c82b7107616dc1cf4367860e10741b38183083634fa1cfc6eb0d9603ce6a2881c814f35ac19e8343060e14c4053836707be35ac1838531014e0d9c20e843518820cf417d834310220f3c2db8c230f9203ac079812701c23c1c59140a79ad6310419e8343014e0bec1838cad107a1aa4408841d076e10a41cf40a7867a0bec28e834309f615ec1f3864d1b3a15e422a871f07ba17fc35586c31d660ce411180a70d2e0a821f3c343067a0f7c297857b067a0d0c21088f31c1e16e441286eb0e3d0f7e17d851d09f610746ce871f0e2e1aac3618cb9067214d41578499093e11d44058d4510310f3e41e86a910210efe1df800118050f361b58a1305e633d21dfc36708be0bf219ec3cf067a20042f78343060e14c41df83670ff636743908625086210b40b183d7083624aa1dfc3cd067a20042bd83bf083a1fdc6ab87f8879b35ac1dfc80508c61fe219ec33d100a0f7c1df83d50f46160c34387ba877f0cf4402851b077e1fda19ec3070a620cf41b387fb0d5e17bc20d433d87ce0f3419e8d5b0b160dec2ea89d687cf0f341a183070a6200ac1ef83e7088e1124058836b05e6081a1f3c1b90886300a1efc3cd06860c1c2988e36879b17bc18385310ff2118c4028041079a1fdc20e83670bf21fea1e6cd570b0619c43d14343860e0cfc417834307be17bc1e6880507ce1074015800d086e0cfc417802b001a1fdc3dd8dad0e990f9e1a183cd1ad620121e6c3df06860f34400857b1ad20d0c1e684ab10010f361a183df079a0f9c38b8c1919421eea1f3c6bf0f450f361a183cd0fee0c1c1ea882e87bf0d0c1e7cc4110050f361a1851b077f1c2c3fc43b7988220aa0efc34f076e16842bd81df0f8207ac40a8a7706e6114c234803e83bf16842938f3509320f640ef43b7869e0edc2c18581025a386441943b78bea1f1c0f585af092e20721a7c34f10261f4413e87bd100e049c6cb434f869e203466285090a52332c1b08003038d0d3e620881109f21fdc2278806825f04bc1a6cb85069a13ec28d86d30df210b421885390a6a0b8407f80a10356273a1a0c6f90e02306435286251a610bf622180ae859b30cc09642b38566367c6e28de482f30dfc0fa850a827b1e7c09e87d08257316c09541658682130c657842c82573104079c0f302ca04ac48d88fd0c9a244c2bd827d1ad633a4002817882cb03cc1b9812b0b420c1c0b288a5120a03843ef874f0d921ad41db82b7195a0ed20b2c0f31ab204ae07988a301c2246449c89030c3a1d8439083ad024e1f7408d8d691646160c081812a81e735843e881651222164448385fd05fa03cc4848467121903ce0b28d6f122214bc28980f282cb0b346b7890f0af60c1c6b487171972241c0b287d0859b0b346b0890e859b15ec6b08c551212166c6ce871d0e421ac431282cd02d21f42166c7750ee610bc21883df07ba0d341a786e7009905e61da830702f203ac62a85591aae0b3444d83bf11f903ae72f8d9f01d603a44f983a5074600740318d8682f30dec1f485b9083a) (q (ReplayFast.packedGroup 6 0x11c5e882e514de02c426583690a0e01241d684c718e614942794049808e2f441728029085202c41b48307001e2b8c01c8b2f020e2c4405a80ef009203440aa864116ca18e47508294809300a421480b100d62f6401c8b2f020e2c4405a80ef006a028c0128f4b041d011e0078029085201ac5ec8039165e041c58880b501de00d416a83b117c200940f680b1008e2f3c0248069060e37b456a863103f21aec0df85bd07c501a60588cb506d101260358bd900722cbc1d882d5020e2c4405a80ef1d3637ec0038307094a3d045f14025804a273c2de8298801f003c5f0404785d60292007c029085201ac5ec8a6f001e0b3c16e85f317a9003e014806b001e2f440238bd518263aac5b280a900722cbc0838b111e5a371c0348abd167e0124050852b014b066410781110075028601c8b2f020e2c440778025006a0bbc5f180a51755011e0358bd900722cbc2148a6f1b8e17cc55e82eb05e6087a007c02900d600e4597800f1706304c7618132801f00a4007842914de02a46e38eab1a6a2af45b2804705ca17ca023c039165e041c58880b501de00d45378bd517be011c1d784f3064a080c2358471029628b2023c039165e041c58880ef179e0c2407e400f80d6003c05b8c128053041c050804701b200a415080b7820e2c446e38eab0181003e083800f1d8610f417280b681b301ac5ec8039165e0ec45e883ad05b60402014c0a1008e0eb4035803917c207b45718bd9165e0ec45e88107162203bc012803501b22f040aa815b16ca2f3474b834b1e6e0c1c02681a90b0e1b345e78f2b00520a3c76e40d9807203645974047814200e4597804701c62b8c08480d982b60362071c107055e371c5f080a9069610dc7a540478142028c0358bd900722cbc0838b1101de009401a8047178201ac5ec8039165e041c58880ef07c21ae435d86470c7e2be41168eb6814701ac5ec8039165e041c58880b501de0b7416d82e105aa060c5ea8bcf17c62f4400783211782028c07186490c7e054468b8b9482a339cc18f831b0695028e01c8b2f14de08740b58ba08143028405140d985022f32051c06b17b200e45978107162202d40778a6f1532034416e82db05c20b540c1863d17aa2f3c5f18bd11bee191c06c8af902d62e8410e8bc10cb20c8408440a180d62f6401c8b2f020e2c4405a80ef006a0eb41d88bd101a219040508a1f0201028601c8b2f00d62f641d88bd117c20eb40508b8301462f8c0d58baa814700e459782e9058a2b8c0aa815b16ca2f3474b8bde8143058c01c8b2f021205440508bcc80d7028c0358b83013610a401c8b2f020e2c440778025006a04240a882af179a01340b78d0700d62e0c01c8b2f02922d9412d8bd517c20b4c16c8bd107722f3a0b7c19d039a2e82035c06b01472f8401c8b2f0146044c0d38b6502aa05ba0d3c0a302262f7c01c8b2f14c639ac5e680a902b62b8a0b7c9fd15c5028e0d38bd50072042401c8b2f020e2c445c180a3016a03bc01a82af01a2190431f81510cca19545e6816f039a01345d0819d09260d4c0f042af820e0a866e3865e853300945168cd9037e190474a41a7834e30b45c141a7834e2d9401c8149165d02de5b28107162202dc2024295957a3aec5ef425b9d8607b601c8108834f2f84761803918720422083c10703d9052e0d38be281430734050804c820f2f7c083867d02962f8474b89b28297041c0a58b3503da19f42cc8d5314b2041c0f6867d17c2049c30889b28477110c6a841ed97c2041c0f68b65020e00e45978155006e02a457141ed886e2f7a0a5c39d17bd041e01c8b2f1706041c099c14916c9041e01c897b021104062c38bce81ff03fc0518682807300e45f040c1967e2d9205bc3c3167d02860ce8ba080d711045ef4039879201ac01c8abd013a2eaa035c06b157a00e601c80b717bd01ae0358bc117b2040408380c116ca00e4082813317a20f1c0508ea31cbe00740598b111b962f5407e8309179e07b41078a2c8267041c5b2802300d62f045ec80c10266135c31b807e826701ac10741079d5a00e2060c0391b8a2c445b28405167e02de05689ea80d701ac571803905022f340ac8ead16c901ae01c80a913d62f7a024c60b179d00e601c8e3b051900e65c1809b01820eb41dd83c717b22f4407f803905aa37145888025020e02dc55e806b0092011a035cbd905aa00e45c18bd918262f0458880ff009a01ac0d486d71d8619046e68b64816f37141dd83c717a22e0c06080b71826371c5ef8ae31d76052c5b240b796222f6416a83ad153202cc05b8d0516c9041e1dd8b83020e304c5fd8b6502961dbc57180151b7d041e06083bb14de041c2cc8bdf015e04ca04dc09b012a2af46e38ae2818337142418bef1561028616e81831b962f52035cae317062f040a5810917c22d940608e6917b22e0c026806b004606a4050867b17a2135c717421f81ea0ec45e78be3006a2eac16b8023013a06ac314861f139e18c434a82a1093a303a109c0511e41083e5e081a9175507b601c858717a106560ea81c283070b5416d8bd1052a2f3a07ecb4d1b9903c607e80f1143105f62dc8cbe82d70a5406c8df709160a5c27941659b2a32d40828e791abd050e2c581071a5904be1358b030749013e097804f104e03dc02285150fd104be09087d5076e013c413882d02661f0418a87290e32) (ReplayFast.packedGroup 6 0x34606881db1139034604e80f311a901fe06a88d900fe034446d87c30b4e03e446b857b171624ba07cc0d511b2034446d87c301f2359c44e40f980fe035446c80d10f8610a41d6800f04d2213c54d84230031034606a88d900fe027446a8c5b11ae034424c82df1189035661988d701aa01fe466809d11aa01fc28288d880ff027446a807f11b603e462d88d681f315ec04e88d500fe236c07c88ad1aae231207cc09d08ca2352077c2bd0e41027604e88cd118a22d417f834714a21f0a06ac8c507b20dcc36287c2813b02746a488d8813b027446d80ef04f6035444e40ef918a027446d861719d222f446988b510be126424f820711ad035600782670f85027604e87c30b26236426f88c4813b0274050cc4111b102763e1884f111a1c5c65c8ee9118901fe462850511b201fc4568601116901fe462833111ae0ddc3e14069847e08f401d40618b0236da02ec0690dc100b602287f4804b05cc01280c905023114050805d00c100960078281004a31b4029802d162607fc5cd81b501aa0222012c111050203e411e8333059e09040fc804d085208ac06a812f157e0704370809d041a063458980ef1ba61aec1fd8be901f6048c59b8d2b16da01fc6418024824703841f040fb8f961f1c4cd87c281df03ec0778be9166e0fc46cf40f994e20e4206acdc70ded0326676856a81433bf4622405b80b62d7a04fc14d01a9025e27c82ff0a3a2e7c1a381230c3a0cec19c842d086206ac04b82d701f101ce088807280ef01dc0e781d880e70a0403980a1019201cc1408127011339645654073813e371c14081d3013e02b403980c9010228a412384b51cc101ce039809f02de03241948089015a0ca41408c45026d01ce0648c5300e504de0078cdd026e26ec606413799ba2c5409b8a56811302b411d81a10112005406e840482df027c194816f0a8e17440cf416f813e0ca4017862080e7027c19480ad082e01cc236808880e717a40b7841700e602220b7cc3313d104be52d8f35064239c2064c281036a06c40ca405d80ba078a04fc2810107071c273808280e331f43894061850239640cb8cc11d56167a00cc15b02ce006403080ad1cf63cdc0388e5918da0a141de82a7002101c60ad81670032018479b828114fa3ac444b4061988a30d4140855c8033059c0ad80ad0bda01847818c350ac215a434480710112006404f8065025e062c064412f80ca30d40e1850f01930ab404d409f82b602b403880890032059c0308c350ad23c0c2f685610d12310462282811bfa027c0e18ee70a1e026c713862f0789027e0568089003215d42b0818f0192027c199812e819339cc04d407182ce018461a85691e0617b42b086890aea391c0ad406182b602b473d80c900c206245e9867d02b63cdc0b3815b00e2060462f40c982b602b473d816f1e6e059c53e89e502f2006c0648ab7031d05e6682815a82df044414081b518da091a0b3c15b015a059c0b78281188a31b46248e7a82df09e4142416b96862e8c10e8bc682cf0ff4646815b88ae05ac0b3815b1c6a07040b7867d051905be6fe8c351c3a063c2b08061056905ae2e181670716302a0b3c1c11c6a056c4f281af1db209e422c415b838238d40bd8d46805b00b43b580bd04b905460a883a3196a3654135834a82a30e8c0a5c43b181504d6017813306ca0d8c0084133815e1132006c3fd001900c62c68030825b16741a88f3a824b3dcc3e54117823e321c083cc570e2e32e423e41018a2a0b0c0e181c703120214043803d03dd014e08b8107059a014c080410780a61e7c07f87b50f4e1e8c3d98601089e1e8427e87ab1c3e041a08bc7a30f4e03fc3da87af024a1ebc0228c1d0f41014e08b812d0f5e17ec0298d46825b1e8c07f87b50f4e3104092c9330f65045e3d087a30f4e03fc3da860118821eca084c3e90891041e178812c820303fc54a87b48063104c3c28245054616b401840ff98821ecc6b080ff0f5e1e9462a85b10b6e04b43ce81670f5903fe3d387a31ac21e9462d812d01fe32b43d640ff90be126424e8f450f5503f63f980451085038e21580fe81b3179c382403180be00c204fc065013d034e2bf820080af17ac02b40d18a4e3cd2063c5ed02f1030621f82fc816f0ffc200803a816b1edc3ce82650f9102c658c81fb17910296136884881472fac10d8bc8814301c4063409f8b2a0aa47488476813715841ca406b824e1012034c045022d012607280e90702030c2f04039883a05f201bc2810bb100a66e38028806b04942bb402996f22abc01a832d0502156c0e680a9021600e401b82811e5a09f40e88019002a01dc06e8599005210ec024402980520126561813917b500a6014843d084e34b46a98503009237540e04049860630342df40478236046448b403993e204e45354035865a37145be4029958204e45eb4025826a3c7a007c00f004a026c5c14025801e00945718097175500966e3800f157a027c5ea8a6f17c210f465a85f2801f00a42148be113f201ac5ec8029008e2f545f082dd1826003c571842900722cbc0838b11016a03bc01a8025009218f432286470d3a2be41f1815b046236aa024c039165e00d40838b1101de02d40358bd9005210a40238bd505ba2f840128c13001e2b8c06880d303f206fc2de83e30d72191c57c815b045a36aa023cbe1001e00e408480290852)))) (q (q (ReplayFast.packedGroup 6 0xbc3ed8045008605cc0b887cf0576180c0128101076a03f421d80e70bba16d424c8a11069d03f605080a7009e03f42018359088d04062d983130bad03f63e780a1076a039c2da8cc3069d039e05080a70f0a013a050c0a7009e0eac07387db0fba028400740e78756029c02787cf01ce1f843e986010202010a073c53107561f742bd80a7009e093407e834f0f9a355c3e940a781ce1f841d581150fba04f409285830b02014c3eb87490fb6029c61b8042827b0eac27c84fd0fb61d243eb41258f9e039c3f081150fba16c42f582bb07561f4c6a78c810a921f6c1b8834f027a33240a183ed03f21c541e98657078104563e783ab0fa6039c3f081551ac20d3a073c3ab022a1f742ce87cf01ce13b43e641158f9e0eac0bb87cd0a02049408a85230c0a1cb439485ff0e320ea427f829d08e61f5a0bbc0e7024b045415d859b0b4e16941a783b507da150a08ac3ab0fb613e415c40e787561f3c29186050e521c643e9851112661f5c3ed8e1f0fba04940bb80530e521c6439586b1022a039a0bbc7290e320eac61b8326824b180c3e980c90999039e3eb8d650932039a08ac5110755040619887dd0b3a1f3c799872d0e561ac4371841307560cc43ee857b06ba39c4092832b0a8e1f5c14e8499034903f63ed8465009d02ae043803a814302843e780ab01461f82055c9330fa5028627c80a3005a01dc02985bd082630dc05087cb106e168c02e40a180160282051c02d00ee014c2098115020100b602280830a6205dc2bd807700a616f40168e0f0e3e1b0c0518023009d028e1118b9f1e1a1faa041c53101f901de041826500ee0ed405185890339028e3e780a31c56013c3af87d281471f3c2bf834f09f215243e940838106028c13e819c814716f40d7408383f216f40e080831b8e279a04fc595055611e414f83a080ef07e404f847b014601dc0ce857f1ada064438d40a38afe13e4051876d1e39028e0fc809f845e02d203bc189093e027c2de851b031601dc029822f09dd027e2de857f00a601de3018991038101962cc805480bf09fc00b402384fa005e011861919d217ac02f8411036610f403b8dbf0516075400b8e6080471864011843b0511008e4f386150ace18640008559074214bc2f5802305d602ac141836a8047186400086150046064c2ac86170bd60acc0998f2d002e3a2c05140238c2a156430c80010c2e33a42f582b30ace14bc770802b0742027c0118b29087a02a469a84f3147e2c1c52b81570a65017e2978ce900be019457e8f4c836714bc7708ce90a8a0e342a381b303a9027e30b809f1576049a010c57503ea0c04010409f813e36b464f41a38a5214247a980030395049620981a2817304944244097809e16f407a875d0eb62084288871f0e2e1c8435586c31972189404b880480bb1184052884901ea13f42c080b91545010e44c810b11f61f340e688f51942010c3948719111a215c02e80430b021a2a0e6c7cd021623ec47485230b52010c0e6826910ae1c3470c826f11e2325c39686e31de5073608588fb11d2073402140d38b2a034a0e6c2f911d9042e085828718b623dc2d081cd11da23a40e783b50b6e21420e7c2b70a422f1413e8418839b23d462d88f7008615ec08582871c1e1c5c65c86fb11d1042e0858c5b11ed042e0e688f5049a042a0e6c1cd0c2e107400a811506390736021857b11da23bc6a788e882ab0dcc69c86c90d6a0b7c1d9878b0d19042e476801d0e221f32037c06f00be042c0aa8173080d05561c9806f015a0e640aa8a8f06a905561fe83930b6233ea0a5cb7b168e0554579406d80da1982037c06f0296309a0e4c0730049019e032805f00ce0bcc604400d9882003205acc41016903f662080fc8383310448a41b59882147a0d8cc41139106be62083228357310412941a7988233720cfcc4110b9067662089c68333310478341959882211a0c7cc4113790636620881e831731043e44189988220f20c1cc4110850606620891a82fb310444740f59882212a058cc4113250266620897e811f31044ec404b988224d2024cc411355010e62088f88073310441a401d9882106a00ac039020a10746ad83e90096085c248824d0b720a0404780270f0a01246e2801d003600542ca83a3058e130420980651d1a318c0e440239d863aac226400598820014214817b02fa10f421d802317de37141a54023801e05f475580431dae049c1d68b45180a229c5788c0101ea026416e802314fa0a040588b1901ea0f846848b9480470eb41a58ac70cfa008c3c888c1009a06640ce8197174905f6007891f172105ee620817b000a00a6014896482f731040028dc5080903be2bd85a107b203bc70741798a523d4c18b8f3082ef1f8c02287fe82df02fc0fb850a806b31742b1401f803e005c01a414d900a20fc15b8812826f15146f782fc80131df42ee8375001101de03b8dbe8263011c5bd40d38d6219a47b98eff01a504be6f3857d059504b608f8176807f079c2bf85e50b4603841b981310cda098401f8702824717d42fb854d0a9e134c2078254822b0fa401540f983d609c407c40fb849e19b409840f986e619fc4e283731e1503ce27e883081ab1314572823515a5034608a85d31609023e6af808e814304b4050405d9c3223c2016c05d005a1b8203bc52900ed028605088c501a2236c03f8d611179) (q (ReplayFast.packedGroup 6 0x1b3c329818f02d2046c0af808b13cd00fe01c8d3b04ee089c5f54039807209e402540398306012469d83e504fa023a019c0990066023c69d85570e520984024878d030500ce6b78d3b0066023c6c88023031e012c62d803909b100ce02482770162060c08d8033009617b4070899104f205f401f84d91852162c0c1816302d2063c1fe80af05662cca01cc19303d602c4024827106e60b8c08f81ba806b055c5a340218042002413c80210442044c0ba80a91b2a002472c807103a500b61da8901122e217c486402184421084037802107060e140a8402180de044c1108d5102ea02a40568795006a367c0228e7f007227742de80911b2a00b40108ed700e201745e381a902d62ffc58b8bf705a608e202ec03504421e5408981750152365403780ad008a39fc0108ed7005a27941c7801d00ba0964044405d8b1617b4016806f13ca15947488e548043088453a838f003a01ec61a81f300410116110811302ea02b40378c1b196100d6093803480732c2c5598141175100d6110811302ea02b40378cb0805f0874590402d805e11040b98281002e0724012806907e201bc016806a805f044c4fe82810ded00b621d81668057316c0df40138ef6162c1f48d5306f60bbc12582a5089a0d7c2aa400980120d3a008c009069e16d4016802b00220034422401180120d3c0168009069e0044009402d87da19c2015c991006d004e4c885b5006e060c00a87c504e63864418806700c10046004834f07aa013c12085b50b7a003428d859903f200542d583cb0e5a1cbc36186511c3200b4093802b0022037c009816102ba03b41fc80950bb612647108537052614d407181dd16b100b627c84f7007100460068011002a0f2c3948c2b0b5600241a783d5048216d400a8127005a2e3c61d81e50aea095c0de802f1b8e01fc043842505da0f42017ced9003a2d54553866116b500b6004834f07aa16d454d8aa506f6082a008c009069e0f5402782410b7a07e4273856f13ee071c61d8aa5002200ac5158a2501e205b40ee402b9c3200541e587290e3216ac08f81990f7e205c27c85a909fe036403a4011942a289c0a48a42801b00241a7800d10920f5470c8097106d003670c8837001e00b428a80f5038605fc2504009805600d40048849001a2114008800f005a30dc0158035075a00241488849001a2114017804f07b203d427c80a5046500be004802b001a00d442288490022003c01683ad052230dc209805d106d0046017800d806a00ac0088509075a14a47ac81370f9603ac006402f806a00ac4228009109203d400a805303623a9c38e802f014a143c06987ca805f00ac01a80f5002a014c753871d0d6202e4004c009002300ac01a83ad084608a2004c03500560eb400487cb1b5a0036070802b006a08640938b22801310a40158035075a06e400480a1005e05340978b8917620d8c1b28011088a2f0a004c02b006a03d40dc884509f2201402287f507fa0034168835b06be0d6441b883f0022160444886db001100d601a8015031600cc0c640358b4e00ac00a80a7006a014c05a81e90b0603247094035814e028c01a80f30f8a30dc04e8581146d00d605180a70f7200d43e2851b0e161efa053c0a3002a1dc402980e7006a029c3f78e19103628f441840a7802a1dc402982730b4e146c64c872b0e521c6470c80a70a22205a053c3730e16029c3f540e7814600543b8805301e609cc2d38c3701ce03ba079c36102f103be0338afb1061039e00a85a704e6326439487190a2200543b88053186e076c40b40d9986e184c288854d102e0db43fe4035814200d477340a788a2160406c40a3802a028c0ed8356814700ac0e0402f8a8e00dc01785c7026502862d980368057316c01580a70142013c3e380a3001d0286053802b03161f1c07787be8057039c070801504e207ac1d680a70056316c13e8017009e049c05080fb07b2014c0818b3081430eb440e811f070e028458f40e781c2005413883ad014e00ac62d827d032a005c02783d9166232a40cc8b66814f029c0a98182814f0eb400a85e718b6039c13885af01c2029c26c881b0af603e2073c1530325029e13e801718b600540ef8b3701430994081805280ff00744b2406789f203ca01bc361002a00dc2948067069e02842848f530b92068c5a58297095a19640eb4067814e316c07a818b04e604b40c64037806e0d3c03380a10a520d8466f84bd09663d4c2e481a3052e12b42f981d6806f316c03f8c3f106e0d8401b86630a22316c259883f09321c7c376825f100900de27e801500a6383467b803680ff005407380fd0e521c642888c3f00fd03f62d382750c11039e3b880a780a602862c6852915363254738406787fa04d43c2403783463bc466f40158576029c02780a1002a06e401b80670fc217ac2d8812705ce1c92033c0150142029c027806701ce172c0998135048609143ed81a1008a1f32073c037069e028403385b3076a1f3c053804f142212646b84067814e013c05080670f9a01143ed80e707fa04d2033c0a7009e028400a81b907fa1e1403382a2806f0eac053804f014200540dc87cf038a0e243ed87d312661f8200ac01501420eac053804f072e1f3c15d802f0fb61f4c49987e1002e0a0450d40158142029c02782bb005e1f6c07e87e1002e16c400a802b006d03f605080a7009e) (ReplayFast.packedGroup 6 0x66c054805d007601fa016cc93005900e61358aa519260854108802d8072026a015c05f007d00a654f80d5050a00960548f4a80473ab432e8d5e80230044000401980320a32000c1270001000e5f6815915e5000600780250002008c0148063005606fc0198061009200b4001402b82e20112014c0250052011c0494029804a0004002802301ed00060128029008e024c0028001005500162128005084d00060128029008e024c0008c8a805300a40cf802500a6011c0b1804103621b540d54041804a01cc03385b100821df2033c37d004900a60148063804a011c5bd405380a60944377405384d2098c0c040478232046c0da826910b500a60128001080a08240144025802a014c0f48025000e011c033858304ca018c18781171091018e40e80631041019e01b8047804a00242dc804680c709d40d64037831a00542a880f4804b0054029800f04ca01dc0c6819518b615440d84007801216d400340138bda01646968715066e00140128012800f00dc00340619ea6001a02fc4e9000d017629884a280a33d74003404b9dce001a024cf31000d011e4288006808b3d1c003404389aa001a01fc5c9000d00f67798006807314c46ea403386c2001a017c4b9000d00b6294800680471424003401f897e001e0168007003e00bc38b8cb900460114422402d807a09ec4148023003e00cc01e8d1909b2321c38b8cb905821ffc00f8033007a346426c8c870e42193c3128717197209ec02f8abb0046046c01c878d19b6102c0b48cf106e205140a3842f067e170c066807d07ae06fc6bb861b005a24fc4eb83350736378a01ec023008e012c01f803d00860122025c023008e007c003802f126e1c5c65c8c4d199a0472024c01f0bee00ca01fc023023e007c01f8032808f007c01180330fb6047c01fc107024500f601984fd0a0200f408540398066008c00f80391ac217dc046898c803f011c019803f04ce092400f8d6f0011007e02385eb006600fc13282670046047c12480ff024e00242dc8577003e2a2c0f8852f04fa0d2400e8b68808f00cc01f8267008d00fe01f80491b221f6a024c03f008f001c422403f824200fa022c78d130100fe011803f00871c5c65c878d120100fe003893700661444095803e800f010c0c980230066338c3948c9b0e321fbc28880071061010e0c985a904ee008c6d98032805f00cc68d89a5005d00fe4948007008500f60038928805f25a400389ca8047231c0118999008e00bc4c3803f09b20f644d68423060a331c081887a805f00fc26c8033004626642bd8047130e231c017803d0e3a1ac434d887b1aea245c337871b03221bfa017c033008a245c13d8c6d005d008e024803f004604a2024c033118e017c4d6804919c6001c394890b133d012601989530a02017c4d6803f118e0de426c4047808e206c01f80490b7235bc0df82f6807f00fc68c80498066011c43d881b04d2231c4d68ce318fe00f2023c991007f245c01f80458066099c40d403f807a1c5c626881b122e00cc16488c6807b00cc68d89a5133e001c4a94039806613f428b8007136900be43d8269103500b6206873505fe25c2003cc25030a001c01e80851db1001e01c802d007e104c6128185186e35940db82ab0a1a16541d38007016e021c0178d9915960024093842114f500be6128d65036e0aac0168595074e001c05b80870b8e196c01f8413007203440c284f100a203142cb80c700123174210804703262ae40178b52800f3594155802d0b2a0e9c17a8039007e104c612818508c231446ee8b0501da012424285b70912011420f805106322c6c5fc8bf3194a02cc0034049805a00fc2098d65055616541d3803905ea37746128c51030a30dc024852d0089012620984f100a20c642cb80c7001206fc53d4045986e1504025403f984a061414f84e2805b033461b80391aca1264612804500c60bd417484b1013e104c0248c6f017a05fc61a803f00660024335802c8097069c0074045984a06146b281b7055616540228413053e0e8408780ab046d01166b28c25036e01142648185007230dc155859500ba012c0288049090e037415f836f034e002419781bf14d901766b28c25036e132423d82ab060e16dc2448e5f083e01245fc8bf301ae21d420381fc808b00e46b2865b1bce033461b8c25093205fc2ca803305a200fc0228049009616c402e88e3116e0be4463405d8066160c0f382050cd21c746d3404b817602fc06385eb0012107c0238a3a809330940c282ab0536117410940459aca126401c8c370cb600fc019826504d2206c3ff804510be2032022c6f51a320ed201fc87710f6222442f8870807730940c382ab0a1a165403c8213191e07c41bf8571019500e661b80390bda0dec6b282ab0b2a00ec2da86990cb616b408686c0807700e41bd8c251aca06dc155859500760e9c01f85690b7613240318c6f186900fe155837b0b2a00ec1d382090bda35941fa80c70a161bc403181f30276121c15f403b984a35940db83eb07de00ec0438e34807300e46b28c250b2a0aac3198c37007e0f5c0d384d9093200cc09f8192807f0dec1d3803f0bd616e40b7403f8dc2049c0df8130807330dc319837b055630942ca85b507da1a646a9896102de17ac2124033830600e401f808f1a760264022803304e2012c6698c6d0055011602480330f1a))) (q (q (ReplayFast.packedGroup 4 0x12ec025400d80060144019803e8007000c09080088007000c0088d910006004c21280588007048400080151ac200341ab80011ac2003400a81db0006006c00c8e4b000100662f6801b0b6a00641bd83450b160fb42e1801d0622391c76c401b8242070200cc0f5003204840d7401987e616d400880830bda00c200bc1270041000e6c88127000635842108003002e183c62a400f824e000e010800305020064001800f0042009c0004003801e371400d80031b8e32c2001c00316f5006e5f6801b002e00840078b7b004600a400a400f96f600d45f6800f029600841408bcb009a2dec015813900d900ae6e38ac8805309d410c40219526006c18e8021029e006c1f48d9e8043089401480210036030408440298042393c00d40218042000413c8cd115fd00860108dc7153a26440044021953e006c03280ae803700a4010801b1b8a29ca014c121004200a400d8dc51816002402780010b3200741bd83a706362982014c121000216640108a9300a9006e0108d95196a0414040815b00422a4c08281651b2a000407480e50036030c724819703a6009e140802680432a4c54f8cc1000200846a88c9501b6044410a8cbd01360c6c00e4021953e00ac01080cf029500866608001153e365465a802905022ce401c8215042215a40168021184e) (ReplayFast.packedGroup 2 0x1e2418dc500b6000e09080091ac2000c090803680070034001812103b60052001c7bf0006048400a4003801a000c124800b000e2072006c00d0022358400440119b220036001800d107e010c41b85110e3e1b8c01e400d8242000470c800d08f620dc4ae89a30006012a006c003000e2644006802f003e)) (q (ReplayFast.packedGroup 1 0x3a000c00504fa00146c880010b32001c0048d91024d002602b8008800b0484002800e80130a140128c9e800f00240028d91024e001a004c121002d) (ReplayFast.packedGroup 0 0xc0008121024d0006000817b0242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22435 : (runProg 6 (evenMask 217) (s22435,get4 s22435 0) p22435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h87 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u96 (R u87 (R u86 Z1210 86) 87) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s22435 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4856 u78 78) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1310,Z6102,Z1310,Z1310⟩,⟨(R u106 Z2284 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3209 u94 94)⟩,⟨⟨Z250,(R Z5396 u109 109),Z250,Z250⟩,⟨(R u96 Z1638 96),Z6666,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2635,Z3595⟩,⟨⟨(R u4 Z566 4),(R Z5538 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1903 117),(R Z7065 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2761 53),Z3831⟩,⟨⟨(R Z885 u22 22),(R Z5749 u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u121 Z2125 121),(R (R Z7449 u46 46) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2951 57),(R Z4635 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4882 u78 78) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1361,(R (R Z6232 u64 64) u128 128),Z1361,Z1361⟩,(R (R (R Z2449 u79 79) u103 103) u109 109),Z3331⟩,⟨⟨(R u4 Z351 4),(R Z5427 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1736 u42 42),(R Z6761 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2677,Z3672⟩,⟨⟨Z618,Z5568,Z618,Z618⟩,⟨Z1965,(R Z7185 u47 47),Z1965,Z1965⟩,(R u53 Z2818 53),Z3878⟩,⟨⟨(R u4 Z980 4),(R Z5825 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2183 106),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3002 57),(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4898 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1433 96),(R (R Z6292 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2493,Z3417⟩,⟨⟨(R u65 Z424 65),(R Z5478 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1799,(R Z6874 u46 46),Z1799,Z1799⟩,Z2713,Z3730⟩,⟨⟨Z669,(R Z5661 u103 103),Z669,Z669⟩,⟨Z2032,(R (R Z7286 u64 64) u128 128),Z2032,Z2032⟩,(R (R Z2907 u88 88) u128 128),(R (R Z4017 u78 78) u109 109)⟩,⟨⟨(R (R (R u86 (R Z1123 u85 85) 86) u88 88) u94 94),Z5851,(R (R (R u86 (R Z1123 u85 85) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u85 85) 86) u88 88) u94 94)⟩,⟨Z2226,(R (R (R Z7696 u64 64) u94 94) u128 128),Z2226,Z2226⟩,(R Z3073 u64 64),(R (R Z4806 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5336,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6506,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,Z2560,Z3546⟩,⟨⟨(R u15 Z512 15),(R Z5504 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1838 4),(R (R Z6991 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2736 53),Z3778⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5696,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z2072,(R (R Z7358 u46 46) u94 94),Z2072,Z2072⟩,(R u121 Z2934 121),Z4302⟩,⟨⟨(R (R Z1207 u23 23) u32 32),Z5966,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z2264 u42 42),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4825 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4869 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1317,Z6126,Z1317,Z1317⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7848 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z276 u78 78),Z5408,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z6682,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,Z2647,Z3613⟩,⟨⟨(R u68 Z581 68),Z5552,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1937,(R (R Z7081 u64 64) u128 128),Z1937,Z1937⟩,(R u117 (R u86 Z2783 86) 117),Z3854⟩,⟨⟨(R u86 Z901 86),(R Z5794 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u106 Z2167 106),(R Z7470 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2974 121),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4886 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1367,Z6250,Z1367,Z1367⟩,Z2454,Z3351⟩,⟨⟨(R u68 Z365 68),(R Z5445 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u106 Z1752 106),(R Z6776 u47 47),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2684,Z3683⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5573,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1970,(R (R Z7201 u64 64) u128 128),Z1970,Z1970⟩,(R u117 (R u87 Z2836 87) 117),Z3882⟩,⟨⟨(R u4 Z987 4),(R Z5832 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2187 106),(R (R (R Z7649 u47 47) u88 88) u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u57 Z3012 57),(R Z4792 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4902 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1447,(R (R Z6346 u64 64) u128 128),Z1447,Z1447⟩,(R Z2503 u128 128),Z3424⟩,⟨⟨(R u65 Z431 65),(R (R Z5486 u91 91) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1815,Z1815⟩,Z2717,Z3737⟩,⟨⟨(R u15 Z706 15),Z5675,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2039,(R (R Z7292 u64 64) u128 128),Z2039,Z2039⟩,(R (R Z2911 u88 88) u128 128),(R Z4023 u78 78)⟩,⟨⟨(R (R u86 (R Z1127 u85 85) 86) u94 94),Z5858,(R (R u86 (R Z1127 u85 85) 86) u94 94),(R (R u86 (R Z1127 u85 85) 86) u94 94)⟩,⟨Z2234,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2234,Z2234⟩,Z3087,(R (R Z4811 u78 78) u91 91)⟩⟩,⟨⟨⟨Z175,(R Z5355 u109 109),Z175,Z175⟩,⟨Z1519,(R (R Z6530 u64 64) u128 128),Z1519,Z1519⟩,Z2585,Z3566⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5521 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z7015 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2740 117),Z3786⟩,⟨⟨(R u15 Z762 15),Z5704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2078 u103 103),(R Z7366 u46 46),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u121 Z2938 121),(R Z4344 u91 91)⟩,⟨⟨(R u57 Z1242 57),(R Z5990 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2269 106),(R (R Z7790 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4842 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4874 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1335 u94 94),Z6162,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R Z2321 u47 47),Z3257⟩,⟨⟨Z334,Z5414,Z334,Z334⟩,⟨(R u1 Z1663 1),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2660,Z3639⟩,⟨⟨(R u68 Z589 68),Z5557,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1949 u46 46),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2787 117),Z3861⟩,⟨⟨Z917,Z5811,Z917,Z917⟩,⟨(R u106 Z2174 106),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 (R u106 Z2978 106) 121),Z4681⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4890 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1403,Z6266,Z1403,Z1403⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3357⟩,⟨⟨(R u68 Z378 68),(R Z5452 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1770,(R (R Z6792 u64 64) u128 128),Z1770,Z1770⟩,Z2695,Z3696⟩,⟨⟨Z654,Z5580,Z654,Z654⟩,⟨Z1974,Z7260,Z1974,Z1974⟩,Z2859,Z3886⟩,⟨⟨(R u68 Z1004 68),(R Z5837 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2198,(R (R Z7669 u46 46) u88 88),Z2198,Z2198⟩,(R u121 Z3026 121),(R Z4796 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5323 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1470,Z6406,Z1470,Z1470⟩,(R u57 (R u53 Z2512 53) 57),Z3465⟩,⟨⟨(R Z462 u42 42),(R Z5491 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u4 Z1822 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2724 53),Z3756⟩,⟨⟨(R u15 Z711 15),Z5679,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2046,(R (R Z7306 u64 64) u128 128),Z2046,Z2046⟩,(R u57 Z2921 57),(R Z4039 u78 78)⟩,⟨⟨(R u87 Z1175 87),Z5864,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2238,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2238,Z2238⟩,Z3094,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5369 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u15 Z1565 15),(R (R Z6600 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2605,Z3579⟩,⟨⟨(R u4 Z551 4),Z5526,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1862 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2749 117),Z3792⟩,⟨⟨(R u96 Z803 96),(R Z5721 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2083,(R (R Z7382 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2942 121),(R Z4356 u91 91)⟩,⟨⟨(R u121 Z1271 121),(R Z6016 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2273,(R (R Z7807 u64 64) u128 128),Z2273,Z2273⟩,(R (R Z3179 u46 46) u64 64),(R Z4846 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4878 u78 78) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z6192,Z1343,Z1343⟩,(R u106 Z2391 106),(R Z3261 u128 128)⟩,⟨⟨(R u4 Z341 4),(R Z5419 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1700 65),Z6732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,Z3645⟩,⟨⟨(R u15 Z602 15),(R Z5563 u109 109),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1959,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1959,Z1959⟩,(R u53 Z2807 53),Z3874⟩,⟨⟨Z970,(R Z5819 u109 109),Z970,Z970⟩,⟨(R u106 Z2178 106),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u106 Z2982 106) 121),Z4721⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4894 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1419 u32 32),(R Z6280 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2485,Z3376⟩,⟨⟨(R u65 Z415 65),(R (R Z5462 u91 91) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,(R Z6836 u47 47),Z1787,Z1787⟩,Z2703,Z3725⟩,⟨⟨Z660,Z5584,Z660,Z660⟩,⟨(R Z1998 u47 47),(R (R Z7271 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z2883 u64 64),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u68 Z1016 68),Z5843,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2220,(R (R (R (R Z7684 u46 46) u64 64) u88 88) u128 128),Z2220,Z2220⟩,(R u121 Z3037 121),(R (R Z4801 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5329 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1485,(R Z6470 u88 88),Z1485,Z1485⟩,(R u121 (R u117 Z2538 117) 121),Z3472⟩,⟨⟨(R u106 Z476 106),(R Z5497 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u4 Z1831 4),(R (R Z6945 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2729 53),Z3762⟩,⟨⟨(R u15 Z719 15),(R Z5686 u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2067,Z7348,Z2067,Z2067⟩,(R u121 Z2930 121),(R Z4044 u78 78)⟩,⟨⟨(R (R u87 (R Z1179 u85 85) 87) u88 88),Z5871,(R (R u87 (R Z1179 u85 85) 87) u88 88),(R (R u87 (R Z1179 u85 85) 87) u88 88)⟩,⟨Z2248,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2248,Z2248⟩,(R Z3101 u128 128),(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5387,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6646,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,Z2611,Z3586⟩,⟨⟨(R u4 Z560 4),Z5530,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1871,Z7048,Z1871,Z1871⟩,(R u53 Z2755 53),Z3826⟩,⟨⟨(R u65 Z840 65),(R (R Z5731 u103 103) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2102 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2946,Z4479⟩,⟨⟨Z1288,Z6078,Z1288,Z1288⟩,⟨Z2278,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2278,Z2278⟩,(R Z3183 u46 46),(R (R (R Z4851 u78 78) u103 103) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4857 u78 78) u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1312,Z6106,Z1312,Z1312⟩,⟨Z2285,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2285,Z2285⟩,Z3211⟩,⟨⟨(R Z254 u22 22),Z5400,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R (R Z6670 u64 64) u128 128),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,Z2639,Z3596⟩,⟨⟨(R u68 Z574 68),(R Z5539 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1907 117),(R (R Z7067 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2780 117),Z3835⟩,⟨⟨(R u86 Z895 86),(R Z5750 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u106 Z2163 106),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z2953 57),(R Z4641 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4883 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1363,Z6234,Z1363,Z1363⟩,(R (R Z2450 u79 79) u109 109),Z3333⟩,⟨⟨(R u4 Z352 4),(R Z5428 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u106 Z1743 106),(R (R Z6763 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2680,Z3675⟩,⟨⟨Z619,Z5569,Z619,Z619⟩,⟨Z1966,(R (R Z7187 u64 64) u128 128),Z1966,Z1966⟩,(R u53 Z2820 53),Z3879⟩,⟨⟨(R u4 Z982 4),(R Z5826 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2184 106),(R (R Z7627 u46 46) u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 Z3003 57),(R (R Z4788 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4899 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 Z1438 96),(R Z6304 u88 88),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2495,Z3418⟩,⟨⟨(R u65 Z427 65),(R Z5479 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1805,(R (R Z6878 u46 46) u47 47),Z1805,Z1805⟩,Z2714,Z3732⟩,⟨⟨(R Z674 u46 46),(R Z5662 u103 103),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z2033,(R (R Z7287 u46 46) u47 47),Z2033,Z2033⟩,(R Z2908 u88 88),(R (R Z4019 u78 78) u109 109)⟩,⟨⟨(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u94 94),Z5853,(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u94 94)⟩,⟨Z2230,(R Z7714 u46 46),Z2230,Z2230⟩,(R Z3074 u64 64),(R (R Z4807 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5337,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1506,Z6510,Z1506,Z1506⟩,Z2576,Z3547⟩,⟨⟨Z517,(R Z5505 u91 91),Z517,Z517⟩,⟨(R u68 Z1848 68),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2737 117),Z3780⟩,⟨⟨Z758,Z5698,Z758,Z758⟩,⟨Z2073,(R (R Z7359 u47 47) u94 94),Z2073,Z2073⟩,(R u121 Z2935 121),Z4303⟩,⟨⟨(R (R Z1208 u22 22) u32 32),Z5970,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2266 u42 42),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4838 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4871 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1322,Z6142,Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z281,Z5409,Z281,Z281⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R Z6686 u64 64) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,Z2649,Z3620⟩,⟨⟨(R u68 Z583 68),Z5554,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1945 u46 46),(R (R Z7115 u47 47) u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2784 117),Z3858⟩,⟨⟨(R u86 Z903 86),(R Z5795 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u106 Z2169 106),(R (R Z7473 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u106 Z2975 106) 121),Z4649⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4887 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1394,Z6252,Z1394,Z1394⟩,Z2472,Z3352⟩,⟨⟨(R u68 Z367 68),(R (R Z5446 u91 91) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u106 Z1755 106),(R (R Z6778 u64 64) u128 128),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2690,Z3684⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5577,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1971,(R (R (R Z7237 u64 64) u88 88) u128 128),Z1971,Z1971⟩,(R u117 Z2843 117),Z3883⟩,⟨⟨(R u4 Z989 4),(R Z5833 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2188 106),(R (R (R (R Z7651 u64 64) u88 88) u94 94) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u57 Z3013 57),(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4903 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1450,(R (R Z6348 u64 64) u128 128),Z1450,Z1450⟩,(R Z2505 u128 128),Z3428⟩,⟨⟨Z436,(R (R Z5487 u91 91) u109 109),Z436,Z436⟩,⟨(R Z1816 u103 103),(R (R Z6883 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,Z2718,Z3738⟩,⟨⟨(R u15 Z707 15),Z5676,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2040,(R Z7297 u94 94),Z2040,Z2040⟩,(R u57 Z2914 57),(R Z4028 u78 78)⟩,⟨⟨(R (R (R u86 Z1128 86) u88 88) u94 94),Z5859,(R (R (R u86 Z1128 86) u88 88) u94 94),(R (R (R u86 Z1128 86) u88 88) u94 94)⟩,⟨Z2235,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2235,Z2235⟩,Z3088,(R (R Z4812 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5360,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z6556 u46 46) u94 94),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,Z2598,Z3570⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5523,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z7021 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2742 117),Z3787⟩,⟨⟨(R u15 Z765 15),Z5705,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2079 u103 103),(R Z7367 u47 47),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z2939 121),(R Z4353 u91 91)⟩,⟨⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2270 106),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4843 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4875 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1336 u94 94),Z6170,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u106 Z2385 106),(R Z3258 u128 128)⟩,⟨⟨(R u4 Z335 4),Z5415,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u1 Z1668 1),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2661,Z3641⟩,⟨⟨(R u68 Z590 68),(R Z5559 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1951,(R (R Z7144 u64 64) u128 128),Z1951,Z1951⟩,(R u117 (R u86 Z2788 86) 117),Z3866⟩,⟨⟨(R Z938 u23 23),Z5812,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u106 Z2175 106),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z2979 121),Z4683⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4891 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1404,Z6270,Z1404,Z1404⟩,Z2481,Z3359⟩,⟨⟨Z387,(R (R (R Z5456 u91 91) u103 103) u109 109),Z387,Z387⟩,⟨Z1771,(R (R Z6826 u47 47) u88 88),Z1771,Z1771⟩,Z2697,Z3718⟩,⟨⟨Z655,Z5581,Z655,Z655⟩,⟨Z1975,(R Z7261 u46 46),Z1975,Z1975⟩,Z2878,(R Z3914 u91 91)⟩,⟨⟨(R u68 Z1006 68),Z5838,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2210 u47 47),(R (R (R Z7672 u64 64) u88 88) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3027 121),(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5324 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1471,Z6422,Z1471,Z1471⟩,(R u57 (R u53 Z2518 53) 57),Z3467⟩,⟨⟨(R Z464 u42 42),(R Z5494 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u4 Z1825 4),(R Z6929 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2725 53),Z3758⟩,⟨⟨(R u15 Z713 15),(R Z5683 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2047,(R Z7329 u47 47),Z2047,Z2047⟩,(R u57 Z2922 57),(R Z4040 u78 78)⟩,⟨⟨(R (R u87 (R Z1176 u85 85) 87) u88 88),Z5865,(R (R u87 (R Z1176 u85 85) 87) u88 88),(R (R u87 (R Z1176 u85 85) 87) u88 88)⟩,⟨Z2239,(R (R Z7755 u46 46) u94 94),Z2239,Z2239⟩,Z3098,(R (R Z4818 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5370 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1566,(R (R Z6626 u64 64) u128 128),Z1566,Z1566⟩,Z2607,Z3582⟩,⟨⟨(R u4 Z554 4),Z5527,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R Z2752 u85 85) 117),Z3797⟩,⟨⟨(R u96 Z804 96),(R (R Z5728 u103 103) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u57 Z2095 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2943 121),Z4385⟩,⟨⟨(R u121 Z1279 121),Z6022,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2274,Z2274⟩,(R Z3180 u64 64),(R Z4847 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4879 u78 78) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1347,Z6210,Z1347,Z1347⟩,(R (R Z2398 u78 78) u109 109),Z3263⟩,⟨⟨(R u4 Z345 4),(R (R Z5423 u91 91) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1706,(R Z6738 u94 94),Z1706,Z1706⟩,Z2667,Z3647⟩,⟨⟨(R u15 Z603 15),(R Z5564 u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1961,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2808 53),Z3875⟩,⟨⟨(R u4 Z973 4),(R Z5820 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2179 106),(R (R Z7538 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2999,Z4723⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4895 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1420 u32 32),(R Z6284 u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2487,Z3380⟩,⟨⟨(R u65 Z418 65),(R (R Z5473 u91 91) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1788,(R (R Z6844 u46 46) u94 94),Z1788,Z1788⟩,Z2706,Z3726⟩,⟨⟨Z663,Z5586,Z663,Z663⟩,⟨(R Z2001 u47 47),(R Z7274 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2891,(R Z3996 u78 78)⟩,⟨⟨(R u53 Z1041 53),Z5847,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2222,(R (R (R (R Z7686 u47 47) u64 64) u88 88) u128 128),Z2222,Z2222⟩,(R u121 Z3039 121),(R (R (R Z4802 u78 78) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5332 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6486 u88 88),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z3489⟩,⟨⟨(R u106 Z482 106),(R Z5498 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u4 Z1833 4),(R (R Z6958 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2731 53),Z3763⟩,⟨⟨(R u15 Z722 15),Z5689,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2068,(R Z7349 u46 46),Z2068,Z2068⟩,(R u121 Z2931 121),(R Z4045 u78 78)⟩,⟨⟨(R u87 (R Z1181 u85 85) 87),Z5872,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2249,(R (R (R Z7763 u46 46) u47 47) u94 94),Z2249,Z2249⟩,Z3102,(R Z4822 u78 78)⟩⟩,⟨⟨⟨(R Z225 u85 85),(R Z5393 u109 109),(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u96 Z1583 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2613,Z3589⟩,⟨⟨(R u4 Z561 4),Z5531,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1874 53),(R (R Z7052 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2756 53),Z3827⟩,⟨⟨(R u65 Z845 65),(R Z5735 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2947 57),Z4489⟩,⟨⟨Z1300,Z6082,Z1300,Z1300⟩,⟨(R u106 Z2279 106),(R (R Z7832 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3205 u128 128),(R (R Z4852 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4858 u78 78) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1313,Z6108,Z1313,Z1313⟩,⟨Z2287,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2287,Z2287⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u86 Z264 86),Z5401,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R Z6672 u64 64) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,Z2644,Z3601⟩,⟨⟨(R u68 Z577 68),(R Z5540 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z7072 u94 94),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u117 Z2781 117),Z3837⟩,⟨⟨(R u86 Z897 86),(R Z5752 u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u106 Z2164 106),(R Z7458 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2955 57),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4884 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1364,Z6236,Z1364,Z1364⟩,(R (R (R Z2451 u79 79) u103 103) u109 109),Z3337⟩,⟨⟨(R u4 Z353 4),(R Z5429 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u106 Z1749 106),(R Z6769 u94 94),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2681,Z3680⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z5570,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1967,Z7197,Z1967,Z1967⟩,(R u117 Z2833 117),Z3880⟩,⟨⟨(R u4 Z984 4),(R Z5828 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2185 106),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z3010 57),(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4900 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1439 96),(R Z6310 u94 94),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2498,Z3420⟩,⟨⟨(R u65 Z428 65),(R (R Z5482 u91 91) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1813 u103 103),(R Z6879 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2715,Z3733⟩,⟨⟨(R Z675 u46 46),(R Z5672 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2034,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2034,Z2034⟩,(R (R Z2909 u88 88) u128 128),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R (R u86 (R Z1125 u85 85) 86) u88 88),Z5855,(R (R u86 (R Z1125 u85 85) 86) u88 88),(R (R u86 (R Z1125 u85 85) 86) u88 88)⟩,⟨Z2232,(R (R Z7717 u64 64) u128 128),Z2232,Z2232⟩,(R Z3075 u64 64),(R (R Z4809 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5339,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1507,Z6514,Z1507,Z1507⟩,Z2581,Z3548⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5506 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u68 Z1851 68),(R Z7006 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2738 117),Z3782⟩,⟨⟨(R u15 Z759 15),Z5699,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2076,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2076,Z2076⟩,(R u121 Z2936 121),Z4304⟩,⟨⟨Z1235,Z5974,Z1235,Z1235⟩,⟨Z2267,(R (R Z7781 u64 64) u128 128),Z2267,Z2267⟩,(R u57 (R u53 Z3122 53) 57),(R Z4840 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4872 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,Z6146,Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u15 Z290 15),Z5412,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,Z2658,Z3633⟩,⟨⟨(R u68 Z586 68),Z5555,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1947,(R (R (R Z7117 u64 64) u88 88) u128 128),Z1947,Z1947⟩,(R u117 Z2785 117),Z3859⟩,⟨⟨(R u86 Z908 86),Z5798,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u106 Z2171 106),(R (R Z7478 u64 64) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2976 121),Z4662⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4888 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1396,(R Z6254 u94 94),Z1396,Z1396⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3353⟩,⟨⟨(R u68 Z371 68),(R Z5448 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1761,(R Z6783 u94 94),Z1761,Z1761⟩,Z2693,Z3686⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5578,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1972,(R (R Z7254 u47 47) u94 94),Z1972,Z1972⟩,(R u117 (R u87 Z2845 87) 117),Z3884⟩,⟨⟨(R u4 Z990 4),(R Z5834 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2189,(R (R (R Z7659 u64 64) u88 88) u128 128),Z2189,Z2189⟩,(R u57 Z3014 57),(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5319 u91 91) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1455,(R (R Z6398 u64 64) u128 128),Z1455,Z1455⟩,(R Z2506 u128 128),Z3452⟩,⟨⟨Z440,(R Z5488 u91 91),Z440,Z440⟩,⟨(R Z1817 u103 103),(R (R Z6900 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2721 53),Z3739⟩,⟨⟨(R u15 Z708 15),Z5677,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2044,(R Z7303 u46 46),Z2044,Z2044⟩,(R u57 Z2917 57),(R Z4034 u78 78)⟩,⟨⟨(R u87 Z1172 87),Z5861,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2236,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2236,Z2236⟩,Z3092,(R Z4814 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5362,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z6560 u47 47) u94 94),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,Z2601,Z3574⟩,⟨⟨Z546,(R Z5524 u109 109),Z546,Z546⟩,⟨(R u68 Z1859 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2743 117),Z3789⟩,⟨⟨(R u15 Z767 15),Z5706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2080 u103 103),(R (R Z7369 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u121 Z2940 121),(R Z4354 u91 91)⟩,⟨⟨(R u121 Z1268 121),Z6006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2271 106),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4844 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4876 u78 78) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1337 u94 94),(R Z6188 u88 88),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u106 Z2386 106),(R Z3259 u128 128)⟩,⟨⟨(R u4 Z339 4),Z5416,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u65 Z1689 65),(R (R Z6710 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2663,Z3642⟩,⟨⟨(R u68 Z592 68),(R Z5561 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1952,(R (R Z7162 u64 64) u128 128),Z1952,Z1952⟩,(R u117 (R u86 Z2789 86) 117),Z3868⟩,⟨⟨(R u87 Z956 87),Z5813,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u106 Z2176 106),(R (R Z7488 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 (R u106 Z2980 106) 121),Z4697⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4892 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1415 u32 32),Z6272,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2482,Z3373⟩,⟨⟨(R u1 Z389 1),(R (R Z5458 u91 91) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1777,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1777,Z1777⟩,Z2700,Z3719⟩,⟨⟨Z657,Z5582,Z657,Z657⟩,⟨Z1976,(R Z7262 u47 47),Z1976,Z1976⟩,(R Z2880 u64 64),Z3963⟩,⟨⟨(R u68 Z1010 68),Z5839,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2212 u47 47),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z3028 121),(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5326 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1472,Z6426,Z1472,Z1472⟩,(R u57 (R u53 Z2524 53) 57),Z3470⟩,⟨⟨(R Z466 u42 42),(R Z5495 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u4 Z1827 4),(R (R Z6931 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2726 53),Z3759⟩,⟨⟨(R u15 Z716 15),(R Z5684 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2052,(R (R Z7339 u46 46) u88 88),Z2052,Z2052⟩,(R u57 Z2928 57),(R Z4041 u78 78)⟩,⟨⟨(R (R u87 (R Z1177 u85 85) 87) u88 88),Z5869,(R (R u87 (R Z1177 u85 85) 87) u88 88),(R (R u87 (R Z1177 u85 85) 87) u88 88)⟩,⟨Z2240,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2240,Z2240⟩,(R Z3099 u128 128),(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5371 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u15 Z1569 15),Z6630,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2608,Z3583⟩,⟨⟨(R u4 Z555 4),Z5528,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1864 68),(R (R Z7036 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2753,Z3803⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5729 u103 103) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u57 Z2099 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2944 121),Z4387⟩,⟨⟨(R u121 Z1280 121),(R (R Z6026 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,(R (R Z7826 u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3181 u46 46) u64 64),(R Z4848 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4880 u78 78) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1349,Z6214,Z1349,Z1349⟩,Z2433,Z3317⟩,⟨⟨(R u4 Z346 4),(R Z5425 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1712,(R Z6744 u46 46),Z1712,Z1712⟩,Z2668,Z3651⟩,⟨⟨Z609,(R Z5565 u109 109),Z609,Z609⟩,⟨Z1962,(R (R Z7172 u64 64) u128 128),Z1962,Z1962⟩,(R u53 Z2809 53),Z3876⟩,⟨⟨(R u4 Z976 4),(R Z5821 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2180 106),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3000 57),(R (R Z4784 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4896 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1431 96),Z6286,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2489,Z3412⟩,⟨⟨(R u65 Z421 65),(R Z5475 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1789,(R (R (R Z6847 u64 64) u94 94) u128 128),Z1789,Z1789⟩,Z2709,Z3727⟩,⟨⟨Z664,(R Z5654 u103 103),Z664,Z664⟩,⟨(R Z2003 u47 47),(R (R Z7277 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2897,(R Z4013 u78 78)⟩,⟨⟨(R u53 Z1043 53),Z5848,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2224,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2224,Z2224⟩,Z3052,(R (R Z4804 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5333,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1496 u94 94),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3491⟩,⟨⟨(R Z487 u78 78),(R Z5499 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1836 4),(R (R Z6970 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2732 53),Z3775⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5690,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z2070,(R Z7350 u47 47),Z2070,Z2070⟩,(R u121 Z2932 121),(R Z4047 u78 78)⟩,⟨⟨(R (R (R Z1203 u22 22) u23 23) u32 32),Z5958,(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R (R Z1203 u22 22) u23 23) u32 32)⟩,⟨Z2259,(R (R Z7764 u46 46) u94 94),Z2259,Z2259⟩,(R Z3103 u128 128),(R Z4823 u78 78)⟩⟩,⟨⟨⟨Z228,(R Z5394 u109 109),Z228,Z228⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6654,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2623,Z3591⟩,⟨⟨(R u4 Z563 4),(R (R Z5534 u103 103) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1879 53),(R Z7058 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2758 53),Z3829⟩,⟨⟨(R u65 Z851 65),(R Z5747 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2948 57),Z4505⟩,⟨⟨Z1302,(R (R Z6098 u64 64) u128 128),Z1302,Z1302⟩,⟨(R u106 Z2280 106),(R (R Z7836 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R (R Z3206 u94 94) u128 128),(R (R Z4853 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4868 u78 78) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1316,(R Z6122 u88 88),Z1316,Z1316⟩,⟨Z2293,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2293,Z2293⟩,(R Z3233 u64 64)⟩,⟨⟨(R u86 Z270 86),Z5405,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z6678 u47 47),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,Z2645,Z3603⟩,⟨⟨(R u68 Z580 68),(R Z5551 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1924,Z7077,Z1924,Z1924⟩,(R u117 Z2782 117),Z3840⟩,⟨⟨Z899,(R Z5792 u109 109),Z899,Z899⟩,⟨(R u106 Z2166 106),(R (R Z7460 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2973 121),(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4885 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1365,(R Z6248 u88 88),Z1365,Z1365⟩,(R (R (R Z2453 u79 79) u103 103) u109 109),Z3341⟩,⟨⟨(R u68 Z361 68),(R Z5430 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1750,(R Z6775 u46 46),Z1750,Z1750⟩,Z2683,Z3682⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z5572,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1968,(R Z7199 u47 47),Z1968,Z1968⟩,(R u117 Z2834 117),Z3881⟩,⟨⟨(R u4 Z986 4),(R Z5830 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2186 106),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3011 57),(R (R Z4791 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4901 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1444 u91 91),Z6326,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R Z2501 u128 128),Z3422⟩,⟨⟨(R u65 Z430 65),(R (R Z5484 u91 91) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1814 u103 103),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2716,Z3735⟩,⟨⟨(R Z676 u46 46),Z5674,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z2038,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2038,Z2038⟩,(R (R Z2910 u88 88) u128 128),(R Z4021 u78 78)⟩,⟨⟨(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u94 94),Z5857,(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u94 94),(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u94 94)⟩,⟨Z2233,(R (R Z7727 u46 46) u47 47),Z2233,Z2233⟩,Z3086,(R (R Z4810 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5354,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1510,Z6526,Z1510,Z1510⟩,Z2582,Z3550⟩,⟨⟨(R Z543 u91 91),(R Z5508 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z7008 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2739 117),Z3784⟩,⟨⟨(R u15 Z760 15),Z5702,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2077 u103 103),Z7365,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u121 Z2937 121),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R u57 Z1239 57),Z5986,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u42 42),(R (R Z7786 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4841 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4873 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1334,Z6150,Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3256⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5413,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1659,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1659,Z1659⟩,Z2659,Z3637⟩,⟨⟨(R u68 Z587 68),Z5556,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1948 u46 46),(R Z7125 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 (R u86 Z2786 86) 117),Z3860⟩,⟨⟨Z914,Z5807,Z914,Z914⟩,⟨(R u106 Z2173 106),(R (R Z7482 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2977 121),Z4664⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4889 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1398,(R Z6256 u94 94),Z1398,Z1398⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3355⟩,⟨⟨(R u68 Z373 68),(R Z5450 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1765,(R Z6789 u46 46),Z1765,Z1765⟩,Z2694,Z3691⟩,⟨⟨Z653,Z5579,Z653,Z653⟩,⟨Z1973,(R (R (R Z7256 u64 64) u94 94) u128 128),Z1973,Z1973⟩,(R u117 (R u87 Z2847 87) 117),Z3885⟩,⟨⟨(R u68 Z999 68),(R Z5835 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2191,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2191,Z2191⟩,(R u57 Z3015 57),(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5321 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1469,(R Z6402 u88 88),Z1469,Z1469⟩,Z2507,Z3456⟩,⟨⟨Z461,(R Z5490 u91 91),Z461,Z461⟩,⟨Z1818,(R Z6914 u47 47),Z1818,Z1818⟩,(R u53 Z2722 53),Z3741⟩,⟨⟨(R u15 Z710 15),Z5678,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2045,(R Z7304 u47 47),Z2045,Z2045⟩,(R u57 Z2918 57),(R Z4036 u78 78)⟩,⟨⟨(R u87 Z1174 87),Z5863,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2237,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2237,Z2237⟩,Z3093,(R (R Z4815 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5365 u103 103) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1553,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1553,Z1553⟩,Z2602,Z3575⟩,⟨⟨(R u4 Z548 4),Z5525,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1860 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2744 117),Z3791⟩,⟨⟨(R Z784 u32 32),Z5707,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z2081 u103 103),(R (R Z7376 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2941 121),(R Z4355 u91 91)⟩,⟨⟨(R u121 Z1270 121),Z6010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2272 106),(R (R Z7796 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3158,(R Z4845 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4877 u78 78) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1340 u94 94),Z6190,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2388,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z340 4),Z5417,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1698 65),(R (R Z6730 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,Z3644⟩,⟨⟨Z599,(R Z5562 u109 109),Z599,Z599⟩,⟨Z1954,(R (R Z7167 u46 46) u47 47),Z1954,Z1954⟩,Z2806,Z3873⟩,⟨⟨(R Z967 u91 91),Z5816,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2177 106),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2981 121),Z4699⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4893 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1418,Z6274,Z1418,Z1418⟩,Z2484,Z3375⟩,⟨⟨(R u1 Z392 1),(R (R Z5460 u91 91) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1782,(R Z6835 u46 46),Z1782,Z1782⟩,Z2701,Z3722⟩,⟨⟨Z658,Z5583,Z658,Z658⟩,⟨Z1984,(R (R Z7264 u64 64) u128 128),Z1984,Z1984⟩,(R Z2881 u64 64),(R Z3988 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z5840,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2215 u47 47),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3036 121),(R (R Z4799 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5328,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1473,Z6442,Z1473,Z1473⟩,(R u57 (R u53 Z2525 53) 57),Z3471⟩,⟨⟨(R u106 Z470 106),(R Z5496 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u4 Z1828 4),(R Z6943 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2728 53),Z3761⟩,⟨⟨(R u15 Z717 15),(R Z5685 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2056,(R (R (R Z7342 u64 64) u88 88) u128 128),Z2056,Z2056⟩,(R u57 Z2929 57),(R Z4043 u78 78)⟩,⟨⟨(R (R u87 (R Z1178 u85 85) 87) u88 88),Z5870,(R (R u87 (R Z1178 u85 85) 87) u88 88),(R (R u87 (R Z1178 u85 85) 87) u88 88)⟩,⟨Z2242,(R (R Z7759 u46 46) u94 94),Z2242,Z2242⟩,(R Z3100 u128 128),(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5386,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u15 Z1572 15),Z6634,(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2610,Z3585⟩,⟨⟨(R u4 Z557 4),Z5529,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1865,Z7038,Z1865,Z1865⟩,(R u53 Z2754 53),Z3823⟩,⟨⟨(R u1 Z814 1),(R (R Z5730 u103 103) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2100 57),(R (R Z7392 u46 46) u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2945 121),Z4477⟩,⟨⟨(R Z1282 u91 91),Z6030,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2276,(R (R Z7827 u46 46) u47 47),Z2276,Z2276⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4850 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4881 u78 78) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1358,Z6226,Z1358,Z1358⟩,(R (R Z2448 u103 103) u109 109),Z3327⟩,⟨⟨(R u4 Z347 4),(R Z5426 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1734 u42 42),(R (R Z6747 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2671,Z3671⟩,⟨⟨(R u15 Z615 15),Z5567,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1963,Z7179,Z1963,Z1963⟩,(R u53 Z2817 53),Z3877⟩,⟨⟨(R u4 Z978 4),(R Z5824 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2182 106),(R (R Z7587 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3001 57),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4897 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1432 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2491,Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5477 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1790,(R (R Z6855 u64 64) u128 128),Z1790,Z1790⟩,Z2710,Z3729⟩,⟨⟨Z666,(R Z5659 u103 103),Z666,Z666⟩,⟨Z2030,(R (R Z7282 u64 64) u128 128),Z2030,Z2030⟩,(R Z2906 u128 128),(R Z4015 u78 78)⟩,⟨⟨(R u86 Z1121 86),Z5850,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2225,(R (R Z7693 u46 46) u94 94),Z2225,Z2225⟩,Z3072,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5335,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z6492 u64 64) u88 88) u128 128),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3505⟩,⟨⟨Z493,(R Z5503 u91 91),Z493,Z493⟩,⟨(R u4 Z1837 4),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2735 53),Z3776⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5693,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z2071,(R Z7353 u94 94),Z2071,Z2071⟩,(R u121 Z2933 121),Z4291⟩,⟨⟨(R (R (R Z1204 u22 22) u23 23) u32 32),Z5962,(R (R (R Z1204 u22 22) u23 23) u32 32),(R (R (R Z1204 u22 22) u23 23) u32 32)⟩,⟨Z2261,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z2261,Z2261⟩,(R Z3104 u128 128),(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R Z249 u22 22),(R Z5395 u109 109),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u87 Z1594 87),(R Z6662 u47 47),(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2634,Z3593⟩,⟨⟨(R u4 Z564 4),(R Z5537 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1885 53),(R Z7064 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2759 53),Z3830⟩,⟨⟨Z864,(R Z5748 u103 103),Z864,Z864⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2950 57),(R Z4633 u109 109)⟩,⟨⟨Z1305,(R (R Z6100 u64 64) u128 128),Z1305,Z1305⟩,⟨(R u106 Z2282 106),(R (R Z7837 u46 46) u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R (R Z3208 u94 94) u128 128),(R (R Z4855 u78 78) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22435 ok22435)
