import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s35283 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 122057602613296) (lf 90117)) (node (lf 8412490009117514285188) (lf 9150566939844758159404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7583965263) (lf 1135033558256894048) (lf 7583965263) (lf 7583965263)) (node (lf 2056431) (lf 84671925010446) (lf 2056431) (lf 2056431))) (node (node (lf 1646725) (lf 1089543) (lf 127557845188696) (lf 1646725)) (node (lf 1062944631225090188) (lf 15301640288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 7674674278363839266836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 1026919677798285319) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 9150620987438333214772) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338139) (lf 1022425979412856888) (lf 6510338139) (lf 6510338139)) (node (lf 136905641107641) (lf 108861718052886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403094669) (lf 138546787385349) (lf 10403094669) (lf 10403094669)) (node (lf 15369543875) (lf 9298276008120105762874) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 81373255860236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 8191291205416773091360) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3391845) (lf 12751192124) (lf 1204359)) (node (lf 3288670247) (lf 119858847760436) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 9372081032898448162936) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 792711603769704462) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 138554572243056) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 15234973722) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 120956211920916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 126452897726518) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665754) (lf 136347495546934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604047) (lf 1859644) (lf 8523604047) (lf 8523604047)) (node (lf 2056379) (lf 8191075029336124031002) (lf 2056379) (lf 2056379))) (node (node (lf 2214780943) (lf 1135043453861691397) (lf 2214780943) (lf 2214780943)) (node (lf 1646665) (lf 138546787385422) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 8191093036038052151308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 7674674287159932289060) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3408241) (lf 118760007204926) (lf 1220741)) (node (lf 12416589993) (lf 16912449590) (lf 12416589993) (lf 12416589993)) (node (lf 14832836805) (lf 1044959917515800588) (lf 14832836805) (lf 14832836805)) (node (lf 7449927759) (lf 108861181181966) (lf 7449927759) (lf 7449927759))) (node (node (lf 9664848006) (lf 14362402902) (lf 9664848006) (lf 9664848006)) (node (lf 33538661720085) (lf 8855274923874838855732) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117012018962432152) (lf 1022408385884373028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16443547829) (lf 7674566193072293806102) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 119855693643854) (lf 2214797335) (lf 2214797335)) (node (lf 1423205656064114740) (lf 139646433230902) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 53332555735073) (lf 1022435876628267088) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544365527102) (lf 118757591285786) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613844508694) (lf 131952938975276) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14564270277) (lf 8855419057754612645974) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 108861046964236) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309881) (lf 127554355527716) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335877) (lf 3187075) (lf 118760544075846) (lf 335877)) (node (lf 33538393350181) (lf 15435874382) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106587159) (lf 1022421578950361108) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057660081) (lf 6125039689778361270292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940559) (lf 16912449541) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 8412697181293080428596) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1022431475763118118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783959) (lf 8191147084731138834454) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 1144031962022789206) (lf 12416458905) (lf 12416458905)) (node (lf 12752191648) (lf 8043744288718243676218) (lf 12752191648) (lf 12752191648)) (node (lf 107598678076771388835266596) (lf 15235514460) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 7674674284960909033504) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 1144008871808253996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7315628101) (lf 1135026961187078234) (lf 7315628101) (lf 7315628101)) (node (lf 893027) (lf 6493929531958414721038) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 127554489745446) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 972878680487854136) (lf 286727)) (node (lf 1368103) (lf 1080958476085887020) (lf 1368103) (lf 1368103)) (node (lf 7583965257) (lf 8855473108646722584676) (lf 7583965257) (lf 7583965257)) (node (lf 1859755) (lf 7010483402019495477262) (lf 1859755) (lf 1859755))) (node (node (lf 1384601) (lf 810742499852582956) (lf 1384601) (lf 1384601)) (node (lf 1369121227708629008) (lf 16912449632) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 118211661586583) (lf 15234940950) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 936830091722719252) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 1116991671687872519) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 9372026952319524274228) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701903) (lf 1044959920468590648) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521802424) (lf 114359276273686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832378005) (lf 1117018060839911524) (lf 14832378005) (lf 14832378005)) (node (lf 47834058006599) (lf 117654187327566) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 8191029985643268849676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 118757993938976) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3408231) (lf 13288128572) (lf 1335435)) (node (lf 3825541157) (lf 136351522422836) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 1022405085738827788) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 828740400788733966) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 12080685108) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 1022413883174158368) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131061) (lf 693636810013884438) (lf 8121131061) (lf 8121131061))) (node (node (lf 1482901) (lf 139646903238710) (lf 1482901) (lf 1482901)) (node (lf 105015911276699) (lf 1035945568885194806) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790294) (lf 1022425980218163268) (lf 139652943790294) (lf 139652943790294)) (node (lf 14020088513050675216444) (lf 7674638252865355120666) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6375612431) (lf 1144050653720461432) (lf 6375612431) (lf 6375612431)) (node (lf 7047028807) (lf 1117018059967332430) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 792710504258076684) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375413) (lf 882795691481989156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3506545) (lf 127556100358206) (lf 122887)) (node (lf 3020251171) (lf 119859250413626) (lf 3020251171) (lf 3020251171)) (node (lf 16443449493) (lf 1022401787338113038) (lf 16443449493) (lf 16443449493)) (node (lf 17114718439) (lf 114358739402766) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 1106016) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 98962489589812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961290) (lf 137999715631140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147479) (lf 87970996813846) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 126452897726542) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 1135033558256894006) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600452128) (lf 1130525566220091472) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140203773386943) (lf 127553684439066) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1297089471455625232) (lf 810742494550982700) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638143177) (lf 1080981565830070358) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 118756651761676) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473723) (lf 96768163708966) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335897) (lf 3416479) (lf 127556637229126) (lf 335897)) (node (lf 59927477723173) (lf 17046683726) (lf 59927477723173) (lf 59927477723173)) (node (lf 47834326425623) (lf 1130525562193559572) (lf 47834326425623) (lf 47834326425623)) (node (lf 8892402629997261095088) (lf 7969714097152671875092) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879587985) (lf 17046683653) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 9298140896832749518900) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 1044959919260631078) (lf 6510321755) (lf 6510321755)) (node (lf 66528305946681) (lf 7674674279463350894614) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 1117012562409111557) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 981886979791339578) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 16846143582) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326217) (lf 855771894291857440) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 837764095133827116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124504285802479628) (lf 9298185953719744233562) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 909387) (lf 7305586271203111387150) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 8560118009296671146032) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 107764488110136) (lf 286739)) (node (lf 10847144912192639614982) (lf 9298194935630231552044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16107839688) (lf 9298240002412830916708) (lf 16107839688) (lf 16107839688)) (node (lf 9224444023323630321834) (lf 8191075022739054264334) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 94567060324396) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 136354743648356) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 124804905009178) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023635) (lf 9932603412) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1135006071204577332) (lf 1220629) (lf 1220629)) (node (lf 136901614280857) (lf 981886979388424246) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451415) (lf 124807857881148) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056315) (lf 120956346138646) (lf 2056315) (lf 2056315))) (node (node (lf 120957017735316) (lf 1135032459483644004) (lf 120957017735316) (lf 120957017735316)) (node (lf 98531217821732469624815622) (lf 119853210615886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 6125039685380314759180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195173) (lf 127554087092256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3228009) (lf 14496235580) (lf 1597603)) (node (lf 7046897705) (lf 639030) (lf 7046897705) (lf 7046897705)) (node (lf 14430134419) (lf 1022418279878557708) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 999877188910546958) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940491) (lf 1105974) (lf 9731940491) (lf 9731940491)) (node (lf 837768498751226002) (lf 1035926877187260468) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691900407449987383320) (lf 1022425977802244128) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16980582645) (lf 8117261029244364079126) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 102263641866298) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 1026940568519524406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690051161) (lf 16845930564) (lf 53332690051161) (lf 53332690051161)) (node (lf 139105000128748) (lf 999883785980313626) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375563287) (lf 1144052852877934716) (lf 6375563287) (lf 6375563287)) (node (lf 5973352521) (lf 1135033558256894030) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 7674674273965792755724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 999889283538452516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171591) (lf 3506547) (lf 8560226106682844512324) (lf 1171591)) (node (lf 11611234467) (lf 131953878499386) (lf 11611234467) (lf 11611234467)) (node (lf 1098999269854691524) (lf 1022431474152505358) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13577312605488510992464) (lf 120955809267726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 15436128358) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 8043744285419708792884) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825607806998102042) (lf 1044959919126413348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800631) (lf 747680005542428694) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 136348502523982) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 1144050653250650166) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 16846028880) (lf 1876195) (lf 1876195)) (node (lf 1148555359906676926) (lf 7674593220167616217120) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2617548835) (lf 810742497369554988) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 8855464093750886432854) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244349) (lf 11140562982) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1106053) (lf 3539325) (lf 8191345275000580702288) (lf 1106053)) (node (lf 97318390292621) (lf 136353804124246) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038389123694614) (lf 1022401787874983958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974965) (lf 7674584206371291693076) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 98964972421172) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1135006070466150452) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 138000520937520) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466033208) (lf 936831191234347030) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 1144034161180262490) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 9298140900131284402234) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 6051171644292049518604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 8191210140623480274976) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499043) (lf 9371783753541599313964) (lf 99517413499043) (lf 99517413499043)) (node (lf 52232238784527) (lf 9298276025712291807322) (lf 52232238784527) (lf 52232238784527)) (node (lf 614443) (lf 82472901722126) (lf 614443) (lf 614443)) (node (lf 3440975) (lf 104465416306736) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 118759604551736) (lf 1204357)) (node (lf 126455112851590) (lf 9372080991117006307372) (lf 126455112851590) (lf 126455112851590)) (node (lf 131955422724240) (lf 9372026979807314968678) (lf 131955422724240) (lf 131955422724240)) (node (lf 925805) (lf 90169483231246) (lf 925805) (lf 925805))) (node (node (lf 9597722763) (lf 1026915282100977708) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 136354877866086) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 1022431474957811738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 107762072190996) (lf 2056371) (lf 2056371))) (node (node (lf 1243022085866012676) (lf 117656804573238) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1531963) (lf 1144016568389681206) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 138003473989692) (lf 8523604059) (lf 8523604059)) (node (lf 1007675) (lf 7010483408616565243930) (lf 1007675) (lf 1007675))) (node (node (lf 2214813719) (lf 1135033558995271782) (lf 2214813719) (lf 2214813719)) (node (lf 963880284776317062) (lf 1135026961187029070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243941) (lf 87970325725196) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 6789194542823244169252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3391851) (lf 15570108476) (lf 172037)) (node (lf 15637749927) (lf 15301640246) (lf 15637749927) (lf 15637749927)) (node (lf 14564352197) (lf 1022435872064864268) (lf 14564352197) (lf 14564352197)) (node (lf 7584211047) (lf 104463134605326) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 12483354682) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 7896044232040197341236) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 1022439171941974048) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549861) (lf 6789122477532624715798) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 1080966174210916410) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 1135026961187029046) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018337) (lf 1022439174492110918) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089087) (lf 104463939911706) (lf 2089087) (lf 2089087))) (node (node (lf 4228046863) (lf 117659287601196) (lf 4228046863) (lf 4228046863)) (node (lf 14027399367) (lf 1144050653250650190) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 7674701295563557027852) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178809) (lf 114360215797796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 139271) (lf 3408249) (lf 120959433146436) (lf 139271)) (node (lf 12550758539) (lf 14362001486) (lf 12550758539) (lf 12550758539)) (node (lf 1098999269451923604) (lf 1022407285298987028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507192074417) (lf 7969669061156398088212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219409) (lf 16107044871) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319124) (lf 9150548929844295155764) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066907) (lf 1022418281623388198) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114800375) (lf 7969741119849947774998) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 117656670437462) (lf 14563877015) (lf 14563877015)) (node (lf 12819243169) (lf 1080966172667134010) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 1044959922616074328) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 8191147090228696973344) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 837764092583657516) (lf 12013838499) (lf 12013838499)) (node (lf 119860392116362) (lf 9372062999808240975958) (lf 119860392116362) (lf 119860392116362)) (node (lf 9150634525732254580904) (lf 81373390077966) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3441023) (lf 127557308317776) (lf 1646727)) (node (lf 792728653582860428) (lf 131956025983066) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 124804636573718) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 91269397528596) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 981883680853491717) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 9150611980239078457396) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 16845766704) (lf 1826911) (lf 1826911)) (node (lf 136905775456441) (lf 8191210135125922136086) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983751221386) (lf 126450683084805) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6778593349) (lf 1135009369001033786) (lf 6778593349) (lf 6778593349)) (node (lf 9003074083391570215076) (lf 78074720927756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227925) (lf 107762877497376) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 963864884700430380) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929465358) (lf 1080989262411497568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056429) (lf 7231817309306648477710) (lf 2056429) (lf 2056429)) (node (lf 3408215) (lf 8560262124484747264048) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 127555160834096) (lf 155653)) (node (lf 8412526037914533249156) (lf 9298140892434703007788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465169) (lf 1135039055815114848) (lf 5436465169) (lf 5436465169)) (node (lf 1958091) (lf 6125039686479826386958) (lf 1958091) (lf 1958091))) (node (node (lf 1253521) (lf 9060139013) (lf 122060555403356) (lf 1253521)) (node (lf 1062946280693858444) (lf 15435874400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415255) (lf 1022438071759241238) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 7969822183543728963604) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1026919680147488820) (lf 14161191059) (lf 14161191059)) (node (lf 94300641405253634983526424) (lf 9298194940028278063156) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690001999) (lf 1022431476971077688) (lf 53332690001999) (lf 53332690001999)) (node (lf 136904835801273) (lf 7969930271034297679894) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14832328853) (lf 138547525812320) (lf 14832328853) (lf 14832328853)) (node (lf 15369576645) (lf 9372062984415078187066) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777095) (lf 6051207673089068548108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211543) (lf 8560226086891635212320) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3424613) (lf 936856480001851452) (lf 1335431)) (node (lf 3825541159) (lf 12080382004) (lf 3825541159) (lf 3825541159)) (node (lf 6107586579) (lf 124805308178464) (lf 6107586579) (lf 6107586579)) (node (lf 1024109) (lf 7674638246268285353998) (lf 1024109) (lf 1024109))) (node (node (lf 11476787339) (lf 1135001673158066220) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 139654083887216) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 16845586458) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 122055723565076) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 136348368306230) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 138546787237942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612375) (lf 2056252) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 87971265249306) (lf 2072701) (lf 2072701))) (node (node (lf 4228128791) (lf 1135043454465704056) (lf 4228128791) (lf 4228128791)) (node (lf 4899528773) (lf 139646433230926) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 90169349013516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244337) (lf 8117396144929766834212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3441009) (lf 120959030493246) (lf 1351813)) (node (lf 15637815465) (lf 17046683702) (lf 15637815465) (lf 15637815465)) (node (lf 14832836757) (lf 15234859020) (lf 14832836757) (lf 14832836757)) (node (lf 8523735119) (lf 7969930266636251168782) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597698182) (lf 14630821978) (lf 9597698182) (lf 9597698182)) (node (lf 64325524299797) (lf 9297996781644673400884) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 1022413883442593828) (lf 1794139) (lf 1794139)) (node (lf 2007221) (lf 7969714098252183502870) (lf 2007221) (lf 2007221))) (node (node (lf 3825410071) (lf 119855827861582) (lf 3825410071) (lf 3825410071)) (node (lf 1423205656064114732) (lf 1117018059967332406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332287299617) (lf 1022438075651555408) (lf 53332287299617) (lf 53332287299617)) (node (lf 115457101795695841518534718) (lf 8191345245313766752282) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1318945) (lf 136350985551916) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 9150566962934502342742) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 8191291194421656813580) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 6789194543922755797030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204817) (lf 3219847) (lf 8191345269503022563398) (lf 204817)) (node (lf 26941055082509) (lf 16107044942) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 1022425976996937748) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506789224625) (lf 6789122476433113088020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 16912523388) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 8486484157588052852788) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 1022435873809694758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 8560081966206000955414) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 119855693693018) (lf 14563942553) (lf 14563942553)) (node (lf 12752126112) (lf 963872581281824826) (lf 12752126112) (lf 12752126112)) (node (lf 134706081112293) (lf 16846127196) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227913) (lf 7969822190140798730272) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 837764093925867564) (lf 1351717) (lf 1351717)) (node (lf 6241689613) (lf 1144034160576036954) (lf 6241689613) (lf 6241689613)) (node (lf 893003) (lf 675618013457858574) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 828759092486406192) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 990893079265771576) (lf 548871)) (node (lf 10846928731713944436742) (lf 1135001672419639340) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7584096337) (lf 9150621013826612281444) (lf 7584096337) (lf 7584096337)) (node (lf 2056395) (lf 7231844330904412749838) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 810742499986800684) (lf 1646745) (lf 1646745)) (node (lf 1369155862660448272) (lf 17046683744) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 135804653068487) (lf 16845553686) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007219) (lf 972858889278554132) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1135006070465789957) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 9298276004821570879540) (lf 12416622745) (lf 12416622745)) (node (lf 6510338127) (lf 15235219512) (lf 6510338127) (lf 6510338127)) (node (lf 9187586568371679461560) (lf 8560262110191096102934) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832377997) (lf 1117018059967332359) (lf 14832377997) (lf 14832377997)) (node (lf 56630687948871) (lf 1080981565829988430) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 82472767504396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211553) (lf 8191345248612301635616) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3424615) (lf 999913472794427452) (lf 1597579)) (node (lf 7046766629) (lf 138550545711156) (lf 7046766629) (lf 7046766629)) (node (lf 1728659) (lf 1022407284762116108) (lf 1728659) (lf 1728659)) (node (lf 16980517101) (lf 7674674275065304383502) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 12080021511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 837768490630168628) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 1022418281220735008) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566565) (lf 7010456384819777716246) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 139647037456438) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1117010363385823286) (lf 105015911211163) (lf 105015911211163)) (node (lf 17047478490) (lf 1022431477776384068) (lf 17047478490) (lf 17047478490)) (node (lf 14020088513050138345532) (lf 96767358402586) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6375858209) (lf 1144050653250650119) (lf 6375858209) (lf 6375858209)) (node (lf 5436416069) (lf 1135032458745249870) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 8191147079233580695564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 936838887815741476) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359091) (lf 108864805060676) (lf 188423)) (node (lf 3959791659) (lf 12483035194) (lf 3959791659) (lf 3959791659)) (node (lf 16443482309) (lf 1022405085873045518) (lf 16443482309) (lf 16443482309)) (node (lf 139654084813030) (lf 8191327224318187470862) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 3288473615) (lf 15301910628) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 1080962874132250676) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961242) (lf 1022425978070679588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 738672806287671318) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893717) (lf 131950321729614) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1144040757645852726) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738332016672) (lf 1044959922079203408) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1148555360443678942) (lf 90170691190816) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319065) (lf 810742496161595436) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 1135024762163822678) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 8191345237617185357836) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 828753594928267302) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598041) (lf 3441021) (lf 8191327260602071187536) (lf 598041)) (node (lf 90673421238059478307651620) (lf 119861129461846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232641372183) (lf 1044959918052671508) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 8191075026037589147668) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027071633) (lf 17046741118) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 9371927873127721943092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 15235072038) (lf 68725987057755) (lf 68725987057755)) (node (lf 66527500640313) (lf 8191183113528157863958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 1117012562409111559) (lf 6107389979) (lf 6107389979)) (node (lf 5570601027) (lf 8412697184591615311930) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644005) (lf 15571116136) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 999887084515196960) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 8412553061706957799468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285802430476) (lf 9298194960918998990938) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 909355) (lf 7674521152677973508110) (lf 909355) (lf 909355)) (node (lf 3457357) (lf 101166881374256) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 108863999754296) (lf 548883)) (node (lf 92370185240710) (lf 9298239971626505338924) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027391120) (lf 9372026978707803340900) (lf 14027391120) (lf 14027391120)) (node (lf 1941613) (lf 87970459942926) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 981879285692973100) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 138553766936676) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 137999044542490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 7674701299961603538964) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 1144013270325116980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622825) (lf 102261024309302) (lf 16711622825) (lf 16711622825)) (node (lf 6376087639) (lf 124808529051708) (lf 6376087639) (lf 6376087639)) (node (lf 1024123) (lf 122055857782806) (lf 1024123) (lf 1024123))) (node (node (lf 120957017735308) (lf 1144039658738401380) (lf 120957017735308) (lf 120957017735308)) (node (lf 118210990497987) (lf 1035947767908483150) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 6493974566855176880140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 747687702123823140) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 999920069864292412) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 14362001462) (lf 11342766245) (lf 11342766245)) (node (lf 14698569923) (lf 124803965485068) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 9529950222) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 12482723845) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 1135006070465806388) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1022431475360464928) (lf 14564384969) (lf 14564384969)) (node (lf 16712114405) (lf 8191048005539336503318) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517546404981246148614) (lf 1026922978548154426) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 1035947767908483126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690051153) (lf 1022431477910601798) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105000128732) (lf 10335256602) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 4228079631) (lf 98967589650476) (lf 4228079631) (lf 4228079631)) (node (lf 7047094345) (lf 1135039055815114830) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487591464) (lf 101164465455116) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 11006345252) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3539315) (lf 114362363281476) (lf 1237127)) (node (lf 12550774955) (lf 136351925076026) (lf 12550774955) (lf 12550774955)) (node (lf 990910679371776148) (lf 15234875406) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13577312605488510992432) (lf 122055320911886) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 15436144742) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 963869282746941492) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350227) (lf 15235055652) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 7231871356900223533078) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 138547525812302) (lf 10268893333) (lf 10268893333)) (node (lf 17047216314) (lf 1144052852273938486) (lf 17047216314) (lf 17047216314)) (node (lf 1892579) (lf 1022438076188426328) (lf 1892579) (lf 1892579)) (node (lf 9408965512754617893054) (lf 8560036935707285307424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2886000675) (lf 8412526040109193527340) (lf 2886000675) (lf 2886000675)) (node (lf 6107521091) (lf 9298194958719975735382) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579048063176) (lf 5534689832924518449166) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277117) (lf 104464745218086) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1187975) (lf 3359103) (lf 8560280156475442823248) (lf 1187975)) (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 1022405086409916438) (lf 122610110882003) (lf 122610110882003)) (node (lf 958563) (lf 8117306064141126238228) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 98965106638900) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 1144013269855109172) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810651) (lf 1022431476434206768) (lf 1810651) (lf 1810651)) (node (lf 113643491687329514818043960) (lf 999881586957058070) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111115) (lf 125351037239301) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 6493893502061884063756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 104464342564896) (lf 3326221) (lf 3326221))) (node (node (lf 125905692565667) (lf 94564443078700) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232104501263) (lf 9372063002007264231514) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 5903651735997144842254) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457359) (lf 107763951239216) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 120958627840056) (lf 1335429)) (node (lf 126455045701766) (lf 12080037940) (lf 126455045701766) (lf 126455045701766)) (node (lf 131955422724240) (lf 9372063008604333998182) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194605) (lf 7305658328797149446158) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 1035922481355735084) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 138553901154406) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 1022435873004388378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 108861583835156) (lf 1859795) (lf 1859795))) (node (node (lf 1243022086067363844) (lf 119855827861558) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638710399003) (lf 119852807864374) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364418639) (lf 124809468690492) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072827) (lf 7231844337501482516506) (lf 2072827) (lf 2072827))) (node (node (lf 2214813711) (lf 1144040758250029158) (lf 2214813711) (lf 2214813711)) (node (lf 1035937878814244998) (lf 1144034160575987790) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755045) (lf 6789140486433576091660) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309863) (lf 8191147092427720228900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3457387) (lf 8560181067388035842110) (lf 303109)) (node (lf 11879653541) (lf 15435874358) (lf 11879653541) (lf 11879653541)) (node (lf 14564352149) (lf 1022438071088152588) (lf 14564352149) (lf 14564352149)) (node (lf 8523751535) (lf 7674728318260832927758) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301739535) (lf 1089614) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 8043618184630142189620) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 1044959918857977888) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072821) (lf 720658407778156566) (lf 2072821) (lf 2072821))) (node (node (lf 117657945956486) (lf 1135009369605242938) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570860077) (lf 1144034160575987766) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 1044959921408114758) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902529118) (lf 7969930273233320935450) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375530511) (lf 119858310889516) (lf 6375530511) (lf 6375530511)) (node (lf 14564270279) (lf 1144052852273938510) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 104463000387596) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211577) (lf 118758262374436) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204807) (lf 3424633) (lf 122058944790596) (lf 204807)) (node (lf 837764100167843978) (lf 14630469710) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1098999269854576788) (lf 1022408384810631188) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507191877809) (lf 8191029990041315360788) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956877) (lf 16107233392) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 9298122882434240004148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 124805710315558) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130791) (lf 91269531746326) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 117656804655190) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 1116994970222968890) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 15235481688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 96767761055776) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 981879282806997036) (lf 11476983971) (lf 11476983971)) (node (lf 6241787973) (lf 9372081014206750490710) (lf 6241787973) (lf 6241787973)) (node (lf 9150666052579047833768) (lf 5682272792713718054926) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 118758396592166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3473791) (lf 8560280160873489334360) (lf 1187973)) (node (lf 1062946280693907620) (lf 136354072559706) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653084887) (lf 137998776107030) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 8191147083631627206676) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 98964972765236) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 9298185932829023305780) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 101161714024504) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775325369) (lf 104463671476246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805797013) (lf 126452897726560) (lf 10805797013) (lf 10805797013)) (node (lf 11953940559313576148996) (lf 1144016568389992506) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 5903624713299868942348) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7674737335355692335136) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 9298122878036193493036) (lf 125906229469349) (lf 125906229469349)) (node (lf 100949364644899552838074382) (lf 1135032458745249888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 7674539167076483022862) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 118759067680816) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3293529) (lf 882806686598266936) (lf 90119)) (node (lf 8412526040113556504708) (lf 1026915279752134700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192783) (lf 1144046255204073568) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958059) (lf 6493974567954688507918) (lf 1958059) (lf 1958059))) (node (node (lf 1384593) (lf 11543814188) (lf 127558113624156) (lf 1384593)) (node (lf 1450033) (lf 16107044960) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1022439171270885398) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8117396136133673811988) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289750265880) (lf 9150666023434607001652) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825498701911) (lf 1022435875017654328) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933528) (lf 8117504223624242528278) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14832328845) (lf 139647037456480) (lf 14832328845) (lf 14832328845)) (node (lf 1026930679425286276) (lf 9372080998813587701818) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 6124994649384040972300) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227927) (lf 114359947362336) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3457381) (lf 13153894460) (lf 1597575)) (node (lf 7046766631) (lf 126455917625396) (lf 7046766631) (lf 7046766631)) (node (lf 1761491) (lf 1022395190134030348) (lf 1761491) (lf 1761491)) (node (lf 8389500973) (lf 8191147080333092323342) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 1144008872278605868) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1022407286104293408) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 127553281785876) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253525) (lf 138546787041287) (lf 1253525) (lf 1253525)) (node (lf 94905178115550791936065562) (lf 981902372551442486) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139652943790294) (lf 15235268670) (lf 139652943790294) (lf 139652943790294)) (node (lf 14020088513050675347548) (lf 90170288537626) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375612439) (lf 1135043453861691399) (lf 6375612439) (lf 6375612439)) (node (lf 5436416071) (lf 1035953265466703950) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 91268860657676) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260721) (lf 101166076067876) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3457393) (lf 8560289153779092930622) (lf 1613957)) (node (lf 15637881001) (lf 12482887738) (lf 15637881001) (lf 15637881001)) (node (lf 16443449541) (lf 16845471756) (lf 16443449541) (lf 16443449541)) (node (lf 16175194343) (lf 8117504219226196017166) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 9371783757939645825076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909905947) (lf 1022418281489170468) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523817079) (lf 8117288050842128351254) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 9060483150) (lf 5972893719) (lf 5972893719)) (node (lf 11658900734477227950124) (lf 1144039658134208566) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 12986944728738600517712) (lf 999913473130086480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310388927) (lf 120956614574106) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509830169) (lf 138550008840236) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 9298140915524447191126) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803301) (lf 8560226075896518934540) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 8191147093527231856678) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335889) (lf 3375485) (lf 120959567364166) (lf 335889)) (node (lf 33538393350157) (lf 16643981390) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775720983) (lf 1022431474555158548) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587536) (lf 7231844334202947633172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879456909) (lf 16912449543) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 8855419039062914973748) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 1022438072832983078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1144050661371723990) (lf 96767089967126) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14564139161) (lf 119855827910746) (lf 14564139161) (lf 14564139161)) (node (lf 104465954111648) (lf 8855401027962940342330) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132933) (lf 1044959923018727518) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260681) (lf 8560118000500578123808) (lf 3260681) (lf 3260681))) (node (node (lf 29140078338083) (lf 7896044227642150830124) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124504285802479684) (lf 8855464095949909688410) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 892971) (lf 7010438366023221690382) (lf 892971) (lf 892971)) (node (lf 3227975) (lf 7969822198936891752496) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 12348522552) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1144008871808598060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965201) (lf 9298194966416557129828) (lf 7583965201) (lf 7583965201)) (node (lf 2056363) (lf 7674566188674247294990) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 837764097616855084) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 126459138850916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 1022405086678351898) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 990873288056471572) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1135006071070359604) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 9372062981116543303732) (lf 16711622837) (lf 16711622837)) (node (lf 8523620447) (lf 16845832248) (lf 8523620447) (lf 8523620447)) (node (lf 1121531562716496056) (lf 118757322850326) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14832279693) (lf 1117018060974129252) (lf 14832279693) (lf 14832279693)) (node (lf 98530627489893313900199942) (lf 1135024762163740750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 7674539165976971395084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244321) (lf 120957017227296) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3457383) (lf 13959299132) (lf 1335443)) (node (lf 3825606697) (lf 139650057355316) (lf 3825606697) (lf 3825606697)) (node (lf 14698602707) (lf 1022408384273760268) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 101164599672846) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 981883680853508148) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 124805307662368) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566517) (lf 7231817313704694988822) (lf 8389566517) (lf 8389566517))) (node (node (lf 3691192343) (lf 102261024309253) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 1135024762163740726) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17047478486) (lf 1044959921273897028) (lf 17047478486) (lf 17047478486)) (node (lf 114852565098911132447113276) (lf 101165404979226) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1812127759) (lf 1144050653854679160) (lf 1812127759) (lf 1812127759)) (node (lf 5973286981) (lf 1080990361923141710) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 96766418878476) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 972867685371576356) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3391859) (lf 7969930296323065118788) (lf 319495)) (node (lf 3020251147) (lf 125356808634426) (lf 3020251147) (lf 3020251147)) (node (lf 14832672917) (lf 1022425976594284558) (lf 14832672917) (lf 14832672917)) (node (lf 1974385) (lf 118756785979406) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 15301927012) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1135006070466002996) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 1022435873675477028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 90170020102166) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 131950455947342) (lf 3825475609) (lf 3825475609)) (node (lf 8523341883) (lf 1135039055815114806) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 13959454800) (lf 827491) (lf 827491)) (node (lf 1148555360443678910) (lf 6789149504627947126816) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1319057) (lf 7896017206044386557996) (lf 1319057) (lf 1319057)) (node (lf 647243) (lf 1144031961552781398) (lf 647243) (lf 647243)) (node (lf 136904835899561) (lf 120955675049996) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522875) (lf 8560118003799113007142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598057) (lf 3473789) (lf 8560262142076933308496) (lf 598057)) (node (lf 90673421238057828838834188) (lf 14362083414) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 15234924564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367650955440) (lf 87970862596116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027202705) (lf 17046683655) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 1026919677798645812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 16845684774) (lf 8389369947) (lf 8389369947)) (node (lf 13872496543863466164312) (lf 101165136543766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 1117012563415990362) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 16846225512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 10737909792) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 9150422824656682041388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232238784583) (lf 9298239996915272777818) (lf 52232238784583) (lf 52232238784583)) (node (lf 811083) (lf 8117243010447808053262) (lf 811083) (lf 811083)) (node (lf 3490125) (lf 999895880608219184) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 8191291218610912624696) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 9298276000423524368428) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131955422724240) (lf 9372063007504822370404) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194661) (lf 6493992582353198022670) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 94566926254124) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 139653278580836) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 1022421579353014298) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056419) (lf 104463537258516) (lf 2056419) (lf 2056419))) (node (node (lf 1243006692703223812) (lf 102263507337270) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 1116994970222805046) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 124809065988156) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040507) (lf 127553416003606) (lf 1040507) (lf 1040507))) (node (node (lf 120956615032972) (lf 1080990363466727526) (lf 120956615032972) (lf 120956615032972)) (node (lf 127008023060679) (lf 1080983764853276750) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 6789122472035066576908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 7674593222366639472676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3309929) (lf 14764703804) (lf 1089541)) (node (lf 11879653543) (lf 14630469686) (lf 11879653543) (lf 11879653543)) (node (lf 14698569875) (lf 1022425976460066828) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399366828) (lf 7674701296663068655630) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11611021453) (lf 12483338298) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834789) (lf 1144013269854765108) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711885015) (lf 1022435873407041568) (lf 16711885015) (lf 16711885015)) (node (lf 2040053) (lf 84672461881366) (lf 2040053) (lf 2040053))) (node (node (lf 83573018345606) (lf 1026922978682372154) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227823600260169882) (lf 1080983764853276726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690051105) (lf 1022435875957178438) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105000063196) (lf 7674701303260138422298) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6375563279) (lf 11543167020) (lf 6375563279) (lf 6375563279)) (node (lf 7047159881) (lf 1144046255204073550) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 999876089398919180) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424567) (lf 104464611000356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3252619) (lf 8560262135479863541828) (lf 1368199)) (node (lf 11611234443) (lf 138550948364346) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269854691476) (lf 16845488142) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13577312605488510795824) (lf 127552879132686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 16107044869) (lf 3288604689) (lf 3288604689)) (node (lf 828761849185206420) (lf 8412679166894570913844) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350219) (lf 16845668388) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 139647037456462) (lf 10805780631) (lf 10805780631)) (node (lf 12819308721) (lf 963872580610670650) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 999917871176597592) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 91270202834976) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 9297969755648862617644) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 9372026971011221946454) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579048063144) (lf 7674512145478718750734) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309885) (lf 108862791794726) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1253511) (lf 3383707) (lf 120960238452816) (lf 1253511)) (node (lf 130304007577765) (lf 14630518874) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441748167) (lf 1022408384944848918) (lf 119311441748167) (lf 119311441748167)) (node (lf 958547) (lf 8191093040436098662420) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 837768495663366196) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 8486529193584326639668) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 1044959919931719728) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543862660726840) (lf 10066821142) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14698373275) (lf 125353251864672) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1026922976333529146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 639588116927201292) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178773) (lf 7674728328156437577760) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 1135001672419491884) (lf 125906229436579) (lf 125906229436579)) (node (lf 100949364644900102929465414) (lf 9372081016405773746266) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 6493947546356924235790) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 108863462883376) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 122058139484216) (lf 1597573)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 9372081023002843512934) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 7674593210272011567118) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 1116987274514333740) (lf 11476770955) (lf 11476770955)) (node (lf 1080961228892078224) (lf 139653412798566) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798001593970114710) (lf 1130525562596212762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 114359142055956) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 6442893319) (lf 12147925139) (lf 12147925139)) (node (lf 33539064422427) (lf 6443089974) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376054863) (lf 138003608223804) (lf 6376054863) (lf 6376054863)) (node (lf 2089211) (lf 7674566195271317061658) (lf 2089211) (lf 2089211))) (node (node (lf 4228128795) (lf 1135039056553410672) (lf 4228128795) (lf 4228128795)) (node (lf 8486466154191170060422) (lf 125351037239374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 738667308729532428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 96768029491236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 565253) (lf 3285391) (lf 108864402407486) (lf 565253)) (node (lf 12416524453) (lf 16107044918) (lf 12416524453) (lf 12416524453)) (node (lf 14832787653) (lf 1022439170599796748) (lf 14832787653) (lf 14832787653)) (node (lf 7584211023) (lf 107761669537806) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 1105998) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286613) (lf 837768493180338228) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885001) (lf 15235022880) (lf 16711885001) (lf 16711885001)) (node (lf 16980549813) (lf 7010483406417541988374) (lf 16980549813) (lf 16980549813))) (node (node (lf 117657878806662) (lf 1135009369739460666) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570810925) (lf 131948912312374) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800657) (lf 15235334214) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529086) (lf 8191291202118238208026) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858199) (lf 11543511084) (lf 6375858199) (lf 6375858199)) (node (lf 15638012103) (lf 981902372954128470) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 8191237151226128269324) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227961) (lf 120957285662756) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335879) (lf 3449251) (lf 127556503011396) (lf 335879)) (node (lf 1417261) (lf 786510) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 82473304375316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715087) (lf 16644087928) (lf 10805715087) (lf 10805715087)) (node (lf 1098977826827436180) (lf 9371909858729212428340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 1022424878693253158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 7674638250666331865110) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393365) (lf 1035945571099918422) (lf 12416393365) (lf 12416393365)) (node (lf 104465954111648) (lf 1135009369000886330) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076773038304280644) (lf 16846094424) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 828750296393383968) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 94564442882092) (lf 12013854883) (lf 12013854883)) (node (lf 5436383245) (lf 1026940568519573594) (lf 5436383245) (lf 5436383245)) (node (lf 9150666052578913616040) (lf 5903633721598635327502) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227973) (lf 8191345251910836518950) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3506559) (lf 120960775323736) (lf 1253509)) (node (lf 8707655931444491223180) (lf 138553095848026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 1022425977131155478) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 96766955749396) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 98965106982964) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 9371972909123995729972) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034767) (lf 124806918275128) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905641238745) (lf 8191237156723686408214) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805797005) (lf 131950321729632) (lf 10805797005) (lf 10805797005)) (node (lf 13490495683) (lf 9150611983537613340730) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 108862389141536) (lf 3293461) (lf 3293461))) (node (node (lf 125906229502117) (lf 981879283209945132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 1144039658134208608) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 8117261024846317568014) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 8191345257408394657840) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 936849882932019256) (lf 155655)) (node (lf 8412526040113757855876) (lf 1035922479141093420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 53331750412305) (lf 1144052852273938528) (lf 53331750412305) (lf 53331750412305)) (node (lf 1859787) (lf 720654009731645454) (lf 1859787) (lf 1859787))) (node (node (lf 1646737) (lf 11543830572) (lf 127558247841886) (lf 1646737)) (node (lf 62125695672337) (lf 16643981408) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 1044959918186889238) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 101165002326036) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1116991672560844852) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289616048152) (lf 9298239976024551850036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338135) (lf 1130525564609478712) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933496) (lf 8191291199919214952470) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 1630279) (lf 981902372551442510) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 7674521151578461880332) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522847) (lf 8560262115688654241824) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3359079) (lf 999907975236206652) (lf 1204363)) (node (lf 3288670245) (lf 131953475846196) (lf 3288670245) (lf 3288670245)) (node (lf 1794259) (lf 1022398488668962828) (lf 1794259) (lf 1794259)) (node (lf 892973) (lf 96766553096206) (lf 892973) (lf 892973))) (node (node (lf 11476885643) (lf 12080021509) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1022408385615937568) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131109) (lf 5903651740395191353366) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957909) (lf 138547525812278) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124557991190806554) (lf 117654187327542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967062742) (lf 16845881406) (lf 14967062742) (lf 14967062742)) (node (lf 14020088513050675347516) (lf 91269800181786) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128783) (lf 1135043454599921784) (lf 4228128783) (lf 4228128783)) (node (lf 5973286983) (lf 1080989262411497550) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 6789194529629104635916) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309873) (lf 855774093315112996) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3482023) (lf 122058542137406) (lf 1105927)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 14564237461) (lf 1022399588314824718) (lf 14564237461) (lf 14564237461)) (node (lf 17114734831) (lf 8191291195521168441358) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1089632) (lf 1140973581) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 981883680853704756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 50033349713947) (lf 124805576097828) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 125353386082382) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 1117019159478976566) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 1022439175163199568) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 140204310257855) (lf 122056126218266) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6509830161) (lf 139649520484396) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 9371927891819419615318) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 114358605185036) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 8560081975002093977638) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598033) (lf 3391869) (lf 122059079008326) (lf 598033)) (node (lf 33538124849165) (lf 16912449614) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 1022435872601735188) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 7674566191972782178324) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14026940557) (lf 16912539772) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 9150566944242804670516) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 1130525563401519142) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 828744798835245078) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576596) (lf 1080983766396960858) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12349472928) (lf 9298122885732774887482) (lf 12349472928) (lf 12349472928)) (node (lf 130307766132901) (lf 15235530846) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 101165807632416) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249052440094292082700) (lf 9150612001129799385178) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 909411) (lf 7231799294908138962958) (lf 909411) (lf 909411)) (node (lf 3342663) (lf 8191183127821809025072) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 104465953177656) (lf 286731)) (node (lf 10847144912192706764806) (lf 9298185928430976794668) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192721) (lf 9371981942711529554020) (lf 62128917192721) (lf 62128917192721)) (node (lf 1663147) (lf 8117288046444081840142) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 94566926106668) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 131956697071716) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 1022418280818081818) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023651) (lf 999880487445430292) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1135006070465789959) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 9372080995515052818484) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909938767) (lf 124807723647036) (lf 52232909938767) (lf 52232909938767)) (node (lf 1121530463204868280) (lf 8191345243114743496726) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 87971266199692) (lf 1135032459349426276) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217785703672605851654) (lf 1144031961552699470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 84671790792716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277089) (lf 122056528871456) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3506535) (lf 999917870841004092) (lf 1597587)) (node (lf 7046832169) (lf 12482723894) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 16980484325) (lf 936826793187835918) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 1089590) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 98962489393204) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 1022424878290599968) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564533) (lf 7674539171474529533974) (lf 7852564533) (lf 7852564533))) (node (node (lf 3691175955) (lf 102261024309255) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078618) (lf 119853210615862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139652943790294) (lf 15235317828) (lf 139652943790294) (lf 139652943790294)) (node (lf 1139548161054703836) (lf 855768595756974106) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228079639) (lf 1144052852743716988) (lf 4228079639) (lf 4228079639)) (node (lf 7047028805) (lf 1117019159478976590) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 828739301277106188) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522869) (lf 990882084149493796) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3424627) (lf 8191291225207982391364) (lf 581639)) (node (lf 3959775243) (lf 126456320278586) (lf 3959775243) (lf 3959775243)) (node (lf 16443285653) (lf 936826794463068174) (lf 16443285653) (lf 16443285653)) (node (lf 62129454063665) (lf 8191345238716696985614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 15435874309) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1144013269854961716) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584816600607743361050) (lf 1022439172210409508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800663) (lf 6494001593950499291158) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 136347495546887) (lf 5972959257) (lf 5972959257)) (node (lf 8523341879) (lf 1135043453861691446) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 15235416144) (lf 843875) (lf 843875)) (node (lf 1148555360443547838) (lf 7231871362397781671968) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 745547) (lf 8486529212276024311894) (lf 745547) (lf 745547)) (node (lf 136905372803273) (lf 122055186694156) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195197) (lf 101166210285606) (lf 3195197) (lf 3195197)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 118761215164496) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 131955757547606) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 16845537300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085497268139327664) (lf 7231862348601457147924) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7674638256168252850316) (lf 17046757502) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 1080962874132398132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389402717) (lf 124806381404208) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 855766396733718550) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111123) (lf 1135026961925505114) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 9150566947541339553850) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414894044227608580) (lf 9297996777246626889772) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535523106831) (lf 9372026973210245202010) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 8191029986742780477454) (lf 811051) (lf 811051)) (node (lf 3408207) (lf 11811651632) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 114361557975096) (lf 1138821)) (node (lf 1035920284480454790) (lf 9372062976718496792620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16107839632) (lf 9372081021903331885156) (lf 16107839632) (lf 16107839632)) (node (lf 8389533805) (lf 738668408241160206) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 94567060471852) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833297) (lf 131956831289446) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 1022425977399590938) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 7674728321559367811092) (lf 2056403) (lf 2056403))) (node (node (lf 10182836929063844724740) (lf 9060335670) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 1135009369000722486) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6376087631) (lf 124809334456380) (lf 6376087631) (lf 6376087631)) (node (lf 1007707) (lf 720660606801412122) (lf 1007707) (lf 1007707))) (node (node (lf 120957017686156) (lf 1117019160485757030) (lf 120957017686156) (lf 120957017686156)) (node (lf 127008023044291) (lf 1117012562409111630) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 7674566187574735667212) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3359083) (lf 14898937916) (lf 106501)) (node (lf 12416524455) (lf 786486) (lf 12416524455) (lf 12416524455)) (node (lf 14832836819) (lf 1022431474018287628) (lf 14832836819) (lf 14832836819)) (node (lf 1957999) (lf 8191210130727875624974) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 12482723847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 837768491972378676) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384921) (lf 1022438072430329888) (lf 14564384921) (lf 14564384921)) (node (lf 16712114357) (lf 6493974572352735019030) (lf 16712114357) (lf 16712114357))) (node (node (lf 963853893275631750) (lf 1035930177937129530) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 1117012562409111606) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018385) (lf 1022438074980466758) (lf 53332690018385) (lf 53332690018385)) (node (lf 1139548161054703836) (lf 8191210137324945391642) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375858203) (lf 102266124582956) (lf 6375858203) (lf 6375858203)) (node (lf 13490512069) (lf 1135043453861691470) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 9395732492) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522871) (lf 7674728330355460833316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3375481) (lf 8191345268403510935620) (lf 1630343)) (node (lf 12550758563) (lf 139650460008506) (lf 12550758563) (lf 12550758563)) (node (lf 1098997070428668052) (lf 1022405086275698708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507192074449) (lf 5903633724897170210836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436088337) (lf 16107217008) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319140) (lf 8855401024664405458996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350171) (lf 1022413883576811558) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 981902375437156438) (lf 12416393367) (lf 12416393367)) (node (lf 12819308705) (lf 102261024473146) (lf 12819308705) (lf 12819308705)) (node (lf 1859747) (lf 1022439175700070488) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 9371756731943835041836) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 9298276023513268551766) (lf 14698504331) (lf 14698504331)) (node (lf 8855486620552901755048) (lf 8191020979543525720078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 8191291208715307974694) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3408255) (lf 122059750096976) (lf 1384583)) (node (lf 130304007577741) (lf 126458467762266) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748119) (lf 1022418280549646358) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 90169885884436) (lf 958515) (lf 958515))) (node (node (lf 3422724115) (lf 98965106835508) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 8855464075059188760628) (lf 66524279136309) (lf 66524279136309)) (node (lf 2072797) (lf 15235153968) (lf 2072797) (lf 2072797)) (node (lf 136905775456473) (lf 7674701301061115166742) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073868947) (lf 125353386082400) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 1080966172667281466) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 7674485122781442850828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195157) (lf 8560172043696106668064) (lf 3195157) (lf 3195157))) (node (node (lf 99517413531813) (lf 1144008871808450604) (lf 99517413531813) (lf 99517413531813)) (node (lf 100948774286038799349235726) (lf 1035953265466703968) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941731) (lf 7010456380421731205134) (lf 1941731) (lf 1941731)) (node (lf 3359063) (lf 114361021104176) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 127555697705016) (lf 1138823)) (node (lf 2751782949) (lf 12080234548) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 9372081028500401651824) (lf 6107619411) (lf 6107619411)) (node (lf 893029) (lf 91268994875406) (lf 893029) (lf 893029))) (node (node (lf 13624254603) (lf 1116987274648551468) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1044959918455324698) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 118757188632596) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 9060483126) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 131948912164918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604055) (lf 127558583386172) (lf 8523604055) (lf 8523604055)) (node (lf 2056411) (lf 8117288053041151606810) (lf 2056411) (lf 2056411))) (node (node (lf 6375612443) (lf 1144046255808168048) (lf 6375612443) (lf 6375612443)) (node (lf 1035945575462789254) (lf 131948912312398) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243881) (lf 7674584201973245181964) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457325) (lf 828752495416639524) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155205) (lf 3375473) (lf 114361960628286) (lf 1155205)) (node (lf 15637749925) (lf 16643981366) (lf 15637749925) (lf 15637749925)) (node (lf 14832787605) (lf 1130525561656688652) (lf 14832787605) (lf 14832787605)) (node (lf 8523735143) (lf 7674737325460087685134) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174434898054) (lf 14362386518) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 8412553066105004310580) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 16845635616) (lf 16711884953) (lf 16711884953)) (node (lf 2007269) (lf 7231844335302459260950) (lf 2007269) (lf 2007269))) (node (node (lf 1677910037) (lf 117656804573262) (lf 1677910037) (lf 1677910037)) (node (lf 1423171021246464044) (lf 138546787385398) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555800609) (lf 16845946950) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902398014) (lf 114359544709146) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858191) (lf 125355869110316) (lf 6375858191) (lf 6375858191)) (node (lf 14027399365) (lf 8412697199984778100822) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 107761535320076) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 122056797306916) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3473785) (lf 114362497499206) (lf 598023)) (node (lf 33538393350187) (lf 15301640270) (lf 33538393350187) (lf 33538393350187)) (node (lf 48934106587207) (lf 124804502355988) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856689) (lf 84672327663636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456911) (lf 16644104312) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296204436) (lf 981883681256456244) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675162) (lf 1022425978204897318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783975) (lf 7969786155846221561878) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1135024762902249558) (lf 14563877013) (lf 14563877013)) (node (lf 12752191664) (lf 1144016568389845050) (lf 12752191664) (lf 12752191664)) (node (lf 107598678076773038304280612) (lf 1044959922884509788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 7231952427191074488352) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 1135001672419295276) (lf 12013887651) (lf 12013887651)) (node (lf 6241787917) (lf 1080983764853325914) (lf 6241787917) (lf 6241787917)) (node (lf 909421) (lf 6124994650483552600078) (lf 909421) (lf 909421)) (node (lf 3260741) (lf 122056931524646) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384581) (lf 3539327) (lf 122060286967896) (lf 1384581)) (node (lf 1062946280693907596) (lf 139652607492186) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 1022431474689376278) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 828743699323617300) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1026919680013271092) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 8855473082258443518004) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701915) (lf 1022421581366280248) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905641238713) (lf 107762206408726) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832378011) (lf 131950455947360) (lf 14832378011) (lf 14832378011)) (node (lf 125907571876035) (lf 9298185936127558189114) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 7674512144379207122956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 7969930276531855818784) (lf 3326229) (lf 3326229))) (node (node (lf 6641602578041397330052) (lf 8486484153190006341676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6510223439) (lf 1080990361923141728) (lf 6510223439) (lf 6510223439)) (node (lf 1958115) (lf 8191048001141289992206) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 120958090969136) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p35283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263c4c88c0d011e0c3431f80e715f609fc5fd8bab141e081c27f83d109d2189c125833719921fa41318cf0a34703ac0474899a3421a3434287070ba2173c44c5199931e26448c748999a1a348c8cc8899066e0ce415e8a0f234631ba8ccc6010e4224d44999199234a023a44cc6990c1a180434289d305b2010444c8991011e463c8d2c66b01d60d9a44cc33b0082468c44c808f231e07341b351a38c1a0a541b3818704fd274e4818afb11fe0cec047918f13a602d413f51a18d321a343908685233e171469183150e1234340b1815f05b231bc15e8afb157e0d9c19d829513a5467e34686850e0a059438349eb867a27aa8cecca30332322a8cdc5251ad125d64ba8977011d466649a8933231d465e3c887608ecb1d9408a883d0ef54456037911510051e4e42a8792a32b0384047519382ca023a8c8c5151719463e14d8299011d116e11381e888a7114c344845a8f9b1f343ec8812a31b1c7436f86490e99452e38c834b22b9448e36b914a90171c7c89147378e361aec39b432d865a1d323fdc85d0ff5105e20b880aa31720743fa518981da023a8c3c7d90f994616423882ca24f1c641a59126a3071c641528349063d46068688864a2ff107c27d84c8a2fb1c640b58501099945ee4348818a2f305d484e51778d9a18fc39d51758c0e1a6c271514b82620bba8a0c38b0afd423640d91409073037c05f47318c561cc241bc3c3011d202e4058839106d0cce390908b0666423415682af229545ce88a806ea1171c84307825704b2422a8b8c78d0f7b21543de4805900a1f0640a87c0a2df107c237432d8d260cb241dc63b0e7517ce41d85f2a2db191c3a5516b82623c4a8b4c6e10e954526390869f055a0abc8a484e4a2cf1c8426f869f06691d663ac8866a2671c5c1e7862322651d763ae88650e4d4596345869f08a9458e24f8454901321d440451418e2e133426585e922811d0638a8740a17b1aec85e51618c861d028afc6470ea14576368873e90371c4c43988770eba1d64432880b22b91d6e3ad881aa22f01bc88b8306a2bb133426585e30cea1c928adc1050279456631d90d886631c8419851558c4a455439d449b885210ac019449589361a4424a51578e2a1c9488e873d8e2a1b3431f873ca2ab44743955153847208cc2b942158aa6155c10a4837899219f42f947e987d244843f4867d0eba20dc2f948118eb620428a8c7210665453e31184ed2183145438a914f0e4a21943ae880910e643028a7c51507a2190c38a86710cea1cec8a284c8a29b21a4405514b87ae45261ea8032a28f10041f45145882e202a8a1d12d10f1450633c873aa27f15542ab8032a27b1b3c28d873a8fd7211c3f5513b8ca644e64338869108144de849883ea26b0f3c38a913390ee1d6440588730eba219427687250cea1322898c63b225f1c5439e50ff8aa218c487f511da23a21ca896c85d105544ae30285f504f544a630286010659426684c85f2a24f0a9418f512582b204d2891c6bb09e21cba39dc7150e75448626483e9101221d43f4511f9012447643a8864826f030c0608027010604da88dc05504254466182806f222f1efc88ac83d0ec9444e1b6839a8b0b01542c28214a223011404f80b685bf010c11981d504050b5616a868b05bd443e02a8235042544363bb88630f15040e21684de8203040c08086a080c301940308095015d442e153832ca2131a4c34f84929f0f11cc23d86a09f073e0c7c383b31efd3e0e1da83b11f05441e020815d011d44160ea8200a203015c8805103a1fe184438f81789eef08d4119827a9eeb3dd47bb83ab1f0544061b883989eeb0ecc1d78f74a1ff1c841298610a1fb05941e490faa1eb015487a50fb80aa08dc0474001801e000411481e8a1f3136c30850f790c61e8287ac21700620e72879c3b9083143c602b83bd011d43be7c8864f1f0943b61aa8f5aa1d7154c38e86df0d4143a60bd82dca1cf0d5c1ad8ff08f23218c3c850e5846601540ea8216a1c7015411a82188fc721843f150e18e26437c2668321101219dc3ae88650e59437e38987c30f961d743ad88651022132c26686750bc61cb286ec71b0c5e1ae439850db86260c5404750d98e2a1b441a78742a1af0f1c04750d5a1aa1cb4432875d0f86212c18f85ef0d0143562f085e50d020c7c869c84f10ba1f1a868c8750f85433e85c8544882f1d6443b44118822021c20b50cd87fe0f341f45089a1121392865c3ff0a914276390909ca19318cc13f50a98a9a1abc31090a8a18f0a9c16e50c58aa215c2861c1290321430638a864307a21cec33c84c8a17f0c3416c47338e3613d439950bd89ee1cca85dc16b064d42e68498816838304c40e050b78d6242d638d8732a1671ab4312833d0e4d42b638a90b2a14b1c54856875d10ca42943e2875910ee42ce39f87410ce2177c39350a5864219dc85250b190ee42be43487c4a15b1c543e18873064219ec39f473789ee1cda855c71b0e6142a60f38560a14f0ffc2a250a58646179439350a38e420cb2850c3c30bb5427e38a880910161d743ac886510ee1c942ef873aa13b094c198509b8be621dc84cc8691071425e35286230e4d425638b816b0645424e43a8872a1230c3409482d8975b190c5d6508f8eb621f2846c4e30d3e0cca845c4e3211310cc21a80328bab140c1e6838b07e9174e2e9808d0ba9) (ReplayFast.packedGroup 6 0x10c01f91c7008a15c43d491c5115e21cc44288eb1152232c31281e705421ab4368807100fe006c10980431d961ebc16282e31f2d1ebe2a68713008201143d787d910e2214c8e5c72d0d02139c20e86b508b13b2e0218fb48f53010c01f91c7115e1ea4439c885067a22a23d4c0450ae2232c03f801b00e201f4021803f238e084c8de835111d6006409a88851152079c46882a10da20d1c021863f0f521b7445f81311d951ea6355861d0e261ad43d4887510e6472c3a147a98a9a207c3d4855f058a165c1788706a397143446351c98d561874393c7130e4d46f62a991bca38f0a54129827ca38b1b648cf47b58dae04c442e87b505d93e4e7cf8ecb05ce3e4a3d6c7ad0f3f211c3cf51c39f663a4415f900ca3830bc416a51bf8082010c35b90c68e531c4c39451bd8b761b6c64551bb83ce3eca8dcc5bb0c8a199a8dbc41f0a22132a3f9c8470fe546d6288873a8ebb1d743e1447588ea1a828d9c2b10d4146c614a8282a35f010402191aaa35b010402190c6904b0b1441288470f5946ae18682d4a353181433550d3a1a61a028d3c1e7198d46962ad8d6aa343087c674519ba33601ba8cfc6470e99322e322858e9207109c27984588ae315442b8482b905621743f845718d6617142b84417882e240c645807b0825465e25a849299ab211c4124c8b882e00fc02289d39aa234c41ee8c44923718fc2bf476390aa1d8c037489980de465c0f447e990462174435471182ae023a20bc7e91132105c388891b0c0219ac481871f0e3a1a34342829b231e436c66a8708895f274c257478190c21e0249ac1611269246e30e805100ae246c3818c8b2342467a426c869109a1a028d0cd511a7e0fbc62a519f8d2e014c02b868d093224fc6ae84671a7d322e0298c8a9237014c38f871d1236322c8cf82e71a19467e02a8cec9237246c48b892b123e430627590c09993322c1738cec8e23240c388868d0d0a3324384919f21b51d963b2806ea33f357434b868d00a6015c6458d3f0932119c46050f78ffe1dde43187768e23240c3f48899082e332433185bb0b2e1b9c03980c501ce03ac07087108ed71dac87b828ca3330ce44f449f193ae0ce44f847118d5618742a6871119f2357465f8c4518aa053c01b809300924664392886d108e20942af855d044e098c1d6806f015e466e4cd8760a33335740a786970d0a139c29f8451222634fc1d384b11003200442a91918f1a0722664c4b50e3e1c746644fa785ce22c266ac4bb19931494482cd690e3a2414507ca0f09f613f427f8b8e941f283c5d1850f1799283e28885151711241638f871d120a2f8c4c7cb910a362ef2482c71f0e3a1f14416cbc70a062e6a3e2c5050a122e1a20bc8990b7617442cb87e912061804482866b082e1a3434287090e221c7438f87c50a9a2aa453e8a89153613fc31f86cd0e8621ec423882d096a29cc8a08a668f8b0d1c3e2898f011e058c1b2498f868e03ac1b24417882e1c74390893d948229541a58aa88f8b1c7439089b1127a0d2c493441791321c0c48285bb0ba2165c3f485591206183418684170f8a436c011820304f51f16300866b0c1a039c13f44178ab2081c20b8721127a228c6648910882f1564103854d0e3a1c4434b868d131e0e7c5078417025633543e28b0f13d62c0a66aca1113d62862507c71f0e3a283c3e28a03143214544fa47c599921f12507c71f0e3a2c3c57485151599263e34b868d141e04ac20b84f90926263a20bc2f10e3a1c443908fa70c421f146648b0f16061b3420b4cc9866e079c66447c58e422b0c0f38cd4882f4644125871d0e22105c17687b30f6e21a43ec87c510fe0c7c19b8b0f0c7e1d0a20bc71f0e3a1c4459c8b53167e18fc3a184e9079e105a8c8c2a3054a2aca7d3c9ef1422277c50c86d1054a18fc3a182ed10f233c642e87b4941f1c7c38e86970d1a283a57dc6af157f21744278680941f12644c7919a93a7200442a878c931f1c7c38e898f17ea2eec2878bda920b240c3468685120a1c2418a89d293d71b3431f8499092e13e41c38743228615fa4e9c8e7231d241644c85d1120a240c38e89b1180e274c38f829b011e12ec29249d38e3a1c7c5fa8d6909fa2eea4cdc8630ed5263e4c785112321263e5e2851b1731241638f890517c225bc4c785091731241654488990b761c8427f87110fd215342cb8905131f240c6b4871f0e3a149425d918e926f058c49ac0e9011d241627f893d133218fc366892712a60d2c3a1887b108e20b48a084b512bd22663f489030d2a1a3430086850cce1994383919f048203b444c8905011e43ec02b858f126a266244cc899120b010c0228d6d19aa156c698489b86760ce4444489981da1a1434687070482467c38e86950c021c8404790fb0046015c2c7830d052a0d5444c8935126e266c48289211136079c19c834b1f4d24d66b68ced0afa34fa3f4c9030d2a1a34300868523421fa42e286670cca15c43838573048203b4022808f00462266120830d052a07fa3f4c9030c0222643f482410ba2199a481c68d0c021a142e78665078a1c123f4c89923421fa48cc87211a460a6c48147e99132468430686010e4219ac33385bb0fd2348c48180e704fe0c3449a89eb157d24d619c89d292070c3448190db12660ce447f4903926a0ce448147e987fa1c7c38e87110c1a1c8460b8be916fe)) (q (ReplayFast.packedGroup 6 0x49163fd880c8f4f1e9c3b05243a4761332920c2a3064148fe05080c2a47b3e447c486eb1ecd0a2e3b087a7051542ee85d9086a477447c39652398346151a91bc133246b1e043ab52338d7e4312876c6dd011212ec38690ed0e1148c60508838a45f028405f522d81d61052915c6d90e9548a627483cf1089489e21384dca44b13a490352238d7218bc27a872ea44321dc3ac921f8d4a4876277921b8c461c922eac3ff0ba9486635292178c4613b49049215a23e1c92909c0e1018148463f9880ea41f066c2a4520d88f21302905c75b0a89482620f84ed240f0f3c264520587fe41d2901ce13034637c2900c23b040d474612185d6a36f0f4426451b185260a3c047517f805e04d28aec105026945561e784cca2831d843d3828ca26b125424984310269448621684dca1db1acc2eb50d58486176a830c0df01813f6e7ed857d20c142ee80e86eb20fd42561b6839ca11f166c37649eb8e2a27aa844c717224124d6389915492371c4c86a487584964252052c051014921a62a891d090c71c7c84448618da64502196c71d0659217630b913490b71c6485d45d58c82175242ac54f211d213e38f884e90a7153c48d48518c5a46c2425c2411269211e38a91b6908b1c5c8bf445b8076116a09bc053026d20f638a915c90670f14209483186ae43b2191c719064515762a6855c8aff153c2bf41eb807607aa0f6c03b03d907a601d81e886f700f41bd40af806e02ba099c04b0265045e01c8116841b0134106420b809a082a108c04d0421046e01c811a83df00ec0f7420f809a083a08cc0390231045601c8114871f013c1c74391809e0e421c6c04f07191cfe38a873e8b03153c2c0482190d220823b3c8750ecd209e43a88268fef21d43fb47b190ea1ec23efc83d0fbd1e5641e87948edf20f43b7481d907a20ca3d2c83d0f49005642a80148fcb215441847dd90aa1f723c2c8550f091de642a87788fb321543f247b78fb21eda3c3c7d90f0d1ff640e87fc8fdb20743f645f3908e17ca41ac8471089208e42e885a8f5721743d547e190ba208a3ebc7d70fc1201e3eb88068fcf1f5c3f34815902a20d23eac8150fa91e9e40a87a68f3720543cd4797902a1e5a3edc8630fb51f3e43187ce8eab21843aa479990c21e62340c8530d011da642886808ecf212c340406f8ed201ba3b0c76700dd1d7e3b0806e8eaf1d7c03740158eae00528b0c71522c10c7e38c831e864f1c6419343218e320c82192c71906491c9638987248e5b1c4c396472b8e261caa84bc713212d1d0e38a8742899b1c5c26644d18e2e1342264c7170991132e38b84ca899f1c5c267455f8a9a157a2b0c54d0ac1478602b91e0a3bb01448ee4e0b8aaa382a892c0532249471638e91c4a33f1c748cf483980a220e2645c5531915105e38d8416a2bf1c748af47318e361cc28b6c71d22d945a638e91688b0b08d42c251ff8466446a85ec71b2179454e2a89152a227015c889515b80a6456a89ec6432279040e38f8102a2171c8488551058466441210bc055042d086e02a821a873b015c1ce439b80ae0e6a1ccc05707310e7e02b839e8e9f1c743a7474d8e3a1d323a8c71d0ea11d2e38e874a8ea71c743a9421980aa0862100c0430401138638f84e089bf1c7c26f43358e420cd2272c71f09c9137638f84dc89c71c7c27141e18aae07821bac55506e9030e02880c28b2b154c2ca413980a604e209ec053027904ee029813a8183014406040bf80a202fa05bc03f016d04d602981348ae715442b945778aa215da2c9c5530b2516462a985908b1f154c2c7458d8aa616320ffc04303fd081e02182068407010c1014205808608121c2c04507090cbe390832ea1671c4c85945758aa215d22bcc5510af11cd638d87348e5f1c6c39751e380a2478a8edc71323b5474e38991d28f87010c3e145718c5215c28bac71f22e9085602a8214a12b0cec0b590df212947f613282611b451d563aa8014a3f71b648fcc6b50e0d02f67ad8f2b0336389a052c0bd01460294308411380de044c3bb8760a3ef3c9c7aa819b1c3d47d67f0864f1fb147ce72a819b1e9147c68018ffb0dd63faa8f7c6a1021e479a8f6c60904b2095c35091eb885e10c401951e99eda40b42a19030a3cf182430380ab227d47960cb8191013602da847c63f0b011fd684787f4a3c703848ee51e186e20e6a8efc6870d1e1c128eec0a5017d476e38b871916e1476635991d78b8a1c128eac62103ce09aa8e9c7170e2a2fd28bdd17b00ae12528e8c5570c12080c13e51cf879a0ffc1fc51cd8d6a12fc38451cba39614242828b8ca3972e8428d8bca8e1f3b2c38751c78dba1ad425a8708a37f18fc54d517b8dba125424b837307353c6e21284569d97142427f8b988e1f2e8428a8be08e1b1c34341870e9c170eec1e0837490cf05640ab8708909f1ad421386a08f8701dc01182028f5f382c75f81ad1e351ea678f8ec5035a383a3aec6b5097a1c1236ac7130eb901c60208043235622a402285711196105c47187a900e21ebc0f391c5116a23ac1a68eca842745ec4334071915201142b888cb11c6105c3d491bf115e1ebc31282a10d5a01c403f801b042646f41a38713008201142a688b511a2092c18f86d50f861f1c43a885d10ca213c8e551bf807e010c8d8889b11ea0cf44464873829244623d7c03f008646c444247a9a37e) (q (ReplayFast.packedGroup 6 0x3f6c84053cd81ce10629e5c3bd073d4f26341869108a91f5e3eb877e94d7058c2604a5994b213ec2818a5a94b329ac27e8a58a78f193c84353c58e06176a89dc61722754f0e1d48762a78317ec307827aa77f08a401d804b028645ca9dec24507921c0c2ee53bb829603cc2338132a77310e422286a0a76f15941c2538981b64e229dac56d07094ece08586a0a76303cc08a53af8dee176437184c0a75b076410153ab8ada17723cbc06b00ce01b40f487970efa1dc49d4c117001a02ba9d0c06b00ce003c00893a0a74f120409c53a58e060c5a9d1c76d015d4e86057935f02294e7e07a8114a73b12341cc539b883616d41c253998eee04529cbc7970ef94e561558032a727026406d80bea72344bc858831ea71f08ec101513ba2761c929c6c6c302520b6416e823d04014e2e27584ff25fd20de0228836a713026405b5387885a125a9c2c8230ddd4e0e36484a309f611b29c0c6c30936115a9bfc5df225d19ee33d831e9eaf032c0648f56a6fb035c0668e049cdf00e401e803b1cdd4dee1d88d4aa6f334d4671857d1ab14dde2ef8724a6eb1b3439e914310a542561db9094a6e7208c43c537183a207a29b7c27304014db63a090b9a1721522933c4f324cd4dae3459150a6d3055409d536781ba03029b2c1170eee1e0a933d2670a554b8e0d68e08a4cf4b8c93384d726c70d449b0c32f06621a4c302874ca6bf1dbc3bd535ba2e64d6a9aec6c50e7d4d6e40184aca6b3041409c535785420bb29aac7410e7e177c3388724a6a704c4176535187fe2d629a7c60506694d3624f929ca6971b1499353498d861a8299dc8131022461c43e933aa68f18cc8555345879217729a1c1e70d5e157a9a0c34f10794cfe1508abea67b17c4193533b869a1d0439f85eb0cf60c9a39bc6330e6d4b8e1a892e1a5c24b8c85553398d8e2afa35ec6bd21554cde2f2872ca66b05ac19253338672289a998c1e705894cbe0fe82dc95970ffc56551ed854e47b4885532d82524b52995c7a30f7a0c1a994c82915c94c9e392911d0e7d4c96021804105a9424635a82a721214c8e1a786d122661cfa990c6c121894c7e35a8721084a1b748e384b5092e0c5409a917b055e154c350528d8d664a32981c6ad0c4a4c0a8bdd1c7096a495c8bd531d86a244a63a787510d2644a298dc6d90e9d4c6604c8032a62f1894392530d86a24c343a853158db61652989c64321b14c460fe82d4a61f1b6435b523b8c4648ea35bc6b7061a1c22986c60522154c2e0a98134a6130a9c8a85267a4ce14aa983c1fd0ae54c16371858ea6070cf43965301854e0cba97fc81b0e7d495e0409256a5fb1b0c0948456a48b48a4922846ea5f70d24152816b064e17c48be52f984960cec8c152f790461bc297ac7d10ef2045a979c13d22b6041c19747678ece2192933d26714f149fe1529122a4cf49fc93392f31542139c5428a9f0d4a0f3c90e911f22f94bce5508a5109ce2a1454f85270d4a0f3c370921d0e9a21943028809066205a426652f186da115a933d18d0e3a1b6435a874d0c0a17fc29391c7084a12d418686a10e0a499c1de839b222600bc01884570562060c198527f94f2139c5428aa10e8e0d1c978816b10ea270431183cf22fa4384408833910de289c094927f243e2a7a93fc6b5061a0b5438381fd0b2e49fc54752f186a2294285fc6b7217d4bbe307827ea2df04c436b916ea5db0a9419052eba1be0c82974c15902754b9e1a48a50a5cb08dc10c52e38bea17f419652e18d061a2c894874ca5bf1b0c0948454a5bb115422992db8d7e0e1296cc42508a94b5e88f84cca5ab1b0c16c52d384ae428a968c08308354b3e15382d8a59b055409a52bf8a1a190c8b083ff257e473a965c7770ebd4b260fe92c78c6215e2962c5e50ac14b0e22c816307821302960c25321454afe0d38548a57b0a9c35052bb902221f439f52b98d8a1a9484f52b790ee1d6439252b58c3a1aac39252b38146030a958c25322154abe12b92ad84b2126a955c1f104f54aa60b0808ea51b1b6c94652a78dbe19243a5509fa13e13242f185e90e4a447439d52a5861a1c1a951c819102e1d6484987250bbe1cea950d09309924a7e2f4873aa53b165c382529b8b2e0e1c2c6528d8b6e4a3294cc253080705d48a840bb81760f3420183f8a51b16342c985f522a64a3488d52978b2e127c3765295884e1142949d11d0e4d4a460ec81fea51f05d4199528d83aa15ca945c36d07314a26277921d07fe4a1e905886ea50b0664237528389de0ffc2799074a5031c9c8c08320a4ff1aac30e880f19aa157c0f182d4a4fb192436f83bb0792163293dc6490dbe16542c682390bb949e62128450a4ef066477d5275830a03ba939c135093149c67c28f7d07de384a937ce2d1caa1bac726526d8472446a935c86f0e4949a60ee911aa4cf1a8424c8107249d49968a684c8a4c718bc35c872ea4c3209c42b525f90ee1d6490e525d9f123df42338ec8a4af1b7425c808d0116021c35a84250eba43c41e19256a4b70ad42af476990221da2399c6bb0e65496635a84bd0e11495e22b849924ab03f409a52538eb22162928c105249f055c09a517b8dba45ec0ab8135226a00bc1cd524d848a175a925c6a70b361bba924c25322a120a6356921c8ffb09142ed43fb87a2107c414882f229a462c3fe84d107f606b4238524788da) (ReplayFast.packedGroup 6 0x335e66b8cf5044233a266bc22f044a335aa43c3bb290d32e66ab8cb5197214dc6594d579aae350429c8d469aaf150c29d8d5698cb319c2a18c64a80b1854a024b058b322c12a4ec0c722e524262a885571211526ea4d8bf70b422ffaa4dc59b0b3a2fe2657c55b195d5266347869b0aa615541cd84989a1735ac6ad86eb1a15525ea4b85430a82354aa4bcd430a7e3502a4ac5f1099d524e2a88557047e080aa48c23f04f921a603d808501ce03b44344815902a1d82a43c5530aaa11e41ce53ff9ab6353c2a18cbca7d70efc1c253a785220914333530785ce31ca92ac3bf279944562a8855312f625dc2cc897e8f4f1e9c14450f581ce104a642c5cf0cc926ae3cc8756931f14845c44909847a080a480c739141e263a40ecd391aae119c6424805811602242eb4803878e198c9e845b182e605bc019458b8c761b1489744918d824c1a02ec04b00ba37c2244d1150955113e18288050959017662a8c53009e01347208e1f091216242c5844f00ba1c14383848127fd01766298c55009a387c0278e410912162c22793fb00ba26ac726405d92021564248804d1c3e4fac7168c5318aa013c72084890b16113c9fd85891caa15ec02f805d0dd616c440e88032926521c09c49018922013470f93eb1c5a013c72084890b12395416f8e1912023934375890913170aec7194901809a387c6298c55009e3904244858b089e4fec4d5444f809e39040268e1f0912162472a858b09223154629868b0d6a1afc9f582df1c5a38642278e4d2772112471e89011bb1253e31890c48913013470f804f1c823154629894f042e00b40ee898b091243d409c498b809e39040268e1f129e085c01689ab1c9a439470c84910d6a1afc9f58e2d089e39541de85d8889f1afc35a898b0dd638f4484844f057e37624d5c159274d253e0268e1f21ca38640278e41011a02244a78e4d09020e740178138929f013470f82371c5a08e472a80890922127c375870d12120afc92a8dd88923013c7208c5318aa26ac361849127f604d40268e1f18a631540278e410d8626ac24481dd090202244a782169357013470f804f1c8252444d5815702b243d47168e4d0b121bac72a54918566001c02d89ab024e521c6ec87ff0eee045a4d5d4910d86013470f804f1c82315462989aaa90f016c02f815502b2384c72694870961524e0278e4100b6017c22e8481095a3932a48c129009e39041dd83b701161b0c22b8425291f10ac09c548981d6104a4c5c6eb0ab6262a480c2bf0ab624024d5c139005e4fec2c5839c8913122424886a0929f013c720848d1ca6314c62a849127f639340268e1f0b1252249538e55129e1bac9278e2c929f26ac290894ea91b4fec09e50f58116022487a548b846e085aa44c5890b161c12a43c04f1c82150c29c8e491ca60ee49ce848d005e04e40418412a90b07540ff5483846a090c2c95383883e4e0a969c2ad25a549b62ca926d0b1952062bc823f21895076353941ca8bf1b64a2f547f81d603b41b14db59b6a3ec41318feca8fb0374917547b8a42143452e5479902a1df28a4c69f2291218e307825704b2218a97bd2f710f151de1a8915ea8eb436c04785d10e1951ce14a8666a8e31b44897540da81a215aa37c6450b761992a36c5530dc64d22a35c62b0d794d262129348a4774824276923aa8d34a4c39d5463883e518aa33c4eb213d19be8c7866d8cde17d433648618a9e2182a32c1550271134e34f84d309b2422c19a546389d65186392911f236d517e1a8874ca4a71c9492986eca41f10141e8863d0c2e13ac392886d10ca21bc3f988090eb60fe490784cca8bb204430b926aa8b7148c3a9545982623c22a2bc1311d8d51560ab813aa8a7209c432545190da20d4328544f86a24c6a8a4c4e507ae4522a26c42d092546d636791b4a3231d8c8c8544b8c6209faa24c3cd07e9511e2d086eca88b0aec2af544387163c02a20c87910461bb29cac25104aa4e52a1fd18710fe44baa1ec0d1051202bc4cd87a0a4c31bb4930857ea8770aac08082dca87344bc2f5831ea86f16d43228664a86b191c8b45433a6e644baa18c23f040d50be1e18384a85b2044437872aa85719dc33886750d4633c43fd82ed08de0bc424f8708a85318ec30c840b0ca1509e125831e8ca7165c1428652a80b18ec36285a1280a44ba956c69f27ee4ab48a8542587aa0e120e0c34f0381503ea07887aa84707f4318827a904320844205385a70a21e2a10c5a10abe506c377541f884a1302a0ec5a10ab9506e4108858a833424c897485d8c7613fc42e873aa82f0aac08e82d8a82b0a0c13f81f104aa00caa09c42709e64b7aa08c12905a9503e41a8652a81b424c39d540b8d5a0ce43935409a26e1ceaa03c40b09de1512983c631260d47b639091eca80b44dc32852698b8649a42ca54038ba201c404746f78dfa1bdc3505401857e07a29ffc1570e021bec9fec13927f7042408386a0a7f303cc08b53158bae4c542ee53f7855a095c8a853f5822e4fce18093f18f821df29f7c1f327db18c42b953eb82ae08dc18b479d8fce1e729f4c58307354f9e0678037009603cc3b253e582c2037441b46578cba195c30853e380da01a403293e1900212aa9efc3c3276d4f7631485d8a7b71b042bc53d98c921d4a9ebc54320fd4f562ed93d3811213029e8c0ed08354f3e04184c09fb7)))) (q (q (ReplayFast.packedGroup 6 0x13b496b92b4ab8700cc02b959cab8300c41b9959cab7f07c40f055bd854e4922addc6150b42335441a941d07b6194208ec3d507ae16c4019811d032156e616a93c104f2060427155b78e4e56d68c09182ab6718b4129827aab631684ad7d3850b1556b612285dca81f18ec30a858b0b42503aad5c6d90e99565643285eb2b2956a635785a12b35490e1e784ed2485569e9b9858aa5274a4c897542785460cdca13559b85ee1b2c37754f7828e53da227c151089d500e2e7940293d7153c4f5509b8e2a426a305c60b2b354ade30b92b6ab33185cacc539982964e62106c225041952de2fb94b6a7eb05249fa52698d2649a29cdc3bf27354ebe1e093ae87f7145c1fd5089879e4222a1fc6d1287d56060a89580a8d31b14a3441c18a3e07029f3c14127cd4f561e493d4a41f142c90750ed811643b2acec6492b3951c631d947088ef056423b558582ae5612ac1c1452b0555e61219578aadf0ed4ab7556d829255b2ab4c3bf2ad1468e02991a2aa8b0904aa254e9829253a2a5dc21f29754e9e31693a6ab4b051c08a53e5848a4f92a00c22928014f1612293c4a4cf13e493355a38a1a4d02925c6c72495548e11f9522a76f0f1c9db55a182c6541a9c0c121270153fe11e94feaa1b054ca8653ab847e4eaa9d2c2452749548611c9520a6e3087c9b848698bee21a2a0ec6152839531e2fb94c6a7d30ef49f448618c822182acfc107224950de3149436a73b0ee49ce536f84764dba7abc0cd1ead4df606c937ca627148498948558d9a2152429c6cd10a50176024805ca7b31b7c9ec52c98d824b228f0c3b923c1105e2fc8416a3ff07548ff5113876e444a882c043220950fe1a5943f224d567636f926ca137153c84d873cab3704340548178a56f4adca38555b8556556aaccd29328e1565e36c916cab2b434418f559384a60cb61a8832cab2345143a153918bbe17949c851938482464aac7c385005602daac6c23b03fd562e1e386632b13090c2ee447788ee04e22bbc6bf0aed561e1dc839eaa470f0ca915585862e1b7409c558388ce03ec09955818dd60c12abfc08d010e09cc9b78029016d164e3718592aafb012c0a28762a64307fc9908200aaf71acc2b955798cbe09d414e557781c248baabac0f502960452ab9c1510ec555c63168668aadf054437584b0aadb0afc08d556b8c9a105293dd27b0ba507ae035806703d555a602280e7011e559e01283848f4b1e943c7556582c603ac41b556381ce02da86bc24321ad558605480a70c21557e35f95369bc706a46f1555d81da090c331829caab70aa4019555980620802aabc0e1082505de0bb8032a34705548d155558dc2467a95ec721257944fe0b8816d227d554e06f80a4aaa30f341f2554fa2721952aa6c6890d221c22aa5c5550aa61a6c34784932a930ee41cd5547971e145c5e35545847a09e29e7c087279d1e1e3248a6083831e1c0e05543854e42fa3c3c78710fe4362aa0c86d19aa1582a47d48f26b2138aa9fc42d0a461372a9ec617281551a63529468aa7719142c653b1827e4ec2a9cc48d027154de3148572a7670974102410d821a4eca6d4c0c71b5154d601e83ab22e554ce1dd808eaa63013c8c8552f820a063aa96c64d082119761e386310cba1772a95c2bf060d54a63be82838f820c1a13cc2790bfa0a0a9c0c027004200640169380a76b0f0c9da552782c653b2a92c02d22354e6625693990ffd548e2b685d8a74b05949d255218b12085aa8fc3bd073112be25781c8aa3b0e941c6551b848a023aa8cc4f32a2f109c271551581ba02faa89c5c50c52199aa88c3bb0731543e3c581c8aa1b03f409c550b847e43c2a84c42709bd541e1e284c0a787013c9e1550580320084047550383b20ac2a80c017003e023a169c2d305961a829d4c99b27514fc69f8811aa7430f14a44436f86de0e120f5c06d04c64e840f587930f2a1db43bd80af001a0452a7fc2cb040553f612285d8a9f7051c9cf409d813a027c30854f988fa53c2a7bc03903921e2c3c687770ec6001c08a548584665212a7ac08902751d9601c8764a9e700e40a583b10ec953c60ac9358a9df109424e54ed807e038c04754eb81ce027c05b54e981ea0afc08b54e78106022c20954e58112022c2c485daa7570f0c9d5479b82b211f409c47618ec21f04180420d809a0ea42be87610f360832a71c0f521ef052c08a90f70955523e243948ea9c3041489254df805602faa6ec21f03a207b2a6dc245047a15caa6cc425096a1ad422b528b876e4a2a86bc0ed21ad535e10b94d5805202faa69c03d075a45caa68cc5b0afa318aa67c467190d53366ac85391ac9532e64d85431931531e30494c6a99352ac6628cfd05823172628c0c918a1531e140938f04fd531662b814b1969530e31994c18d0e42aaa5fc2bd0292045aa5ec3c527a152a62a885531a5b2bd457c859d15ed34ae6958d2d0756352a8d0d4a923423342008c01103d152ee1609370a973053c0a38c66a96f18242a985571eef3ddc10b54b5808600fc14054b3a2e61baca58c7bf060d52be06794ad812a02ba9c7c5510aae4e3a582cb05160152aea558c5f05763162a55c2bd057e331aa54c22b044a3302695c3b3075e34aa44cc1d11131528ea51875ea94f033c06b8c36a94b1d8c3af876d27531ddc9d454a38eee046aa50c2d11211527e6a585431ab1) (ReplayFast.packedGroup 6 0x127c1e096b710f621e466a88230dda1bc42cb82f105aa0b640f182a9086a04740e681cb14d6023c22e847903f608cc503859b1409047621386c309e604a422c8377112a225c0c8811d0b625a0c1c085e50ac22812b84d0bd15115c1ea6d8316ae0b0d2cb65912eae070e1422c55cba8265a0c22c83c12849178635284c58c4613b4993921b0bc21314432909321a2572ab80c3cb2d055bfe19d96dcad0f0a94b4356fd879e13a48be56fb89fe452c43b914d215e4beab7cc6a92b355bde33e84c70c371c64125861b0be5511e3539446adeb14248b056f389e6109c505824b284e0c9c57881690d8604a4271819522221162b76c3c108b1451632196d5228a5bb443d56ef8496509c19396ef15e15bc61259427064e2c1cb77c16921854516b6a851522895bb633e9684add70a94193824b13891af60988bc48abf1a9c30f855e8c6718cc35e56e98d761cc2b73c4a30a895b961da8762adc7461c43f87cb1022107c28887430bd21342b70c4970dc6444ab6fd11308ad5b7636586a52d755b6e27f9224a2c71bc40889162adb3102ca0256d78eb6429e28490a6adab190c28a8742ada7190c28d8742ad770a941a593910e4e5aec94956d18bf6180c33356cf810a020c18b56cd84de09d430856cb8c86299ab64c35306c5572eae58326ad8f0d4c1af56c5a21e0d9ab61c6450b215b062de86e30c8a0e542c656bf850a0d9aa25c25328955af617b9356aca35944b175293a7224a4ab5dc8650bd6434489356b982623c32b5bd31313e55a7e365969f225d5ad632286e30b6a1632b59c2a5064d57fe43b875924355256152871702d657e4aff9494ad63041c09e56af8672288ab3cc62d0ccd5066a0c831eac4b0cec97c9419a3021cb29bfc6452cf117869bf85e10bce506439255b9ac4a56e2410c5a11041566631d9598ad5b1eac16256ab93d242cc55e56a9abba1652b53c6170e495a961df8418ad4705d429356a181060a723b3c54d0ece4ad2b4fc63b0c862e7ab4ed093227a2e42b4dc2952b655a660ba964d066159eeb3d858aad070d2c15284dd09c613e40b496830e7d5a5e27a8734a74f08f489593a6ad2b10045ab56938b3a1b2c89688230b020b8c377529b879a194494d83f4ad232194849913d16395a3e1a78b12a66f42bc3ac9337063d59e63149678ad1b0734b45c3c708255a2631d92b6a89b148ca265495a92a0c9ab43c24b10b55a1638c824b2bd70f34af55683a1620c9ab40c239043159fe2f885ed21a6216a9bfc713109a2afc43b886b26fd57e61a482a502d657e2b3ec6c5107554fe2a985d31ad54a161a694268a3f147c94247358c561cd240fd0d1103d516ea2d86032a7d59ee43b90af284d59e62da8666acef283419e8af2aceb149c3a756738c0a09fab38c629218951a6321862528d14dfe9bf8724ab8f5714ae384dcacdf05cc1eb84e4acdb2d5cb35c6430a421ceab34c62d04fd4ae628c92b897ef16845fb566785461d9ca05566581ea4fd2b31c191032e026c0bc5661aac2063ab2fd393031d59765d084011805596ea9f86032c5d596681890390dd64032a5ac60f07aa0f5ca5a8032aca3180cb28565795de100456456558a4650d2b29c6e10d415946216852309c9593e0ba84f522a2593630784e2ac97010c02082dca8b71b84a2d56498c7e426ab23c6930ea55916437921aac87424c2c5498f8a3e263ab20c63b0c2e4a4aa0cd41910c958fe1e08492a28b45148db563dac7a148428c8b90ac7b2f8c28b8ba2ac77190c52e56399c6606a47b65637941a14644fe5635877a1252217c497092a10bc1cd56338dc2148c3a756319c9a0684786562f8a4645a2b16d5dd24d958ae324858cac5301140218578ac4f1b842494a0793f2164c503562584f2063416a43e58fd60f92b11d389031d4ce62a79338ac43181c350561faab61a82b0ec59705e21c2ab0dc3b30ec558662b38634a6a71b5c9a956178db61632b0ac68b0d261c2ab09c1ad1c9d584602a80570b2915d62ba88ca8b0318e42ce86c70b015136370944c8aeb18c42ba560f81ea045ab06c59d0d8e1bbaafec54f2bf946ce01780312365582e1eb83d52ab600cc0f882d6ac13461443056078a9e19042f956058be20c8aa0ec63d2839580e04580890bb9580630a85a10ca150762008650904350744108650abff1f1c26785ed157d57f63698abeab7f0aa4adf55fb8c921b7c2c755f98e3220344098abf230e17bc19355f783e609ea1fdc38b07f62182adfc2512b7d57d6021803f04f157ce0178178abe304340bc532f8d824cba99fc6cb267d322e3718c8aabdf039405b55ed83020a02af5c6270be557a60c082d104f1381e7038ebb03763daa8a4ce0f1d8a06ec7c54de3a292378c7795149834a06847184de183523782431c86322924542a10c6152841579e3d88856abcb1b6c2c755e3832e03948f255e18b2e577e0f18572abbb015c1cb8032904f209c41f55db82b204e2607c59d181d459e8b3860f09c15766884912509395206a4085db2189454e8a98573214215e2932c86322920cd28dad1b5083e14449328876abaf0a54aeac62d0cd5574e7da82671b754aae12892aaaba338b4a2a8df08147028c8a855cf833638caae6d4550276054c16c55cb8bd644baae4c61d0d56157a21ad5c50b62137c27084352b8f0f5c01955c588660f5426e52d7879e)) (q (ReplayFast.packedGroup 6 0x5ade2909160ad6b0fbc78456ad9eda066cb4fd3931c65546e1e3951aad07394c0d08f12acf71414b22c6cf107558ae2879216ac53144490b56258d8a1ceab05c6bf0ae5475e35f86dd096a475ab00c4eb256957ae0ef82b0abbf109425a8496ab9719d439255bb846a076c88d4899843e2262397c13b026a1b749fd46b18d621cba089c14b01ea044aadcc7172452107c3b455af825256a636182dca6074c0c19e81e72d5a21aaacdc513242d560609492cf8d864b3aa9fc8112c8953fe20f850f236d1fa6ae487e9256904461bb811108b14e56287923aa67b04a4964933d265e0e049ca549581e61d922f9c3cf0be551262a8953ea83708c4ac053438d9e5b4a23bc621268504260848476a7cb01449f253c587924f129d3c1d929fd4a5e1849296a67f165c2cd858d18394cf63188129259207f4140932f070202ccaad5327879e13a41f4455f8b36157c92548258c424d0c0f388249827166c609531194e62a6c1c58a66a5a30f1caab52c58dbe58aa2f7c80d10262afc8c385ef06494a5e11f82d4a40b0a549d35163866e28628a2c5971525444604592d0a137191caeb4ecb84760d9a6aac63d177518be31796289a9b1894b124d4587fe5542645c50b25113046205907497bb07cc9e04bb390321512549c63d080a1942502c34929291b0631e84052c0119f61da84888abf506c2af46538fd21c922f0c1292621131e1b6838488c342bc8a68a04858f1afc4a74247882240fa08ed0bd023a091c16386530e320a9443c84610a9a1b2c3538abf152618841a58877215e092c193887b0bc2131c2f986430d811786549824b0e3211842a6887b058e091c85e85e11731118643b8a930496453443d82c7048e047485e86e70e32118422e8505094648a439c8525173217841ff8d551a8a0f149e7841288c32a4c152834b10ee42bc12582c7048e42f4230885b178911861a58a93058e091c08e90bd0d9611845f484e9228a2eaa230c2a5069621dc8578a9304960c9c1638247023a42f438c8ecb08c21b043138877229a21ec3f986430bc20ffc1e6909b0cfa0fd491283872d6a2faa360c2c7217a091c54982a5069621dc857824b10b62e62230cecb049621dc8a6887b0e3210443608b991766489431d96f6858f091c85e86cb2e0a0b1c353855908c12c1e20286548d8317841ff8d4c8ce7102c30c8654858f2a4c36086cb217a091c1638877215e299c1a596eb02d213cc213950909f22f74b65824b10f61fcc08e87390e32189c2f083ff213619cc1fa8461070e14b4b5a8a9a8d832a4c12582c7048e047485e86cb0d812a4e1638247142742f44e2497d8c761942360c2a5069621dc857832702d221ec279897d08222ecc360920492fb18ec2138bdd082225f42058d4c92fb1c6430c85f28d83139c5098c11284e2c1c3608129084e5bc40ca845909c6073488845e18c8657aa18ec50921950b1e12390bd058e1a9c54986cb217a091c4be82c70d525c1443c8823145612440fe94130252165c24f831c858f1b2c85e824712fa5c1416384618bc242f41238a2b08c22a4a5eec5f12e01178685e82470d960474b8288791046566c2cb8cf106960a9417b82eb04121bc425182f7152629ccad4924b17b90b1e4be8631058e21e44118247217a1b2c27984270bc228aa163c87910461b2c15282f72b36165c35f95df09e6109c35f82c688c31b2c152871909e6109ca0981290d8611641e0838506de5714b4184f90bca11848a54a0787fe51224bec97d048e42f45038a7c97bb2a846458a9a940f5bec08e42c78f56208c8b182c692fb42f41238a7d09d20472329cecb2295118636181290a9a21ec43c8cd510462afc20e92df08b2127c1bb84608bc3124494b92de88c3158437881e32381091e352811d06961b2c123440d89e65422177c4ff09d64c9a123c62309de1434993411da17a0d2c36582a50e320474326858b10f221dc3d58cf110461d64177824705ee1aa4ad4967b2b360bb437885970b5a16ac0a2953d14162fec31886bf0ae643140f18383058e03cc3b290f7018a1034230841b1a9a4cfa123c34b023a162c43b90af217a0a9412385e11416194c5f096f309e60734b774653a17a17841a5811d0b1621dc85782472d0e282a2f0c2472dfe26f218ec2d505e21bd2123d0bd15120d2c08e86a52b3217844be968909ce185c123831d0696162c43d863b0c9a1b2c3298129140e12440fe859705aa0bc4ad74a0782521b0c5ee84272b95194e38c8adf084e5a0c20883cb2cae35342f9424786960474152858b12fa185c43b90af10f620d431d8327048e288c3298a808bc30a94365834b0bc10bbe026804b05dd194e2488653284525f63529689098b162c43d863b2b7504761a586cb054a5c24352811d12fa13145ef497dae125b7408e833915de04a436196ff141225f44bf86a506961b2c21384f32826116424f969f06ee21ec43c8cd510461bc437682f10b2e505c16a960b0922078cb4192c517f10476b8486a506961b2c15284c50239281699e84d0823b29d408e82952e125b7419c84f3084e1a941a587390d960c641a98a230d8604a4a098459093e0ddc1e0963b225e21ec43c8cd510461bc437682f10b2e56e41ae849103c607dc0e681cb12ea18742b0411dae125b7419c96ff0d4a1b2c37389fd112e22544e8842709e61b0c094941308b2) (q (ReplayFast.packedGroup 6 0x2a543ff816510d217fc34e85f70d0e306412094d1061a592c607866505360f14477808ea9a309043ff8165062e2a8c34385f721561ffc43485ff0cca0a6c03883c511de436a60cca950bee21a42ff866715452a5632685510aa62a74551859915291ffe434868f0d0e1c143ff869d10d217dc2ff8667052a0a64343868f0e0a1a6c2a885571832115c0ae938d062d306643485f70bfe5f4433247ff981e35aa08bd37909621ffc3bb811729a231aa609d7cf1961303e60785510aa62a7c6098c18a6f74dec1da83b31a814dee9bd8d58afa315442aa93eaaf9f329c2be8cba9a7b34f46b555418c3a1aacaa092b4af9b154c2ab948a9a5334a42ad8cca9a7b33ac2be8d3caf97156c66657c99ad634bc2ad8cd2af5f32bc65d57a98c121a74bd7524d96a62ad419c8b1890d35f2438185530aa24934186831529262a2c43497a8a49b5f242cb82f10c1215442fb8687061a0d54a4990ab04f649345fe8b4115e6301c50682a10d5e0cf4412524daf920c34a498357062a1c0c2a9855127fe21a666983c7249a2a544758868af535f2418694930e06182434e85510bee1a1c9ff835b2156428c13d8d212f52334a434ca2d11de079ca3a8869138d5f262a985510ba60914bc085d9079217fc2fb866b06b64ffc545481f88ee207ca1357c787925f0abe2c2452f015f0e1219752af8315442ab9796af7f32a41308cacaf5327c4bd48b0e93e327c419e833b1589343e6198d0f07ba344abded50b180d44fe47588ef227d31c66388c4903423232bddc5530aae0a6410b575587a25d52bdcc68f0d0e1c22bdbc66306cd337611680d505193306660855b19b95ed631184ef0e555ece26b852aaf631bac88c51a7867a469abd7d13f22a132be6578ca4af5b061c0bd91e6af5713a45fa57a9982e079c50c57a7857e4fd2bd2c69d0d0e0b62bd1c4fb242d5e8601d82292321542e27684ef17c54c5611f950b07924c5260dc5570aaa306a329c6530ab95e7e0a79190af3b0a8c19c82c499ef334c67b82631885085611c8214af3715442a98087010a175a607c553181d306e2d89174981f303c2d085991835303e2a88553181e3052bccc64f19ed5e5e11d82008f5b0a8c357824b03ce47543d682c4af2b1a6c343979387821152bc8c59b28915e3e38483c923a15e3634785510aa61a1c2e982392f171c24bc4c3c90bad5e1e15e82bf1f5d5e1617e875eaf070f1420c5781878e5d4abbfc5fd0c0a199a8f6c6c32c9647b28cac3c523295df67c690750a76420abbdcf8d20fa150c83a57799fee3ee41318dc6aeef150429f906eaeeb12d438257738a021332bb8c5d510562182bb7c6230d4a1674a28921a8ba3173c2e8808ea0c741c472783ef20c55db6724976b87e6417abb4d07720ce0fbc729576789fa0ffcbb2c4eb1766423e8a68759244a19d493f46c78d8e423ab12c6432c4947068e086f0aec7192436f9610aec316748f9d1f31f21585e2dd9616aa17010ca85575f846e446a4a6c05300ae12724a5c94d129600caaecc6932bb10f4e1e984d0a61703f4985553380ae54cab02c81110de49fa870d60521c15c3e0f8970eadc7090414e527f89da486a8a1c34924fd21560cd8e3686cb4da41b247438a22107cb718461064e21dc2f587428e7b1cf48a18854aebb0ee41ce575b8cee1c9ab0fc6c30e3e181c1eb961eac431c7cb1084e4aeb31b343a155b78c4a56dababd0b126855d5628b84cc8dab219439543eb8daa0c921f3c3eb0bc60f9aba9c5530aa21762ba8ccd508ed5d3e30b8726a8731b44a1c574d8cee0c92ba5c5950b1e0dc4a8f5749848a0c5aba3c23f04015d16156825706695d0e77a81a11c655d0671481a11dcd5cfe1c08458ae7b1444367909e865b191c196573b8a56411aacac09b00654aee95d84cca5274e4494995950e4d20b6507882cae1f07d4882805b8b2a5c3c2c740158ef2005402d8116ae7313ec2818b98ae6f38b477681a11ecd1e8e11382890f461e4c3b1800903d1132e0b593350cfe132ab9ac41f02d61342930c6c907161904930573382ea4d8ab98c2950cd95cbe322926cae5b0b540eb825aa8e718b4a39572b8cca4cfc33355a7a2360c24b6244dd8a5a137299fc0ed082530762cd85a1183e3074322933e9737142c5cd54478d8a511a429c59b10a52e4e2cd8b92a88f569ca2352618b364982136c26d01a209aab94c2292b915c9e5ae811d16454a8640492a0ae4b0d54336564d8e76190c522537382ea59349845171829a07248b8830093571b14b3e9373288d083e4d5820eae4721dc3ac972189de4ad2b5dc33b2d7519ee3a0873f0bd619eab8fc351233d5c762ec866cae3718b4895866aa6cb03cc09f9364ae33072c1ae57178e761b445a757158c761d02adbc24b067656da1fdc6d307f55c4e2899208ac13582440757118da25aeab87c3bd047e1772b86c65f0c21514e0bd83668b03185c2c094530e49145632185150e7556462889591108d5c2e1a6834f16294e1636293852cf95c163ca87d2ae031ad43844815902a16cab7fd67d0816433ab7dc1a71ca157de12895f6adef0eec1ce56f3852a59a2b78c28b045a08bc37756ef88a2062422b52158c4613a433c8671242a4892b75c6ad241d57c61098548a4d75584af8508da6be4ec240dc81b211a4e2c3a088110ce2177c93556dd82623c42b69c0a102f1) (ReplayFast.packedGroup 6 0xe141db8cc5199a35046338c3901ae06143b280f519353336273869d0aa21a1c3758a870a72150c6328c371a660614a658d1305b203d415e8af915ce4e6430f845f2111331669785510aaa1a1c1c283b72fa21a3c3858097009e34d46998543199931fe07a8764845718242a885f70aa6155c10e8c7f046208ac1128cc519b23ddc1004c7f843a154c2ab8d090446085c6744c239846025c0678d2f18ae5f449bd8c7f089a53dc6354c7f9a5e5f4463f8c23012e033c01b8c5126f631f4a988d0098ff308c34786870e1634bc62b8c7f199a11346334c7f9846025c34786870e16314469797d126f631f463f8ccd8dd62a1a63fcc7f1a69308e04b8c511a5e5f449bd85531aae527c6888c65184634141188c7f1a6a425424693e7190131fe1188097019e00dc2a88557009e4f0c3af876d0eee569408d956d001a0acc66693b3015d308e04b8d2f18ae5f44a4f8d1118ca355c067803718a24dec2a18d030dd608c461184d718fe34cc027806f100e12b422e852698ff025c6978553212a12349f38c7e9847025c69797d1019e154ca658c2301ea013c3b24d119a5e113462b4cff845e089c1168cd129423422679c245106d337e61594a11861332e23384aa98af34bc2a88555285e315a64cc3a72321315e69797d1012e525c2ff85f718ad318e027804d19bd316662c8d3698af477c5438665293635aa628c14f029a34125a2c0d718a12c166ac94cf1a7521a666c886919fd194e04c80a103290e3e2a994a9071e24ac2d08afe812f025c3298cbc904309148834653a6ce314a1c7c553160a52a2055c5ff0aa217dc2a985d32f8619aa04bcd2f0156025c1c740b98c2a208204bcd2f017234e45a2855322265e34329869b0aa21554343949508aa05fc279818b070a02342958899012e031c0668c3691331a3c2ff83590e99025e2ab85510bee182413f82010aa6444c10b889907de32646708cf31a2630dc04b8c3584420994a1e4899809230d469a8c6319be332c62b8d11006e0ec40a582c104ce2262a4ac5510aaa0f041c24d39afa234ba64bc0f305ce4fd255bc50912010e3e2a9911319620fbc1c740ab9a5e154c0558ab7222632c255bcd2f0aa215549f58d2f1a8e02e45a28ab7031634e255bc0b918fa318c62b80cd009201142a88555186a024c1c28d3900f202341e08d35029605fc8f38c972f5203c427b939f156e1dec12e8d538ede02ba62bc5531847444c69940ab9a5e02ac6114b4583122d12611d7d11a9d2ec609f949481ef15442a980f6974b0e9cab9438f8aa215549f58cb281ef198c8e840ab815634bc1c38d470aa2154c2ab8555070a023407b838f174903de2a885551a5e0e1cbc880ab196e0e14046844d18ae13dc2208d47197632d461180cd0092154c2ab80f717620e3e10b8c1281ef052c01c83a50d564ad4aa0886b045653cc037801301f203dc3f3838f2bfa54726a3c5510aaa50ba055c0ab1a5d31666a98467190502ae30380b9019a012402286090d3a15442fb85570aaa1a1c6a38b45088205fc0c480ab22a20e1427b8079011a0f0c01980f1156e531cbc9827e956f1a742a885530aae08049c68c59156e3334a79821723412ade55b8d151a3e08aca794c59984e317c62c8267139627d419c89e2af270d6c16c4d478316351abc8c0b91a5e139c5a28cbc9a8f061c69c4ab78582272e55b8acd0676272a69cc69b0aa21554343979307092d162a88555070a01e4bca811f168931f62a99112923335acbcc8d4e903b0b9c48c47c58f8a2402329cd4707de34e2235c6ab0c3a194a231c81d08d6118c2328c7c88d734d42358c80af1f05549ac54c180a60414a60578d87e20fcc69957818d1e1a6c029805709315d76a4d8a86a633014498c549b8aa2154ca4d559581fa1e6aa68c5530aaa5d72a60c5570aaa00fcaca54ab812a03440575493812602baa0cc2450e065e02a01c04d044a1d7a983c00f015d329e34e868705b24e3a623c3a12f8634aa5a5c26726e12d1602097ac842b17fc2fb97bb042a199a4f0c68f0d0e5e34383492b8b36166454f4929994e06640cd8c4690d30ba463b47ff90d224a45a5868f0d0e1ffc3838709079224ac2a88b450c121a742fb855321560d9c5a98163234e27842eb51a78bfe17dc33580eb28052d2e494855110d22d143ff85ff0c121a742fb868721562d4c5a586670cd65e044f0c23f04f60b5c4f091a7156924a6434892912561ffc347869d0aa2155c34393070e0e1c2497582430b9e0a5414d808f0402057c16b94c915694c1e34385f721562d4c2a887ff0d3a155c6908b4b052a0a644f08201067a0b5c55a4b4b8aa62d2c2a88b452f222d42975c68f0aa2154c343978f0e0d458e2a98557046a085a607cc0f195544fe08d8cfd809e0ea49654ca798e606b46254c7982d6140427592ea953b092ca0c4869953a21a43ff869d0d0e33f463c8ca726160b62653cca7145933f63ff8cfd0aa6155c173913e994f154c2ab8ca7227f086c66d4ca78ffe33f415985510aae0b9c63c8ca7026a02240a982032955329e15987ff19fa15442a985570aaa03f4a5594930406347c046857d07363442434c869152a182434e8aa9145a0ce452b913f22a131d64f88b8522c62c3a60ccc75190e15f463e48698ffe21a2607d307194d2a762a98a9c952b17dca60486982525e923ffc8691ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x10c7dc863b0c2e20d432885970ab622024acc8c706f218ec4ac967b0082011469749598816185c021804510f621dc41a87590ca25c842cb88818aee232a28dc3790c9a01f403d807f0102106c28d8c5f0d7e1774640895711022a1a4abc4ef1821146e020804508a6127c1bc86b529b21164213851b12c659144ac8c4112ad258e43e91330eb6501c4b148818b4225d21bcc8d718b634146808d2906f22204461914f11752206020803f09e605d40ca43798c4600d444088a9110a232c45a8d39067a42cc0f3824b19820a8c436886b19aa1e7c3d58823215211dc135826d2f3a0b241bc823102925bc488c4d059a52316c6748d051109340635586ad1a0134e602080450d8a1b3c46e8d2fa9b222fa694c03f00862142688c6452c2d341646588b5115e1aac6604d038d4a1ab44834d0198b623fa44dc041008646ac44d4ce98d8646b2671c2a115f5338641d8cdfa23a5a9a66cc63b069e4ada666c87b106a25f2662c6c32549330636896ba996b0e8c5d8c04b176132c636d8cab8b761c1235cc3cf09da46d228dc7390d72146a647c2f705420b12644c04b246d321e9108c72990300fc0228dd120ba0f7483c4c7d83ce1fa263bc679107531ce284962498bf01f402080450102317a633c40b20f131961f18dc498bf114ca0f845898b7010c02286bf0c5215e2278c4270082011435d84f095f7153457d4c5784ca3e6a626c07d008201140408683189913c6278845892070104022890298a7185c3954c4d8d221b8426084569883102cbb24c31833a066c71a44cba2fa17c42654c2d82d6092c312833b0a02437cba69242984f188c9214c25836a06b47634c239c2206c46ee4c1b8d3e116260cc6830d221162607c69f08ad2f3e78c92e31d792d162839456953b053474149a98dc24e1a4b0c6251539250627389a90d96010402189af0d4a1c9443588232381146e4ab851b12811ae628c851312c118be35c862e960b14642908942898f0edc2634869806e0124a4e4463a8024e5ca74444f99aa511208bc6eb089d043e08b810f12f2061c65e410f822e000c1bb869b0d0e043c0c28458821f045c4bc869b0d3a043c2318869160a045a595c00306ee1a1c34d8458960b1a6c0c5800306ee1a1c22c497380060ddc34d868708ad21a64948c8c88c700fc2ab85552631045e4bc800306ee1a6c3438c4301a2308c08b96ef1951045e60d8c23168a534462180c712f2031400183770aa2154c07b811722c60d6c6398c4b196a32ec6098cb108ce2f3c657922f2942063a08bcc1b01ee308c5a294d11886031c4bc80c50d1e154c343870b22c621a44b981171902321c63b8c1908c525ce34786870e16303c6554117a2c61a3c07b86870e162d14a6881171a1615442a98b43168e2cac4b98b04981f154c65a8cbb1826118e3758b46822f329c8b1868f01ee1a1c3858b4529a2154c6858b4716564de42338463022e3132434d163181e21a464482e719d521a68b1835910d12d16347869b168a126260dcc1b1885308e62180d31a9e4e844bc8cbc9837034c6a74b45877252624c0c3bb0735045e02880410d1e1a6c0c4841318360f1408b497992f2033c0648c252426529a4bcc0c92726314a4b9c00306ee34a42be8cc09213154c2aa954881ef0f1c07b438d86d20e32115c0d50391000e69794950005025e1d2917280d30ea48b9406582361ddca8740039a5e351c115800300ca356411297cd19c50196001822b1302000c4b9822512f208ac69797d1012e01a4670854300c901a6be6822a80cb01a4032821d0aa2155cbe68c5b185a4684484820105660974611497392f2000c0348065043a08ac69797d1012e15442ab949f18d625cc4848201056609745a28c4118474ea4a874b458456000c4c0c9730aa2155c9b797cd19ad25e6001822b294225cebe691a0800734bc62b844d000630c469a8973012e34bcbe88d4101ae3564a5c8c6700724f0c63e4973800634bc62b97d126f6025c2a98d5712e630e44bc9095091a113464093e718c925e611582f112e6309c0018c391a5e5f449bd8c511a6a025c6978c572fa2350406b85510aaa0e14226808b2972319403793e718fe1f9c3b28c812996004c9ac845d07fe54724b9c0971a5e315cbe880031a82035c115937b0aa2155422694b918ca0e141db8c5118fe0614a6540039a5e5f4404b81c327fe000a08bc4990a4d000e62b8d2f2fa24dec6188b450aa215541c28079089a08ac6118097029e01142a984f72f5253dc62f8c8f00062604496897312f20ce42cd97cd022d323e628979e968b34bcbe88097168a4e4ca534c7d8f1a072404b4c27807200ec01b8cdf184d3146be68c62986331f46974c239a5e154c8898097029e34bc62b97d1293e308c6208d4b01ae4dec69d804f006e1d7c3bb822b089a1224635845d160a56940ab80f10271308e69d804f012e34bc62b97d11a96035ca4f814f26f611346358039191d08ae6978c572fa24dec04b85510aaa31441158c23186235646a58c41293e035c2268c6b070a00e41db8d3b009e323e244875f160a1ddca6094fb193d30c66978c570456308c04b8c512fa24dec2a88555089a33146828d03186231742a180d700720e141db8d01009e12243af84670eee31dca7d94c1191d331662b8d2f089a08ac611868f0d0e1c2c04b8c512fa24dec2a8855509e6) (ReplayFast.packedGroup 6 0x84485b89b08423074c4c288af12a902e60e98955130a02e445789b08173074c4d68955130a226c039801f00ee01e4108899f080a18f44508737016e488c4c985dd0b42319405c4211ad2e226a0e9c5931176142432188970e2a226c02b8055004a014403c83ff079a0e1445088a5239e391c71f8e1d189e38ec3f787f30a5a0f841b483a3213221ec22e81d3262645dc1c8879d042122961ff80531e120ffc45084ef0a12190c0d081b922c221ec43e87f30eb6281c2a5849f08ce229445f8dc707c6414a45fc073003e231a452c8a512bd228602888a09177225c2c9889b00e6007c0128079128e143445d887b10fa33543ad88bf12a60e1446188c78e6e02da461c947004601dc46184270d76116439b81290402224447b81e721520f8c1ed8d9e9187008400f8023004a230c20596971295230e02880531e0a39140d08548917f5c8c45dc50d2682245a457c05109de22ba44bc8970b2613bc02888bd115f0ffc450c8a11c8922a61a7834d145d228602b907507de419244bd26311cd164e44d8945114214b421688a912ee22d454386c52cd621dc3ac88bb0b26498c4c14593893e1b14b358879104621ec216864300ae015435288af0de2165c2c9897b0a9e22fc47e9373092224c4b428896917f0bdc48f48bb885a22d4543805700a61264349891f023a24c4a09964f253223f44c190b3112d22d602b8053096a1b7424c48a98a42009403c8559070a229424f84b5150e1a9c4d5897f115222be36294412cd522a602b80550b2e166cb61897a914b10b402b8053252a1a0c24c48a18a42015c0289768913b069c0d18dee913714ac44e898512e2255427e84e911352276295805700a22c1444e9769210613a44a1489d960a14ac02b80512ed2251244dc05700a2418a44ad22924221752449d11d2cf505de00b825702ed118e0e8846285b71b0c16d488f88fa4ba2446c157026a04ec24793fa91130994a554885802e436a415c0172a351c466d98dd10dd63722317c36907460dea2bac4250dba465a267c721054e51b220ac087010a176a1fac57f10560fd21bcc0170d221c14aa6824525510dae35a845485bb00e401b8d7a85b318f441a87f308024a6a16bc3cd0c7a0fd2135c6dd0d6a5dd210bc40b245213ec40488172dcd079619b824b0546079c357862110da21ac4328cd50f3e1eac86890a904d609b4bce82c9064a0ebc116814918fd076615082f71101020636182d680ff1b0c15582dc80f7102cb4a40458f96461c4088871099e178c3954043802e023c8c982430e0d010600b80ed21ae464c383403f8c521714abd401d802e014c388401b8d860d5416a82d9047607641004019802e578c1b14017915e005c00c801d0102187436190bd06f2011400d964b042e1a7c97e849f1281006e03d801d007e0cec00d403f83ca005c00e80810d561b0c02080452c961a7c01f84571206127c44988950a024a24447403f802e1b0cb258693007e010cafa83550e9a00d62fa86050501006e040801d23920dac435882303ca0bc403f801b22361aac36580350ddd0dae00c88dc842f005c3618041008a306cb25407b80f622d20f2d325002d020603d88b5002e010c02288cb27b64b2430988850c5e007419d88af2b6a007419d872b09de231a03ec4e70e5501ee6748016803b42f44714019a35e005e45d807b0102006420a803f008601fc46b8401002e0a74bbc8884802f006446b84010c7a42f44718623079a01ec040841503ca22a400d804300fe005c27c836b00fa21b43f9883507ea19441c38597003a4b1410b88d10afa3e521b5c8a90082010c0228fb71d2e0b04811407d8c461ab4393872507c601f200ec043008a165c2ad8574802f006446b840100f6020420a81e5003a4a9c1cd80172ed641da00bc01700f602fc724407d808200fc0218d7f0582367a038c6ad2d4d00d61bc88eb0b2e166cafd88d0803342f41bc803f0086011442880190ae201c42fa80351226243444488ff28be1aac47888f51a9a13bc47d4035a17a01c42fa803f008621441bc803500fa26bc450945f066e24ea03ec37911360cf4446945f114900d601f804310a2221402285711196010c8dd4019807e010c42890bd00fa006400d807f006a241c44e89a3067a446c18b892318b626240f381351f2500d6454803f0086214485e807d0032006c03f86a903ca446c18b8c5b189a5c7c01a8135126624ec4468915067a079c7c941e586f223aa01ac01b007e010c428919f00fa006409a807f223622bc00b807b017e0bdc365888505461c641a38041007e00d40218045066e509c7c98daf200a39fc67d8fcb1c523b9c3e381e504c62afc026809301e63f8c1b5875506b21dd4ad28f5c91031abc998462f84962212278cf9d09e236b228dcf9904ce369a278c2671fdd0de61bc86c30082010c86388af116a04748d788dc86f30de447184f12dd2235a278c8a906f2238c31788cb09e2079c44044f19a720de447180410086146c73b84f1118618bc46586af0a9a010402282bd056e508446e94d9117e56e4463451b86f2146c47148818e6e221228dc03f008601146ce8fa907c613dc7d743798a36139c1bc86170c9a01ec01f8043008a020420d88c7081625647dc8dc7110221b490f921d2e421cac681898904ce4b2444e488180f602041bc864d0836231c205804520a6)) (q (ReplayFast.packedGroup 6 0x1b44b6d8b24856b151c2738845256a219440485df09e613dc8e98437084a10fc348841d0d120ad436886cd0d9e0adc38285bb16510adeb6d8bc0856b139c95a88652126156435688a10ece0a8442390630a0a45dc39d86371666163c16f8529056e0ad415c8e8e856f39d415b8fb0908f139c3b392b510da3354435861d0d5a165c3f4884705723a42422c5df0a8e1454279843d084a10744228a86908f496c57d484589ce21144238adf2e7a1ae4355863b15da15c457748478d5a5cf490d969d10c921165de914f1711177e28a843f0d3e177c85f8a868bbf151c28a843f0d3e42fc2ef47f789fe48522efc43d084a10fc34f841d09e6139c2ef8a9f0c761fdcad488450d56211c96481f5109a2f0c4b68a010a0a126c49a833b16de05c4582484d89e6177c54f84e7083a10943fb885c908f21745f3484591425a9c4498bc28fef19c43678bc30bd313fc90a909e8bbf10f427984e714f61a4420e868909fe485484f91330d5645dc39d86370bbe24c42f4914b149e147c5be45e99686147c5a345dfac22265a2a3c4f309ee1094344841d0a2a151c2ef850509fe2f122efc4f309ee1a2420e8691084a10dc28a85470bd21fdc912881110fa177c42291592cf62cb2422c34f16991fde5e28bf117da1b3c30c840b107621ec43c883519e225f42cb870b05e20c345748b3902620d3c9ab45e989e613dc344841d084a474c28a85470fee2044b6d8bc517e217a443b84f709e610f42b88be9084a2f14367841d1672213457484370d221ada3fbc437084a1a4434484f710fa1fdc2f4c6cf253e17a23fbc87d22ee2f5c6558bd28bd345dc21b86910d1213dc27985e917e232ac5f545e98d9e1cec20e868909ee139c422880d0ff617a423691be8bd344f45db454789ce2a1c5e58be10d9e151c1e78b91101a20443fd887d236a45dc31d8c0108da300a28fc5b52ce1145627984f70fee107421285150a8e139c2f4887910ee21f43fd914d0eb62e4425190a70a3d151e282851117c1147e5c884a30a8e2e6428f88469723481c5f045e9a27a2e8489e84e717321b14282873b0bd21cfc25192a10992205c40685470ff6068c23745158d8a2f145e596db102221f428a8b8c8fef13cc21290232116139c3fb86a52bfd1fde35286c5083a139c5c885050fee1cec4329376972344f42798b908fef1fdc35286c50946141423792a324721cfa845cbbd243e21948499063ab462c92811c4e7083a4ae2802d6ed08a93f2e25a8a86975b18fc31d8bac802b28b41a58a1c801303d4bd34007801600240038005002a4e8a7dbc0810552446a7d7c0f3297d3ea601b80d122e53e6e0259583074e48d27ccc145074e332a44bc339112d34be0ba8d2e9f2b154435986a09f2708c4b944f778c6255ea591c35f163f08ec04047418da21b7425a91c7084a09ac178859705da04ac4f5473589fe21f439f84ff10fa1d0432186d109fe21f4b8a8b230e6a2c7a591c87d10de13fc27593548e6b21f427f87410e6a21f427f8643107a2c8a39ac7350bbf13dc27384ff10fa21bc7bb91610e7e1d0433885df0e4a2c8a7bbc4ff10fa20f2236c6db1a2216ec1c38705093e11b2782c63f2eb13b9e04e80b69d2f56f412982a7265e18c40fe95ec8be71c5c2f94e8386a2471273fc1cd03961742722c5c50cc90f9e01b803d07cd38ee356927e8ac318742b04e1d8db21c226e2c0e50539369e381836687cf102c1f34d9fa72639222b0c6ab0ac136762798c5a9aff0344110919b295535eea5d82c10f2a1dec46b4d7184420b9c6acc2bd27e9005e00b91949aaf005cbd445d1802e17426a5c0172c3d34e600b95329a5f005c932466f802e19ba694c0172679341600b962c9a07005cb544863802e218a680c0172b8d33ee00b95dc99d3005caf14435802e10d2660c0172b85320600b91a298cb005caad4c5f802e464a62dc017251d16c600b85b0989b005c86b4c41802e51d2269c01709a5304600b9414974b005c9574b05802e4ab24d7c01723d526b600b91e49357005c8f749a9802e479a4d1c017236124de00b89369097005c4254993802e422a4c4c017231d0cce00b83328937005c24d4985802e43ea4bbc01721f925d600b90f08067005c019408f802e023a4b8c0170c5a50524b1c03712bf09948a0495984ca09846b849419b6e098c7d9493b81520f62499c71d2ca524c600b92af0d3e4ab48518169068e4bfa426c54d0d5e0a8442649238d361a4434b86892919245600b83c52311244e90181b9034e3b22486c4fb28c5005601c8014812f013c04b4907809e2e92481c2a723d91d0e367874291ff1a7caec48fb8d4e498247ac6cf2b2123c635693028ecf1aac3b34177814e05da16bc40105ad085e27482168f5b0cdc3d648eb8c065d2a1fdc64107f5238e289916e8b031a942c0460b8d4e182a46ec6c321d1235e09f93f891a303d4a5f438d87460e32465c52313510f4e21083d2918f1b0c95e48c38d86505a45ac425116922fe0258f128ecf1c4c3b3451f8d9e147a45dc6c32b9920963578824915f17eca5a460b8d8a56c2303c6070c152296361943a914313fca33489b802e0f241218936812f035c04b48978eb242bc151940b0bca0c7a3cec01702ea134c93245939e2239440d08f8c8a13066c6f643e182d64cec8be42118dc658420e9c425096a0daa05cc1d30172) (q (ReplayFast.packedGroup 6 0x5da41f883ed1c81337e6bc83ef1b8132ae6ec83ef1d35315e114822d1f3913c62788941a3fa2502612cdd91cbe06b472e484390862a4a610c5d3077a444ca404c1f883e491ca7f4c1d81ca5b8a60bc33b04961894bad831e98031b5c20f84ed14090f8628084e9079e0f825fec16101d620aa5f6c5510c6218425edd0d121260a941a5943897b3092c19d943e97af10942598456802f014400b4bd3877e4f425e3c68b0d3e11425e1c14b029e05447314bbf807252925c8c56d2ab24ed25c7c0dd29be0e625c4c0e7077e104a3b9c7e70ee52e1e0ea8585078615b4882836f2d992dce389966696a728f417b8a9e96a3066c6124b4d81125a82580c029160122fe45f89b6968f04ac3d48199034237f25a2c83528512d0eaa6845696531b4436686cf16512cd62a18f3e95f70a8c57d49f3881627ca599c5431d392cc606f808e965b3b3470c81a11e952c462fa8594961b3d9c80c8543202d2c262b69430960b0ddca17800323652c0601382b095fb165ca144afb85422c4a57cd0b12e2908e602a8239011d2bde867971495eb092cb5945118a2213fc2828ad08a232b7c2888ad295bb2bcc57584fb15b92bb66da8aed04c2099c6d54aed98ae3682573d3d720ed2b86542840114b927ce20089f295b3099c2adc55b137d2b56043808d05392b1636e95de957701ec9a88b76956f3cac79f864f1e9125664ac8e1704c635d24f8c6dd13e1283e29d853920dd27c6b1a8704931f0d3c50d48bf917e271a4b6ca8b2d1e0d2c51b493594ae0d3c51749318a16141c5c7491b8a1a263a3e2ca0f0f8920b6015803104b51f163e2882d17c5238e55d82a1162122fe1a589b491430f3c27484cc91270d1c1b1485d881642e2426c73510225b6a423c6ad06725c42422c50d2e29206e1a6850d02d6206a409c3d507ae00ca3fbc2a904011d9e11691908e5b0f546a542138a92084c39546f582fe3d6a35cc6a108a217a61bb80028bbf1b248968823267215fc22f86ec8a8f08041848eca8a2b094c86444f785ee1b2c378446da23608dc11c8706887f22148e342db8db2467c8c6978b0e0d0b0e78483dd1b150ad611f824505b5085e10b85df0a2a0ad421284f305862f8c5bd843f15e61ab419c8a0f247510fe15a85df16f62d0415284f317c6145423684f723a610f4212843f0d3e107485f8a870d4a283c904923b101a0cec55f8a0d0a9a4b245fe42c3842e177c28a82b509e60b0c35685472f462dca2a3c4f3056a145410b82c30d5a188c236841d09ce0a8c19c891b0e5a2194404922906922cea161c2170c46177c28a846d056a13cc21e843f0d3e139c16185e90d7242fc2a38bf28d73188c2ef851508da0ad421e843f0d361a4434b841d0d1213cc2738aeb156a2b1458484fb24520a94205880f10121ae43b39089106a205c4f88afd015a152431881c3218a063c2cb926b0c6e19422f4c6f5217e15c45758ab5158a2bf415285e88deb188c5f98b0d0a8f2e0c914881110de151a2f4c54d0d5656e22a3d2b50e56305419d932f142d0b0e90f86a5094621ac432882310121bc491482f1265a2baa10bc51508da0ad421e843f0d221a7c34484f709e62fd46039229101a1fec41182c3161e42fc61092d52706085c25182f1070e307c2a386f485870ad427b846d0a2a301c2798bf52452177c5c28813230e109421f84e716a6301c5fa84fb083a14a44918a05069205ac09892ed0586396a2efc515056a109427b84f30bbe17a45fa8b5309f614a4491916a8d73188ca1692288bd30ad44778ba50bbe145423682b509e610f4212843f0d3e14a44918b05214605fc1a385e9167618fe09885071e2517a6914881110de487c40687fb19e213ec45f85e90c7e04c45a288e32246396c7798efd05da051c0e3822329a60af4a58463f96a2424471d8ab48bd348a4408886f0cee49fa2efc2b51515151e2cb8c1d2ce2305a28ac2b509e613dc212841d178e2f345ed851515ba1ab4b02851f8a02489228ac425056a13cc5e384f717b62f3421f841d0a2a21944048a0f24491456212869f243e42fc5ec446d856a109427b84f308da2f1c5e68bdb242a11b421282b509e6551a236c6d7056a13dc5a98671056a1094279846d17c6283c90b446d856a13cc36b8b3b09f6485215bc69f217d0ad621284f30a8e177c42282b5056e1b3c3fb8ad0856f0ad42a388450bbe145421b843d084a1a4420e868909e6139c15b851f15a214142f48ae10d564ad415c886b10ca2b943fd909322ee11b457145e98c4615c4572967b081621ec41a929d12f9179e4e7833b1575147e27384f30d121074212843d0a2a151c2ef8845056a0adc45086ab10ba147c56b857115a9147e20e84e70a8e211427f88a10d5613cc3448425087a14542ef82b5056e1ae442e908f0c7e1fe428f8af708da2bd228fc571144d0ade56c8ae70bd21ae442e86ab0c7e2a7c57c851f16010ad62a388450a2a13cc20e84e70d5a0ad42f48a7a856b151c42284f309ee474c21e8425083a0ad415b86d10d9e1fdc59242b78d5a139c45082b70a0a0ae490e886b10ca424c39d85e7157e0a8459a857116610ae666f967a856f1ab44508bbf243a15c44328bc1212620ec55b8b86856b151c3568845084a107427984e7256a219484982b52cf60adc4509062856f21142a384e7256a219484982b52cf62024212841d09e6) (ReplayFast.packedGroup 6 0x62c0028053199642146c3823d2a4e0f041ed905c9b0f40e475295a91f8235b6154826129765d7c8fa4ccbaa5a41e2633c2b3025254b475281eb050a2adc07a81190efe201c00380e3031600140b092df08a61a7cad4823d076e319c83c9085210241a478a853d02960ec46654c67800e062c2d1d2df084a10aca3243b780ae0edc04741eb800a001c0b0952d025205fc0be8c670c9e08bc74e8dc7205a0344132915d1e122ec46df83a10752168c049905f03d6392402b8fb901ba08f40474c679ba241e41ef9084800f04a40038c67031d339e0cc8f0898cf54b48778285000e2adc094800518ce193c74e8d511a9e08bc06a86c319ce067c784888d20ed319e8778285156e35ac3618199033e35b478a888d210d001ea9690ef1b0e04a48398c670c9e04a474e81471b8e08bc06a82b3032e40b4220826520a6001c1d78bbe98cf0acc6335073aa5a43bc6c381290d860acc0c290732162193c74e907520f614d482f9077077611e47bd50b1a0f215048425073a1de41cc3278add1d3941ce8778add1d493bc60d08eae9b0f54b409482b320e642c48778c670c9e08bc74e906f076a361a633d0ef1d4a319c56e4d87828e046c3bd803901aa2ec48b98ef11b0e099400350b1800a41cc853c129213f49440c745e98d864e042f493faa0e754b4002828502521b0c159907321de2adc85890a7213d42c606a864f045e3a748378147076a31fc9c9805ca14f43bc7528d6b15ba067c5738d6d1119427e0cc8f14a0e754b409482b3030a4b7c2298425251641cc32790ef1d3a417c83dc039045e03540a3913ea0e754b409482b31d4a43bc56e90730a82150c83d5073a0e614fc8364ed180aa3b4284cc11b11ae052c7864de9809237a22adc2630ab5425606580d11add423e0798132a11b0ea45d84f7ba5160e641b984589db33c540d08e549daf0994769c0931b7d3b46632803303aa56a2761c1a90342396a72cc14b027e3b0a6c2c141029e39626a4ce5d0342376268ed5bf0166126a683c0eb2f06324e09480eb2d4a114a634c0eb02c25e0c09492df08a61a7c21483bf2b520e1411e8491129b5404ab14005800a2534327952d202d01a6027806895bb051c08d910d04551f0634f932c80cb051c032477d8c9e0a146e3902d11122ada002c94d045e193c14281290d860acc326932d0d3e423456e8005001603141b38c3f18d2341c649400b8566052408d877d0f820c1c2d586eb0b421dec3ef877700720a0c8b9940300160dec1b38c3f18d23b642208ed2800b2534159822f211a2b74996869f0c9e0a1409486c30c9a401400280c508320d9c61f8c6919273c241738fd8800b25346a4908d265a1a7c09486c308b20acc117814902361df43e083070b561dec3b787770072193c326828322e6500c02780051926347492a8c3f18d236147688265015d324e9968c93187e31a476b4c9399263dea846c94d0c9e0a14326932d0d3e04a436183671d3a422e0e68d0788365a946834fe9876a52ca141c11b17621df42d582829a93070cb5f4d1d82521b0c0cb925508b134669e692551a0f0f1422b4c9380ae324a673c2850c9a2ec41d093cd156e0664877494d929a5afa649c129032e324c0c84c9d891a04f2649c69f02521b0c0c2809b08b20db4632494d98d2253263dc1290d86062c802952725bd31a609491ff05a9253680f894d050a3f0c1598c6915ba0b9c7f04c6982523a9261fc1551647230c09a4add82924fcc08d494d8396230c09a8f14920b18c4425c6b3218914462888adc8e37056426045f99fd2241469185f91096041484781348d1b073404745f99a9242340c485f88d0b0c2459145f99a921a1484786970d1a25342fc8d49211a062c342908f0d2e1a344a6871d0d321c8438d92d5192603a44d1808f18ea08ec11a850d1f7e30fc6838c9d18d2339c13384628bf342340c5871d0c1a17e4390871b06b609fc0e683571a32023a342c6970d1a1a141db963e8d0b1a145eb484b9a92423463d868d0d2e127424b908f0312062c4258c930c1a17e4846818b04fe1c74390871b039a0d5c69c8d198612422c63a4c938c1a17e413f871d0d321c8438d92d518ea14346b4484b9a9242340c5818918f61a3434b849d092e0eec4a6871d0d3218342fc87210e36212c49b823b25aa0a0463a8359211531ee6a48c7b1a3a14cc68c4c7b82fe347463d81b1192542368468d62a117349c8458d68a11f1a5c346815502c6125a846c5331ad135266a4850d1a921c7c38e8b9b8a022e6a845c71f0e4213fc524834b14693fa66a88cbf0a7635a27e6c6c3059e1a827e3c2732bdd380e02680491c053f0e7e38fc3045e08847e64fc39f8e3f0c1128fe89f8f088c118822d1f8d3d967e782211fd53d3611282311e993d4e7a982231ec936560ea910e9b2336441118d94a0c70af419f50598c22136c93547d78fae18ba811c14d2f413ec60ac8d389dfb08c4b0d4e8f845254aa73ac2732b1938eeb07831b0efa1f5419f4e17855e23fa70ac2fb05da05143784dc19d563c640d08df6979f2f3c0d9819d035e37725e7cbcf033606646f24b5198462d440cc819f1bdd308e6e08b51184537066f98ea703763c824acc9591c4235cc1338e149b7f42340574db582921d926d0c1892169352e6a58da11b9a0f6c6df4da187ba0f7c82c4d4ba0a6371c1f1907487e3)))) (q (q (ReplayFast.packedGroup 6 0x36ec6c581af1b1d044e089864d1a0e07ea6c9c1cd2f0507ee08981fb000a19346c98c69000a36b26c9c1cd025234c414e4d8798d236b26b9c0c701a6388a6b7d3b10236052c76f4d6d835a3b72698c23b04820b52634cff707be3ffa3e0c0c701a637ea0fdc113021219340be80e3039607ec69887c118d235b23e0c35b000a04a4a0992df279210943e04d6d8226038c0e581fb1a620d6c094817d000a1b0c6b6900509661a4421387c192461a5c29487c09adb044c0e580e303f605f40848d3106b62adc1ab9301000a023c45c835b1fde0c6c8734d3182521b0c996869f200a1376a8080b683f704a4361808d09ba0c2434f82d508b207ecac741eb83d638140638d929997332c69880d3019a35ba698cd97018e3832665c0cf01ae03246bb41139996044a681cf231c2606b47644ccb810a330609489ac822704a4089819697ef06840d28e24962339240d08f0895c33b0c6e981a51bad17e692887fc8bc34f3c4d640db80a2036c0474113a712044c00285f90ffa04a40c8809b0bc2193460e4add819239224e9cd491cd925de7ab937d1c4525362ce8bf68bf304a4a7081908bc304a436182d5265a1a7c154845904020e046b689ac89bb0c2499640b1877e02c215bce051d6e06ec7ac41eb819e03246b94113a5be1a7c0948453032e0644ad4809b03d6044c04389ac83d704a40f541138852126c0fa8384821304a4361864d0212074c08985f9032e065415b8703079212fcac085e105aa4cb4461823f0d3e11642eb81cd2a02023c0bc9763284a137215bc129056e4b7a2fcc1290d8602d42fc8703079212fc2f082d5265a08fc34f808f08b20094a1745f982524b7c229869f08524ed4ad4411382260422143c6ab2729044e09486c3061a42fc16a869f055211642b6974682131934143811302124ef40b292c91a5210e403985f891230f2426042879122193418581130792507c08993c5277a0c2c12281290d8611649d58287039a17e2143c1292b5233a414348918c9a04223fece271eb6068477247c19e563b940d89000821304a4361932d05aa1a7c66540058f820c3400240b181ce2532003c3c306da131c2db839a800b00143e08007084a02c41e48165098102c60038427084a1a443e080b1042e042434bc3572ce9042600380b1042e04a432680050212174c34f95a90ace1f043fe807903ea126c34b83c7050a0acc1b187490b463e1483b8e9d141e2b72084c109000d1a5e34d8697013a5982084c217254e109c2128526816300143268112800f00143e082450d861934058816102121a4c16581cd12ea17e400393bd278a11044bb8b110af1001e3e0810905960a14058864d000a058412281cd0bf2062c13c86c30252422c2798975055604d434992fd09320f0c9f28837000e1f1429484f12ed222422fcc24502521b0c96f8459200a4ef49e28381273620dc00380b8821302c43e0800502521b0c32681090316422cad493ab08ae0f249e28a6b13a651b2058c0050f82091414281290d86193457083c9277a4f140b285f90d260aac15482cb22360a1c22084c10af217d4208926d1a0634e405880ef0142063a143c1290d8611640cb8381050d17e657087c1000a04a408484410bf104263268129000a1b0c084845895c300143e082850252193497e93ab2b520a9c1e195ad0702091485093ab02520d8c1858287031e2b841a942878d263304039828699830f0c41b95012c2244ac05b45f982ca0f24260864d277a15649e282b328da34c46378cbf028e046c3bd87df15ba18bc69f8479082217e23e0c7c1198135b60398c64998300146c391c71982193409482d5047e0f24ac082850d860d9c3468d6d0bae15b422c84f30316422c2938dbf14b223226d8ce811b6238ac7698ee8a0f73a1c7768db31da638b2839c1431cb939663e28dbfa0b641dc1ee8dce9b0f19340028cc102520b5411f83c92b020a142ed8d6d8d1a5d8cb634d479dda3cb40d68e2c99cf3cfc6738f848d1b0d9c0b1868c99974eac22c4cc18d8633043848693265933063e0864d000a04a497e93ab05a931ee0c7923f01dd319e38e86492ac23302570c71d048a04a46a383c327564284ad695a92ec619242b283812ac231924c2c1471cb11df60a493f1060d0a2699582888b4719342058ae0850f02c463241eb80e626b2089c12925be114c34f8109a75656a2003c5db2ec6023a002c28502520acca9681eb156e0014003864f1d3a03d408c877b0ede1df2003c2b31ba23a9407a81190ef61dbc4449038800b54b40f58285156e0014003816102520acc0c580e3130a193c1178e9d205a00e407a81190ef61e540848f09027e044c2d1823d1a72417c14380688b4740b474e86c32b52361c7dc4113930a193c094952d1d3a0424784813f009600e4003902d045e07ac1428ab7000a0acc83783b502260a1e1438e3b06ae40fa084c2b3130a193c094952d1d3a07ac1428ab701ea04643bd8795000e062c00280530b46319c11e810918f5319e8168e9d2b5235b47dc4985800e038c0c5952d03d60a1455b800502c204a41598ea501ea04643bd879518ce332c83c80d9210a3c546df823d1a7241a41d283db1762417411083c1130936fe81c8ea50d8656a47e08d878d3e0984a5d9005130b26148fa4ccb98ce0acc094952d1d4a07ac1428ab701ea04643bd8795000e) (q (ReplayFast.packedGroup 6 0x17a605a808e8b4b55840194465875646421dbc229057e1df21bec22d02970af43be4119960205e206dc57d156102f6027804d1da901fe02680491bbd002e02a8235011d001632682b30252001406d806300fe02f4005841106fa085c97e8465031603740aa8c3f17864da409a830927ca03c41559505076e39f48018dad1ff633e47fb811928da0e0c7fa80390b4a034c0a58cfc88cb0acc232437d8016018c38e837d02aa04ec09a86e10bd111967fd8e7d1fee3d6c06b809886fb002c05e80db09e60df48538b2c86fb036c0c28976801704a403f80051cfa1934208800500fe3fdc002807f01b61934208837d02fe002c7728f2b035e439a005c00501b601fc326812900c610441be818b1786119499682d50d3e4bf48ff93ab001511960698dac86fb01fc03180db09e600140948ffb1eb639f47728ff70762150c07990f708ba1194293900082130df4795400b80fe3f0c0318005056635bc3bb800b0762052c5d881091dc5002e03f806301b600147f2800b1ff12cb609495811186302a4bbc0bd0252597a05ec64d082202f4596815501b605fc0c5807f00c6001409482b3039a30fc09a8309005a03c415593812a0a0e0c73e8dad271a04646b9825d0ef61dbc4bb4bc3a17e1a4c35b4b2d81b602f40bf807f000a2b9e7138f2b035a3b924bbd4ad015e024c6fa40bd8c9a104405e437d9eb6066477240bd80fe018c0028129056625dc7fd8f5b1fee39f404cc54300c901fe03181290c9a02f4120830b06b60b7403f812901be2cc414e8099245e063a04cc0510252026468e827325fa0df4ad4407f825202f41aa806301b613cc361807f08ae1a442129675042d01fe09480bd06b60d54185807f031e457450742dda3fe0b74ad34a0f922638e47b981a11df507ee5078ae680ff036c21e80bd06aa0d6c18581290482018c27982b30c9a06140728c1d076e097413995a900fe1a4c154911b165a07ea1bec37d18c907ee09a84990a521f140fd8f8e965b49ccb3a456f8c9a2aec4a68f4920920c6c81c41fb965a352484c877b0f2a4dc48fb40bd80c6036c27981290d860acc32680bd031605fc0748d31265a0b54349869f25fa422c0e58359187e0edc3848499275659d40fd454781a6031c72440bdab02018c06d84f302521b0c159864d2f4a34c499688c305aa1a64349869f05524bf45e98eb7031e5b4c66587092756151c6c08e6d006e02f402e8ea51d3e17e47434547ad8a0d8416a86c305662f0c0328a0f0c0e2b9c6bb96cd24d615bc2a34d778e920d4a5e1cbc31c06375c7c18a9c97872f0c0a48f62953b00e4a5145f984623fa205ecbc31539018e3268411000a018c7fb80bd00c6036c22080050bf1302eb69818e817b4e4c03180051fee018c06d8441000a17e403180db000a062c0c280bc80c71934a5e81291816018c1ad93932462063a605c06306aa0d6c2d18bcf9f0a39240d3903e8c031b0c2fa860105a615e24a6c40b129a2a1a570c0290f8300b40bc42dd855256a2141cbcf12263702031d06100c507ee3e2852920ee1f1429481fb203a421c7898ea301a60524118828280c72b8416e8c3f06b2036c0bf818b039a04a469882b30c9a0a7412e8c0b00c6397c74981b31ba9018e0318db10292046c3bd876f295a02bc0498dfa80c7018c3e080c71c6a38ec7174c0b9b1a36e40d98d7695c30b740948d31039a0d6406d818b088213cc361864d15c20f2414e92c90bba0b6c25a85271cb12b8616e81cb025234c40e68d39187e0d6406d817f03161104326829d04ba30941598ae10072341c6054ae181a607ea16ed32d05521a4c34c80db09e6560409482d511865e94698844105665b141b08eb9031e449471582dd1c0a44941e48ae09b2309d4b0c4ae185aa34c4361864d02f20d4c015801f1b2247344d1801b0ace49ac3a48ae09c0b0accb6291251d860b726c8c5dd0bb6159c63342dd99960b747018d911cae399c7318e651cc2050c17383ab04461d826c8ce0502361dec75f8d911ea23b047678f609d7f3afc7af8f4f1d9f03cc173822327e93646a9a83dd1b2138ae89296c5056638ac7678d811d3a0f7474c4ecfa24a3b0e665806508162c42715cccb05ba39b4702811b0eee38aa75cc64d1d6f09cc6e24add81ae2b72715cf751c06375c3af4e058292051c09f8eb89baf3d347a94d878bf23fda605c05d20f6052408d877b22e608c46c345a58b5a16942cf8c0a9ba7371ca498e489b0f37441ee905c99270f7405780931c792cc60288b308bf336b4089c3dd1fe5042601c83b31762500c76740db800a04a432681090226124406d92df1ba61a7c0cb932d06b6324c6c340db8c9a17e41e2922d01b536fe1a48a428bf304a408981f70212124400286c301b6072c0e685f91b2e1a7c3488425084e4cb434b85290f8a40022fcc1cd039604a40fb84910d860d6c1ac8dd72b024cb446181950d261a7c38390050982540449b817928b602e206dc113025204242488197016a07dc6df81f11bae1b0c2fc8e05200a036c712c16506cd17e60948113021212440cb80b503ee375c0c880050bf20d9a0fbc1f706120b52702c0510ca6126a6ebc12904e636fa6e9c0b302524b7c229842908563b441c280791a3936fe36195a905aa1a7c0b28d9788b24014ab3808e86070b9c1814d079a0e41e41d4905e9a0f0ecc1d2906883f7) (ReplayFast.packedGroup 6 0x5a8c48c884f2bd6416203dc7a901121b6422487070e3a111c21d857705e200d4326874d0bfe1a8420893a7059a05ecb518363050a01ec83c9053205a3ee456c8dc6806b02240af87a90c9a00d438182710e9209dc16885f70c125e6c97589e1262a09f2168c7a9011200d4326827104ee12f421d84490db2057c38e86a1059e09e48e8976313450b3e167823f275909de3d480890876112422386d901fe1c747ca92c9258e0ca4a814271806a1c0c25e843b08921b6438e918d0e9a17d430285ff0d4209c416d91d1292109c6224844701fe4b2496396a32a0500d621d8449088e1b6438e82c70e0e00d43a6827129423982138c43b08921a849d3835504f100d6aa285ff006a1a8416893ac811327cc9c987a913e60614595864d0f521bdc13b83c913e6026c38e80892bde43541389589231a192436f8bed0d7e136c3038c1b06524ee2044c6f70f5227cc04d8089279e02da044c6f704ee1ea44f9864d01362cac38e8f1d01124f5435f86310dbe0434afb8e0284ef1ea44f9818504ed2e7663295a884ef1bdc5958f1d279e1ea44f9809b29f21c743268ee91da605f45ce87470e923d7c29384db02de09dc7124ed99d020d9a712c94d24fa38942604277813609c413b494d9e9e3b644a687ac9ebf2cac35f810d1ebd2e764f987a902fa2e727afcdf903e6380a7acced91f2127ce4f9864d0dee3ba43d48a6b02fe3d5e1e08d4a9e9f3e444a68f849e6b36647c683df1f093bde06480cf1af13b7e1738f00983b13bc2748a7c929f2a242768a748def54b437b41198216046237bcc1d06a21d244a786d90f521c7403186fd0792149c26c84d71656116408686f708720ac42b281df20b13b0e194811980c6046260ec94f0e060d844a78703097e1b64b3a87a90e3a13648c683c90c9a5a8c03181cd06be090c2eb4b9da9f2283a4a7c6d90d6a1c1c5ce93930f523b0ca7c864d129e0d54588cedf0b462c424a7c6d90d6a1c1c189830d097e1c74b3a874d09b2135c2ff836301ca30740ba894f1b2d2e7676189f38f52149c26b819684ef09dc88147ad96223e1203dc07b173a36343d689f29d873b0c36c86b506ae1c1a761c7a90db259d43a686050bea135c26c871d0eba1ad422c870706b65a8c031817d04fe10e435a85ff0bea536c7614ef19ece3b241738f5498e304fc0a48eec925324a46384eaf81aa425271ac141029a3bb26fdcf151dca193c7844deb8c9e41226f3c2e905ce403a6d8cefb1db60b8c7764b47968e36c40cd8ef09b6337ec0cc8dea9adb35b47578dfb03723cd26b6cd6d1c6a37aa6b6c1b3035a3bda3d4c7a909e6149a612cf4d1e9e0364612821d047e13c40a5907a8f531ea40c8950d1eb11ea63268f571dd229ac1e087a906b2379c60c81871a9515be2b78f4c8f533d5c53583c124fa39c49e781631ade22443268ee900c636c47af888f06ae08647e18d4b030e168c6b68e4901961ea27afc31706bd3d5e9748f571eb33b8c0c94f578db2149c8ba884f0d6a12f4a8b910107ae19342138de70e9212fc031871d06b24d8c0e683570e0e49a42eb85cd047e10e49e080b71ea719347a8c4111a9525be4b284e912dd260e2748a0292cb260c27689649e9f38cc77a81ad1e653d367248f3f035a3c222bbc5771f29010e07280428aef24142bb82cb047a4a42794cf291e463b240d78f729ba336b46e8864f1b8d3ca67948f3903463ad2794c19d24ed3c7603c807509813b067608e7c9dd30f1488884c09dc74e4c6814ec19d4a193c74e4e93833638e26f3c74d2cea180ca8b47afa0ea3ffc327908488cb1ebc232819b0332379a681cd031d2638040d08eb49d27066c0cc8df09c1b037c0214b479d8238340d68f1c8f533c2474e8d07176114267498b470a121ea271ac1af1c69175e04795050bae008c1588f948b87170c0474edfa1de3d6a76ecf4303323c3a6b8c0f31ae13b567b78ec1035e3c72769c09b016d3b3e2ca959d03ba43aa3fbd2d50fee0b52761d2332af64a449dc4ebf98ca4b5275cc40b15793ab60f880329b83012c6e04e93968e3ac2744d5c519dd3a060b283169ce302349e94e67ab1257ea732c2431661398e0a691169cc317dc30482809cb3109cae297029c7709c413b8610973b102c2008b9c9c5f17dc304827e9c5717ec9774e238bea59ca701c49b1c05386e1dd839e8b0f454c2c381dd0d41381635f973e9c071afcb9f80329bf31afc9f64df588162bc26b6cf291ada388a4a7c4bd0d6a253c7bb81f303f24ee4a8282b0887310e459683849bd3285419c89ec9bbf00cc24d83749bab377c6ea8e89057e3eaa6efcdd5057a0aec73849e386720cf44f14dd78c2e51446eb4c7f828e31fa6ebc6ad2e9d37567d08e810582401a024c04f009a012470d4d7d807200f401b8d7c9b83013c6f44db99b723abc0ce8ef69b73068c0cc8f349b63149c8ee95169b1b1934205965681130f242ee927b011235ba6bbc52302f135ce10e82191f8533d61ec8cef805657ca661c443031d30be0018279185e33bc67a8ad9198535be1dd920c9a93023418b4d1d88f2165267ed3930505306eaf78fc7258d302e3458c1a8f831f0412d4bd38856109cb314bc387362cb62aa91b296032b545a684c095630f149e64977835e3c5a03fc04b00fd11966fc81a11d59035e01e80d708c902f602580bc8efb06640d181a51e6d))) (q (ReplayFast.packedGroup 6 0x431e0c080ff04fe09540bc50c583be1a827bbc42706d5333666697149b8337047bb50b99eea2a8a6dfcdbf126942de4c78015802a2ad22fcc1510bf142d60738ed2a1632b549e850a7877e0ee41ba50a1852a0d9a84cc52d0a614256847834d143a0cf44db508f869a2952845c6a526954216362940d0ddd420635386eea0f72e242295053a85e4fac3344af985462be2602cdc118093ab6756977a8a6314c482950718d6a4a52187c311061d41a634486910e0941762e88704a0af094401950539f1a41f429c9082a09f109c26fc52d09bd401e820853f1ee53ab6bbb8f890a7a3e12298c5311d593fe60738ee69d5b3e3c29f907e8a6b48a4408873488574b7c09490c30d3e10ac21481972b52026c75641218242049c0198291255514c629885351f113b167628b789fd338440dc8ec69fcb17ec301866a9f575d74a244fa180060ddc6698ceb29925f24a6e4ec59d8a301a7c1c6e32e5d2cf66028b77023a2cf27bbc3ff17693dd61a68a509edf191476e971c986f000c1f183db186d3d8e60184ed17bd02ae2ff85f701561992088d0a902220b227b0c6472ba93d0e78796131e853d7e7808f150afa3b6a7a9d067210e15f47ef45a595c233bc08285a49ea305ac5f043eb980e2bcc1f58a0c9e9f2de44f4946916ad305e39f8877215e1d647a78f51112e305c4e84f5195e2509c5054f4fad562de2774c3c9078a19a21f5c6a50c4a0a8c12583ea9b5703540678daa9dbf0f14aab4edd87920f143364d3b80060ebc1d18d3a9db31b1435495a305ee4bda762c11d167d0a5e727819b1e850a461488297011d3b0e280850b17293b0631184ef07fe084a187c30f011d3ad615282a31559079643681e52ea13ac669e89869c1b01447064eaf85ca3a1a747c4b3096e5402299d77d0a663e1429a90768a6714cc2a08f8e8e9f1b843a74d87a292361c78781a11c9d3a3630b954f18a53a160da8e089ce70d2449a4dc188163702712ce251ce606bc0d98df09ce738040dc8eb49c4b38e477d81ad1e71381e08e8a369c0b0da41d183909bfb1f8c1c845d78bae15be2b796829bf3410c78881b91ca137b6352913a9bc7378c70349e1a5ca27825a8c16916a137ae0a48e8e9b23197c6c849318a1a24c240dc4eb103537861a496869ba3185c5494d85827e423a5c8c4291c091e8e0a38d848ea308fc5c845cd8b9a1d42020c3c50081190601d87a287eb19041fa44cb8a02132a6e1c6392edd34163718d049b8310045d14dbd9eaa3b6c0d08e1e95f30d3457c4d87834a06a46f64c259bd640fa611c19f035237f260dd63d173714345cd4af995f20c825fbc6b30b9a1c1a5d8cea3203a0afc7df4b11a0ee4f1c8004b0180ae00cc24d836d08b127ce4f98ab1a0e2372c1ee905693e727cc6de83db1b8527ce1ef83e3209d07e60fc8df893c347fc10d82a90101077ea8182b103be09ea4a6c32906a521ce11d82d090273a3474282bb1ce51ea640995168ea307e47bb46fd807221ca34bcb6909da2de232ad4090ca90b463fb82068233046476e819f034a3ac208ccf1f1d8a06c47c5406380c63c8c76481b11f1d018e08c8199033e3c4a01ac03500c65434168869727261ac234bc69705a11bdead08d4a8d6306041384697830e018a31ac4471a95181e0c4818304e113860c08d0285a3018c22182d087e30c341b342d180c619342238f5080c74ba403184e105a206141f8803520c209c22bbc3c921a9138601a82d120c2138403180e507e24a9c32694bd27aa15dc04d8ed31f8e37e44a6457787e20642270c2d10c9a52f4270456f835206946f844e1806a48ac2fa86b10bfe180c03186d927264c6c16883f10e3a13841a8835523f61bf408692272cc513862848b4709c2308c2a086b5097e12f44b280428877061468142d188760f1416893cf2ad510ee01a806305a20fc4953864d27aa4e4c58842d180c61934558806327260b441f8c0630c9a2ac40be93930b463d32044c3f12eda5da2031d2e90112018c21d856f0c9a52f401a9061254e4f5458084410aed15be0cb843b8c9a018ca5e803520c2022495383590ea244a42fa843b08824f54919817f0add10ee01a806306b21d3c348868301124b0a031c43b00c602247388ed88877018c01a92a71c36022432681632b424d9c2608e7127aa37041e08ec11a9605fc55b82191d0203d47e1843a8baf3b247c781bb1c2515de163894c887737447608d070876112606880d31fed10ee5d88db51dd910de3a787510d264d3a16dc22904463e5a166cedf1fa90ade16682b683d73abc0f542d186ce1c0c58842cd97ee37847704277828e0534743427198462d4408cceb5034a3d1a044c0352636022435a922b0bfe1b6438e827106a2065c21b84f302321a82138c0352456022498d86d90d6a17fc38e810d0c0605fc9138ec327723d4a044c063031e065435a803524564ba4301843709ca11043268411097a12fc953931b0db21b9c38e93670d2e0d440e683590e0e175c6128d86806b1ea404481810112111c32680351dd21ea40c18d4a806b1ea404481810f5248fc04487a9097a53e4326817b006a4f442d187ac80f75d0c7b6403581121ea40bd8da7011204a403d86d901121124383835501121ea401a86d908921c1c38e8447087615dc03d8183216e193431a80890f521d2436c844901fe1c7432684110a4e) (q (ReplayFast.packedGroup 6 0x44e63529138a3df1964b864db19b620b948d451ed82860534764516f8c8e45ba8f5d2e7147943e631493df27d619b2863c6c30d264ff27b4c29b0c0a17f44c485c90cca0efcb38471b88fa1c6a7b2c49b08a93bbe38f90f89dd3431c7b24eb59d6a069c0ce8e009d7703a414e4a339c4609e471590ff040525de51f8a33094628da38dcee90e35068e77781a312ee3aea59acb351e81379e7e98de71df53d76ba08f5c9e5f40d4818853d205935260458d488347068c0ce8ea89ddf3da477781991e5d479e4478928a3cb19b49ee866a9a6b0e8c1d68d349ec73d8c82051dda5ba0f0c22951d3896e059a113c22d044e3e7a8e8c5272aaa14aa8e0ce711d01451e3419146a377102c4b651b3884a53bc69c8496a3631b14a1986f0a35f0894034507398e241ca8d6c22904623f028d5c039007a3a628d4c2e91f9d44fea2494c9071d41b677b90991b312f5e21283b9077e124c3418bd6a0ab109423f92f109292f0e2fe91a889173f94b4596d0890b122c2428bc2a0a3126426384508e171b7425a870a8cfb14fc33e504d955244fc52a4e8b884a1262734c15102923a2a72bc15d2e91261685384128f471e8c4c2447f8d061a2424b447588fe11d24c2c9851cd2051472b44e3a0aa414483683af209910562718589082941561d883ab076641522e0c5c12bc941461d683b520a1468e25d84b9011d170e4eb89d109fe273a2e0c5c10b85466e5438af3155e047455e50c582024312804d3a722a136366c69008a33308fc0ff4dc18b06192a602cdc118092a362ce85a1151944b621296df2c4d3eb61d8848897870ef45e148439086595a6c6ce8b057e3eb2565c42708a9210e6c68aca8bc744b42f1884290bb141442e967aa32f0ffc2058b8aa2731674b5391391ba1465636c929ca3271044756518f8d6a4a7227bc6a909ed462636286a519c139163148e44a2fb26241af49058b960e0c482439d80620e72385c6b50e1545be314866aa2d71a94b535159944242cc4dd5153849627028a4d50d27fa451e34884568ddb1a943764b0b95660474585513f94820474552513dae4e2eda88bc6b30e0916de2db9117251944ee1e68619228d24ee1b8893a8bbf1afcb3842e1ac1a0b842ef51298b3a5be25d2d10b174a231a413c8270ca117be349870889a317bc26842d98c320b621fac38b07e917be38c85ee8d731a3c35c5123854a2aba5b9c6ad16e5445e94589049edf3dbc335510d82be35ba55fc6d7054a2afa144c22d0511440e2878b9ea1fb077423650fb8bf6180c33250eb8d864b5486dc6930e0d30966128ff09e6f496411c91f89e2f3c5c0d88eba990b3cdc6428f709d4f3b4c78c81bd1d4d435ebaf96c4986b024c61a4e698f46261473450c980724b2c46850c7844608b47e44ef39de6405a84ccef7018e384a6dac22d019636d2271c3bd29ca08e2269c4d309c53b567178fcd04f11ae6343869d0d361ae26dcc23d03fd1f0605387c0991b36e476a4c4b991a06cc62541fb83f6431a6f7d0991c6e06bc6f74b35966a3c8a779cdc71fee3a748168ff91e7d07ee0fd8ef2a18f07ec7c450c3847e0b424afc22d12bd17262e485c7011d075e0eb9796a07740ec7a350a58cc2196caa9503ba076400284cc1b31c6d40ee6e78ea3206e3fe480e502f84ca1dac4444ff991a24d7c4444f37990a43aa71bce371e6e06b477c4f999c46544c86d4f63a07e14f48214f51878608e27a7c3a7076a40ea42acf4f033a21527a7cf37034e37fa642cc850efa3acc0d58eaa8dff1bfc37c86a09e63388cab842cf84f218c41674ef39f1e14dc7c24ed3836206dc75e4eb59e46384c0d98f729b57196c7fc4c85833a066477c4c1781ca38ec7734bdda08e068c789436fa17a14b41b78191032654349c982709747094cb794af9867a2832400c4ed13f91d0e71b8ef903423dc21b7c36f0e8654340b880c30a5a175a3a1c36f0e86065c296939302da3b4c04181390bad1d0e0cb852d016a456c215d22f0bad0dbe84c891b06de0644296874308563cc47b5950d03323bca3a1c36f218510ae1b781910a5a10aca86811888574264296836f2a121a5c87d83391ea220021f5cef31e6206647b5436f86de1b0c09490d686df42641f5836f0a5a1f1487890332f7a1a5c87d82a320661a5c0b4834d214a1d0a1f5c42b06de1f140b4852d21320fac5d190331ec65ef434b8af921f52e8e3e2816921062006bde869721f60a8c1a683390e850fae5708cef052a18b486386890d7e43248958e230406060404692dc86df0dbc29690992826104448d903720ee2aecb2b83392cb90dbe0b4852d2132109c5ee891b282643c48178f6b029e0dbc35f929508aa4a2c1c181812a1a049481389891b563bcc4008f9886df489c48d95c506de0fac543491b92362f3428e8ba286df180c2fd907106de4fac64243eba1e20fac8788c171e9d2f7691386030bf6571414a8e2b086a06045ee905308a5238e75a88e287d70fac5bd4c17869a305a3a1cbe10e862f2a87dcaf109da2b7a878d0fb21e20cf48cc50fb95e22af419d89d0a1e3282c19b8b78982f1b1460b50ef84e621ca83ec2312785419683e8f1108ce4192875cf21035e3b1a7fcc661052a3fe24c1c4ef130543a63488450a1b70a54316885104fe55141288202a18f431c86bcbd308a9433e0428412a19318b4677905308a6) (ReplayFast.packedGroup 6 0x1ffc3d0818d0306222c9c797c111860a4c06089a891170a1c6ab87ff0f4206344458c088f43222c65397a50f41246668f8cbb1a1233446358c9f12f2317411490c8911701042ff869d0aa2154cbe385d327fe575c4b997c1031a020487892228fff355c143888b06aa34946a7868f0bfe1d343ff85f70cca355c8dd8f748aab35ac020800306ee1a742a885532f9256a42aa8d2c911701040018377188e17fc34d85510aa65f1c2e997c327fe0ef463195d7042a5f04445818d24464bf487847a1808217fc2fb895a8e37531c5f2466981da0f1462f428d82ca005a143c71b03121c6c22183670e3606340c181a7050e242469a8c290c1217dc13f8003007a1544a508c5112de30bc67f855b112a1044326828d22821e840a7899b1936222461c4287850e17dc304827f0aa252846179223112a17dc2ff866927fe246450449abaf8a5eda4b7c6090bee09ec00183770aa2336a38dc97300821a3c2ff869b0d3a1a542fb868712de05fc0c58ba70e3626ac76f866a986705248644ba78c1217dc0c5827f008215442a985d3198e244634e85510aae2444102496f86ce25bc2fb85ff0cce25cca438d3b18a22e9c91c8e2f016a0614bc194b71966335c63f4ba78bee182413d8be5030a4e4c8f3496f92e601042a88553079253f41b34965804e24a4a738134833b350c001803d12f21d7c0ce877718c253ec64a41a78082154c2a885d3240e17fc2fb97b70cd50676625819d034e3122445cd4311152586648819f1a35256e332913e922348e496a488b800600f465e922512f24642143c0410bfe15442fb85530cd6174c48c8d0b153d010e4b284ef12dd0106020804300e620cc1434043808630dc4458c3a8087222c02181871655222e021804103121a742a8888b25aa1f0ca6488ac91fb0cec4b0488b8086062c445828728320d6c2fb804100ee18242a8855704fe08045f2488b8bee1a1c85582870c121a74021817f22a223f402088b903160624001837712b64b5465394c729922444445833b1a1d2b661ed8d4e8083010c56c868f0d0e30cc0b18041174e010c619816315b203ac34785f70d0e42ac38391a72f0530cebdc8ba780862b640758ba7078a22125d3c04302c22b64075882b23bd2b6656c8ba691ef23dc68d4ba780862cac0c3924295b3010c143868f0d0e23f444d870712b70d6c02148fd8086062c47e85ff0bee19ac0c485570316182413f85510d3a4b5410294c902fe210c77948fd8c1217dc13f870324722f9247bc0030aa2359461e8ad9199d0a1e343804300060ddc34d96ee80870a1c2a8855700861a7447b808126de182497596f32f8123de143868f0d0e010c38380f7174e30cc47b8443096a358490680570006154c4ad897b128a0e2c1ed8d3291ef0a1c9c78043174e532447b88fd050e1a3c34380430e0e03dc1ff8d4e974f30cc25f82870d1e1a1c021870718660f244c492ea80870a1c619868f0d0e05943818241174e528402180ed2f9a010469c8ca180060ddc2a885532f923ac2021cc330e0632840218cbd0bfe17dc3328d6b1a9e35842a09114808730cc0b2868f0d0e0a1c3818ba7097a52840218c0899432e9c6198703185752840c68c099cc22f925d3c30d174d265669e8994980700741aa8a0e974f0a1c6198ba701da20ca5f2c0030aa234846b58c4315b2334a5d3c287271e30cc38185f70bfe19946a788430aab348463682c119a50a1e619868f0bfe17dc34382871b4e199c38394a10aaa0f149e68cc68aab155430485f7050e1a3c3438da70e0e528413d90ab0d3a2e9c8ba915117ca35848d289832f7e32925f2c0031a2a345c1ed8d12974f52840c08cc68aab0a1c34786871b4e1c1ca50818d198d0a1e6d38c330d1e1a1c3838287078a17dc2ff86670c124f342aa489584c2099461542879656369c34786870e0e17dc30482870aab09fc91c8cc6850f30cc25a8c330d1e1a1c6d3870700060ddc6958cb30aa61554b7b8c51050e439466b818518fd0a1e2a98da712321a1c2ff85f70cd642ac304869d0aa209ecad4818522a213cc1438ca1174e2f44604889517c90a1e5fc8bc918062f7c8788287173d369e6d38c32a41b32f48d2c5411a9d350697485d698bb051c0a68c5c998f18242fb827d00060ddc2a8920c9943000c8d28cd298ff32f46368c7f1941318e8b18c6298675ee44b99235198e30cc0c94cdb994a5ebcbdf89be998f25cc663818d02ba1a3c34387051a82336c41580fd01c224a26a0c053246d345618690f099b720ac07089a8998f1a5435c89730306000c6199233186625cca508e610bee1a1c85586090d3a45449ff8d41000600f44bc830d2f9a43c466d8d15198e013410f9190986725cc34a818d0d71156e00185511866331c2ad8d1e995301e40398412985325e465480d11851491eaa587c4a48730dc61d523b891a04ea91cc00306ee17dc2ab823d264132ce4bc8cb301b232a291bc051125134d669a8002a46b1a540c186b8a46732cc1ee8c28a44b334c10f8cea9a2b32b40a78d14a447000c68983dd1865350600183ab075a35026a1d4b9298930ee0018d4307ba30ea90bc23f2f11485611f808092bb15f44ae5211876a55f2906d7c919ee26fa38dc5ff0bee1c6a903c5ff0bee481c333520980f201dcba95207af8a19aa8f2c64723c9480e21392c3159547f681f85432081)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5852234c46908be3c32625c8bb027931260028a22988f4a5c11f818704f1310e01a930e85ff036417f8fac987b0a7c350872115f6448c55e4c3b8c32507242cc8592df12f6e9858d02899713ac26546d5a7222f6c36a4c398dba1ad421286a0904b166c4124c37897212ec8be4a99a3fe3eda546c35b141d17a6148862d04a656cc13f823f0bd124ae546892b152e168454c4a91867630dc5504a8d95222a345474c37866e00145154c2f84aa415a615c6a524a530a60cd8e52984f48c41b3442b8856018a60fc6ab1a99305e570818e8bef411c7b981a51df50de664285f706f103de1c580f69827094c92481852cd1302631485c90cc92f9628c93228d3b2e8c0c2869c97af144c28b8b8c885f44d41dc954922fe10ba5d3c6cb2d792e9640686d928552e1e0988f5e96875dfc8a8483fac8620fa1fac6d307e92cae082915d249e43b256cc3552145000e0018eee8caf000c32b4a95800647ba4f8c003218d11d600184749357000c86249a9800645224cac003174925f60018c168dff000c37f497b800642924bcc0031f9925ce0018daa92df000c71d45a5800616924b2c00327f9161e00185868c03000c30049618006319a4aec00320b1256e0018b86929f000c773488d80062232499c0032d9924a600189328e5f000c3974919800649aa488c0032ac124260019552918f000c463409d80060272086c00302190b4e00182d291ef000c9a448bb80064fea452c0031149226600193b8814b000c052484f8006213a080c003020122560018f868c23000c30846a180061a82445c63b2cfa5c5a42ac61712f90da61b483908fff089424447a78ce25a9a3d0c5fd0c0a19923bec00709311d5e1a794708e975824a7f471b8d4a0cec61346b9a2b6283a34ed69b052a094c8048366824f049c0b3469b869e28d22c0c519050d0b8635296a710d6208c38986390b3a0b842c04695a8ba5d52347ced12b7d1a2611787a68d0f44740384609a0c2340a2ffcf17033e06947544379990a0de4753877d1d5517de0d58ea68bdf17bc2fb81b7035606fc6f945f78bde215479081b31c2117be2f785f71d0a3c622fbc19f035237da2f7c8551ee1156e34585ee8aaf0d1c75a4555a39a3cda2a9c1691bdd134e26991668aa35ac445d4439878a2f5a1c7c2f120e50de60cf8ed2860702b484c40ab828602aa01ec4b90079075e13781d6850f13b4899883b0ce20f3c33c953f099109f61e08438842b1b2c70a4205806e35fa0d3c1451f3506763448378821f30744a740a9815233d207bc50f183d02ae111830280871ad45a1403d88fe27c2004c2290011000e01e80f70156000c595818707c6310a020c0d1205d00f6055804100060ddc2a885530aae067403b805500ae482401e8cb7182632ec4bd8987195e0804a6184ef133100f601e819d00e601e40218413186d010e055819d007a2cac03a807300ee01e426e8181298645d4021403d833a01040d3803d08ba3c7201ec0412412015c69d8053021e015402380ab000600f46418ce51a6e357c0a0822506d215f46fe8756834f5e04020920900ae015402980ab0aa6357c6728d3718b225720cec205034e067407b82150bee17fc3338669078a26240af8ca722c61ffa10ac3c500060f8c9e68c42840b0e3c0d3c0f715b2000a0cec69501561ae207bcd61015703dc039807908260104904805700aa154405580050f863282055c079008202ac904805700aa154c4ca40f78bee1a1c855869d0d0e1a6c0ce868f042a060cb108189031a069c13e844301ee010434785ff0e96081407b94a11cc2491c47b427d842a06240c685550252531a102cd0b0f422a1a0d3ca95042a062413e8215033a182434e85510bee155c13f8d570886069c143938d04090a1e30485f704fe1a742a8855712de30bc47b855b112a26fc143938d21e115560ce82150306355c2218129197243c44b08cac850f000ca6685392f9509f60c6821584fa0854143855506b6222a2aac27d042a010400183770d361a1cbe396ee84fb18242fb828704fe09f448885ff0bee199c2aa427d8d3a18242fb828704fe155c2a897472b5201042a985d3042a0674347869b0d0e481c0bf962104f90a1e0c58215842a0a1c38d888b0e36000c01e8cbd18da35ac6218979028e0ebc604938f2f820acc12e93a928065f34675488b994e30223ffc003007a32f46b58ceb1f4225e462e83af0f22500a3d0cd67197a14e46ad4215850e061410a87a101ca25cc9c495ef004e0a6474795db12511e8638d85510aae4dbc2aa4215850e0a54343869b033a346410a471b80825f1c4b94287833a17fc34d85f70d0e0a1c1c786670aaa244468c8e2e871f01042a885531356174a13ec6090bee09f42ff868f0e96359ca648cf70b850a1e2ff85f70cd608560208fab1ace353c29d8cbc833b0a1c3d0819d0312062c1ad8ca71cc203dc5f2419d850e1e840ce8215031a060c07b8c09271e230c90989a8842b06741438ca72f4a1e8407b871b01ee329ca6497a5121234ec63180410bfe061448c9393071e51cc4b295ee833b0a1c3d080f718561a3c14385ff06aa1d343d0866901ee242469d8c63033a5ecc0c7419d8bfe03dc2a8855726de06142aa9473042a4e248d0819d19791e8614387a10312355c1ad889906b2329ca64869d25aa42dc69247a18bee1a1c8558d57050e) (ReplayFast.packedGroup 6 0x330426b8d02872b58bc1ca8ad5169a1304a094395918608d438e95bf115e24cca08407d813a0e5403e8339067628844dd8005052a29e203ec42f013a1aec1a8835920c21c741a38f6d1c6658e403d819b206e4c2c9768f330e92461c08285a510e2598c309807c89ab3db4ae78566872b0e5404e816b0e4610bc15286bb06aa0d441ac871d068e13543238a870d4a15a47998c270ac515a614a835521e24cb4349801a8acf3ccc8ad807a8acb0ce419d89b28ac74a04799807b0c26169226ac395013a10bc1528347150a05ac30b8a870d4a4a0419c8c48872b027421782a50d760d541ac834709d6140463c88750672135429986cb0d4a281420f8395144e483c50f4395800a04a499689c114de0b541548d2903c60e54547892b0fd114ce54f8509800a28a226ac295013a0d1c28084eb10ea270c14a8647013a10bc152834718f20ce428084eb10ea0d4438e86cb0d4a281420f89b90dc2006c4d9442f813a0d1c20a842f09aa28dc2848295146a13ac28088751369142651e8a35147e1a949078a3089b322ec89244d58db210bc20a809d06aa0d6426c84d5147a149c8b644d5806a135226cc355238d10f60cd8f32885f105404e835506b210f4953842f2b2e28f483084d5006a594459585d6885f28dc21e92a706b2418426c850903f614cc3709655222210ba299c3590aa2175a284c4d9087a0d541ac8509006a4f3c51e916d10661a4c96a84430a651426830843d06b2158a26cd061087a105404e835506b20d1c26c85090ac75944a7085d68a134f3c41984f30a65136629881fb09ce200ca968a3d052a286c15186ad067223f4b2c89c2887b105404e835506b2148c21e8a3d006a135451b84d914360ce44bb903089b3418429183590aa2148c01a8d0309ae464a26ad30f0e1a200c51b91e908cb0ce450d443d8e8e1aec1aa8965052a41842918415013a0d644da8977067640c4974807a80370a6c14a83590d8604a400d86291232253c0c74423a17a2cfa20ad0bd148102761a8809d145d092685e8b16813b0d541a8809d049229441ecd1c70db200d4b804281a54e192468e42498d7602741aa86d912c902761aa835106b2317c04e82950492293c1ec82810dbe191c2ca92a720c2595424688ac87b31b7c95390610e3a5b14add8235006200a401684152caa35dc681848d2a760f6454a4415805a4a9c36f864720c20a5409e87230a4e294c20a86090006135c32f86611d5a33a4886953a882b2af487882f71eb90a0636f86470e3a57ec2ca88eb0b7a0e644168a9484930d44529824918be0d445228a4b148e093625186a51915092604e829518be1c4c1a883590e3a0d1cb2a943520c2292c27c805d14a61a9445989b7148a292431283d109d61c94a30886d10d6219433f84230842581c67888231012093412482152eaa1d540b487751a060454985848d19563a744b9818e813b0d541a88359013a0a02170cf551fbe067c0d48f27184e387a140ca4b20c2175c9858a450a1640dc751901d057a29440028a1c83bb18247ac97371b7a33bc2be82e707363c0204ec35906a20d5462f809d21c61d24208828120c2293c170888f0276456c09e808b005e43541cc81dd1fb50b8677887ad14a6292c5288a470a820b82140d62f14a6292c5288a4514921a9490741dda3ee47cc2be90130dd6294a04ec35906a20d549539061013a4b14afd96c5005a327414083b927a102761ac835106aa317c2b28649254e418404e8ad5169a55740ee84152d8a56ec01681351a06000c57044158dbe192495387230b2a48ec6b7807b2e6e36f477887ad21e20b9c2a18f0c83bb562436f8649254e1c8c2b18d9103ba165491d846483bb1b7c953871d2d8a077401686a1026a340c26c8ae0813b090c1ac835120c20a4c04e86310cba580c4ba959d005a04d4140cabb0f5902761ac835106aa159436f8649254e418438e8567050210541de9589087a13544b7809d22020dc4b1783d889ab4a9c232930b2a5e3272232c07b2e6e36f43d682e71d9a0aec560443d877a1c7413789330ad644044ae848d15762d1a140c3590ace1b7c32492a720c20d4438e959d0b2a00b412891ff0c220a0421e808b026a10ec2708578887b47fc12882810e3a1844016802900620a4c1a883590016562423285690b0e049421e8bd288cb119426a83d888cb15e4985818108ca2d1c1ed85088af3598c26d81908acf0f1c9e845658dbe1924830871d0d8608d4afd8595077a56242b382d5114a020498582a90aca18c42bc45658ace020415482d526161c7436f88a5046a57ec3248595077a562412186c320c23714aae85790aca5cdc6de82e705863bfa2bcc57906da25822b3c2352bf61b7c3248595077a5624121906103fa5c3c2b38dc50dbe1924953871d12221b0c36f871d12f2040498595c112c3258468149118d86063c488972d12b908d611a8a9898bf42f41a88a5498bb456c0c84395ab3a435c1ca8e6698b3149c9534ac19d722b024f3c2f72e6d22b6681873185320a6c14a871d15c233bc3e0959d21ae57ec32f8a950b7a25d44b09101023e474a35dc35111720d541ac89e7115a01cc03b88e70d761cc49a3829c915b0ce419d88ad110e428400288da93cf014c1ac805100f525968e692591311219e43389648bcf31642f3833d0672279a62ccb7114060cdc5744c51a49e)) (q (ReplayFast.packedGroup 6 0x1d422e80531be2015c72084671c9a541c03c80730f8615c420c4583815611e615e8e32880f101c3bd80531be211e49d88dd888f3014c6f880571c82119c726844708861972055c0531be2015c72084671c9a117402a8e1f00ea01e423c84070f7e02ac37384c0880f015c7208e49074a0154029807d110637c470f8223028601748b9891f080e245a23cc05500a601f44798df100ae39042338e4d08ba387c03a95070dce02ac3dd877711ae04a46ec4449a6ca3612089c21d022608847168095078e03b46014113874e088c02e83031c26051c01b875f0fb6266c8b9877b2ada1d9454e8e19001a0acc11f80af04ba1d441038e3d0213156431740dd84460b9c64440a18582235a04ac0a11eb602540848ae7242602847ad80dd030e36b40c48c6881bb02847ad809502122b9c06e93931b59037673e80a11eb602540848ee51e5606bc7f883571fd603ec7f782bd1f5e1dec08981cb01ba4fd2089c0a11eb602540848ae71dca3cac0d78ff106ae3fac0d8900105ce3f2490991ff1fee11247ce8479277d037673e80a11eb602540848ae71dca3cac0d78ff106ae3fac7f78faf0ef61dbc06e8051043a3ba462b823100c2023c801825d29ae16e4861410981423d6c0be8dad0b063ffc08483df1fed04260508f5b02124e847fd410981423d6c0be8dad012a3b940bd8e7d027e160c7ff811302123fd41d3846721ee4e6408a853d0eea1dec7fb87812aee4eec71381b910d2439c17c8fea822702840898f5a821304242c1c0a10de904260508f5b02123ffc0508f5b07be3fdc255c0eb0772104a231c2bd2a523eba1f9c58327950e761de95210b120e7216dc14f2dc9044e04a8ee501f603cc0898f2a812b05548ae80951fd63cac1ab8730812b4c2c73e8f2b01ea02547fb82f105b60e841e283c71ff647c49cc845d26d10b6e79582db0eea1f8c04a8ff701d60554029808f09563fcc23194f508ba120423e8ff520020e341f995571c4d118e2558ff302aa014c04a8ff701d6023c79582f1261639f407a8ffb075a04d49b4802708ba4e648f8823f04723e747e4846304ba02dc27844ab8956055402980951fee03ac047821d05e24c2c73e8fef245a052c09a91f1005e17241c2473389261afc26344ab82aa014c04a8ff701d6023ca7a848319f2567c44c42dba61639f44688fee812b1ccc9858e7d038620c47f58fef0dd23cac46893690eaa11f47fd877f100e12347fa83a708ba0524255853d1ffe013c0298155026a00bc0138ebf0ef61dbc0e6818b1b5a034c04a80af21920f7412e82db1fe51d560aa86e91e5604d40139001036a545471347338dd23cac398c155026a009c7f881cd036602fc71346e982aa4572034c23100d1044e0bd8e7c821305f46d640a183861cc408487fd2aee3fdc0508fff0eaa0f7c6d640a183861cc408480a1030a36b2050c731038604240c18e7d03861cc43fe81091dca55dc7fb80a10e661ba49d887770f1607242a18ffb0882044a3aac73103864e4c3fe447987620e941d58ffb1fea3fcc23c928a8e9304149278c268e631cc40e18745a49e0d9a398c1051e56066c71380fd1cfa03c401387311ff602fc04180e11fee150c1d8813b08ba43da398c88f0e611cce06280be8e630564800819f22ba3caa374c141028e3b949858e7c8cbf253c314958e85b7197c5848f5105b5197e1118231235a52147f0465d9ca238f41ed8e488a8f151c6e985471925182615e8223153916965998e9e8af3070c3d685432c6115de6e78d990a7237222b4c2af02da49220abc1570e5d13561e49297011d10be783901505ce3f5a1cac1352365077609291d280fb387c1738df08037027435d835506b2006c36c91c70d6a473492c89650276387470689a3006a42f403e85271bc62a444e0407d9542270419d84d4803742f41ca807d085e02741aa835106b229f40b58aa500365b1411a8ae114560bdc796401b80fa0d641a88355013a10bc1ca8579154a2a2453e8a670a2e05ac83085a51536006c3a486470bae15a455094e10aee5d8200dc07d068e0d641a883550d76027421783950af229f40b58aa50b4a2a6c544842520c21b8438e91690cba077430480ed0cbe0a544e28de100361f1c5158cf1174e0bdc19b812b1eb9197e88890f3154212642ce915d1e91077654d90610966223c0ee465d95122a944018609096e12cc4c485768c130d541ac8b0d05ee28ac002801b154116965448aa50dc24a9c324930505021654401848d161a2cd417b87311456001455045878f962044b7e446f85da1ba4237457986b20d5403e83952e12149c83090bd14fa2a946a08bd70ad307ec40190ba872b1ccc1ca456382622e9a1cac359085e01f41ca852309e641841aa8aa50ac615a44f38a2a8ad3109c00292df15424f3c14a8cc0872b41841ac83948acf13ccb2d43958ad2175a03ec39500fa15e4b2d80352826159a26ad63909aa148c81b4567872a01f404e835506b213cc32685670ac60ce4830841110861eb22b3d65b0b0e18240b48c270acd161eb2d813d0276009c04180bf09a90e5603e8359072a158c2bcc4f300f915a62798563a616596c62e4395872a02741ac90610ac64ccc03d4563852a159403d439586b24184361871d072a1d2432487450bae4c2c2a884d922590e561ac83550d7601f4830962f0aa20e5414a829b0bae) (q (ReplayFast.packedGroup 6 0x21ec43c88230d9a1d7c3aa8047041e0fbc7848fd905ce249a107c05700aa014c1668926808f1b1466a8051012e015c02a805300ee01e43b3820f0b2e1764376864504221e0c1f783b11faa0b341118883008d1e0e02b805500a6417c7848fd908ce2072107c05700aa014c68396c3119e261c7c980471e123f641738920808f014404b805700aa011c02980cd07de3c047ea82cd0286083a3b3d18500a2025c03b80790af61764466859b10a60fbc83c475f868e458443b875910f2208c43d8cd50c86014404b805700aa1cf43af89a7131a47243b389972d8619142cb95d706aa572444f826101291d9e03b80790af61764b92475f8d8a1d9c352875f21091d9e02b80551322420492585972d862662366c8e7286e234c2ae86cd11bd1d562ae88de8d9b0d1c8b088770eb21b343aa475f8b2e5c923aac6a50e72221c3aa93168d9b0d1c8b0887910461b342cb97308e7b405c1f790128d9b1a943668051012e014c37793750e7a0fbc7d38f088afb1ce41a3895126ba21dc3ac895312a21a943aa921a8abb0d1c02b805500a234443b3808920ce3f7c83b875f129215f443d88771ea633543ac85c5128e5ba44a992b50d5618741ed855c8ecf1ce445a852c8ebf45dc8b089488eab139c05c4733869a5ada398c4f301711bd6943872a800f148c370871f096a1ad44278ac50aea22ec628800709e641c233ec63d160d197627e91b68c5f4f2496c873308a516e6b1c90368b0716d4afd455f8dbe3b3a2a3c6c318ca1a8226cc8270afd13261b7817b1eed12b631e83cd08020fe223fc4ef243a21b4432886f0fe6424c3ad92be88f34c2c0ca445b9c364f2c382444d93920cec5594449871640f220dc4ff101e21ec63b84c8880f125423f84252dc249e21cac14d01aa1d9a1b4c16b2dfa1f3457a43039ece3cb40cf901c8597021c045808d072908964548dbe843f47f47b942059ee63a4c79c41ed884a41420f2c4d909064ba20d7c4b50069069e2cb89ea828b0794a05414189f24c7c3e240ab8d6a12f4802845320d233ccaa640a18d0643a204bce33012e384c050817d015638b402983571c49028604b8e131af202840c48e5102820f8c71e414180a637c404b8e13014205ec7008d79015638b402b8e4100aa387c02e81af088e39340a2835b012a099410240a19af2025c70980ab1c5a015470f80531be237640d38e19028207b43e1821f014107b6012807903da0e1210fc0d1043d07b66ec80531be20acc46b877b00aa387c0d38e19015638b409f80971c26015c720805d0ada395411283a91f52087a0a0c0531be2015470f8d79034e025c70980ab1c5a050415981ed04ca087e1ad80948283014c6f880551c3e069c70c81410f8507b602b8e411c7a0e8c0298df1027e35e405588d70eea1dec3bf87e30ede1f7c40385472742393423384ad06d2157c31741a784ce35ea0a0ce3d00a637c409f80f300ae3904084c55901631f5c08a409780aa387c08480971c321f0c0588d791dee05046ec80a11c7a069c11282211caa02541ee88031c91069e02b8e411c7a0e8c02993e71be1028602a8e1f0ada395411280a0828300dc3e1855900ee008c0ff825d00a637c40a080571c82015470f805d034e38f42b6844d088e39547288e4d044a119c33e41a780ae39040d7803700ba18bc3ed87dd0ebe1db40308e0107c6044e0c18e508163042404b8e190f8601dc01181ff00aa387c0298df104e6025411080d5016207b46ec40b180a637c402b8e41014232d471e40a180ae39040298df10ada423472a409780a637c40a080571c82015470f807500ee00ec10f81131c7a069c1658dd91af6028412e877b0162025c72442cb80a637c40f6c181080d069e0898e3d00aa387c10f803b00a637c40a080571c8201746bc8ef704ce35ec6ec844d035e111c7288e4d08ce14fc244411380aa387c10f803b00a637c40a080571c8201741d181131af23bdc133875f1af60f8c4cd8dd91ca252bc0c18e008227044c0d38dd88227015470f80531be201d4039807700f207b2084c0551c3e014c6f8807500e601dc03c81291bb2042477b80d5012a044c70c81ed9af6097426e4113803e3f1a084c2b300a637c40948dd911ae1dec3ef876f0eee00e40a081c3015638b402b8e4100aa387c012805d235e39540f68e1905960c0c3af93b51c7a042402a8e1f044202540558e2d00ae3904011807704024dbc12e8d790a8e044cac587031c990c0e02b8e4100ea01dc62a83a3074e38f4726856d275e22620f6c2b300a637c40948dd911ae1dec3ca80390282015c72080551c3e01d403b805d043e07445a581ed012e45cc6bc85591c920e8cab48e3c834f014c0e184e081f7235c9cb845a815701540298df100fa02ac07d81a7089237620d7c3a3074e38f42238e4c834f04a407d805500a601f447940fb85e2008c03b82b3131638640ff80fb04e638cc15e8dd9030e0d9a07dc0fb08f2376207dcd79006e0154029807d1c3e088c02b8e411be203ec22181890306393418181a71c0103ee6bc80ab00aa014c03e8df10286106c709817b1c66380407d81330f06266c44481af012a0d6471c441b80ee0acc011898b1c3207fc02982f10386283c1b38295003601cc03c841b0171101e0cc8e008157014c6f880571c82119c72680ab0566101c2c18dd9088e16e44c58e188b73) (ReplayFast.packedGroup 6 0xd3c545439b884a125c24e84b307350b2ea26810505960e6a3d2c3510f951e5e2dd826a8de318ec6aa422b99ba1e9411546ef90da21ec3d3883a857f49e48898e8a801f012c11482bf177e235c3cb877b001e354a35bcd8b1af206846cc46798a265cd232ac40b15e5177e12c8171066114ce216966f003d1366b158b68899b598c0868190897742f45b344a98d5a1a9429943fbaa1a4ba409e813b12461154229802f01164b6a1fbc3fb013a291c52584a307ee42f452a86a525122912210ca5707f6027452386c907ee59342108a5107f60deca358a552442292a210c00506f70dec1fd8a4b143a027452384a3084221ac41184f7145d10861fd921f14950fde04e8a470a3a291204ec09d06f742f452a409d94960fec04e8a51243e13bc205886d10ca370c8498a4f0dc629146398a570c92142c16c409d94961084524837b2c0221bc3ad8865101221ac411886d0fe613ac25d8a5707f61a9404e8a4509fa432a04ec6e103860fdc178919f013a0d9a1fbc3fb2496293c52283d10cba13f433c84cd0de21bbc2a18597258a0e1c0cd83f6884312ecb2a8a5686f70fec52684d910d6208c437875b0caa129c254849f0c462194404886d0fd613ac35288b7116610945228d4507fe197486684fd06ee152433c8421019e177c97e837b0b2e28743ed97850ddd1956bb38a4489770fec91084ba89b3487c1fd44bb87f631cc5224485861a04a41b390bf0d26209a1fdca53217a29540038a5714960fec5288485108a21dc3ac800510522872242c0071269112624f8c8a87f7294c0038a571152001c1a990bd14aa001c52b8a4b148a14348b088770eb2411c29686dd07f64764b908a4c800f291452580070db21c7422495970d6a149c21284b504d6471c658888d09321adc2424449800e12ec5244007889229445228007148e1b6438e8a2f02621ad4427886721fa46f4527845b2885112622480070db200d426c83572e01136600380350c9a292c52386d90e3a28bc09886b510ce104402b4449949629140038655238a294401a8a4709b2463410f8a4f2b0e112232aca45149647145288405000e00d426c86d90d6a40fcb808705222203ac36644d98caa001c1a391c514a200d4523865514961b6452284050c7a46343a68a4f0bea0e2c369880b0d6a295438286170b2e136232aca4b149229141a391c509772944202863d0db206bc35a90bd0d6e1c1452a8a1d0b2e185c275945100e10fee40e84b909761c0c03c947f0ca900ae015802701660fea421d30b031d0406080810d031d20de1a688449063091400e482da8e60f1caeb482b8c0a17f4052c0e10149151e14d85d0803f007c2a344c9803e132226ac01f09a902ae00f80aa904f007c4b24821803e367240ec01f186d206e00f8c2e8ffb007c60445e9803e17a221fc01f087d19a600f86688fbf007c7b447dd803e2ff23ebc01f1ec9170600f85c08f9b007c8d147cb803e26522e4c01f0b91134e00f84d28243007c09047c3803e4172187c01f061d0dbe00f836e8523007c14847a9803e1ea23dfc01f17391e7600f8dde8f07007c701468d803e1a323b3c01f1cfd1d7e00f8d2e833b007c0ce4177803e05da3aac01f0f391cf600f89148e63007c4b8472d803e226a366c01f10551aee00f88208ba3007c2e8466f803e1cb232ac01f0cdd18ae00f8d288bb7007c43145b1803e340221ac01f0869169600f95648afb007ca76455d803e316a27ac01f0b61137600f8c4c8937007c62043fb803e3042199c01f106d0b3600f89ae8427007c4d14211803e24da107c01f1325069600f898881bb007c19940b9803e126a04bc01f220d00ce00f8032811f007c0474079803e221203bc01f1205015e02b8f0c80e7169473640579d92150c7844055880a084a029c1b91d6501460d28e08808f191c30840258c761952011c4ed1a9900860a180dc803f32a4023805500a6007c4bf899f0172499c49c802109ea0f844b3402192fe267c4ce881b09e6259a00fc0570042007c011802500a202244a5405380aa014402980b900e6175cbd98d0280e7015405c805100a605fc7a688bd080a232202ac8bd008e01dc02b8051012e0154107821100e60d5c7d3873c80ef01dc46f8079116a230203cc34709ba01dc46f86d911b622f4bb188d300a2014c22e803500f20fec46281751c4901e62cb85990e0a1acc466407791b622f4bb188d300ee01e4373859d0bb60b3446444dd91720d2445842cd880a41e2023c04711790846028809700ae014c1084047808e015c0288053012e01cc0dc8211ad6a3c02039d03f07de40f2023c04700ae014427c8089128a141c49f943512aa1cc427f8942808f011c166855d0c8e01cc4a9862b00e901ce02382cd0aba5d8c03b80790422011c166855d00e63d841ac820e80eb006c3354073808e0b342ae86471c8a01d4039807900ee137401283850046080402382cd0aba15f435d96e911451aee00d97788afb014404b805707de337c1ee904a8abb5ba44d842cd808e23bc16686471c8a1b642ae971f11711576323807500e6009403b80790d76575c33590f909ba233445888871a961aac2738d4c80ab014404b805700aa3f541f78fd8859b011c477807700f25d8c108c01b23c9083e028805724e2025c02987ad03420fbc7804047add215740288097068e0154029857d22c2)))) (q (q (ReplayFast.packedGroup 6 0x27604e810906b60b8c743409d9cf20d6474a800b01e21ba472f831b06b256ec198809d26d104261ac8e9481e30d6474a8e5d06b63aba058c0b11df5038e3458c0e81a70cbc15792cc81630b9c7e9407b826a04ec2188107125101be2d0863b0c3a1b1495a846b0fd237b4615886d10d60eb413088351046215484080d902a20aec3204069879208e202cc06900b2002e034800b1dea01bc71980c7035a067c6db406fa72601a46918db701a60344084406981b602940378f2f23d201a4719800b1dea06b4434406f80d2002c03d806f095640a2037c06901b640c40058ef500de3a44079813f00960e9c3b280e301d603c481280db2062002c77a8467074e01bc74880f3027e4e6405885a92d1640e2078c3bf043a0e540b0808e80d3029406d800b1dea4d9c7b6806923d1029607880db2062002c77a806f1d2203cc09f8d2321ee04541d883ad076a0e9c4318775205a409481c9029276e1e049f48d8503b63f44173900d014a1f7403d40f181b640c40058ef500de3a44079813f009611742339029022a1dec0a794d301e1053e0058ef500de3a44079813f022a1dfc40380db2062119c814845d00da12c40a78f6d04224034b2c8223073a3f42108c21d042240e41178888842305840058ef50fba0ef48168b8f0afa38cc6db81ad07be21d20a7c1c300163bd403d8199247e3cca06dc14f205a0edc06d83b7001608421dbc00b1dea3ccc1db81991ed90ede799800b1dea06b49b38e32871b04340bc4211a47e01ea0a7c3c5029e3ccc00582111de9053e9d0957701c501be037838d029e40b40058ef5035a484c71943a5830e18d20a7c06f031240d40a783df1b6d0e360bd8f32842306b4441419f82fa3cca0a7c18700dd01a6abb806881e34a2c81240e3801601ea037c00b1dea3db4034800b030640d40c08db700f655dc1ef902c80d3066479940598f363db2005c00b1eda016481b9639033e1d24799400ba616002c034902d00b2053c0378f3301b705f40bf8db707be40d2037d0311d22117481683b1206e14dca714069a6160164075814f0872104a005c1551a46053c2408483205201bc1e280eb1902087496680f1020e03f444c8e91204a46ac06d900d0292002c1ac8115012a0e8c027877b22e601a4065969e80174084005835e81b71ba47998059206e0d5c1f1400ba05209043968d3100160844a41900d20723f448e182e301b501be02c9037029e1204814902d07da0e94374804f0906117469191252616041c7488039076e0d6404a80d9113240941c687e706ae4034071814900dd0ede1db903687c706dc81043b7a04206dc799414f82aa04e4bc78f3300b240dc0139515036a38ca02cc88f00b1038e8068223045a08a47e88fef10a63eca02ccd2301c601646db80c701a603447198109a05a20747f7405981c6042402c90288213053c0aa93932a7238cc01780cd0b7101660849025029e10f4806888701c6062c0c38f331d2203d4818903500b23fbc0a8815501620f6c2ac902d21de13747d99659076d04260a7843d201a221c071818b030e3ccc74880f5206201647f795750efe201c06281551a4604248168f2f019a55bc719903907863992084c9732d490166748805900ce36d471986532a29038e818814f07c636dc0c388871e663a4407a843d201a05440719029009e0e9c3b2822d04520e547f78fb3204a042487740e3910e3ccc07a814f01c610f4806815102aa4e4c3ca805d0eca0874118897520710f8e21e900d206205440a7815507c640a424687952a72543401780f11d224e7481683dd204a22141ca876487c710f4806903102a20e9c01b804f091245cc3bd88871e66053c0aa939f1d2254340c4845d07c5122621e900d029e05541168231072a3fbc81c880309ba40b21f1d03520620e9c02780ad006e40340a8890709120f8c9ad876d1e5e4094b2c94ad01d61694199823f09e110f60a78357204210f4719888703663cca444c35b1fdd221e374814e90070f74812443d829e5454013924e829f053c8ad814f2a1a3db4799819b2cbe38ca1cad00d0452200a0a7cf6d0f36117423e848d206240a40a7804f074e4c2c7488039111210f46db839527c61222401c8871f650e5681883a7009e3db40a791e910063db481891e9201a3a440a78095072a08b47d495770ef64e7c7994803a01a3a4401c9031100640e4b2c823126b510f623e9031091a40a47b6879b113614fc9c990351c66061421e489ba0620e9c7b6814f08ba4f82444c88924a23cca444d6ad2616427a3cdc0cf01925a7c6db47958762218c2dcd39d20590e567198f6d201a02540cd807b0b723ccc082879b206200dc02e822d1eda053406a915d193a022c0419029074e0e54145956b23d116960e584dc80d340343ca8db7006e03ac04a80d1045a01a48b9903907460e9c812903102c616947a8823f1fa23ecc2789371088e470a443d00d1a46088c11682311fa23fbc4ad9038910b013c94590289107555c7194875a06a21a60bf8f3290c70e9c1d6902906da4092429c23b2a4920ee1848ecb01010c3e0b2830f098120a624188f6904f056c0474395809e0e9c1ca421184760842317c4250c5d1626073808e83b70db49f493b72a4216240ed91e10c2120764bd8410901738dc3edc7db036a06c46f247db9bee06ec75547a78d6a22348e34497946e) (ReplayFast.packedGroup 6 0x512c13c9545274e428c8a8925106ae05740f88197042e231cb67842a83e309e4a258e2304a659a42929545274e428c8a8815d062e0d5c92886e503e2131c24a8441032d07c629282792896388c71582532cd255149d3915102ba0c5c37286910d061c842b48171228e3a0423a81f1076d0c5e8ff805b0a6e151a0aed5e902ba0c5a2a3c6e3228e05949a28591279e34e229bd3ab098e1642292ce2306a21492299c6e92616065a292d6472581140e918859289bb5ef4a8597aa8963057c0d28043095612c4296801b0252132e6a4801089630a6c255950d001210aa023c71d008d12ae25b84b30349126600d915e891312245ca84fb1715122628184fd1781120e97a833e88d705bc0ba95eb0005119637288c6889b437c4328809099511161a582a50da21b5221ecc73226e1b0221ccf1329e241fa218c6d9222d103e2ca951f0b1d0fb61df80a087c70ce402c43b786ea00ca1cec39d019636a21cece2101a235d21cac50d21b104fe09f8767027e47141ab80430cda4e84386438389de353209fc383008642f402c83f106ce04fc2b289c5066e28aa1c1ce8307ed04fe18a864700863d84b3c813f01ce1b32021c043003647121bdc353002103a60798d5880870a6c14c80e90086151c078870c86d31a2c86d416782ea0da2058c3470021010e045837b0162002414d829901d203c4021870d02ce17141c2802f02790dee14d829901d203c438681250a8d0da629685da86bf1a2c87e435b8e322afa1acc71f0a650c6e324855e85f30d241b440ab810e02aa172c355151904fe186813e80c31afc03042e38d52323a140c6a70d8d09f63708280848f1d54b4c42398c1a20aa108c64728e5076e34c89f0802300441af415581a2257a0a7c44504f904863168120827f0a547cc407d80fa38b208bc16d06a503c625e84bf011d03a614d80790b9e03a43d090fb062a0d5407892d321460cc434586930d3e042c3e18e0b01fb05c401940f1853601e425e80b1001203a414a90bd06de13cc29281fb1a2a0162074c29b00f2173c18a83550162105c14c80090e7a198432d83bf12120dbc35a875d1352451c0c1828281630a6c8e380790b9e09aa00ac1750a55004600483608017045c074400986b6005436180091b4202c2004c0090016004459f8b3909d2076a004c35b00120054361813f187e0d64b198155029e034e0bd9202801700540e580fd01a6002c00880f109de076a0a7c359029d076e0aa835b002a30fc1ac90611bf105561ad8015187e0d640bf814e81e32c4c19d89dc802b034c004800b00220d6c1ac80f102b6045c96993612e6656340bd817d02fe05542758014822f1c8c08b833d067227620adc9dd067a2aba0aacaad067a276a078c0d30012002c008835b06b203c4969936125c25cccac6817b02fa05fc59f8b3909d20052078c0d30016004485e80e993be2c5c19b8ab281a7002c008873701a603c40748a4081e3072c109800906b24b4c9b0973301e205b40b892c12b2600cc349869f0c06382cb3a8393093103a6232837a81a7004414a8154801342f4004401582c237347de82671391002600a835900124b0484e868b0d3e05ec0e5817f200a084a004c01502b60d64969800b00220d6c074958d03b6034c4e495d3030e05f400441db82b6002c00881db0421056e1ad80fd02b64b3a108c011131e2ad20edc33d136903a60088a4081a7403c15d8fb4802b0054008835b06b203a40694155800a28f2074c2b3001608d411280e9201e3bec7e9814304460c043dd87771f5e3a540bd80c11c49034e00a835901a605ec0a7d0611c49034e008800b06b60d640694117889a2aaa069d24d01a6403c74a82bd143503f6361835b06b24b4c958910b054e1a140408ebb0fbe5e5a030c3830b9259c200ac01506b630fa00ac01503b61ba400590bd01e200441ad835918ea1434030834d211e276419e8aaa80c305548079047001203f4a8695952a7211748208061031213747b14061a0923d3c118811680133ce48078e95001203d415e93f5290a088c7e9401583b61ba400590bd01e200441ad8359050a0a5461f801509de290200ac25d00c2084400a90b9029e2e1430b807110da20d433e8b5e83b7002c85e80f100220d6c0ed421181a6018680790431e7206240c58e951b76234415e96650ef61dbc03041db967e2c4c61f8339155d058675082bd2035053e19c8aa881e30d6404e40d3869a0dea004ce95201e3ed40048f38816334c4058401180224c2c0bd80e906b60d640698e2529aa443a069cdb11bcd02c686e86330fed00461ad835901e20044969809d221e379a04ec6e901a50046078809d06b60d640a790bd00b2004411a8c3f0161004615e814907ee0d645158a23115615940e582950426289c1d0801105f204745168a9d231a103c512903f0b3a137482440118aca0cec15e81611f6a08a46f587bb0eee1e4400894be82c30e8451388ab144605248ff82731fa636ec1118bbf081e091a0a7c0f106b60d6480740f186b60d640788059029e1ba49668107065e3cb418d83f6829f0d641ad80f1029e05820cfca2d15520cf44e3413f8db204fc70e4161a3523bb20a7d10f21c64b4c8c68e72827f1cb438341099d9a099c6c540f1813a03c415e805881e30b8c172835b06b203c496792d3131e443c51693610dd23b6a078c34907ed)) (q (ReplayFast.packedGroup 6 0x24640758ed5031d14ce1e4801100361a34094929684db09b440f4525941e48fc794426d83ce1884357824b066e0a8c3e487c719aa1e7c3d590a923aa09b444082c9075e08b437e42df8c320b7a088c1e70fc21eac0884515894e1d92217c717085d1396841907707b6416a17fc63b107e1942171c8230f565be4af082e285fb182ca079405288e0bf417f40f78da603da267d0d3266911e62998478864b0c945ee8f8e864b06f40d58ec8808b1ca439586750cee17940228324898304a497e821708a5122e1e380eb011d0ad615a85430a76392a1acc6e12b8a0d62217c2a5069210ba232c8970f662e9a217c41f2cfe19e420f95f8880718f450f40538aa6202c0298dfe865b057c109432b8f760c1a18bc273047625cc6e2431182ca1c0c448400d801a4e8a16ec17f1d110ad672385391c850a26966874484af0d242b1424181a20994144423f941a2a1c4ee811d13d100f601e8078847344e451d420194fa13f453341f59f4a3eec3758fc083af0fdc7038a8a824f122c27240ff8676016205cc017040202e40918bc3085e0c2c09340b9854e005c091866d0472080424280b9054e005c5e191510cda3f9474b862d2baa5c6c71192ab0c8a548c04d85d927020ef43ce40b9802e080411f82a7024619b411c86c3017203fc267836f025256a43a881f481ff005c1008485024619b436185d9078603fc0eb41f5842e115a05cc201054e005c0918bc322a219b431485c90cd648fc077809b02524b54ad481f50ada02e48a38600847f005c0918bc306a2442a11cc08d010a08e415a42018252080211cc08f0d764852100c1231dba121415380171786454433686c30e424b54ad482b502ca494404793cf112a11d4a77946d2a4648fc93a8c18824704a409141d7a4f20dba091c2a70d864b54ad48ad906161f7c0eb40ff842e4bf200bc01701fe048c0b3417786160c240474017854e005c958910b25a60044342947f0bfa0c2c366808f077e4c84ad74017a42603fc091852f0aa20a9c00b915104e203ac00483572efe4b3c04083c7047e209a00bc0ff02460c4400b82a702ee0d5c1b78129030a56a416e8ba3042e4bf4232928b0ea25b0a0bbc0ff0246005c967817b062d048e07f82a706a25c7c196947726020044342947f0d22183c185808f214e05dc29340ff81fe1b84b8f40ff81fe0a9c8a8820101d60384091915d047214ac2eb4239854e03fc2014201854e03fc8a88201098220ea100c123054e03fc8a8915d002e023c1dc8015092903fe09182a70d86183c12c825304ae0b3411c80ed04821f7c0478201214e0204ad4803306aa03fc9804239854e18142fe81230a2a149411c80eb06ae023c90a977e8473094c28a832b04720964ab1853797b6063a292c3c70ccd1456091930122ba095c12c82cd002e05d40b680330a5612541b692fc898305ec46e823d25a910be153915124a2054c96741238616048a188c42f0622048e09192ce885f0c3421780170ba21c32217c0eb0909005e1538129217e0f14153812925aa0594ad4823d011e03ac00b86c30e42130444a88290bad09061208b1e87cb174433642058aae0812194c381016600ca16fc3cf09d2102c1f2841a838314f46e441b78fb606f40df81b71bb5064e9698a3282bb56ac6a44141af0e3e8c160900a80b7050402d825302fa062c0c3916522a1050602d814104a615a40be80b30316061c9fb91510d3e1a2c8028b0111fe29aa0a0c05b04a605040be915082831a7c15782ad028216c402d944f217a05f49c9959f1836043c7a141418316016e12982792896388cb34852500b605040ae82df032607040b1857d02fe07348a885c10d26485c8fc41c1a89609e429b81c1085e4e9c1ae8329198510be39082170d41070638083668327131c13c944b02ba0b7c0a0805b0a4a14540e08197032612d422387c5021e10ba29bc6fb06cd10be7ee8ffd1b9640cc61a8e4f2aee2ac20e0c25304f2512c2be814102c6057416f96691c4607040e693148383388c13c944b02ba0b7c0a0816300b6131c0e685c104a659a4bc18569026a070c292836922a205a460d8b11147a10bc6028bad038212d48cb8bc8898f05d42ed414184a6512c13c858d274e157c129944b04f216349d391510a6e016c29296691c4649449d38ac502820dbc16f81d52916085c2a3414182ea1c8435a8ac502820dbc0c1821708ae1bfc26395e516223d4c54b458d86ce016c129855b22a255340bd817f06d515f69d3855f86ae428a2a3c6db118d14de129966908210c5e0c1836e82bb016c1f8805b2a8605ecade410d845a088c7e2405b862e094c02d869322a20574a29810c86e70dcc57543b795d22ce417b8bf086e72cec17b8bf2821b094c02d869304f2512c16f915102ba14941b386e928fa016404a837302ea306c751810d1e250dce02c8db31f9e30d471641f19d463c4c80e810d9ae23f7a02dc2532cd2512c13c8e23062e0b7c02d85d3021a07c49858373210e3c540d88f4886e707c40ae9452862f0574ac0410d84a659a4711944b04f21c842cb831700b6163416f81d50d8656f4463810d06e603f218bc2532cd2512c49541f184a659a4a2582791c46057496782df00b6174c0f88569062e4b3402c8f15012a407c7f08d711d490c5e13c944b1c46094cb34815d259e0b7c02d892a83e30d9c0aec52504a6) (q (ReplayFast.packedGroup 6 0x24336835723821b0c00280d921724c043e5817f183104b6189812c846f022401a8357231a1324004866d1c364da49728a3d152e2e1c537412d839a03c2044c237061a002426483570111036600480950cda349c81f9049184a079406c83b3045e28f477d804b00120254096823d12c636ea11ec17d27263892044c0950d8619b411e80891a4e40fc8248c2503ca03641d9822f147a235446c8efb025a0a2a044c6c3044a1c8498082a7112a11d4a3e808914620d3c534423d8d86058c38e918d0e9e1b843a6807b08e64d9c2fa82d30ae613fa11bc4c9001219b41ab849f039a1f7c11e823706260ba48c6874f0dc21d3423e93670bea582c27fc92b20923c540dc8e5485d302543368801184a47d41128821013a22146fd82e91486286c51a8a37082a1b1435484fe90032a7c51e8aa3144e3b6454247df8f9a3a0226fc7df1002151a264c245039a209a1f7ce312056409c1f78a62802f005c05c800917864c24885817b06ae4b3a228c4f30992137a227c44f10f50b3e35a84510d42038c0c682cf135522ae2919651254e2caa2c1c5b50b0647fcaaf489b8496226a452c30d002117de88793f706a50c9619285f69147190c50348018fbe2002425c4ed09de2b7a1bfc5cb06fe212a32ec4eb229a1d64ae5865c8a8739342a18e488f7f088c8b845c78f2a047400541d783ae2a1a248c7a900b10a5e6c39251052e3c7c70781b51f150a5e61182968243124496481fd2846171c1c0825502421efa44fc4e706dd226e1a59757224d19ee44b8877067219ec8c090ac90b741849c982788b0f161c42d4885910a139c2ae888b950e221e27784e90d8122163058885000a28a403888652126221c4454899879e5dca445ca87111329ecb758a64910f45e4543834706a2211455348859386182c02c833d0a11220e19e83370da903fe07f83f68f4b210c3d24875a43a447c450486990865c7a02aca9f0c2e0152431c50d26d92156004809490a705f47114193a56255140c946b99f1a5bec82142058d720812428c20526d23892421c6e10d260d4419781750a4e4c7241fd68121c65b420fcc1cb039a01842e481f9011d20ae05a96f28a2f010ca8944ff89fe13ac670448994d6002476e4419ae8a0cc4197860504b20abc68243a59d862f7c28b8b9e81bb073406e41ad9e8e3c4c0d68e5286130c2432940dd874a037400884bd00f10e9606e8129238200421b4c48917be440c5e440dd888e0d5c0c3818902f60e9406e93630f8a14a44158369097a10644f9436980121d9c1b48b428def13ac61643a586a606240c384470dee062409f9783074920ee296840c905714a43e28189030e111cad089f29053039c1e280788b1344ac13c971b240a59e41e3858880db01b415e814b094e0192028c1bb00a101d632380748e7b057c39e482787920594047461d8b8229e4355861d121917fe38f888c87d717fc1f5468f805200b43474201a17a08021dbd0bd076d1bc685e86f0833f42f40cf400ba17a002a2f3d0bd0bcd207e85e913c902742f4445480ba17a5ce2403d0bd2099200e85e8b0a8fd342f449e47e7a17a3b123efd0bd13051f7685e908e8fb742f484a47c9a17a59723d4d0bd21e11a5e85e86968f4342f460e410fa17a043a26ed0bd09b91e7e85e8de88f3b42f46fa479ba17a272a3cad0bd18e91e0e85e93108d7b42f435e4781a17a5b2a3bfd0bd237d1dee85e91da8e1f42f43874775a17a26823b5d0bd13491d9685e890a8ebb42f44874755a17a2fea3a8d0bd11c11d2685e88e48e8b42f44924737a17a2d22398d0bd16711cb685e8a7c8e5342f454d4723a17a28aa38bd0bd14e51c0685e8b5c8dff42f45c646fda17a2b32372d0bd14291b8e85e8bb68dab42f45c046cda17a2f82363d0bd15851b0685e8bf08d7742f45b84699a17a2f12342d0bd17d519de85e8af08ca742f46034645a17a2de2320d0bd179518ce85e8b4e8c1742f45524601a17a2e822f7d0bd14cd174685e8aa88b8342f455045b9a17a2eea2d8d0bd143116a685e8b988b4b42f45fa4595a17a2aca2c8d0bd161d163e85e8ada8b1b42f4574457da17a27522b1d0bd1605157e85e8a028aaf42f44fd4553a17a27d22a3d0bd141514f685e89ee8a7742f45084539a17a2fa2269d0bd1755122e85e8b7e87af42f4606420f841e5d14269833507aa0f5c238c2af006510ce38f843316590de62f7939310860de2224d39320c2388a21fcf45210606d472840c78126031c3b580ae828305044094359a4ae10fa184d0bd2395013e027804b08e10aae498891a81d70c2427782ab0a1a03ac841430983a62a1a155c1d31042188c27782ab0d461aac3568acb1452127c1848bb91706305428583ff0c561bd419d8a168557074c90e886521a20aac5ad835917710aae90e886d0fd613bc3118d4506ee112422940eb83a62a1c27784f901d64874436886510de1fcc849875b257e4d0459040eb83a62a1c27784f910421c7c35186710d561ab456580eb1452127c15582a90f525c2c0b9873f0f0621f4b6b8ba886b3148ca2d810306b20d1c0b48a2906724902184c52306b103ae44a8aca805704fc32395d7042220b407590a1061205dc05a885103fa00ac36f85d880571b0c38e916d0056149c080873108660b4a075c1cb188e122a015c62d00564aac36186470e3a5954166968b21ea) (ReplayFast.packedGroup 6 0xcac985826705f5042600d8353063208d413b80590132002406f9393017e024419582671b1e063c0cc930b021108d6830800920da07bc56e80c918aa07d64b98ad5279900063c8899b0576099c00080ae8133418470c837900120a3c04c8f97009a09dc0a68059261639dc0fa94e11f7601b430441f59c32066c792409983de443c01682c127ee48c470c8099169a04d41bc4099a21e0b049fb92311c320024147802d06aa08d413b8059008602641c58a2881330684766930b224a39dc7dd81f5057a198c04c8fb886d3220c51443358f3e28a2147c0c9066a4e4c70c41ef84ee01641aa800904ba0a3c14a82c10632216c02e836506d2053406481ef06fa39dc15e90630fa21de408d438b857a39dc1bed30b06f3068476641ef80b200ec15d8229067e1f443de87930ec60c1c0f481ef26e20e8437385a7039e15642ee96c51fc10da602c8e1905760cfc3e8879303d24dc40e796c51c3d0d9602c8f4b05760cfc3e8879303d24dc40e796c51ea90cd67a580cf1b450cae15d833f0fa21f4c3c9876f26e202bc6d2430380b20aec3c5899b0f2207a40009371039e02bcb628da485f7362c0cc8d8e83d30aec11481e88583006c1a9427786aa09dc6d980091ece0cac17d93931c5a066c79694f906aa40640048f6704ee36cc02c9231013638b40c280c9203614fc0c08e8700ca0b047e38fa484ef0d5468680091ece006c13b832b05f6223c58690190a7e406c40e8e2d03365ecc79642fb9ece407418181a905f509de1aa800904ee0cae7768f672e6e06649188f2c84ef0d5402c80091ece033c13b81c90f16266c19582671f4a08ec12e878f006e006c98582d106a64b3c8ff958d25223f3c014802d107238b419a81a920390cd609e8d0d193a121c24790130d4246bc2b5901e84ef09dc9858e34865752b40578f2d01260bee9188e2c846708ec75b42058c1e18142fe897c81ef471417d80f7040a00d453742058db2081417d931b2cea08cc292936710a205ec26b8f76848f1904569833d13f1081600482fb20c208120b1c5431c2503de17d931b09f2463407b803502c62a0c52e838b048e2184417918b05ad091e2cb859908622a020b1c2fb01ee00d436c874d0c6e4c6c27c918d02c60fdc123833506ca463c1954365880a1ca45128339231e375a19ac2fb188603da195c40507ea178c43042478db2058c1fb82fb01ee1d3431b918d14c2091c6218a1e848f00d412386d30a9e17bc30b86d90e3a54f45b9886d230a15fc35a886708d1058e17d86d902c659d2123c5970b3210c452f416381ee091c2d180f70db24c6c17d80350e9a180c30291c5231a0cac26b83352d62058a195d0752222561ca479064848f139c123416390a24d9c0b140f78db24c6c8e2918d150a2a5c53180f706560fdc933824681ef170453c861d09d62a3c07b874b0d664d32195c3190db24714531918d152e0e2c17d86b508b647ac81e42fb85f614949b38e2502f605fc0e942fb8e3a1e9c98d4233a8aa0d920b1d213247e3232051c0a3017d05561a789c6825b48fc1bc41218b1a13a433b410d8cca0efcb9540fb9ece3e242fc8f9081bb002419240db8cee14445778af3050e2b7a05ec1210bb23cc2020c04100d302240084041808212f405e806900821b6406e81cd046603ec0448163011e47ec5fb85270d6a213c21984f3285e302a034c069008202f409f803526d21b6406e81cd001202249538d931c364d9c2aa83ef03e20432034c041017a04fc01a806909f210341b440bd80821b9c0348009012a036c05e80dd0a5a0df420687c51d4502f60348089071d010603480dd001202241ed818b09e6010429487c52075010653583c101ba0f6c0c58d7d00821224004806902c6541c448812d153e0eec1d08e7101120cac9b48a3d017a0bec04a80db02aa11ca1edc041001201a40b19507112204b453583bb0782122473880dd0112302c99683db24fa0cac9b48a3d16a62b5c5c38afe87b729ac1e081632a0e01a4296840d0f8a1392020ce7114d601a4044804106560e3e296840d0f8a4072195d27d043104b601a80d909e604b2020c1631122541c004832b008200d43d784f301b1010619580090112058c4488fc300d2406c0c580db012a36cc0208f2c865729ac1e081632a0e022480b83db202104b601a904f01b101a60b1817d02fe04b437380692f1e05f40e680dd00120224774809501b611cc0688265071e39747768c71057a4ea4195438f812a036c2398ee9071e3f3c61a922f1c590e3e1c784631cf230d49178dd888e736946c08d8b1ae236ca21cce5d02963bb2174c55713ca0ce44e642d38976155c19b858e8437293c2b183370a7501a60e6816300d203ec0448353043600c4a8892c5043247ec73840fb839a0374004808902c60d449b4823705d201a410d93f702fa0b4c07d808905d207340b1806904364fdc0bf817d025b29aca838f5681f7086c0e7849f0dce03c410e80fb1fce39ec0a58fec81f747fc576812d08723a8c07d8fbe8437446c10d8e710db647e2174c351046e4da406e800901120b4c174810c82b7056c21142e983e2036a169c3510a5904367f38e7b1dc23fb47e2810d057a325a11bc4f9098e1f12119c08902c61354875412d80b202545d8823303e102269d0808881b314a43e28b10811302240968a6b0782036c11b80dd0992))))) (q (q (q (ReplayFast.packedGroup 6 0x17e0048001009a09d4149842b20c2340c137801b00be000c295405f801209dc8f68ec9000201341398d8b019e09748308df1012602bc4cd878b03921dc43ea876d00ba00dc14a80590036017c032c7630742084c1a9831920c639740af93d10af1017e11882231e2a161476d404da0c209dc033806b1db6088c02680091d92017c6c580cf006e47b4032919101025574858933f1e2a19341e283b91e1a3d7c375881481033b243d680570586150477f84411e21019600d83530012019c02f8d8b000208ec1aa809100ca02047848f0d2aba0ed478a40918012175c076829b0f5a0f7c20492671e21020611d806510663c22035d1ff0001019e00091ff04ee019c11180091b7a09dc033822304623f8467680010476037c14e95790cb22422033c067001209dc0008081220a01ac17381991b7a48c4793406b84ee0004040920105660d54439806704760684048806b0539024600480c501be03b48b88d03013e1eb2040c0670096017c004827723da000411d805901022d3456a829d16620314076809101d2068435b8d030f5a274c01b80990392027e2a08112813347b43c6878f1dfa54d47ac856d1c79024617391ff1b790206004827700020a6c03582e723fe03046de406b80ce012c02f800904ee47b402c80e900d641b4040917103421adc4e9803709621d847268163076a55747ac408180b226d419e841480d70a6c060406780be002413b91ed00020d5401d90610012000413b8067044647fc7aa40678012366401b906d00ce3e14025800104ee01640748e6d00d63e4404083b107563e242238f78810300dc3b082b307ba2c247bc406b80123e146cc906d006e09dc1aa85970766446491e84431e69019e0258001047609dc02c8355001203b4aae829d1f2208c40748e6d09623e2491e83b5223101961d083b107660eac0478f0d1eb23bfc0af856d2185017e02f800104ee0d54119939300ca019c8ff807d00d6332418b406b8192068402e800923da3b6c784822300d6150421d8f1080d73c24a1b85590c9a072406b878d1dfe1f942b68f15076616bc8898f5e80cf4e4c000823300be09dc02c806500ce061404d81812ac6002456e943721ca140c4e987ad1b7a150415e87be80cf00246814065af2e00a47e3405f801200041aa8ec900764e4c2708001046609dc02c8355001239b487780f31ab208c41118f911eaa16d4872403b9b2a3bc2000c27700b2006c1aa800903de01947a582bb04520204033806b000236640488e6d0076026476480f327ea3bc488780292bdd00ee004806506aa006c13b81ef0102019c03580011b32039402f80591e960aec01d8cbf1f1203ec1d883a71f0a3df4a7582050cae43ca04cc277001201941aa801b03de0204033806b0002366407283a1197e056404781f504863e141d98f9081230244004806506aa006c13b81ef0102019c03580011b3206047714091801201941aa801b04ee07bc040806700d600046cc80e500be0e8402c8f4b057600eca868153011e090c7c880fb075212047be40019e9608a402c82bb04ce00043dd830706ca0c64a0885c68103002403283550122020416a82a92d8a02649858ef081330244032800900b20d5404082d51e960aa4b628f5504ee08a415d809906024c2c8f6409983a21ee43cc820a812309dc004806506aa02441b283190581024613b800900ca3d2c02c82bb0e46024402c800900ca3d2c1338d99197e07bc9c98e13019a07d47c2409180360d4c00480651e9601641338d9904ee08a49c9805d0122157402c8f4b057608a41338d990122212c7c64091830a06347918c331cd901960f7827700b2006c1a3814d013200ec15d8229046a027c084809102d248c416081750632045c02e826700ca408c3b18e630fa21b9c1a081cf06e613ac54e8d81030a3a820e7c27700b2026415d81ef046a027c04882c106320534114923100ba0d1c00d816902ea045c03290230212143454e852b1d45045e2be89d713920cfc4e786d10f9e4e2ca8740658132027c160827700b20aec391809900b209a4048810904ee0aec04f8235045207bc00d834702ea045c37381cf0d9601941b98af30d4a129c27585010e4a30ac43783b32415073e3528ab5155a45c436282ee822f006c08b923104ee053402c8355001228a418380430f762d343bb813513a63ebc21c4065812205d403281ce8123006c2fb809080cb1a943658721013201641348267021209dc15d8235029a07bc00d834700121464177908b107a01940e484e710ee36047518789032245349c987e302d2045c1e989d303ea456c64e8e9d08ba32aca8e8e9a839f016404c82770576027c510410984ee016404c82bb013e08d40a681ef06aa00249858109012248c40c081830d6e140c133857d060613bc0e44109a61609dc02c82bb0036002488785f706a6073c918818106321adc133833f2e0a07a204fc35501020a9c16040918212002429b809103de57ba048c2770132006c1a98319046a0024048828f04b2039404f4259801209dc04c823500360d4c18c8091051e009c0848d030e4208d413b805901320aec0f78009261607d48928e5f166a019204fc2770132002411a801b06a60c64048828f013e09648a8868b004e042402e872103de340c0fa8135224a022c5a68a952a6e563c27190230336058a147c059031e) (ReplayFast.packedGroup 6 0x2a1451e82a52172019c040883b02d20aac8a58877215e0c9c8a98a3d00ce020441d82ab229621dc3ac915b001a14b403384f30b8228f404084ef2e423c3c0988bd0801b170451e862b001a1704423844509de2bba033cbdf0b82024499486e701022f04283809100d6019c5f78529147a568c43c8cf1012642445b64093947a0d3c2e08081178204c436b82a50cf6450c1768ae50446052c2a881291cb5019e2e086d9009a2db419c806715c9024635a8081178228f443290932b462fbc38e86d91896149c31f408194f2208451e842d01021b7435a84b50e0a13cc1b5907126161df2040c567153e2cf42e08411010204746438b58810317049418bb480db148c370839b29c20b2a035d7b50b81012e36e86b300221c245fb8001009500f607b835100021b64455965b085a148cb2888cb254e127491f898105ba06141b3841101de00f2033c30d198a14cc9874065869a19ea02fc05f06cd01361a880f6809712e434640438e32107c267403982d220ea016c4f307323dec0948432803b107c922401980720a6414d8001003200740084019834a0a6414d802d012e0064000800919fa063a016c02d0012077200cc29b245e0004016955500320a54025804300ba1242021c00900020a6c14c8295003200b425595550086017c032804b009a4944203404d830606142798ccb0a560134969816d02e200cc1c9801d20a901363d480a48097002401684ab00860004aaa804b00ba0132032c6630cc2196c1dc972a809b010c000802d2aaa12ac00c82950012013427991d1009707ec1dc804a80bf00040084043800200b4aaa8042809b01643ca87db200e1ae2021c04300990176410852a8087000414d8299008600640088d49012d0136026852b09ae0a5414d80091359013601684ab084a006414c8001092a124c0829585002100ee93c81831e3500de2c888030d8d00b60008299008600640168e81002100b600c829500860a6414d8001001200b4279803b0e3a467c323849910d2008400886830d2213e404b801d08ae197c0c78169246233bc57083852b1a54dc33180371226087a01bc037150d012e0008009025a0a6414d8011003a0b9201dc039005a13cc14c829b000200242948361003a037201cc01900860004265402d80320a5414d8001001226b409281a506de0086323815d0021006614d8001002205dc00c8669077e04a401c4019852a0004008830b053605dc0308021095600240168129003213cc01d402d83b604e4016938c8077000429380dc806f0fdc4de97090e3629d2010c1290012000414a8123282600dc10f91e900421fa445f833b084100860048001052a0a6c008817728260c2c0308123233e1a4c0104039a28e467c26040378086000409180370d26467c0eb403780020044004812306160a6c0bb8061052a0086ad4938d2afe305a00dd2cf06a5004e1b48334801b4ccc21040038aba05d493385da8003418400080031b2a09dc02c801b06aa002402e8013006e00341a9803903ca5384137936a801b0024001800100360d54006930b06a64b3c01093f71cea063a010c03b0012006c1a9817518363e3a006c00900b209dc0008d9500ba004c1aa814d0192066c0d4800d0096008411191f700760b82025cf4120fe00ee00d801506a50036001803b001a4c2c74f403b84ee000c0008d9504464c2c73c400d802606a40cd80c904ee0534001800100ba006c1aa800d1cbe3a8c08282c1259e456c64e845d1d360e9c02581c9232212bc01d82f7114d012e29f97b31d4100ee3c6878f0f7a534c182941b1d321b9c7528b09052a4eaa01bc7210e3e32fc676814d0192066c0d48223194635a4082817929f2026c6ae8c45004200dc637950d030612346b18d3f0a7e326201cc159224a2c8c01c4021857a01b454e401384ee00040018d951c3e088c0048e13029a004c62a823b00b2006c1aa803b26160d4c1688dd9259e0af4ac68021005a4494726403ba0da0c5c56e4039805a5632010c03900ba17e472a856d1c7a0eb454e401384ee0024709814d00ba000c000823b00b20974149827320da35e48ff8e1f0446004c7208fb11c9a4c2c6ec82bd00da2efa009c277000247fc70f822304e635e4004906d052a0974709814d00b200346ec82bd27521eec02e8bbf060e0ea41d186e71caa4eac71e400da616000e000823b04ee01641aa8009009a0974149827300be004c0d0800d20c2000c83686b71eb247fc1188037009647b46de807d01d2274c0108e41007639341da97b08077057c69c4021806e41f4106876d260d003662a92312339000e02f801303420024026829308560004139829504ba09dc8f6805900360d54830906d1a061adc8ff8dbd00fa088c07489d300ce000c7268e41044600dc02583a708ce00843b1800c8027002402682930856017c0008273052a097413b91ed0476016400d8355197e00ec6cc9061006e41b46818e13012602bc3b687d90ef21e147d78e6d00ca3e440338f8900d604cc00980031efa0e9c4838391044615ec8728f548007370413782751266000c49d406b997e117492e83bd07e64404499406787920cb2032c04b04623bf49088f850e7a3e2202fc0091d92000402682731b16033c01b829504ba09dc8f680590036418402e8df1012602bc3b6877113361f543c581c900be075476d822300c9)) (q (ReplayFast.packedGroup 6 0x15a41a3912f2db20bfc43d8597106a19cc142814709d214e435f82c728964fbc19441478c76046c41088850d8a0d1c897887b0fd6186420582ff00b20f9c31d86c5225e21e467885ad0b560c6412e83430fa21c3c43181c715ee0b6cabe8ba70e89046e410811b053228a208dca29001a0c6412e8059067e1f443e987790ede0a74410811b0c2e212c8b5886d10ca1fac40490930b162bac32a8af3079e00041f480912956025208dd179213a212c821817f03063dcc74a814702350a76006829b931e28b214cc00d0b2218ec2c6831904ba165428c834f21b221ec41a85910b1a146431d875d0eca016404986770f3a0d14a1496ff26da1f442d681c705b50a5644e8fe885231b0c0f2428f823a0fda145cb7b168256dc50641bb84c2099457689590376360a101d30b0d61068606881a1216906fe711827917da080a0d5c051035606fc6ee42878ca614042d242778a0211346294275803207e41ae4273884e504c2069519107611ec337426fa82613cc094822b00821782115c30d0d860014996822b0d2600448e38096817b109c22840778c9a01da006c64d001900f6326803c800702f4001410d821a000a134c5830005036e32680da802f005c00140218042000a133d5550005006600c800284b320fc001424d8b12000a0fcc1f9000501563268054848b20ac001407580ea000a015c02b000502e605c8002808f011c0014127824e000a121c3e5000508ee84d800284731e5c001413f827e000a030c061000508d641680028423084400142338c9a12a2118c7fd000508be2f480028457121400142299826000a111c69d0005087e87c800280d701ac0014213a3a2000a106cf6f0005082ea9d8002840b32c400141f5a2be000a0f7c517000507a62e4800283bb51cc00141db9fca000a0eacba300050746b798002839f414c00141c98f86000a0d2c64d0f910686b3c800283330a44001418d9f06000a0c0d16d000505e676e800282e31934916416d8c9a2d320b1c64d1009057e3b3800282bb5b44001403f807e000a0acd6c100050556688800282a7475c001414da6fe000a0a5d5d70005050eacb80028273467c0014133a8de000a096c49b0005048ea1a8002824315c40014117a372000a089d1bd0005042620b8002820b171400140fd8b7e000a07dc5bd000503ce2dd800281df191c00140ed8c5a000a074c629000503962e7800281bf193432540dd8cd6000a06bc667000503463368002819b1a943568a28819321a400640af82aa26d2055c6b502fe05ec0e980410fad01de006800300ee02acb8480af10ee1d6400288211446043c03840af892e5c52055c821015601dc0578003021e2d1437740af815601dc0018597021e4624143826b14f502ae03b88210e5a1d443a480030c7611740878619079e102c16f841b0fd620d400283e9285219cc39180d1045e0ebc20a863b069e568c368936d25762bdc43c81c5033233c45d3935a80ef51ec0068a8b0a1629a2026c2af055a33ec70b400d90860d440268077001a1d4c9ec85f50c0a180c2e985df21461a2c34f809f184202961c08374801b01dc2cb8003009a0d4405587a5014a148c00680af019217bc39180cd082902961a885df0186000c06e852680ef0d444218003014a037c293807701ad037e00180a506a2177c061852301bb05d42d1841125e635b206bc003014a02ac02683510a4e02bc00680c90bde1ca439184150b3a0336b7c885f106a30ea064c6170d4a032450f8a6114b6167427587250eb2216451840c98d4a03249078a768193043c89c40ab809a0d44b848a5d150e28dc30b86a50c7a1e944108a230a4e0bdc0068a830b3a583442f88350b461942052c351009a210c98687530ebe4f6421b8169021e0294055970914ba2a1c53a86a50d2902ae9ec80af015617bc39487230e5a08042ce86a92eaa4114b49880c81571a94b53886b10ca208c40480ab22725d5453b40af9452222430540ab943e44a43c340a5946e10545188239147d027e156847081370a7c34588f12c3a31f204cc4050a160fe204bc35700821c22016c16b0059024e425812080a306f4028409189d22262040c08b01550186045806080d700648b74067848a209a016d0df06461794870400f829a08aa003c143001d000e02c80030b824ccc00340038006001c0b584c30b8228f4033862b005a2fe41d292d6805b001c00185c109d600b42e092b5151d019e00385c106762702016c8651012434497d4007805a001c1fb87a5150a0d442e0804d153e1a940018a27067a270484e816910e90036969959d08320e5c0064007800e2a8a016c00309860e92006c16d01f9001e51e80030a324c8c2e04003800e00b40338b7701022f2451e8003153e17041a4800d02622e7c27984270d4a56dc2328a0915de18ac361812925be2fe4802849f11f63dec18d8bfe80cf1704277800d0822020451e84f307f65b748cb9074800f00b40068003153e020451e85c1167a001c09884ef09e60fec788402d904200360408bc100062a7c5ef85c1049a2e52003c003153e020451e8b65023a2f52001c0070006019a003c00d0b8200b4186800707c6289a016c00d147a019c07b80010db21c7c040809514de298c46c88d50d6a213cb8092590262312c542835f00823bb47748ef1029a071c016828b07123c02006c4211546) (q (ReplayFast.packedGroup 6 0x3d60e1809d0a95032e06e80d101d250c2057c51b04ca09846cd40ab877e115a051c73b22ee1b4439b403180621a3a04ec40b03490206b368b7a80eb45dc527834d0e664d745d7405d8b460082029d3930405006e003805f0036494406f401b9f1e063c7a393931851001e026800106ae014c00d809500b20174374947d02fa05ec0dd80751ca640746e78f131d463efc065800680eb01740ba80c91835017602680590002025400d805300a200941ab80c90bb6017403a9393010209847df8f25036a3862040c05d00a6013402c801b06ae0c640408f47203a3a8c5d8814901ea120a040c0530192176c60d4075800202544a0903b173658da02ec053039a176c064930b0182306c0d6401b809a0d5cac0804d003605ec9fb930b00a601440128001233207fc046805d02e2051a02ec04d003605ec9fb8051004a07fc0469199039a00040db401b80a6131c02683570192014c000801b02fe062c60d903a80370134000809506ae032400d91ff00a60144012805900ba06549c9810f087d0176374817d03e211cc13285c309be0582029c0c900b901460288053039a01341ab80c9263e010403a855b014501d615593690359014e0268357238e0324296405182f601341ab817f039a471c04086b50082067422a404d809a027402985df25a602aa026c36300a603240ba852b00ea0064029805129c2078402692c0813b014c04e801124a248c4172409d802a014c012836302fa36ec04a805904ca05d40bf84df208501d691880538192177c03a9515013a014c057820f0a5502be03a809d0bbe545402980c909e614aa03ac3310c0a17f419782af213a1c8403a818f27260a0c09a8083129d01d6198930b25660a0a00ac10d068e01d41a3810d002a4274980832f055e03241a381b1015e0a6c19e81a3026a493c0b64015a47e0d1c00a9251002100560648347021a0054028410d816200241a380c9013a08f442a80590bbe064ca8a80af04ca04320f0d25122ba05b60b6835c83b71c3c14341c7936a0d3c2d841b18206174209cc64f012904366bc81b91b15040e1a7841481fb543430340fb8a2605ac20f86c9054a10bc098834908c21ecc3fc846e81bf175c91f806280ab2a1c305800d00aa2dbc5ad8233241d0156305805509d603ea02acb97110e015406f860a80ab142c202863d0c16185c39580551d1a1bd44368865038a071c41a90d115260ed407e8a0125f22cda07ec96b12d2097434440fb82d609dc06fc3390a11034e30b84eb0cba13f42028bb2812318e42a7816b0c320f3c2058091101e1fac41a85f30c364c9c3398651049e167ca1e40a181fa03ec047407d81de08d4a44823a80db38a47f18daf1f3e089c03e405180a206c2010c021003201b43a386df0dc21b6434984f3086a489c307815d03b609640f0952329ce541c0504021804201b437086d90d261a0c21384f30252504c80293cf061e4cb2010c06d0dc21b64341842701de13cc010807500825bbc069810c80eb00641b14021804201aca3f841280db01d438e84270d7e1a8403680a789e6109c33782a90252545c5c884f480db1c740c0842700ea1afc35080e901de11aca8c80df00da5ac400c806b01ae5a34681406d89e601d429181032b8a09a4036407d84c6031a03ac4f300fa01d409c80a7047608365c48196814f029c03a807d09e626b40e7c13f2d9e017a09cc019030201d427984530a46109c22c86b500fa4f3c4198e71041a03b44d6407d80fa04e2086d5190bf60f5400481ce80fb01d427981810a4603bc0208453084e01f4a8c85fb07aa4774086407d8302148cbc7817d28fa136c0ba80a706ae01d4279804108a6109c0e681cb00fa08764c293ea80fb0064229823b01a22c247a88333043a01643d4800b048a01f40a083ff0f3509166ea81c187ee1594391407d8032070404a84f1018e01f203ac075014e0742114c6b51659074600c813f00be5b3c6a48e57036f104c06840dfa0c2037a03ac17b2a3200242fd8139039a01d4b45815c814f109c3379519084e03bcb17871d0cde029c30880ed04dd029e38e84270d861a8415480a7118e096c015c019005506ae36286cb163106a6066872482c7484c03a40dfa3c6076a028c1ab00a237940d48ebc80a706dc029404d804a0abc628813522b64b4c88485df055e0034019804d06e2037c87f816283630a543a1414796222adc0d88dfa804b009404fc005002d0096064802480b7033490e4025804a20840a3852b0e42094c12280c103a202cc00c805b04060a2411481850d161a4c04f80e304e20db470b8c4a851318bc1b741479042094c0128245003215a4892852b00b610aa08dc4e70aba1372012c821028e00940068a7e804b0a240b480250236051c00684dd00e221944049155012258f2144d09d000200342b482890a56016c0314147910a00940a3834722f2160434d41478b16009406688770eb25a9c273855d021d00964108025001a194c2d2840b2a5a16e427e852b20ed009608d8821110a1b1431d8619028e0a641a3912f10f2208c01296f90845009636285690b2e16843aa86bf058e4fbc1c080330e1e06940598025050a512a14cc00d0e1e108c1a7973a828f20844428147258242742ef870f02d2027c409887b10ee20d48a694290122165c2d0853907020b1a0a3c40b0c32208444286c50c76) (ReplayFast.packedGroup 6 0x284a02ec00d0032056405081b6806b00340108c59006a0104006801d005e0d5c0e6805d01da003409f8a710192006404a8059028604a499689e10fee038c774808d252e563c937871104ca031a02ec035001a04fc00e8a7103861c5c006801901de03741fe804500ba13e40c0404589de57c490f4035839a00340358061082500be00680210125007601a800d004204fc445800d003203bc01780e901ae01ac00e81f90c56073cb45401d801a04fc01a802114f600340108035027e032404b81390c4600bc03583fd0032141c20f908907ee107c28f881110de203467885070dae04c400e84a518020a941a4816b008a1ab49a98241012904e60a386c0805f003409f80c9006a0084445802f01da025c07b8139028f1b5417c86e482730034010813f0192222c04b80f707ee300437b86ab137d03de50086c116de307c5f34097966e18cc4da86f71629024e10981f4805f0034010845d005e0176006801901de035c06e83c7027e1b7c86785d8806b024c02e8035001a03bc01080190192025c2cb821101ae03a4042409789461b2437380550d761cc42c683b704ae1aa4af386f280ab188c02a409380ba00d425186c9001a0084064802b0126188c313855e81270034077802100320324015808501d2035c2cb80550e59021629c8a3916d626fc352838280bb00d425186c90dce117400680ef00420064064850700ba021410880d101ae0ff430980970aa2030c07b859b0d0a27fc527833b012503de02a8f0b0d7a1cc2061c00d00324f3c7388179061e1a3204bc6e711c6179c04986850abe16341db8824812713bc37a40858b2e117436484a300ba0034010861f00aa1a14bb885a880bb00340108c5880ab13bc615403589f6486401a403d801a006403594fd01a100d6064803501f6105201ac4fb09461b241248131003900ae006802a805f149c0c0400d801a0162014cde3247e0faa006c005005213cc014800d005e54b402e907509de0332014c739001a0244006803500522d5c19c8ac8805300a401e808500aa03dc36c800d0e3a149c9158093089202cc35a8867012e0e3413840858d4a00d4014800d010a0ce426c8b62810b1a94569962b15bd00d62058085005229642938035007a003404980552a5a04e42778dc320d621b443284a31012051c32486df01860b645aa409381ee48ac0008e22810b13bc30b8029006a0034056808502921fac3f6886d109248740d486510d464652014c03d001a1c743708093005202b40599393005e186420584ef2a5a02140a487eb0fda21b4424921d0352194435185970e0e0e340ab8f4c829313bc205861922764c9c52d40298126102c0144147949e5bf419c8ae281875bf419c8ae305b22b1a042c40306720fda014c03d2a5a00a4000800920c22f3a014cdc70e3a09e4715809523fe3f6461a8e49018603049598029010a06fa049c03d0dc2003438e809301ee00040a38279035e10941358229276a0b3a0a3c03d012602d41ac40cdad5e0fda049c147001a00bc19c8ac915be05ac066833901261a520a3c00d07ed00f600687a9001a1ce401e809081a7092c509403d8292003406985e7007a051a069c61702921b8400681670026058490780d30cba1a8c24f8841228a1c120b3c00d0d4a483c0b0c9e30f3505260068149028f051c0094149801a050c005813101ee000436c8161006a1c7404a86b507b2219c04b870505e20c5418981490c7e015c76492d1078e5744047853f1a06039c2c98d8b09ae30d4570846d1db5058600687a8829300340a180352d72002a0a1c14305a5051e006802f0292050c0a387a8829300342b385e70f52003401786a524fe219440496fd07ed051e09c886f0eb6003401784ef0816141cb73414385d20cf419d8ab88273003490f802e81b34ba406c813d02ca04e402083250002050a06cc13d02ca04e405f8041006a1ad425e86fb0e060c4c97485d7051a383406c4143817e00d4448950701b104e605f80350a5d02fe02080bf0622017a05fc03502ce0dec01a80bf0d6a4ba425e84bf02ce010437d8353044a04e47068a0e82730c4c0208a0f051a309205fc035107605cc020805f29e24f3c020831102ca541c05f8138827b010402f41399eb21eb417281388277050c10b836e826f1c4c20f86d70ed25c4a04cc62b04dd024601785d080971b74359804b0e0a172c03c408b8e2e48a4396402f828e1914211809101320174a96802f28b21902017c4230c8204c4a96803502924da47c2813d005e04ec0458399026e456c21186410262180428e81611e7e147438e8c3103361d1c2568c4f1c7e312c3f8845f0d460d6a0b0cf0722b64da409b8f3d1f02066c7234149aa5a05820a3d52d028e0264048805d029213cc1fd8f0882c33c0c8ad9369026e3cec7bf819b1c85052602e803520de25dc0988716828f1b6404c8091006a03dca9684f30d6a025c7564099812200d404c86cd0d32202c39886bd0d9a102ca9685271e0e456c9b481371e7a3e040cd82b48133024404c81470a1e13ec30041478c8213f437f409981221c5c20a83cf07ee0d2436b813101f610bc3058ba50cf102462b3809907ee5c24048872c8133027422e861907ee5c2439687a10bde080420a83cf0c7a5bf417c880f0fd61fcc993955105ae026405d94930ee6381209ad52d013a40fa086cb050e09)))) (q (q (ReplayFast.packedGroup 6 0x2a1a007d7090042003a017c6a50515003e0058a8b0016003c8cd8aaf10422f9456f400f80162a1c36286a5001e0c6419c82a312da4a4a007c00f150e00cc0178a870d8a1afc35280152c8203a484b886b05c628da019c00f150e0cf40178025104226d45f289fc805f2bec58982f7004f002c496892f16261b1422e86a512da2d5c04086430a4221ec43c91b1210a1fcc6788823076a02ec10a87ff05d5003e0058a870d4a009c007919b15f600bc3d4833903f22dec5898b6305ee58a45b484f306de127c8e084f704ea215c1a387b126a500be005800f2336009c07486bf150e00bc0198b1305c621ac84b40338d4a047459386232d221c9a017c00b001e466c54386a5005b002c5e68b410dae2dec4b6842f04ae2f8c3d990af00724bb2007c0590016001c4108529046e009401380e900321afc0ad82470262006c092950d00a65c1c7638d891dd63b84132800e8057002cb3b40278016009c579802b004a2be402c402b80160f8c5bd402780162a1c013919b00b2002c57d833916262d8c17b896d0d8a44c43da8878804f002c54386c50d4a0054012964102b60364b448007113d0086b84822b15020084013802b005e16dc594802d001618ec2e6890501e2023c0e5836f09ce13cc48080db0d0e1cea016c027005e16dc0108631010e073414980b5073e09fc715802d0d22029440d811f2a5a31ea016c0270c620a4c05a827f04aa094430681cd005a1acc08081df006610a47ca402f804e173401782930f9a012a017c6dd005a009c318802f006a09fc306825104aa4acc1668f950562041c0858e24806b009c2e680b5120a01e4b8c808e805f002c1a9802d804e18c4129856900a20134000827b289607cc05a80b300660dfc03c805e8047109c011402b80162a2a013c00b1516002c51b80210c76009c3d4802b0d5a25b4acc402b93a22f6455e4027946e008400a947110ee1d6451190b300e2139c2ae84de804702fc2284021801600640f7803f020a04840f180d1092e2e247118153146e2a2c4de8a230d5a0cf45368a5d05424d0c43c87ab058a0bc409e870c803b002c54388210fcd004e0058308801b03b40aa8133022e0ee4a738198801700340058013027e2a1a009c00b001a008453a80270192003400c8013001603ec00e854d0a9e2dd40a68a4e803b009c00e80c90016003400980fb157a0a8417b841f00461a94010877b0d92117434087b726a6149c1a381f4804f008c352800d0192007400986c9001600845898b2f155e05ac19c82a3083e144c26885f10bda010a00ec01d0047003400580210d9a004c064864501f6108a00ec6a50026566c352800b001a008459780c900562da4adb89fc8027004c0058a37004600740058a2301921a94015802d09ce0fdc6a68026805b04a4361800d0192006421286e100421c7496f84cd096e073426a883301a1009e00589bc80470074005864115a61a94005800d00422ef432080c900562d8c593802313f1007600e800b004e03245b1402787c6004a00ec0c907ee1b84006818109f2099c1a3800b0026008419c8a75021e00b2009d70900170034010802f068e002c0b180ed003a004c0698415054a161c3964013803a004c006802f0016058c0768021243e219440496fd00b20cec4dd401d81920fda009c00d005e002c0b180e901da032409f8021012e222c009400b803a00340648019027e0084013803509ce01240c7816919de2b8405490d7001600ac3e0804701d2087c9c680e30d26127c061818104fa13e401d8097002703dc00989c280770034064802100760214353803d0e624a2458d403d8d4e1b2c396805525122e4a01dc0c922aa2044437921f14261054009c2f907ed002e006802f003a017c0138049031e494401080c915c2435c03f8cef02d200640f5803509ce0bc41a3813f01de35240e78413047601ac068803d01960e142cb80670dbe4a9c207803b0f4602548f4805709f21a8c00985e7001604bc039806d22aa1b2c150880d19e2208c17586f304421452024c01d006a003402f8019027e06140248d49039e43d402ec0d11062340a024c01d006a061402f86c3061601ec6814035804e003402f80c9003204fc07780210e3a598c0cb81910216068401a816511224e9437088f6806b41ec7564027801a04a40e8401d805e0034064871d039607341ab80350dc2109402e801d03d2018402480272226053c58283c32b1e3a2c2258478804f02340068035039a00740178061039607a41ab80492862009c09180c900320084049847d00fa01642f384e90282070203ec18b02fe01f2049c01d005e003403081cb039a07a41ab804928620234b45802701920064229818b00b2002c03682f71baa02bc1ff81611425023601a81cd003a5a2c0e5805d0dc206249858187011a3a2c8898d4a811b00d4006812308fa00740178061039607340f48357009250c401380c9003205ec0c3807d80b2002c6a382f700db13c44d94061801a01f2013c1cb001a073400e81e9005e0d5c013804982524a5c3fb4027801a032409f801300b100760e581cd006a0174006812309f21094370802f06ae070c0648019027e007407782111ae6035c068815d106603a41fe8413043a02341d083b925fa086410380491d164b3498580271cde02dc0308a29002601b46c6839d1cd24d6a030c04509e2) (q (ReplayFast.packedGroup 6 0x1fc00a883716c101fe00f86ad001e13bc15c807d00ee009cb448b2480f7003c035884510ee1d64013807d003e00148ac407780f60d1c00486dd001e211443d88350d6a01da03ec07b1042012a03dc00f0c7601ac422887b106a01ec1b182850ce501ee007840b0386003c035801f0c7613bc431401f801e040c422887b106a2bf403d80d9003e1c34004407b8012003c081884510f620d400f94290b2e1c2a00fc103001e143409a83572a5a027483b807d003e01ea03cc7010dfa4a142a94027804e160403f80810e01009e1e7802680ef12d457e8704804f001c2c0863b00ee01e4273802680ff003c1e8807f098600fc28c80090aea0e1c16b84e90fe6106a040c3e1001d01fe00783d10b0218ec2748079a36a1c5a030c01500c101ae00a88a8806304744da4009801e54b4205807f00f2255c2ae80910a1a41dc019807d0062405c0588009012a08b422e800f0a1a01ac2058619108a333443d887d0fe61d6c07a8151076a1bac3ba876b0dc602ec9ad4031aa5a003c205807900fe15744ab80910a1a41dc03e8d5106ae40fc1a680310e021b54784843d111a1afc245407d8066003c756847d0f5a4e4c31a819680f7339c985807b1f0901e6007840b2a5a01e40049367031605fc0c480951c92371c79f8e9d00b206cc7fc903f06ae405a03cc00f081654b403c930b00f901fe01f805720ed01f67c2805f24a201ee79f818f0336367a03cc0df003e339a018c06b037a0d340dc87010daa0f3420083f90fea5892001c0030d8604a4213845928264e841064003825200c421a800303a600ca001c6c30252109c802862b08b25094a8c8173006205bc5808005282610d403c8019006612dc0c68d97016a000a03cc12903ed002e00581c680e7002c0ed4037801600da037c00b098101b6005893080d7002c37840698016067a033c00b2d910196005880680c3002c3f440578016306a02ac00b1299014e005821680a3002c3ca404b80160d4a024c00b14d1011e0058b5e8087002c294403f801614aa01ec00b145900ee00585d08073002c56740358016285a016c00b138d00ae00589f68053104c35a80aa80470394a2a870c804304a413784f301d5007e00597b28027002c00986ad001e290c53482a1003e36fc1fb889706721fbc010918710e24872010c31f064217ac760819b239d007e00588e911da271c356800f0236188c90e928907fe21b443787eb106a1d6c8668d450a9202b406783ad038a07546e886890cf9004e356800f0026497c9a04013801e11fc518400f803e00540098a87001e5c24355802324fe21ac43287ab2126008428c935c8043002c00f802d0026009400b8a872e12003c5a08af3141a00ac0ec401f8016008c0108b7b003e5c22009c00f2e121aac01680190046008400985590a9a1b9c11586b5021200a455e8b1315f61a5c09b8b63084a1b747e58c3904d62c14167809b13d100a60059709004613b401a802d000e017c18a80e5045e1c0c07986f902121ad40ab80130456003c355854d0a5600a48bd813b02b6091c61e8136806b002c016800700be042435a8157002a08acb8480190046004c007855904d6034429492131bc60a5c5a882230056091cb1d88f4805b5c240058a8b0b02008a013c00b01b20dba011c01314e900860098a750016004c0108653001e05ac60d92d680435c2400786ab00421b441a582a509da008c99b88772daa2972011c021023a2a1c18c970904560332010c42300260084597914f163900860058b408027003c0108023005a18840098423123a0512009c021005a092c009831900460acc3d482a3001e1abc013842709e61ad408887c7230500b6005801300420c6401182b30f52003c3578547141a5c444da40238016009c009803500420c6411587a9155e2bcc56989d111362b2200ec00b0179004e0098005002600d400c80ed255613cc0198434802700840118013063200bc00e40238016004c01a80210632003c3558023067200bc54382ab00ca00b2011c01300420c64017800b00420c648cd4013801600d4010800f00462a1c02c801306722bcc037834d0989004e005800f0b421a9c30a86530cee004c9c2844f2cf9008e01a800b004500d6216802106321c7c007855909e6009c36e8c39096a1ad45e394130219009e00580210632075a010c00b001e15640108a87003a109c279882103562dec497892d006a11744b6808110f2208c01c80270d864b7c094849f096e12cc72c86ed050235bc23d85970416293a013c00b004220845bd801d150e00d4589919b05ee2bec013403980162a1c007800505fa466a01ac00b10422d8c58984f312da0aac1fd803302620d4c77c4033801614b2010c821004200be00580192d920d4c0af806904d602f2010c00b16262dec0078645004213cc373875710f633542b0837720e23f2c06c402180162c4c01082a116f61b4400786450d5615644b68cd90eae5664273887905761ad467882ed26a604ac5b186dd096a07b2010c22b1579007e8a78b56801f2a04005970900422a1c352800f000a18ac00c8017047e00bc3128059029a025412f833b149e007c4b682730066455a00fc005002e00640a68a4f0d4a002c0028129002e1afc4b691572c92139c1e58b9100661c7c2138acb013205cc913847b003d00ce00280170d2d00be005862b005e) (ReplayFast.packedGroup 5 0x40078017007601ac39a881100161ad4084800300e613a44508169001212d40f28043008209c408c939319850026000803b00d61cd4408884d0cfe5bf429a86b5040a1dfc004887919e2006c003805f062a000401d87351022213435a8205083a042439787290076022c36e81a704d5006e01d84bb04921d04527401780061cb2005c0030e5a0004007800300e60184005801700be00ec39a8811114205a400c801b004a5b3c6a481b71a925b3c72b88312c46340a00dc00100c2003c00b801900cd005e01d873510225bf43ad84e90386001c18e8700802b001c00d930b01bd004601f853080170004002c0170032001400581cd02ee012c008400b8002006400b8066800b00040bc806f077e0f0c06840038e3e00ec0078821084e13cc005800d000a1b0c09494130006207c802829107fe00540448177032e4e2407387ac802b00042798003282604a400c932d05aa017c34980a721864e840684005801600344108005006d003600084f30dba1ad411c91c7096a45ec2ff82be80170004410802f1042001401b84f3000609ba002c8210009002601d850d072a3c1439b400580020014373800f0076143400c80090fba002c3a28249250a461c136887f14723c140a68736801700ec12e82b300161f1c43c931300f1002e01d87dd001621dc857942707ed002e0008cf10f560a8401d86d10fba003c286825d05660e54782863703de002c17582090226086c44083d680170004007803b072a18dc0f7850d0fba3c1498986d10f561f8415086e70e2a0bd4179800b09a61abc0f38ce308ee42a416483af01f216cca3c811480170cdc38040058012000400c825d056602540028175000e4fdc02c805f04c209946dc8f251e96368c0cd93891c310016007803b0a1a1f740028877215e509c36a828f04910026005800d000200ec4da800f00121434ad1853b10f605543f983871146154a006c001001600ec007800d0f02018428680a310f621e43f98cf10e5210542f782a1140e1d043c1400b80161b9401d89b5023a208429e400b804a0192004c9b50542003c01d850d00163c1443c8cf110f61fcc2a989b50076003c2ea87410aad001601d935d22c21b8a000c01500760164002804d000e0002002c005002a002402588a500a1000600280150012000402c83f100d100160028015003e003c12e80130a16012200fc03d002b18ec013800f003e01f403d825d09de005403886cf2cf6141415c887b10f221f433a8005106a1fec3ad804f11f2102c42e94290ce6151406a84a509421a22038c01500fa01dc013800515a10056007801f09de01f403b80270d5a01c415c88652126))) (q (ReplayFast.packedGroup 4 0xfc0ba841300b9002e02c800f0a1a003c2858003001600ac19d833d008e027c01c400b80020024003801906c60094025400780020064001800f039a001c00584f900da015c285850d085a011c093817f02fa0164890833b1c5600aa005c003000e03fc004800b001a001c1fb89c3006200b2006c001039a030400780030c0600642778e2310a6062ca8b803f087d002e00081cd00160774b45814a8017000400381cd0396070c00480190006003c00683fd0015003600080d1046202844df9721001621941ff909300ea00aa005c4ef008a15244f680351032205c1a6875921264874338873e8013000400c800d01a2002408486b503ca002c25a80410006003c02f831309de0a340198d86801b002425a80410019002e00484b50082002c006c70300bd002e0008053001212d402086b502120064068800b009a017c37d88290d420154661400b8002006400484b50082019a004c009001a0072004c0010d6a006400480530016072c0e696ef04860efc096400b8002002400c800f0016004401f81fa8023000435a810901061cbc0628205001e0384073803f00ae15dc8bd856f056e03f47298f6b1d8e3b5c735400b80020024029800f06b2010c0fd84130052008c0c180628013003c00880010d6a00640e581cd048607241f6812c8007) (q (ReplayFast.packedGroup 2 0x17c1a396f510ee1d6402d801113da1894860802116dd0046000830b003213bc12692b503fa2df2005c0010016001c004800301720164514833d00250036002800b000e000c0078001003213bc311889321150016000800500060164006833900790036000800700be002c004801907ee5b3c6a480150182) (ReplayFast.packedGroup 1 0x8019000e000c1b183190095000e0008005001a00240058b5b000e0064001800f06c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35283 : (runProg 6 (evenMask 217) (s35283,get4 s35283 0) p35283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35283 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R (R Z7686 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z913,Z5169,Z913,Z913⟩,⟨(R u38 Z2033 38),(R Z5845 u112 112),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2743 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z3907 u23 23) u87 87),(R (R Z7848 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5292 u23 23) u87 87) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z7122,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4291,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),Z5409,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2405 15),Z6506,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3094,(R (R Z7277 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z683 78),(R Z4665 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u106 Z1746 106),Z5584,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R (R Z6747 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3422,Z7476,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z5200 u23 23) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),Z5872,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),(R Z6972 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R (R Z5308 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,(R (R Z6290 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u121 Z2945 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4352 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1470,(R (R Z5461 u91 91) u103 103),Z1470,Z1470⟩,⟨(R u15 Z2421 15),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7304,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4721,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1818,(R (R Z5736 u103 103) u112 112),Z1818,Z1818⟩,⟨Z2677,Z6803,Z2677,Z2677⟩,⟨Z3546,Z7516,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R (R Z7790 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5220 u23 23) u87 87) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2173 106),Z6022,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u53 Z2818 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4220 u23 23) u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1305,Z5336,Z1305,Z1305⟩,⟨(R Z2293 u112 112),Z6350,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z2981 121),Z7196,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4522 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5493 u91 91) u112 112),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2469,Z6654,Z2469,Z2469⟩,⟨(R Z3235 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5069 u23 23) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1859 68),Z5792,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2700,(R (R Z6868 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3586,(R (R Z7566 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R (R Z7826 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1087,(R (R (R Z5263 u23 23) u87 87) u103 103),Z1087,Z1087⟩,⟨Z2193,Z6134,Z2193,Z2193⟩,⟨Z2901,Z7069,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4245 u23 23) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1343,Z5391,Z1343,Z1343⟩,⟨Z2345,Z6426,Z2345,Z2345⟩,⟨(R u121 Z3037 121),Z7235,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4618,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5551,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2585,(R (R Z6698 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3352,Z7438,Z3352,Z3352⟩⟩,⟨⟨Z859,(R Z5101 u91 91),Z859,Z859⟩,⟨(R u38 Z1941 38),(R Z5821 u112 112),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u53 Z2722 53),Z6905,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R (R Z7632 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R Z7692 u94 94),(R u1 Z10 1)⟩,⟨Z917,(R Z5174 u112 112),Z917,Z917⟩,⟨(R u38 Z2042 38),Z5853,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2748 117),Z6937,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4126,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z5296 u23 23) u87 87) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2230,(R (R Z6230 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2933 121),(R Z7131 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1431 96),Z5414,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2409,Z6526,Z2409,Z2409⟩,⟨(R Z3101 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z691 78),Z4682,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1770,(R (R Z5718 u103 103) u112 112),Z1770,Z1770⟩,⟨Z2649,Z6761,Z2649,Z2649⟩,⟨Z3469,(R (R Z7482 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z5205 u23 23) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5970,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2780 117),(R Z6982 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4190 u23 23) u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),(R (R Z5312 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6302,Z2261,Z2261⟩,⟨(R u57 Z2950 57),(R Z7178 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4366 u91 91),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1485,(R Z5476 u91 91),Z1485,Z1485⟩,⟨(R (R Z2450 u79 79) u112 112),Z6602,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3181 u64 64),Z7337,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4726,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1828 4),(R Z5740 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,(R Z6819 u94 94),Z2681,Z2681⟩,⟨Z3563,(R Z7523 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5227 u23 23) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u106 Z2178 106),Z6038,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2843 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4228 u23 23) u87 87) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R (R Z5366 u103 103) u112 112),Z1313,Z1313⟩,⟨Z2316,(R Z6364 u94 94),Z2316,Z2316⟩,⟨(R u57 Z3002 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4536 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1565 15),(R Z5501 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2478 u64 64),Z6664,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3257,(R (R Z7397 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5073 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1864 68),(R Z5798 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,(R (R Z6877 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3594,(R (R Z7577 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R (R Z7832 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1094,(R (R (R Z5267 u23 23) u87 87) u103 103),Z1094,Z1094⟩,⟨Z2204,Z6160,Z2204,Z2204⟩,⟨Z2908,Z7077,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4249 u23 23) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,Z5395,Z1358,Z1358⟩,⟨(R u38 Z2350 38),Z6442,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3068,Z7242,Z3068,Z3068⟩⟩,⟨⟨Z599,Z4637,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5559 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,(R (R Z6708 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3359,(R Z7444 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z885,(R Z5108 u112 112),Z885,Z885⟩,⟨(R u38 Z1948 38),Z5826,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2728 53),Z6910,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,Z7641,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R (R Z7711 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z943 u23 23),Z5185,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z5858,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2752 117),Z6943,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,(R Z4148 u103 103),Z175,Z175⟩,⟨Z1221,(R (R Z5300 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2235,(R Z6254 u94 94),Z2235,Z2235⟩,⟨(R u121 Z2937 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4308,Z440,Z440⟩,⟨Z1436,(R Z5423 u91 91),Z1436,Z1436⟩,⟨Z2413,(R Z6542 u94 94),Z2413,Z2413⟩,⟨Z3105,(R (R Z7289 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4688,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1789,(R (R Z5725 u103 103) u112 112),Z1789,Z1789⟩,⟨Z2662,Z6780,Z2662,Z2662⟩,⟨Z3489,(R (R Z7488 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5211 u23 23) u87 87) u91 91) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2786 117),(R Z6998 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R (R Z4196 u23 23) u87 87) u91 91),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1282 u91 91),(R Z5322 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2268 u42 42),Z6322,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2973 121),Z7184,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4396 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1497 u94 94),(R Z5482 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2455,(R (R Z6628 u64 64) u128 128),Z2455,Z2455⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7359 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4732,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1836 4),(R Z5745 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,Z6833,Z2690,Z2690⟩,⟨Z3572,(R Z7528 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,Z7806,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5231 u23 23) u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2183 106),Z6078,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2880 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4234 u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,Z5382,Z1328,Z1328⟩,⟨Z2321,Z6394,Z2321,Z2321⟩,⟨(R u57 Z3012 57),(R Z7217 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4544 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1583 96),(R Z5507 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3261 u128 128),Z7417,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5081 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),Z5803,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2710,(R (R Z6883 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3601,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3879,Z7837,(R u68 Z159 68)⟩,⟨Z1105,(R (R Z5282 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2215,Z6170,Z2215,Z2215⟩,⟨(R u57 Z2914 57),Z7089,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R Z4254 u91 91),Z387,Z387⟩,⟨Z1394,(R Z5401 u112 112),Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R Z6456 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3075 u64 64),(R Z7251 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4648,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z6717,Z2607,Z2607⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩,⟨⟨Z895,Z5114,Z895,Z895⟩,⟨Z1986,Z5835,Z1986,Z1986⟩,⟨(R u53 Z2735 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3683,(R (R Z7659 u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7726 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z5192,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z2081 u103 103) u112 112),Z5865,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z6958 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4168,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z5304 u23 23) u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,Z6270,Z2239,Z2239⟩,⟨(R u121 Z2941 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4336 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1447,(R Z5430 u91 91),Z1447,Z1447⟩,⟨(R u15 Z2417 15),(R Z6556 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7298,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4704,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1813 u103 103),(R Z5730 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2667,(R (R Z6792 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3498,Z7501,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5216 u23 23) u87 87) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2164 106),Z6010,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2807 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R (R Z4200 u23 23) u87 87),Z281,Z281⟩,⟨Z1296,Z5331,Z1296,Z1296⟩,⟨Z2276,Z6338,Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7191,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4408,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,(R Z5486 u91 91),Z1507,Z1507⟩,⟨Z2461,Z6642,Z2461,Z2461⟩,⟨Z3211,(R (R Z7369 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5064 u23 23) u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1851 68),(R Z5751 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2695,Z6850,Z2695,Z2695⟩,⟨Z3581,(R (R Z7556 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3859,(R (R Z7814 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5259 u23 23) u87 87) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2187 106),Z6114,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2892,Z7048,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4239 u23 23) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1337 u94 94),Z5387,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2334,Z6406,Z2334,Z2334⟩,⟨(R u121 Z3026 121),Z7222,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4594 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),(R Z5538 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,Z6682,Z2560,Z2560⟩,⟨Z3331,Z7431,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z5088 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5815,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2716,(R (R Z6900 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3620,(R (R Z7622 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R (R Z7842 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),(R (R Z5288 u23 23) u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,(R Z6194 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2921 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4281,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1403,Z5405,Z1403,Z1403⟩,⟨Z2401,(R (R Z6492 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3087,Z7262,Z3087,Z3087⟩⟩,⟨⟨(R Z651 u79 79),(R Z4653 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u38 Z1724 38),(R Z5570 u112 112),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2611,(R (R Z6730 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3415,(R (R Z7467 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z903,(R Z5158 u112 112),Z903,Z903⟩,⟨Z2001,(R Z5839 u112 112),Z2001,Z2001⟩,⟨(R u117 Z2739 117),Z6924,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3718,Z7680,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R (R Z7687 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z914,Z5170,Z914,Z914⟩,⟨(R u38 Z2034 38),(R Z5848 u112 112),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2744 117),Z6933,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3914 u91 91),(R (R Z7850 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z5293 u23 23) u87 87) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z7123,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4292,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1418,Z5410,Z1418,Z1418⟩,⟨Z2406,Z6510,Z2406,Z2406⟩,⟨Z3098,Z7278,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z685 78),(R Z4668 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u106 Z1752 106),Z5585,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,Z6750,Z2645,Z2645⟩,⟨Z3424,Z7477,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R Z7742 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5201 u23 23) u87 87) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2102 57),Z5895,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z6976,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4184,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R Z5309 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R (R Z6292 u64 64) u128 128),Z2248,Z2248⟩,⟨Z2946,(R (R Z7171 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z478 78),(R Z4358 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1471,(R (R Z5462 u91 91) u103 103),Z1471,Z1471⟩,⟨Z2439,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2439,Z2439⟩,⟨Z3158,(R (R Z7306 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z711 15),Z4722,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1822 4),(R (R Z5737 u103 103) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,(R (R Z6805 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3547,Z7518,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R (R Z7793 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5221 u23 23) u87 87) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2175 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u53 Z2820 53),Z7022,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4222 u23 23) u87 87),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1307,Z5338,Z1307,Z1307⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7197,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4524 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5496 u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2472,Z6658,Z2472,Z2472⟩,⟨Z3237,Z7392,Z3237,Z3237⟩⟩,⟨⟨Z758,(R (R Z5070 u23 23) u87 87),Z758,Z758⟩,⟨(R u68 Z1860 68),Z5793,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2701,Z6871,Z2701,Z2701⟩,⟨Z3589,Z7567,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,Z7827,(R u4 Z152 4)⟩,⟨Z1088,(R (R (R Z5264 u23 23) u87 87) u103 103),Z1088,Z1088⟩,⟨Z2194,Z6142,Z2194,Z2194⟩,⟨Z2904,Z7071,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4246 u23 23) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1346,Z5392,Z1346,Z1346⟩,⟨Z2346,Z6430,Z2346,Z2346⟩,⟨(R u121 Z3039 121),Z7236,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4622 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5552 u112 112),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2597,(R (R Z6700 u64 64) u128 128),Z2597,Z2597⟩,⟨Z3353,Z7439,Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z5104 u103 103),Z864,Z864⟩,⟨(R u38 Z1942 38),(R Z5822 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2724 53),(R Z6907 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7633 u94 94),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7693 u94 94),(R u1 Z11 1)⟩,⟨(R Z938 u23 23),(R Z5176 u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u38 Z2044 38),Z5854,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2749 117),Z6938,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4128,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R (R Z5297 u23 23) u87 87) u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2232,(R (R Z6232 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u121 Z2934 121),(R Z7132 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4305,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1432 96),Z5415,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2410 15),(R (R Z6530 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3102,Z7285,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z693 78),Z4683,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1782,(R Z5721 u103 103),Z1782,Z1782⟩,⟨Z2659,(R (R Z6763 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3470,Z7483,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R Z7756 u94 94),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z5206 u23 23) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5974,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2781 117),Z6986,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z225,(R (R Z4191 u23 23) u87 87),Z225,Z225⟩,⟨(R u121 Z1271 121),(R Z5313 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z6306,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2951 57),Z7179,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R Z4368 u91 91),Z493,Z493⟩,⟨Z1487,(R Z5478 u91 91),Z1487,Z1487⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6606,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R Z3182 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4727,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1831 4),(R Z5741 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,Z6826,Z2683,Z2683⟩,⟨Z3566,(R Z7525 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5228 u23 23) u87 87) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2179 106),Z6042,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2857 u87 87) u103 103),Z7028,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4230 u23 23) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z5369 u103 103),Z1316,Z1316⟩,⟨Z2318,Z6374,Z2318,Z2318⟩,⟨(R u57 Z3003 57),(R Z7205 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4538 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R Z5502 u91 91),Z1566,Z1566⟩,⟨(R Z2479 u64 64),Z6666,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5077 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1871,(R Z5800 u112 112),Z1871,Z1871⟩,⟨Z2706,Z6878,Z2706,Z2706⟩,⟨Z3595,(R Z7578 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,Z7834,(R u4 Z156 4)⟩,⟨Z1098,(R (R Z5277 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨(R Z2909 u128 128),Z7079,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4250 u23 23) u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,Z5396,Z1363,Z1363⟩,⟨Z2351,(R (R Z6446 u64 64) u128 128),Z2351,Z2351⟩,⟨Z3072,Z7245,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z615 15),Z4639,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u1 Z1668 1),Z5560,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2601,(R (R Z6710 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3373,(R Z7450 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z887,Z5109,Z887,Z887⟩,⟨(R u38 Z1950 38),Z5830,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2729 53),Z6911,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3675,(R (R Z7642 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R (R Z7717 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z5188,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z5859,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨Z2753,(R (R Z6945 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),Z4158,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),(R (R Z5301 u23 23) u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,(R Z6256 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2938 121),Z7139,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4310,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1438 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2414 15),(R Z6546 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7291 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4692,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1793,(R Z5727 u103 103),Z1793,Z1793⟩,⟨Z2663,Z6781,Z2663,Z2663⟩,⟨Z3491,(R Z7491 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R Z7763 u94 94),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5213 u23 23) u87 87) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2126 121),(R Z5990 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4197 u23 23) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1288,(R Z5325 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2270 106),Z6326,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2974 121),Z7185,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z517,Z4398,Z517,Z517⟩,⟨(R Z1498 u94 94),(R Z5483 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2456,Z6630,Z2456,Z2456⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7361 u64 64) u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5057 u23 23) u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1837 4),(R Z5748 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2691,(R (R Z6838 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3574,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5232 u23 23) u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2184 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2881 u64 64),(R (R Z7035 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4236 u23 23) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,(R Z5383 u112 112),Z1329,Z1329⟩,⟨Z2322,(R (R Z6398 u64 64) u128 128),Z2322,Z2322⟩,⟨(R u57 Z3013 57),Z7219,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4548 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5508 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6674,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3263,Z7421,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z823 1),Z5082,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1888 53),Z5809,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2713,Z6884,Z2713,Z2713⟩,⟨Z3602,(R (R Z7604 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,Z7838,(R u68 Z160 68)⟩,⟨Z1114,(R (R Z5283 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2216,Z6174,Z2216,Z2216⟩,⟨(R u57 Z2916 57),Z7091,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4256 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1396,(R Z5402 u112 112),Z1396,Z1396⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6470,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3076,(R Z7254 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z634 78),(R Z4649 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6719,Z2608,Z2608⟩,⟨Z3380,(R (R Z7460 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z897,(R (R Z5141 u103 103) u112 112),Z897,Z897⟩,⟨Z1995,Z5836,Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z6917,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3684,(R (R Z7666 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z7729 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z5193 u23 23) u87 87) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z2082 u102 102) u112 112),Z5867,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u53 Z2757 53),Z6964,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4172,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R (R Z5305 u23 23) u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,Z6274,Z2240,Z2240⟩,⟨(R u121 Z2942 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4340 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1450,(R (R Z5456 u91 91) u103 103),Z1450,Z1450⟩,⟨Z2418,(R Z6558 u94 94),Z2418,Z2418⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7299,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4708,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1814 u103 103),(R Z5731 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2668,Z6795,Z2668,Z2668⟩,⟨Z3505,Z7509,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,Z7780,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5217 u23 23) u87 87) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2166 106),Z6014,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2808 53),Z7010,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R (R Z4210 u23 23) u87 87) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1299,Z5332,Z1299,Z1299⟩,⟨Z2278,Z6342,Z2278,Z2278⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7192 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4414,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1509,(R Z5487 u91 91),Z1509,Z1509⟩,⟨Z2463,Z6646,Z2463,Z2463⟩,⟨(R Z3232 u64 64),Z7383,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5065 u23 23) u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1853 68),(R Z5752 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2697,(R (R Z6855 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3582,(R (R Z7560 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R (R Z7816 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R Z1070 u87 87),(R (R (R Z5260 u23 23) u87 87) u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2188 106),Z6118,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2895,Z7050,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4240 u23 23) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z5388,Z1338,Z1338⟩,⟨Z2336,(R Z6410 u94 94),Z2336,Z2336⟩,⟨(R u121 Z3027 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4596 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),(R Z5539 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,(R (R Z6686 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3337,(R (R Z7433 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z5094 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1935 38),Z5816,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2717,Z6901,Z2717,Z2717⟩,⟨Z3633,(R (R Z7626 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,Z7844,(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),(R (R Z5289 u23 23) u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2221,(R Z6196 u94 94),Z2221,Z2221⟩,⟨(R u57 Z2922 57),Z7115,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,Z5406,Z1404,Z1404⟩,⟨Z2402,(R Z6493 u94 94),Z2402,Z2402⟩,⟨Z3088,(R (R Z7264 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z679 78),(R Z4656 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1736 u42 42),(R Z5571 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩,⟨Z3417,Z7468,Z3417,Z3417⟩⟩,⟨⟨Z905,Z5163,Z905,Z905⟩,⟨Z2003,(R Z5841 u112 112),Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z6926,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R (R Z7681 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3730,(R Z7689 u94 94),(R u1 Z8 1)⟩,⟨Z915,(R Z5172 u112 112),Z915,Z915⟩,⟨Z2038,(R Z5849 u112 112),Z2038,Z2038⟩,⟨(R u117 Z2745 117),Z6934,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4122 u23 23) u87 87),(R (R Z7851 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1182,(R (R (R Z5294 u23 23) u87 87) u112 112),Z1182,Z1182⟩,⟨Z2226,Z6222,Z2226,Z2226⟩,⟨(R u121 Z2931 121),Z7124,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1419 u32 32),Z5412,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2407,Z6514,Z2407,Z2407⟩,⟨(R Z3099 u128 128),Z7279,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4672 u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1761 u102 102),Z5586,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2646,Z6751,Z2646,Z2646⟩,⟨Z3425,(R (R Z7478 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z5203 u23 23) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5954,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2762 53),Z6979,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4186,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R (R Z5310 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z6294,Z2249,Z2249⟩,⟨(R u57 Z2947 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4363 u91 91),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1472,(R Z5473 u91 91),Z1472,Z1472⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6598 u64 64) u128 128),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R Z3179 u64 64),(R (R Z7319 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4723,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1825 4),(R Z5738 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,(R (R Z6817 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3548,(R (R Z7521 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,Z7794,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5224 u23 23) u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2176 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2833 117),Z7023,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R (R Z4224 u23 23) u87 87),Z334,Z334⟩,⟨Z1310,Z5339,Z1310,Z1310⟩,⟨Z2308,Z6358,Z2308,Z2308⟩,⟨(R u57 Z3000 57),Z7198,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4528 u103 103) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1525 u14 14),(R Z5498 u91 91),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2475 u64 64),Z6661,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3255,(R (R Z7394 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5071 u23 23) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1862 68),Z5794,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2703,Z6872,Z2703,Z2703⟩,⟨Z3591,Z7575,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R (R Z7829 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1090,(R (R (R Z5265 u23 23) u87 87) u103 103),Z1090,Z1090⟩,⟨Z2196,Z6146,Z2196,Z2196⟩,⟨(R Z2906 u128 128),Z7074,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4247 u23 23) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,Z5393,Z1347,Z1347⟩,⟨Z2347,Z6434,Z2347,Z2347⟩,⟨(R Z3050 u91 91),(R (R Z7237 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4624 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5555,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2598,Z6702,Z2598,Z2598⟩,⟨Z3355,Z7442,Z3355,Z3355⟩⟩,⟨⟨Z869,Z5106,Z869,Z869⟩,⟨(R u38 Z1945 38),Z5824,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2725 53),Z6908,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3645,Z7638,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨Z941,(R Z5177 u112 112),Z941,Z941⟩,⟨(R u38 Z2046 38),Z5855,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2750 117),Z6940,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4134,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R (R Z5298 u23 23) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,Z6234,Z2233,Z2233⟩,⟨(R u121 Z2935 121),(R Z7133 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),Z5416,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2411 15),(R (R Z6532 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3103 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4684,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1787,(R Z5723 u103 103),Z1787,Z1787⟩,⟨Z2660,Z6773,Z2660,Z2660⟩,⟨Z3471,(R (R Z7485 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5207 u23 23) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z228,(R (R Z4192 u23 23) u87 87),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5319 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),(R Z6310 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2953 57),Z7180,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4393 u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1495 u94 94),(R Z5479 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6622,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3183,(R (R Z7352 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z716 15),Z4728,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1833 4),(R Z5743 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,(R (R Z6828 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3568,(R Z7526 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,Z7803,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z5229 u23 23) u87 87),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u106 Z2180 106),Z6074,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2859,(R (R Z7030 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4232 u23 23) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z5371 u103 103),Z1317,Z1317⟩,⟨Z2319,Z6382,Z2319,Z2319⟩,⟨(R u57 Z3010 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4540 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1569 15),(R Z5504 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3259 u128 128),Z7412,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5079,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5801 u112 112),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2707,(R (R Z6880 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3596,Z7586,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7835,(R u4 Z157 4)⟩,⟨Z1101,(R (R (R Z5278 u23 23) u87 87) u112 112),Z1101,Z1101⟩,⟨Z2210,(R (R Z6166 u64 64) u128 128),Z2210,Z2210⟩,⟨(R Z2910 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4251 u23 23) u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,(R Z5397 u112 112),Z1364,Z1364⟩,⟨(R u38 Z2356 38),(R (R Z6448 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3073 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4640,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z6712 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3375,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z888,Z5112,Z888,Z888⟩,⟨Z1982,Z5833,Z1982,Z1982⟩,⟨(R u53 Z2731 53),Z6913,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3677,(R Z7649 u94 94),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7720,(R u1 Z18 1)⟩,⟨(R Z966 u87 87),Z5190,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z2079 u102 102) u103 103),Z5861,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2754 53),Z6947,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4162 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),(R (R Z5302 u23 23) u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨(R u121 Z2939 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4314 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),(R Z5428 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2415,(R Z6550 u94 94),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7292 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4696,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1799,(R Z5728 u103 103),Z1799,Z1799⟩,⟨Z2665,Z6782,Z2665,Z2665⟩,⟨Z3493,Z7495,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R (R Z7765 u64 64) u94 94) u128 128),Z35⟩,⟨(R u68 Z1002 68),(R (R (R Z5214 u23 23) u87 87) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2805 u102 102),Z7003,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4198 u23 23) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1293,(R Z5326 u91 91),Z1293,Z1293⟩,⟨(R u106 Z2271 106),Z6330,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4400,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1499,(R Z5484 u91 91),Z1499,Z1499⟩,⟨Z2458,Z6634,Z2458,Z2458⟩,⟨(R (R Z3208 u94 94) u128 128),Z7364,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5058 u23 23) u87 87) u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1838 4),(R Z5749 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R Z6845 u94 94),Z2693,Z2693⟩,⟨Z3575,(R (R Z7538 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,Z7810,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5233 u23 23) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2185 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2883 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4237 u23 23) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1335 u94 94),Z5384,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2323,(R (R Z6400 u64 64) u128 128),Z2323,Z2323⟩,⟨(R u57 Z3014 57),Z7220,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4552 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),(R Z5533 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6677,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,(R (R Z7422 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z5086,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),Z5813,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2714,Z6895,Z2714,Z2714⟩,⟨Z3603,(R (R Z7617 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R (R Z7839 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1115,(R (R (R Z5285 u23 23) u87 87) u112 112),Z1115,Z1115⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨(R u57 Z2917 57),Z7092,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4258,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1397,Z5403,Z1397,Z1397⟩,⟨(R u78 Z2384 78),Z6486,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3077 u64 64),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4650 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,(R Z5566 u112 112),Z1706,Z1706⟩,⟨Z2609,(R Z6721 u94 94),Z2609,Z2609⟩,⟨Z3412,Z7462,Z3412,Z3412⟩⟩,⟨⟨Z899,(R Z5146 u103 103),Z899,Z899⟩,⟨Z1998,Z5837,Z1998,Z1998⟩,⟨(R u117 Z2737 117),Z6920,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,(R (R Z7672 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z7731 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z970,(R (R Z5194 u23 23) u87 87),Z970,Z970⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R u53 Z2758 53),Z6965,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4178,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1231 u87 87),(R (R Z5306 u23 23) u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨(R u121 Z2943 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4343 u91 91) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1455,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1455,Z1455⟩,⟨(R u15 Z2419 15),(R Z6560 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7301,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4716,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1815,(R (R Z5732 u103 103) u112 112),Z1815,Z1815⟩,⟨Z2671,(R Z6796 u94 94),Z2671,Z2671⟩,⟨Z3506,(R (R Z7511 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R (R Z7781 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5218 u23 23) u87 87) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2167 106),Z6018,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u53 Z2809 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z4212 u23 23) u87 87) u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R Z5333 u112 112),Z1300,Z1300⟩,⟨(R u106 Z2282 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2979 121),Z7193,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4416,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1518,(R (R Z5490 u91 91) u112 112),Z1518,Z1518⟩,⟨Z2465,(R (R Z6650 u64 64) u128 128),Z2465,Z2465⟩,⟨(R Z3233 u64 64),Z7385,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5066 u23 23) u87 87) u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1854 68),(R Z5789 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6860,Z2698,Z2698⟩,⟨Z3583,(R (R Z7563 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3861,(R (R Z7817 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1076,(R (R (R (R Z5261 u23 23) u87 87) u103 103) u112 112),Z1076,Z1076⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨Z2897,(R (R Z7052 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4242 u23 23) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1339 u94 94),Z5389,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨(R u121 Z3028 121),Z7232,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4604,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5540 u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2581,(R (R Z6688 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3341,(R Z7434 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5095 u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1937 38),(R Z5817 u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2718,Z6902,Z2718,Z2718⟩,⟨Z3635,Z7627,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,(R (R Z7845 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1125,(R (R Z5290 u23 23) u87 87),Z1125,Z1125⟩,⟨Z2222,Z6206,Z2222,Z2222⟩,⟨(R u57 Z2926 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,Z5407,Z1409,Z1409⟩,⟨Z2403,(R Z6494 u94 94),Z2403,Z2403⟩,⟨Z3092,Z7269,Z3092,Z3092⟩⟩,⟨⟨(R u78 Z680 78),(R Z4658 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1740 106),Z5574,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,Z6740,Z2623,Z2623⟩,⟨Z3418,(R (R Z7473 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z908,(R Z5165 u112 112),Z908,Z908⟩,⟨Z2030,(R Z5842 u112 112),Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6928,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,Z7682,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R Z7691 u94 94),(R u1 Z9 1)⟩,⟨Z916,(R Z5173 u112 112),Z916,Z916⟩,⟨Z2039,(R Z5852 u112 112),Z2039,Z2039⟩,⟨(R u117 Z2747 117),(R Z6936 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4124 u23 23) u87 87),(R (R Z7852 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1198,(R (R (R Z5295 u23 23) u87 87) u112 112),Z1198,Z1198⟩,⟨Z2228,Z6226,Z2228,Z2228⟩,⟨(R u121 Z2932 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4302,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1420 u32 32),Z5413,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2408 15),Z6524,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3100 u128 128),Z7280,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4676,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨Z2648,Z6758,Z2648,Z2648⟩,⟨Z3467,Z7481,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R Z7751 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5204 u23 23) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5958,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z6981 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4189 u23 23) u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),(R (R Z5311 u23 23) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z6298,Z2259,Z2259⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4364 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1473,(R (R Z5474 u91 91) u112 112),Z1473,Z1473⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z6600 u64 64) u128 128),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R Z3180 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4724,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1827 4),(R Z5739 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z6818,Z2680,Z2680⟩,⟨Z3550,(R Z7522 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7795 u64 64) u128 128),Z88⟩,⟨Z1023,(R (R Z5226 u23 23) u87 87),Z1023,Z1023⟩,⟨(R u106 Z2177 106),Z6034,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2834 117),Z7024,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4226 u23 23) u87 87) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1312,(R Z5365 u103 103),Z1312,Z1312⟩,⟨Z2313,(R Z6362 u94 94),Z2313,Z2313⟩,⟨(R u57 Z3001 57),Z7199,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4532 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R Z5500 u91 91),Z1553,Z1553⟩,⟨(R Z2477 u64 64),Z6662,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3256,(R (R Z7396 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5072 u23 23) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1863 68),Z5795,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,(R (R Z6873 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3593,Z7576,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R (R Z7831 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1093,(R (R (R Z5266 u23 23) u87 87) u103 103),Z1093,Z1093⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨(R Z2907 u128 128),Z7076,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4248 u23 23) u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,Z5394,Z1349,Z1349⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨Z3052,(R Z7238 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z595,Z4636,Z595,Z595⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5557,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2599,(R (R Z6706 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3357,(R (R Z7443 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z882,Z5107,Z882,Z882⟩,⟨(R u38 Z1946 38),Z5825,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 Z2726 53),Z6909,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3651,Z7640,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R (R Z7704 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z942 u23 23),Z5181,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R u117 Z2751 117),Z6942,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4146 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),(R (R Z5299 u23 23) u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,Z6250,Z2234,Z2234⟩,⟨(R u121 Z2936 121),(R Z7134 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,Z4307,Z436,Z436⟩,⟨Z1435,Z5417,Z1435,Z1435⟩,⟨Z2412,(R Z6538 u94 94),Z2412,Z2412⟩,⟨(R Z3104 u128 128),Z7287,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4686,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1788,(R Z5724 u103 103),Z1788,Z1788⟩,⟨Z2661,(R (R Z6778 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3472,(R (R Z7487 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R Z7760 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5208 u23 23) u87 87) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2784 117),(R Z6995 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4194 u23 23) u87 87) u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5320 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,Z6318,Z2267,Z2267⟩,⟨(R u57 Z2955 57),Z7182,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4395 u112 112),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1496 u94 94),(R (R Z5481 u91 91) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6626 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3205 u128 128),(R Z7353 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4730,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1834 4),(R Z5744 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,(R Z6829 u94 94),Z2689,Z2689⟩,⟨Z3570,(R Z7527 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,Z7805,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5230 u23 23) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2182 106),Z6077,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2878,Z7031,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4233 u23 23) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R Z5372 u103 103),Z1322,Z1322⟩,⟨Z2320,Z6390,Z2320,Z2320⟩,⟨(R u57 Z3011 57),Z7215,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4543 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1572 15),(R Z5506 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3260 u128 128),Z7415,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z811,Z5080,Z811,Z811⟩,⟨(R u53 (R u38 Z1879 38) 53),Z5802,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2709,(R (R Z6882 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3599,(R (R Z7587 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R (R Z7836 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1103,(R (R Z5281 u23 23) u87 87),Z1103,Z1103⟩,⟨Z2212,(R (R Z6168 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z2911 u128 128),Z7087,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4252 u23 23) u87 87),Z384,Z384⟩,⟨Z1367,(R Z5399 u112 112),Z1367,Z1367⟩,⟨(R u38 Z2362 38),(R Z6454 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3074 u64 64),(R Z7248 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4644,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),Z5563,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6716,Z2605,Z2605⟩,⟨Z3376,Z7455,Z3376,Z3376⟩⟩,⟨⟨Z890,Z5113,Z890,Z890⟩,⟨Z1984,Z5834,Z1984,Z1984⟩,⟨(R u53 Z2732 53),Z6914,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3682,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7722 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),Z5191,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z5862,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2755 53),(R Z6949 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4164 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1224,(R (R Z5303 u23 23) u87 87),Z1224,Z1224⟩,⟨Z2238,Z6266,Z2238,Z2238⟩,⟨(R u121 Z2940 121),Z7146,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4328 u91 91) u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),(R Z5429 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2416 15),(R Z6554 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7297 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4700,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1805,(R Z5729 u103 103),Z1805,Z1805⟩,⟨Z2666,Z6787,Z2666,Z2666⟩,⟨Z3495,(R (R Z7500 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5215 u23 23) u87 87) u91 91) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2163 106),Z6006,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4199 u23 23) u87 87),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1294,(R Z5329 u103 103),Z1294,Z1294⟩,⟨(R u106 Z2272 106),Z6334,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2976 121),Z7190,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4404,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1505,(R Z5485 u91 91),Z1505,Z1505⟩,⟨Z2459,Z6638,Z2459,Z2459⟩,⟨(R Z3209 u94 94),Z7367,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5059 u23 23) u87 87),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1848 68),(R Z5750 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2694,Z2694⟩,⟨Z3579,Z7540,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,Z7812,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5234 u23 23) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2186 106),Z6110,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2891,Z7038,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4238 u23 23) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1336 u94 94),Z5386,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨(R u57 Z3015 57),Z7221,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4590,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),(R (R Z5535 u103 103) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6678,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),Z5087,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),Z5814,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2715,Z6898,Z2715,Z2715⟩,⟨Z3613,Z7620,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R (R Z7841 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1118,(R (R Z5287 u23 23) u87 87),Z1118,Z1118⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨(R u57 Z2918 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4272 u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1398,Z5404,Z1398,Z1398⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6490 u64 64) u128 128),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3086,Z7259,Z3086,Z3086⟩⟩,⟨⟨Z644,(R Z4652 u112 112),Z644,Z644⟩,⟨Z1712,(R Z5568 u112 112),Z1712,Z1712⟩,⟨Z2610,Z6725,Z2610,Z2610⟩,⟨Z3413,Z7466,Z3413,Z3413⟩⟩,⟨⟨Z901,(R Z5147 u103 103),Z901,Z901⟩,⟨Z1999,(R Z5838 u112 112),Z1999,Z1999⟩,⟨(R u117 Z2738 117),Z6923,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3716,(R (R Z7677 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R (R Z7732 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5197 u23 23) u87 87) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2095 57),Z5871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z6970 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4180,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R Z5307 u23 23) u87 87),Z1235,Z1235⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨(R u121 Z2944 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4344 u91 91) u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1469,(R (R Z5460 u91 91) u103 103),Z1469,Z1469⟩,⟨(R u15 Z2420 15),(R Z6562 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7303,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4720,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1816 u103 103),(R (R Z5734 u103 103) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2673,Z6800,Z2673,Z2673⟩,⟨Z3531,(R Z7512 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R (R Z7786 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5219 u23 23) u87 87) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2169 106),Z6020,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u53 Z2817 53),Z7016,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4218 u23 23) u87 87),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1302,Z5334,Z1302,Z1302⟩,⟨(R u106 Z2284 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7194,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4520 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5492 u91 91) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2467,(R (R Z6652 u64 64) u128 128),Z2467,Z2467⟩,⟨(R Z3234 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5067 u23 23) u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1857 68),Z5790,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,(R (R Z6862 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3585,(R (R Z7565 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3862,(R (R Z7822 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1078,(R (R (R Z5262 u23 23) u87 87) u103 103),Z1078,Z1078⟩,⟨Z2191,(R Z6130 u94 94),Z2191,Z2191⟩,⟨Z2898,(R (R Z7067 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4244 u23 23) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1340 u94 94),(R Z5390 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2344,Z6422,Z2344,Z2344⟩,⟨(R u121 Z3036 121),Z7233,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4616,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5541 u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2582,Z6694,Z2582,Z2582⟩,⟨Z3351,Z7436,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R Z5100 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1939 38),(R Z5819 u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2721 53),Z6904,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3637,(R (R Z7631 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R (R Z7847 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),(R (R Z5291 u23 23) u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨(R u57 Z2928 57),(R Z7118 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1410,Z5408,Z1410,Z1410⟩,⟨Z2404,Z6498,Z2404,Z2404⟩,⟨Z3093,(R (R Z7271 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z682 78),(R Z4660 u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1741,Z5575,Z1741,Z1741⟩,⟨Z2634,Z6742,Z2634,Z2634⟩,⟨Z3420,Z7474,Z3420,Z3420⟩⟩,⟨⟨Z911,Z5167,Z911,Z911⟩,⟨(R u38 Z2032 38),(R Z5843 u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2742 117),Z6929,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,(R (R Z7684 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35283 ok35283)
