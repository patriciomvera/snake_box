import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32483 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178809) (lf 8191291218610912624696) (lf 90117)) (node (lf 1035923583015338118) (lf 8264925065921484406828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 1022407284762116108) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 7010510423617259749390) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1384593) (lf 3424615) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1035923578652377134) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 1130525562327777302) (lf 5839151171) (lf 5839151171)) (node (lf 7449731119) (lf 8191237155624174780436) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 1144008872278605868) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9371927873127721943092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1558297154291458122) (lf 1022421581366280248) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 8523817079) (lf 6789140497428692369440) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612439) (lf 123154362794062) (lf 6375612439) (lf 6375612439)) (node (lf 8523341883) (lf 15033172046) (lf 8523341883) (lf 8523341883)) (node (lf 15101321425) (lf 6051171644292049518604) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 855774093315112996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1044953867785797692) (lf 1335431)) (node (lf 11879653541) (lf 837764093925867564) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1022405085873045518) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 972855590743670798) (lf 893027) (lf 893027))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 105015105904783) (lf 123156980039726) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610110882003) (lf 1022425977802244128) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 6789140491931134230550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691192343) (lf 1116988374025961518) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796951) (lf 639030) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332690034767) (lf 124808529051708) (lf 53332690034767) (lf 53332690034767)) (node (lf 2039929) (lf 7969786161343779700768) (lf 2039929) (lf 2039929))) (node (node (lf 1319065) (lf 15301927012) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 1144046255204073550) (lf 1515697) (lf 1515697)) (node (lf 1876195) (lf 7010501415318493364236) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 8117396146029278461990) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3490127) (lf 8560226107782356140102) (lf 1613957)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 990906280788394124) (lf 1022439170734014478) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2056431) (lf 8560289127390813863950) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672337) (lf 9371981913024715604014) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 1022424878559035428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 8191147084731138834454) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 1144013269854748677) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 1117012562409111606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376054863) (lf 1130525565012131902) (lf 6376054863) (lf 6376054863)) (node (lf 9187586568371679461560) (lf 7305766425083811184672) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528357437477) (lf 1035945571099918422) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940559313576148996) (lf 131956428636256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229092) (lf 5903624714399380570126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440927) (lf 7010591507102250238000) (lf 3440927) (lf 3440927)))) (node (node (node (lf 204817) (lf 3490139) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 810743594062610478) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 1044959918052671508) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 8117306064141126238228) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 131950455947269) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 9371783757939645825076) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1022438072832983078) (lf 136904298930391) (lf 136904298930391)) (node (lf 1859795) (lf 7969849206241004863510) (lf 1859795) (lf 1859795))) (node (node (lf 1794187) (lf 136348502523958) (lf 1794187) (lf 1794187)) (node (lf 1414163272303001642) (lf 117660227125306) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332690051105) (lf 1022438075651555408) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884494345342271550) (lf 8191345248612301635616) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526037914533249156) (lf 1117018060839911524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 9371927891819419615318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 8191029986742780477454) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457325) (lf 8560145030894435418160) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3309881) (lf 891817184522125372) (lf 548871)) (node (lf 3825541159) (lf 6862999537914772619308) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 76972458213388) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 6789194530728616263694) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646761) (lf 3228009) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 8855274920576303972398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 747685505717813280) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 8191345242015231868948) (lf 16040911023) (lf 16040911023))) (node (node (lf 1466515) (lf 95666571755566) (lf 1466515) (lf 1466515)) (node (lf 101716973740181) (lf 8855464075059188760628) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967070931) (lf 1130517868027969592) (lf 14967070931) (lf 14967070931)) (node (lf 8523800679) (lf 8560027928508030550048) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228046863) (lf 131950455947342) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 17046683726) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 7674485122781442850828) (lf 15101305049) (lf 15101305049)) (node (lf 3293443) (lf 8191210142822503530532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3260741) (lf 8117504245614475083838) (lf 1597579)) (node (lf 15637815465) (lf 8264979109117012951084) (lf 15637815465) (lf 15637815465)) (node (lf 13624713357) (lf 1022413881966198798) (lf 13624713357) (lf 13624713357)) (node (lf 909387) (lf 7969849201842958352398) (lf 909387) (lf 909387))) (node (node (lf 1206973497100812292) (lf 3506547) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7010555477762724118670) (lf 139649654702126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653084887) (lf 1022435873407041568) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 6494001593950499291158) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83573018345606) (lf 1144009971319816199) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638307581975) (lf 14630469686) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 124809334456380) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466033208) (lf 828750296393383968) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 126458199326806) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 792710504258076684) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 999890383050080294) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3342673) (lf 8560289158177139441734) (lf 319495)) (node (lf 12550758563) (lf 8486466138791496826924) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472298741900) (lf 1022407285298987028) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1859755) (lf 7010438369321756573716) (lf 1859755) (lf 1859755))) (node (node (lf 95667109314694) (lf 3359103) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124826914660876304) (lf 98961281433652) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 1022439172210409508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13651122103079349665842) (lf 7969822184643240591382) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805780631) (lf 102263507337270) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1117018059967332406) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 1022435875822960708) (lf 140202833862875) (lf 140202833862875)) (node (lf 7852499005) (lf 8191210140623480274976) (lf 7852499005) (lf 7852499005))) (node (node (lf 88255274414891845003001860) (lf 1008926172358901850) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 131956697071716) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 8191020979543525720078) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 855780690384879664) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598041) (lf 3318163) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 8043591159733843034158) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540187664) (lf 1022413882503069718) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676909) (lf 7010555462912068419604) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 837764097616855084) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930377) (lf 96763667513392) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 8191237156723686408214) (lf 2007157) (lf 2007157))) (node (node (lf 1319053) (lf 12483338298) (lf 1319053) (lf 1319053)) (node (lf 1126004372998078634) (lf 126456320278586) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800657) (lf 1044959922079203408) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114718399) (lf 8560036937906308562980) (lf 17114718399) (lf 17114718399))) (node (node (lf 30239724216359) (lf 1080990363466727526) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9150621006130030886998) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 720654009731645454) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506479) (lf 8117540266714912718896) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 1044939574134423612) (lf 286739)) (node (lf 7046766629) (lf 8043591158634331406380) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1022431474018287628) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 7969786151448175050766) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 3391851) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 1008901980485697582) (lf 97318524510351) (lf 97318524510351)) (node (lf 981902380672499858) (lf 1022418281220735008) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992464) (lf 720658407778156566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243006692703223812) (lf 11678031918) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025301) (lf 9150620987438333214772) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321755) (lf 1044959920468590648) (lf 6510321755) (lf 6510321755)) (node (lf 7986798647) (lf 7674593220167616217120) (lf 7986798647) (lf 7986798647))) (node (node (lf 1288081174635479062) (lf 14362386518) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 140200551866543) (lf 1008926169741606990) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 5903633720499123699724) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 8191345250811324891172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8191327250706466537534) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 981879282807193644) (lf 3154485291) (lf 3154485291)) (node (lf 14027366541) (lf 1022421578547707918) (lf 14027366541) (lf 14027366541)) (node (lf 614443) (lf 8191237152325639897102) (lf 614443) (lf 614443))) (node (node (lf 11611021453) (lf 3424633) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715618958) (lf 8265123225404600696878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415255) (lf 1130525562998865952) (lf 135804250415255) (lf 135804250415255)) (node (lf 16174948529) (lf 8191102048734865047574) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 16107044918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523620447) (lf 138003608223804) (lf 8523620447) (lf 8523620447)) (node (lf 16712114409) (lf 8191183119025716002848) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 123159932829786) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 8191183108030599725068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 8191210143922015158310) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3227993) (lf 8191345275000580702288) (lf 1368199)) (node (lf 33538393350187) (lf 8265123224305089069100) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232238784527) (lf 81370504724500) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 6493974571253223391252) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 3473791) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 1116991671687888948) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348761) (lf 1022418281623388198) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007251) (lf 855766396733718550) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 1089590) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280857) (lf 1144046255204073526) (lf 136901614280857) (lf 136901614280857)) (node (lf 123160269373654) (lf 1022431477910601798) (lf 123160269373654) (lf 123160269373654)) (node (lf 208914994659388) (lf 8560181050895361425440) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 125905692565667) (lf 1026943869403299936) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 136354877866086) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 6789077437138304417806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 972874282441343024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3514795) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 8855247898978539700270) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948553) (lf 1022421579084578838) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 7674674278363839266836) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 11543085063) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570648) (lf 1022424879364341808) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 958565) (lf 8117504223624242528278) (lf 958565) (lf 958565))) (node (node (lf 1810573) (lf 1035930177937129530) (lf 1810573) (lf 1810573)) (node (lf 4094074925) (lf 9371909862027747311674) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1044959922616074328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089209) (lf 8191147092427720228900) (lf 2089209) (lf 2089209))) (node (node (lf 88859811120682653817520134) (lf 1144046255204073479) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 9372063002007264231514) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 7969714093854136991758) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260721) (lf 936849882932019256) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 990906273405468732) (lf 1204357)) (node (lf 11342766245) (lf 9371756731943835041836) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 1044959917515800588) (lf 1663171) (lf 1663171)) (node (lf 9150634525732254580904) (lf 7010591488410552565774) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 1116988373153202222) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 1022421579755667488) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 7969714098252183502870) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925139) (lf 1008901983103090734) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 12482723894) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810651) (lf 124807723647036) (lf 1810651) (lf 1810651)) (node (lf 16712130775) (lf 6789194540624220913696) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 15033475168) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 1080987063388209230) (lf 1564857) (lf 1564857)) (node (lf 827491) (lf 7010483400919983849484) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 8191147093527231856678) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3162443) (lf 8191327254005001420868) (lf 565253)) (node (lf 3959775243) (lf 119858310889516) (lf 3959775243) (lf 3959775243)) (node (lf 14832672909) (lf 972855591482097678) (lf 14832672909) (lf 14832672909)) (node (lf 2056429) (lf 8191291195521168441358) (lf 2056429) (lf 2056429))) (node (node (lf 3154255887) (lf 3219847) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688749) (lf 8412724199592309817390) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 1022413883442593828) (lf 122609976533143) (lf 122609976533143)) (node (lf 958547) (lf 7010555464011580047382) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136297) (lf 1008923970718318646) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451407) (lf 1022431477373730878) (lf 69825364451407) (lf 69825364451407)) (node (lf 16712016089) (lf 972865486348320800) (lf 16712016089) (lf 16712016089))) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 8191291194421656813580) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 8191291208715307974694) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3359067) (lf 8560280160873489334360) (lf 204807)) (node (lf 33538124849165) (lf 8855473077860397006892) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 1022431474555158548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 8191075026037589147668) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 9060335621) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 7896044232040197341236) (lf 16174686381) (lf 16174686381)) (node (lf 12691792317210438467608) (lf 1022424878693253158) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023635) (lf 999881586957058070) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 126452897726518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 981886979388588090) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 1130525565549002822) (lf 139652943790294) (lf 139652943790294)) (node (lf 1720444884563640414) (lf 8560226086891635212320) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 125906229469349) (lf 1035953267681312868) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 139654620758136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 7305586271203111387150) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 7674701315354766327856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3457381) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 11677384750) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 1130517865746268182) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 936830091722719252) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 1035922481355735084) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 8043744285419708792884) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 1130525564072607792) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 8191345243114743496726) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832279693) (lf 1089614) (lf 14832279693) (lf 14832279693)) (node (lf 4228341815) (lf 9372026955618059157562) (lf 4228341815) (lf 4228341815)) (node (lf 15101321437) (lf 1044959923018727518) (lf 15101321437) (lf 15101321437)) (node (lf 2040049) (lf 7674674287159932289060) (lf 2040049) (lf 2040049))) (node (node (lf 783718705347707014) (lf 6862972516317008347180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 16845135932) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642281) (lf 6493992582353198022670) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 8117423177522647384120) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 8191327247407931654200) (lf 90119)) (node (lf 1384489) (lf 9150368781461153497132) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1022408384273760268) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659625) (lf 7305658328797149446158) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1646737) (lf 3457383) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 1116988373153005614) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151123) (lf 1044959918186889238) (lf 5839151123) (lf 5839151123)) (node (lf 16175194343) (lf 8191291198819703324692) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237139) (lf 1144008872412823596) (lf 1237139) (lf 1237139)) (node (lf 93091568007182266614972436) (lf 8486511179185817124916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1558296054712647754) (lf 1022424879901212728) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 8121147495) (lf 738678303845810208) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128783) (lf 125353251864654) (lf 4228128783) (lf 4228128783)) (node (lf 4228309039) (lf 15301640270) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 6493893502061884063756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195139) (lf 936838887815741476) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3178821) (lf 999920069864292412) (lf 1597575)) (node (lf 12416524453) (lf 102266124582956) (lf 12416524453) (lf 12416524453)) (node (lf 14027415749) (lf 1022407284896333838) (lf 14027415749) (lf 14027415749)) (node (lf 893003) (lf 999877188910546958) (lf 893003) (lf 893003))) (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 105015105872015) (lf 125356003328046) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 1130512368859136032) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 738672806287671318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 1116988374160179246) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 136347495546934) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701915) (lf 118753900298300) (lf 69825498701915) (lf 69825498701915)) (node (lf 66527500640313) (lf 8117360113933724549152) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813465) (lf 15435874309) (lf 15100813465) (lf 15100813465)) (node (lf 1515681) (lf 119861129461846) (lf 1515681) (lf 1515681)) (node (lf 1892579) (lf 8191093036038052151308) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 8191183122324250886182) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3211601) (lf 8191327255104513048646) (lf 1105927)) (node (lf 11745452195) (lf 136350985551916) (lf 11745452195) (lf 11745452195)) (node (lf 1062963874826322060) (lf 1130525561790906382) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1958091) (lf 5903633724897170210836) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 3473789) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 9372026949020989390894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 1022425978070679588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 828744798835245078) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1144013270325116980) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750364184) (lf 1144034160575987766) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8523604055) (lf 1044959920871243838) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 7674701306558673305632) (lf 2089211) (lf 2089211))) (node (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259681832964) (lf 136354475212896) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8707908163813707907236) (lf 666610814203101198) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490079) (lf 8117396151526836600880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3539291) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 6862999539014284247086) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1022405086409916438) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974509) (lf 8191093040436098662420) (lf 1974509) (lf 1974509))) (node (node (lf 10805715087) (lf 810742499852582956) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 12080234548) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 1130525563401519142) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859763) (lf 8117423158830949711894) (lf 1859763) (lf 1859763))) (node (node (lf 1794235) (lf 139646903238710) (lf 1794235) (lf 1794235)) (node (lf 1414164371814629418) (lf 119859250413626) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018385) (lf 1130524466708447312) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114783967) (lf 8560280130087163756576) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526040113556504708) (lf 1144039658604183652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8486511197877514797142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 8559964868217642598414) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522861) (lf 7969930285327948841008) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3326265) (lf 936853181466918972) (lf 155659)) (node (lf 7046766631) (lf 810742496161595436) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 124803965485068) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 792711603769704462) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767374980) (lf 3309929) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 9371783754641110941742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 6125039690877872898070) (lf 17114718383) (lf 17114718383))) (node (node (lf 1728659) (lf 837765197128482862) (lf 1728659) (lf 1728659)) (node (lf 99517816152213) (lf 9150611980239078457396) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070923) (lf 1022435875017654328) (lf 14967070923) (lf 14967070923)) (node (lf 8523800663) (lf 6494001599448057430048) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375530511) (lf 136348368306254) (lf 6375530511) (lf 6375530511)) (node (lf 12819325103) (lf 981902372551442510) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 8190993956846249820172) (lf 15101305041) (lf 15101305041)) (node (lf 3416479) (lf 8560145024297365651492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8191291221909447508030) (lf 1335443)) (node (lf 15637881001) (lf 9150422824656682041388) (lf 15637881001) (lf 15637881001)) (node (lf 14832722061) (lf 1022418280012775438) (lf 14832722061) (lf 14832722061)) (node (lf 909355) (lf 8117423154432903200782) (lf 909355) (lf 909355))) (node (node (lf 1206988890464952324) (lf 3252619) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8781505959783715651750) (lf 8265105211006091182126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 1022438072430329888) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175145169) (lf 7305658333195195957270) (lf 16175145169) (lf 16175145169))) (node (node (lf 963853893275631750) (lf 1144009971924451374) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 15033172022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338135) (lf 138003473989692) (lf 6510338135) (lf 6510338135)) (node (lf 16712130777) (lf 7010591498306157215776) (lf 16712130777) (lf 16712130777))) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 131955757547606) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 7010555458514021908492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 1044926379994873894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3424599) (lf 8117540284307098763344) (lf 581639)) (node (lf 12550758539) (lf 8855401020266358947884) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 1022408384810631188) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056395) (lf 8117243013746342936596) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 12080037940) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1130525563267301412) (lf 1777753) (lf 1777753)) (node (lf 2023669) (lf 8117396137233185439766) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 102263641554998) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 1144039658134208566) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 1022438074846249028) (lf 140202833862871) (lf 140202833862871)) (node (lf 7315628093) (lf 8560145022098342395936) (lf 7315628093) (lf 7315628093))) (node (node (lf 88255274414894044227608580) (lf 1035947770123173978) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 136354743648356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 5903633721598635327502) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 882802288551755824) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598057) (lf 3375457) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 8264952088618760306734) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 1022418280549646358) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941677) (lf 7969786154746709934100) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 837764092583575559) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930329) (lf 124806381404208) (lf 136904298930329) (lf 136904298930329)) (node (lf 991349) (lf 8117459187627968741398) (lf 991349) (lf 991349))) (node (node (lf 1810593) (lf 12483354682) (lf 1810593) (lf 1810593)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 1022438076188426328) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114587327) (lf 6789194542823244169252) (lf 17114587327) (lf 17114587327))) (node (node (lf 56628540203047) (lf 1117019160485757030) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 9150666042126304673878) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 7010483402019495477262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178801) (lf 8191327243009885143088) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 972886377069330492) (lf 548899)) (node (lf 3825606697) (lf 8264952087519248678956) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1022435872064864268) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 8117360104038119899150) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3441003) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 1026916379263615022) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 87967574491168) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 7010483406417541988374) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 11678048302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 9371981916323250487348) (lf 134702322458773) (lf 134702322458773)) (node (lf 191321466445914) (lf 104460248924220) (lf 191321466445914) (lf 191321466445914)) (node (lf 7986667575) (lf 7969741125347505913888) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288081174635479054) (lf 14362402902) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 139650796044462) (lf 1080983764853276750) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272225) (lf 7010438364923710062604) (lf 15101272225) (lf 15101272225)) (node (lf 3211529) (lf 6789194543922755797030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3227975) (lf 8560262132181328658494) (lf 106501)) (node (lf 3959791659) (lf 1026915279751987244) (lf 3959791659) (lf 3959791659)) (node (lf 14832771213) (lf 1022424877082640398) (lf 14832771213) (lf 14832771213)) (node (lf 13355938164704931299370) (lf 8191246159524894654478) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (node (lf 8781505959233624260750) (lf 8486484154289517969454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631495) (lf 1044959918857977888) (lf 122609976631495) (lf 122609976631495)) (node (lf 8892402629997261095088) (lf 8560036930209727168534) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910037) (lf 12080701492) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 16643981366) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 127550328954940) (lf 52232909938767) (lf 52232909938767)) (node (lf 16712114393) (lf 8560118000500578123808) (lf 16712114393) (lf 16712114393))) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 855760899175579660) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293461) (lf 8560145025396877279270) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3277145) (lf 8560280156475442823248) (lf 1630343)) (node (lf 33538393350181) (lf 9371927868729675431980) (lf 33538393350181) (lf 33538393350181)) (node (lf 43435743043599) (lf 124804502355988) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 6789122476433113088020) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 3506559) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 1144013269854765108) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882121) (lf 91266109374502) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007219) (lf 891795194289553430) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 1105974) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 1144050653250650166) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 1022435875957178438) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208914457788476) (lf 7969930276531855818784) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 125906229436579) (lf 1035951068658057312) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 139653412798566) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 675618013457858574) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260709) (lf 990888681219260464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3375461) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907596) (lf 9371756733043346669614) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079633) (lf 1022424877619511318) (lf 16175079633) (lf 16175079633)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 11543830572) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 131953475846196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117012018962432152) (lf 1022425978875985968) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 958517) (lf 8191291199919214952470) (lf 958517) (lf 958517))) (node (node (lf 10805747853) (lf 1080966174076698682) (lf 10805747853) (lf 10805747853)) (node (lf 1423171021246464044) (lf 9371927876426256826426) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12986944728738600452128) (lf 1022439175968505948) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2089201) (lf 8560081973902582349860) (lf 2089201) (lf 2089201))) (node (node (lf 88859811120685952419553286) (lf 1144050653854679160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 9150621013826612281444) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 8117288046444081840142) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 990893079265771576) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 999913472794427452) (lf 1335429)) (node (lf 11879653543) (lf 837764092583657516) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 1022398488803180558) (lf 1794251) (lf 1794251)) (node (lf 9150666052579047833768) (lf 8191183109130111352846) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171595) (lf 3408241) (lf 1171595) (lf 1171595)) (node (lf 131404458762415) (lf 1144009971320078382) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 1130507970812559392) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 8117288050842128351254) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147957909) (lf 1026916381478387758) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 981886979388424246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843421) (lf 108858295500860) (lf 1843421) (lf 1843421)) (node (lf 17114783975) (lf 792721499374354464) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509830169) (lf 15033171975) (lf 6509830169) (lf 6509830169)) (node (lf 1564849) (lf 1144037459110920270) (lf 1564849) (lf 1564849)) (node (lf 843875) (lf 7674566187574735667212) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3408207) (lf 8191345268403510935620) (lf 1155205)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 15906414733) (lf 1022435872199081998) (lf 15906414733) (lf 15906414733)) (node (lf 1941707) (lf 8191327224318187470862) (lf 1941707) (lf 1941707))) (node (node (lf 5301739535) (lf 3375485) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688745) (lf 9371954891426951331886) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068439) (lf 1022418281489170468) (lf 135804653068439) (lf 135804653068439)) (node (lf 958515) (lf 7674638250666331865110) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 1026919680147488820) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136281) (lf 1035945568885194806) (lf 66524279136281) (lf 66524279136281)) (node (lf 6376087631) (lf 1130517868430622782) (lf 6376087631) (lf 6376087631)) (node (lf 16712016057) (lf 990879885126238240) (lf 16712016057) (lf 16712016057))) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 139652607492186) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 8191327223218675843084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 8191327237512327004198) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3391835) (lf 8560289168072744091736) (lf 335879)) (node (lf 90673421238059478307651620) (lf 9150620983040286703660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644899552838074382) (lf 1130517865612050452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893029) (lf 7010501419716539875348) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 1105925) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 8043618184630142189620) (lf 16174686377) (lf 16174686377)) (node (lf 12691900403601495359512) (lf 1022425978204897318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023603) (lf 7231979443291280621590) (lf 2023603) (lf 2023603))) (node (node (lf 1532051) (lf 131950321729590) (lf 1532051) (lf 1532051)) (node (lf 11584834534455804051498) (lf 1026922976333381690) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1843297) (lf 1044959921408114758) (lf 1843297) (lf 1843297)) (node (lf 1720444884563640382) (lf 8117540257918819696672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 125906229502117) (lf 1080989262411497477) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 8265123247394833252438) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 7674521152677973508110) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260711) (lf 7969849220534656024624) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3539301) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 963865983540707374) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080987069898621072) (lf 1022435872735952918) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449927727) (lf 990873288056471572) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 1080958476085460999) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 52233044189267) (lf 1044959919931719728) (lf 52233044189267) (lf 52233044189267)) (node (lf 16443547829) (lf 8560280124589605617686) (lf 16443547829) (lf 16443547829))) (node (node (lf 120957017686156) (lf 1105998) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216705591) (lf 9372062984415078187066) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 1130531064717836382) (lf 123710025179345) (lf 123710025179345)) (node (lf 2040033) (lf 8117396144929766834212) (lf 2040033) (lf 2040033))) (node (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1022395190134030348) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 738668408241160206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 8191210153817619808312) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3227961) (lf 8560262128882793775160) (lf 155655)) (node (lf 2751782949) (lf 9371729710346070769708) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1022413881831981068) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 8117315068041846112270) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1384601) (lf 3178857) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1144009971319881774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 1022407286104293408) (lf 6107586627) (lf 6107586627)) (node (lf 16175194287) (lf 8191327227616722354196) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 810743599498428462) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 9371954894725486215220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558297154224275530) (lf 1022425979412856888) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8121147479) (lf 7010501426313609642016) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612431) (lf 126452897726542) (lf 6375612431) (lf 6375612431)) (node (lf 69823216672815) (lf 16107044942) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321377) (lf 639588116927201292) (lf 15101321377) (lf 15101321377)) (node (lf 3227907) (lf 990882084149493796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3195205) (lf 8191246185913173721150) (lf 1204363)) (node (lf 15637749925) (lf 7896044227642150830124) (lf 15637749925) (lf 15637749925)) (node (lf 14832771275) (lf 747675610113163278) (lf 14832771275) (lf 14832771275)) (node (lf 892971) (lf 7231979438893234110478) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 1022431475360464928) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177937) (lf 7010501420816051503126) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517546404981246148614) (lf 1144009971319816197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 139646433083446) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510338139) (lf 124809065988156) (lf 6510338139) (lf 6510338139)) (node (lf 13872496543863466164312) (lf 8191147090228696973344) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 123159664394326) (lf 1450145) (lf 1450145)) (node (lf 1859779) (lf 7010510422517748121612) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3244369) (lf 8560262136579375169606) (lf 122887)) (node (lf 12550791339) (lf 139649520484396) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472298791052) (lf 1044959917650018318) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1958059) (lf 6789077440436839301140) (lf 1958059) (lf 1958059))) (node (node (lf 79174434898054) (lf 3506557) (lf 79174434898054) (lf 79174434898054)) (node (lf 91882494582086001678942224) (lf 9372062977818008420398) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 1022435873675477028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811059) (lf 7010591492808599076886) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1144013269854748679) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 1144037459110920246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604047) (lf 1022425980218163268) (lf 8523604047) (lf 8523604047)) (node (lf 2056411) (lf 7969849211738563002400) (lf 2056411) (lf 2056411))) (node (node (lf 88253503491431971867082756) (lf 1117010364392734806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495683) (lf 139653010145376) (lf 13490495683) (lf 13490495683)) (node (lf 9003056068993060733092) (lf 7010429358823966933006) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522847) (lf 8191183127821809025072) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3244381) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 810743595673223214) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771784) (lf 1022407285433204758) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175177901) (lf 8191102047635353419796) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 94566925910060) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 981883680853704756) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043081) (lf 1044959919260631078) (lf 136903762043081) (lf 136903762043081)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691))) (node (node (lf 119859250872458) (lf 139647037456438) (lf 119859250872458) (lf 119859250872458)) (node (lf 12819325107) (lf 123157785346106) (lf 12819325107) (lf 12819325107)) (node (lf 53332690018337) (lf 1022439175163199568) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114783935) (lf 8560289137286418513952) (lf 17114783935) (lf 17114783935))) (node (node (lf 8412526040113757855876) (lf 1144039658738401380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575462789254) (lf 8855446079352376918102) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870067985174806694) (lf 6493974567954688507918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 8117504237917893689392) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 972881979022753852) (lf 286731)) (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1022421578413490188) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803301) (lf 7010555459613533536270) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 11677581358) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 792721501991600160) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 6493974572352735019030) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 95666437734446) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9371972909123995729972) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 1022439173552586808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800631) (lf 6789149504627947126816) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858199) (lf 136347495546887) (lf 6375858199) (lf 6375858199)) (node (lf 17114325179) (lf 1008923970718318670) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 6051198665889813790732) (lf 15101304993) (lf 15101304993)) (node (lf 3514795) (lf 8191291207615796346916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8560226103384309628990) (lf 1597587)) (node (lf 8560118009301034123428) (lf 9371783753541599313964) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832771269) (lf 78071969841166) (lf 14832771269) (lf 14832771269)) (node (lf 811083) (lf 8191210130727875624974) (lf 811083) (lf 811083))) (node (node (lf 11610988683) (lf 3375481) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 8855401021365870575662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 1130524463487221792) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145137) (lf 7674593214670058078230) (lf 16175145137) (lf 16175145137))) (node (node (lf 117657945956486) (lf 98964972421172) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855638) (lf 15301640246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701903) (lf 122052435230780) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712130745) (lf 7674674284960909033504) (lf 16712130745) (lf 16712130745))) (node (node (lf 11208532131) (lf 16107044871) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 136353804124246) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 7674638245168773726220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 7674701309857208188966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3178841) (lf 8191327260602071187536) (lf 1171591)) (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784583) (lf 1022413882368851988) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 8191029990041315360788) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 3408255) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 1026919677798301748) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348809) (lf 1044959919126413348) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056437) (lf 8191183113528157863958) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 8926117942) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 1117019159478976566) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 1130525565414785092) (lf 140202699612375) (lf 140202699612375)) (node (lf 208914994790492) (lf 8191237162221244547104) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 99517145063587) (lf 1080983766396960858) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 6124994650483552600078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 891809487940714544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 8412526041208705155118) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078722576) (lf 82470016352278) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1957999) (lf 8191147083631627206676) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 11543085061) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570696) (lf 138000520937520) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131109) (lf 8191246163922941165590) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220749) (lf 963872580610506757) (lf 1220749) (lf 1220749)) (node (lf 4094124085) (lf 136351925076026) (lf 4094124085) (lf 4094124085)) (node (lf 53332555735073) (lf 1022439175700070488) (lf 53332555735073) (lf 53332555735073)) (node (lf 9408965512754617893054) (lf 792723698397610020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88858040197222780681601030) (lf 1144040758115811430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 8855446081551400173658) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 7231844330904412749838) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211569) (lf 8191345257408394657840) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 999907975236206652) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 8412526040109193527340) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022439170599796748) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063144) (lf 8191147080333092323342) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155211) (lf 3457387) (lf 1155211) (lf 1155211)) (node (lf 97318524477583) (lf 1035923578652573742) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106587207) (lf 124805307662368) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510795824) (lf 7231844335302459260950) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243022086067363844) (lf 963865986829303854) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 828761849185206420) (lf 9150666023434607001652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101305051) (lf 124807320944700) (lf 15101305051) (lf 15101305051)) (node (lf 17114800375) (lf 8191102054232423186464) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613844475918) (lf 14630821978) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12819308721) (lf 1117012562409111630) (lf 12819308721) (lf 12819308721)) (node (lf 15101206689) (lf 8191029985643268849676) (lf 15101206689) (lf 15101206689)) (node (lf 3227913) (lf 792724797909237798) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3293511) (lf 8191345265104976052286) (lf 172037)) (node (lf 3959808043) (lf 1144008871808450604) (lf 3959808043) (lf 3959808043)) (node (lf 15906513037) (lf 1022425976594284558) (lf 15906513037) (lf 15906513037)) (node (lf 1958125) (lf 7969930266636251168782) (lf 1958125) (lf 1958125))) (node (node (lf 1417357) (lf 3473785) (lf 1417357) (lf 1417357)) (node (lf 1450033) (lf 9150566940944269787182) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1130531060557086752) (lf 118211661586583) (lf 118211661586583)) (node (lf 974965) (lf 6789194535126662774806) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 981883680853491719) (lf 2214797335) (lf 2214797335)) (node (lf 31339772813353) (lf 17046683702) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 127558583386172) (lf 69825364451415) (lf 69825364451415)) (node (lf 16712114361) (lf 855771894291857440) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 999876089398919180) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326229) (lf 8191246172719034187814) (lf 3326229) (lf 3326229)))) (node (node (node (lf 57349) (lf 3293529) (lf 8560289163674697580624) (lf 57349)) (node (lf 26941055082509) (lf 9371954890327439704108) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 1022424877485293588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 720657308266528788) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 837768491972378676) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 124805710315558) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056439) (lf 936831191234347030) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 123154362794038) (lf 14563942553) (lf 14563942553)) (node (lf 16711622809) (lf 12482887738) (lf 16711622809) (lf 16711622809)) (node (lf 139653010940122) (lf 1022438074980466758) (lf 139653010940122) (lf 139653010940122)) (node (lf 1711431637323710524) (lf 8117504229121800667168) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99517413531813) (lf 1080987064931844192) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 136355548954736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 7010438366023221690382) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309861) (lf 999895880608219184) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3391845) (lf 1646727) (lf 1646727)) (node (lf 1062944631225090188) (lf 837765192095285294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 1022425977131155478) (lf 15101206673) (lf 15101206673)) (node (lf 7584210991) (lf 8191183112428646236180) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 1026915281966759980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 9150593986187843141784) (lf 1022431476434206768) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 8191327228716233981974) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378005) (lf 1080966174210916410) (lf 14832378005) (lf 14832378005)) (node (lf 1564735) (lf 9371954898024021098554) (lf 1564735) (lf 1564735)) (node (lf 12986944728738332016672) (lf 1130525567025397852) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2089185) (lf 828752495416639524) (lf 2089185) (lf 2089185))) (node (node (lf 127005338443943) (lf 6641611587432091074604) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 9371981942711529554020) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 8191075022739054264334) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375413) (lf 999900278654730296) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 990910671452045372) (lf 1138823)) (node (lf 12416524455) (lf 11543167020) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 1022399588314824718) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 855761998687207438) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 1022424878290599968) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194321) (lf 8191075027137100775446) (lf 16175194321) (lf 16175194321))) (node (node (lf 810731505810817156) (lf 1035923580733145134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 1116994970222805046) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 124807857881148) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 7010555469509138186272) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509830161) (lf 15033491552) (lf 6509830161) (lf 6509830161)) (node (lf 1564833) (lf 1117019159478976590) (lf 1564833) (lf 1564833)) (node (lf 811075) (lf 8191075021639542636556) (lf 811075) (lf 811075)) (node (lf 3178765) (lf 828753594928267302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3440975) (lf 7969930297422576746566) (lf 1220741)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 15906611341) (lf 1022438071222370318) (lf 15906611341) (lf 15906611341)) (node (lf 1941675) (lf 8191345238716696985614) (lf 1941675) (lf 1941675))) (node (node (lf 3154239499) (lf 3391869) (lf 3154239499) (lf 3154239499)) (node (lf 62125695688721) (lf 8486529190285791756334) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 90166597746724) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 7969786155846221561878) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 1035926877187244039) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 1080981565829988406) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523604059) (lf 1022435875420307518) (lf 8523604059) (lf 8523604059)) (node (lf 16711884985) (lf 999887084515196960) (lf 16711884985) (lf 16711884985))) (node (node (lf 29140078338083) (lf 1008923973335646294) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530236715075) (lf 125359358771296) (lf 55530236715075) (lf 55530236715075)) (node (lf 134705543946405) (lf 8191345237617185357836) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326231) (lf 8191345251910836518950) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3440987) (lf 598023) (lf 598023)) (node (lf 90673421184014633310388236) (lf 9371981911925203976236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 1022435872601735188) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 7231862348601457147924) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 117656804573189) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 8264979113515059462196) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297584074776) (lf 1022431475763118118) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 7305766419586253045782) (lf 2056403) (lf 2056403))) (node (node (lf 1794195) (lf 131950455947318) (lf 1794195) (lf 1794195)) (node (lf 1414164371881812018) (lf 1116994970222968890) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 53332690051161) (lf 1022435876628267088) (lf 53332690051161) (lf 53332690051161)) (node (lf 1720444884563509310) (lf 8191327234213792120864) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6641602578041397330052) (lf 1080989263820882020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 8855419057754612645974) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 7969669057857863204878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 8117423173124600873008) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3359079) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 981880382318624814) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 1022438071759241238) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 999880487445430292) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220755) (lf 1116987274514333740) (lf 1220755) (lf 1220755)) (node (lf 33538661720085) (lf 9371909858729212428340) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765570287955625001034) (lf 101161714024504) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 136355885383860) (lf 8560289131788860375062) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 2214780943) (lf 117656804573262) (lf 2214780943) (lf 2214780943)) (node (lf 4228341807) (lf 14362001486) (lf 4228341807) (lf 4228341807)) (node (lf 15101321433) (lf 5534662810227242549260) (lf 15101321433) (lf 15101321433)) (node (lf 1974497) (lf 8191183121224739258404) (lf 1974497) (lf 1974497))) (node (node (lf 1035920284480454790) (lf 7895990184446622285868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 1022398488668962828) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 7010501416418004992014) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 8560145035292481929272) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286727) (lf 3277113) (lf 8191345261806441168952) (lf 286727)) (node (lf 3288670247) (lf 810742494550982700) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022418279878557708) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 8191102044336818536462) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646745) (lf 3211625) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 102266258800686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 1130493677161185312) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 8560262109091584475156) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 95666437537838) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 8486529193584326639668) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967087323) (lf 1022431476971077688) (lf 14967087323) (lf 14967087323)) (node (lf 8121147447) (lf 8191093047033168429088) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858209) (lf 131950321729614) (lf 6375858209) (lf 6375858209)) (node (lf 8523341879) (lf 16643981390) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 7010402336126691033100) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260675) (lf 999889283538452516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3227973) (lf 7969930293024530235454) (lf 1335435)) (node (lf 12416589993) (lf 8043618180232095678508) (lf 12416589993) (lf 12416589993)) (node (lf 14027415693) (lf 1022408384407977998) (lf 14027415693) (lf 14027415693)) (node (lf 909411) (lf 7674701296663068655630) (lf 909411) (lf 909411))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 136351119769646) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881991) (lf 1130517866417356832) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177905) (lf 8191093041535610290198) (lf 16175177905) (lf 16175177905))) (node (node (lf 118207768879251) (lf 1144009971790233646) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 14362001462) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690001999) (lf 120952923586620) (lf 53332690001999) (lf 53332690001999)) (node (lf 13872496543863466164280) (lf 8560081971703559094304) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1843361) (lf 15436144742) (lf 1843361) (lf 1843361)) (node (lf 104465954111648) (lf 125358687682646) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859747) (lf 8191102043237306908684) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 972868784883204134) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3260753) (lf 8191345269503022563398) (lf 188423)) (node (lf 11745452171) (lf 8265105209906579554348) (lf 11745452171) (lf 11745452171)) (node (lf 1062970471896088716) (lf 1022405086275698708) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1859787) (lf 675621311992741908) (lf 1859787) (lf 1859787))) (node (node (lf 95667176464518) (lf 3539325) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914795094032) (lf 837768490630168628) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 1022438072698765348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 679987) (lf 7674674279463350894614) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1144013270459334708) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1035953265466703926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025195735) (lf 1022431477776384068) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056379) (lf 8117423164328507850784) (lf 2056379) (lf 2056379))) (node (node (lf 88255274378863047984037892) (lf 1144031962157006934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543875) (lf 126459138850916) (lf 15369543875) (lf 15369543875)) (node (lf 9003074083391570215076) (lf 8117234003248553295886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 8560118009296671146032) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335897) (lf 3277149) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502259728) (lf 1022408384944848918) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941733) (lf 792714902304587796) (lf 1941733) (lf 1941733))) (node (node (lf 14026940559) (lf 837764092583575557) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 1144013269854961716) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043033) (lf 1022418282294476848) (lf 136903762043033) (lf 136903762043033)) (node (lf 9224480056518695862450) (lf 8560145016600784257046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319061) (lf 102263641718842) (lf 1319061) (lf 1319061)) (node (lf 12819325099) (lf 125356808634426) (lf 12819325099) (lf 12819325099)) (node (lf 53332689952801) (lf 1130525566220091472) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114718431) (lf 8191102056431446442020) (lf 17114718431) (lf 17114718431))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9371954913417183887446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 6789122473134578204686) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 8191291214212866113584) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 999903577189630012) (lf 548875)) (node (lf 3825541157) (lf 7896017206044386557996) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1022424876948422668) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 7674638246268285353998) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 981880382318821422) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569923) (lf 1022413883174158368) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 6789122477532624715798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836929063844724740) (lf 95666571952174) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 8855473082258443518004) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1130525564609478712) (lf 1810525) (lf 1810525)) (node (lf 7986798679) (lf 7010510433512864399392) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858191) (lf 136348502523982) (lf 6375858191) (lf 6375858191)) (node (lf 17114325167) (lf 1144031961552699470) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 8191020978444014092300) (lf 15101272273) (lf 15101272273)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3162439) (lf 8117540274411494113342) (lf 1597603)) (node (lf 1400875) (lf 11543363628) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 124804099702798) (lf 15906513093) (lf 15906513093)) (node (lf 811051) (lf 8560145012202737745934) (lf 811051) (lf 811051))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651726) (lf 9150548926545760272430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 1022439171941974048) (lf 119311441649815) (lf 119311441649815)) (node (lf 132506789224625) (lf 8117315072439892623382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117657878806662) (lf 98965106638900) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104703966975552176150) (lf 15435874358) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338127) (lf 124809468690492) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456473) (lf 7969822190140798730272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 8191147079233580695564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 8117423167627042734118) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3211609) (lf 8560262142076933308496) (lf 1237127)) (node (lf 1417261) (lf 9371909854331165917228) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022418280415428628) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 6051252713483388846100) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 3441023) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 1080962874132054068) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 1022413883576811558) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 8560117995003019984918) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 9060335670) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280873) (lf 1144040757645852726) (lf 136901614280873) (lf 136901614280873)) (node (lf 1144037465621479638) (lf 1044959921273897028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208914994790460) (lf 8191246169420499304480) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99517413499043) (lf 1117012563415990362) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 131956831289446) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 6493929531958414721038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 936845484885508144) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 8486313017503677579310) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206729) (lf 124804636573718) (lf 15101206729) (lf 15101206729)) (node (lf 7584211047) (lf 7010591491709087449108) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 11543814188) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 1022421580829409328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131061) (lf 7969930271034297679894) (lf 8121131061) (lf 8121131061))) (node (node (lf 1810581) (lf 1026922978548154426) (lf 1810581) (lf 1810581)) (node (lf 4094124077) (lf 139650460008506) (lf 4094124077) (lf 4094124077)) (node (lf 53332287299617) (lf 1130525566756962392) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114800369) (lf 7010555471708161441828) (lf 17114800369) (lf 17114800369))) (node (node (lf 88859811084653856798556166) (lf 1144040758250029158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 9371954915616207143002) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 7674566188674247294990) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 855785088431390776) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 972891874627551292) (lf 1138821)) (node (lf 7046897705) (lf 8486313016404165951532) (lf 7046897705) (lf 7046897705)) (node (lf 12175256455500754599946) (lf 1130525561656688652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855486620552901755048) (lf 828740400788733966) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 1080959575597367342) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232775721031) (lf 137999447195680) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488242360368) (lf 7674566193072293806102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876947) (lf 981880385338818606) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476296319140) (lf 102259816349750) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 107758783856700) (lf 15101305051) (lf 15101305051)) (node (lf 16712130791) (lf 8560036935707285307424) (lf 16712130791) (lf 16712130791))) (node (node (lf 1288081174635397134) (lf 14630838362) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12819308705) (lf 1144034160575987790) (lf 12819308705) (lf 12819308705)) (node (lf 8302034753247350751392) (lf 6493974566855176880140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260681) (lf 8117360117232259432486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3342663) (lf 8560289153779092930622) (lf 303109)) (node (lf 3959775267) (lf 117659287601196) (lf 3959775267) (lf 3959775267)) (node (lf 15906611397) (lf 1022431474152505358) (lf 15906611397) (lf 15906611397)) (node (lf 1941731) (lf 8117504219226196017166) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 9371927869829187059758) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653068487) (lf 1022408385884373028) (lf 135804653068487) (lf 135804653068487)) (node (lf 958563) (lf 792716001816215574) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 981902372551442486) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087639) (lf 1022424880303865918) (lf 6376087639) (lf 6376087639)) (node (lf 136905641238745) (lf 936836688792485920) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 8560145011103226118156) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162391) (lf 7969930279830390702118) (lf 3162391) (lf 3162391)))) (node (node (node (lf 139271) (lf 3342681) (lf 8191345279398627213400) (lf 139271)) (node (lf 33538393350157) (lf 8855464070661142249516) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 1022425976996937748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 925805) (lf 7010483405318030360596) (lf 925805) (lf 925805))) (node (node (lf 3288473613) (lf 94567060045829) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 102266661453876) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 1022421580158320678) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023651) (lf 972859988790181910) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 125353251864630) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 963872580610670650) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139653010940118) (lf 1022439174492110918) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089087) (lf 8191291205416773091360) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 1035953267547095140) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 139654083887216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 7231799294908138962958) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 1044931877553012784) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3424613) (lf 1187973) (lf 1187973)) (node (lf 1062946280693858444) (lf 95662746550318) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948497) (lf 1022431474689376278) (lf 16174948497) (lf 16174948497)) (node (lf 8523735143) (lf 855765297222090772) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 1026915279751708679) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867454455960) (lf 1022438073504071728) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114405) (lf 8560262110191096102934) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832377997) (lf 1116994971229945914) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148527) (lf 9371972912422530613306) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 1044959922884509788) (lf 123710025212121) (lf 123710025212121)) (node (lf 16712081633) (lf 7010591500505180471332) (lf 16712081633) (lf 16712081633))) (node (node (lf 127005338427555) (lf 783720896786710572) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 9372063008604333998182) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 8560009904213916385294) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 7674701319752812838968) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 999917870841004092) (lf 1204359)) (node (lf 15637749927) (lf 1144008871808253996) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 720654012348891150) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 936826793187835918) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 1130511269347491872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175194289) (lf 8560009908611962896406) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 1080959577141149742) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 1144016568389681206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690034775) (lf 114355853721660) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577781975) (lf 7674638256163890004000) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 15301910628) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 1144040757645852750) (lf 12416589985) (lf 12416589985)) (node (lf 811043) (lf 8560009903114404757516) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 7674674288259443916838) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3457359) (lf 8191291226307494019142) (lf 1351813)) (node (lf 12550774955) (lf 126455380754476) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472298791108) (lf 999877189246369806) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1958115) (lf 8560280120191559106574) (lf 1958115) (lf 1958115))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 62125695672361) (lf 9371972905825460846638) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 124805576097828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 8117360108436166410262) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 1035926879402246196) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 1117010363385823286) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825364418639) (lf 1022439173955239998) (lf 69825364418639) (lf 69825364418639)) (node (lf 136904835801273) (lf 7231979448788838760480) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078370853) (lf 1026938371845161046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459205866317692932) (lf 126458870415456) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9003074085041039229124) (lf 5534689832924518449166) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408159) (lf 828759092486406192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598021) (lf 3473755) (lf 598021) (lf 598021)) (node (lf 90673421238059478307651596) (lf 9372062976718496792620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434569) (lf 1130525562193559572) (lf 62127843434569) (lf 62127843434569)) (node (lf 892973) (lf 7674584206371291693076) (lf 892973) (lf 892973))) (node (node (lf 5436219409) (lf 119855827861509) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 8855274923874838855732) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12691900407449987383320) (lf 1022435873809694758) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056371) (lf 7674701301061115166742) (lf 2056371) (lf 2056371))) (node (node (lf 1532043) (lf 136348368306230) (lf 1532043) (lf 1532043)) (node (lf 1414164371881812010) (lf 1144016568389845050) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 53332690051153) (lf 1130522267685158992) (lf 53332690051153) (lf 53332690051153)) (node (lf 1720444884026638398) (lf 8560262115688654241824) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 8412490009117514285188) (lf 1080989263955099748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 9150566962934502342742) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394278) (lf 8117243010447808053262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326247) (lf 8191210149419573297200) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253521) (lf 3408231) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1008901980485500974) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 1022439171270885398) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 8191210134026410508308) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 1116987274648551468) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 8265123228703135580212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1558297154291458130) (lf 124806918275128) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 4228128791) (lf 119855827861582) (lf 4228128791) (lf 4228128791)) (node (lf 69823216705583) (lf 14630469710) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 5903597691702104670220) (lf 123710025179297) (lf 123710025179297)) (node (lf 139654621692128) (lf 8560118002699601379364) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 1035923583082487942) (lf 8043564137036567134252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 1022405085738827788) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 8191093037137563779086) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 7969930289725995352120) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p32483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c0b2478f8f1e20328dec23506ee0d6a8ddc2d904ed46e601e803f236946de01e803f211521e617f887911421fe28dac34d062946ce3f38812a137426c36447e591961f928d8c1c3197d46be1028ce4a32f01b48cb80aa8c1b1a0c2ef45bf8b421bdc30685bea35b228443c51ab8cee17323cac8ab0f2a01b24f2c9e500d945fe036917f038946a643b88b31181469e0a5808a85270a4c0fd47b7916e1eda8d2c4eb011546763a287432339229645f88a50d91468e2889128a343113c24d897c92e325c41b6893e8f2f1e5c036519f909e1eb645c87aca33b153c5ed8d5894530db4514519b94320db4516519987ea137a8cbd1890f25214642888ab232b1f240cf4bdb8e862f6c8c9d1930a3e14842918b8ea327464c5cd853317cd464e29a853917192f6e3a2874323262fbc29fcb910a7e2f6a8c9c7450e86435c8c8cbe10a4e2e5a86bc5290a5a2e2a3cfd0d70f3d1ff645987fc914f22cc45386c8a31f22ac428518d9106204a8c5c64b0889462645c879ea30f0c9c870518582aa03bc04548e386de0db4471518381e2022a8c0c511176545fe3e787928f2f1e5c08888970f61437603690dd10a527964f28794a2fb21444f2c8ab10891f4645587d093c7278c4f2808aa2f7055c045517985ba0b6c045517784660dbc1af51758d0a0aba8b9c489076a0f7a8b8c20d038945be11e8030a2db0bc41779122a2ab0b9c1b184ff102f205c4108862a2271c4c8aa484b9166212a447c6330d22444c447484190e221028b5c0f3011545a64108816a2cf0b2c15548839142220a8b2c37b21ed2326173837906b51b06464880d0eb61b041ad51638d1a1dfa8b0c35d22bf425445d515d8d260ad4155515b8a4a14028acc8bf10d943fe2cd90fea2af1c2433b8758a2ab048c198515387a61732890c85b2241454607280c4a29f102c045514da1ba01b28a5c7c9100b22ac402514990aa20264348808a28f176430c51458ce221628a1c6710eb1225644a8632a2831a14155513f817e362a3c5c78b11791e3e3c788bb0e9d44f6122865090b3216c42c912086d31d1c12283910d160da436d876ca0db19ac836513b847e41b242cc8590eb21e3c35a88bb0e9944e64658858a243140427f8629224144de33e875ea26b048c772486f8e1a1d7242dc8c9119a1e3c3c588bb10b644d23c6c78d10dd437e03690df068d44d628084ff0c461ae43a644f1820604ba276c2b5074d131e276808709e1130626386d9098144ce33f870d070a1d6a898c74d220a44be38486770eb517462cd85d0a25b168c2d381faa2571e3c447863290c31e3443051298a72449c3a688bb0f1e21644649086a24f14e420a867d0d6a1ae43ac908da11a13f2892c8bf10b5448e20e841900614236846885a876f028c1db810b006143e633590f89103220446751218d7e1d6288fc5a50b4e00c288ec70b0a7e1d6288dc693223322f445f889aa22f185444c51158cb2440c34987e52227232c44c51118cd642f2887c6710eb544363338650a21706d41005109848a0aba883c5a10cd242f2882d0ed119122064598880a20708c415c8284a203191431a826e9123224431950ff87a6174287ec76121d20a1287dc2d904dd43e605a8274a1ef0b9c1ad427b8c4a18c434a827b08ad43d611a82e706c543ce0a68128a1e3191431a906ca1df2164876c8cb11751f9e45087e6a1d708d41bf828b0ec243a63f388a111a1439e0fc868903f9439607d811ca1c701440fc8689215543861a2806d21bf201c86ec8970f2d436e1d783e0863f00fc10c81ad03c10c5618a86d3063d43663d690d791721f1a080c10101fe1b9a86ac2e906d1434e36d86e5097d12a625084a90dcd434608585090921433e01e814f011512de2ec8405096d43362d185db0ca1432e0d681dea1930c6418a86f90df6089430c50c180a64302863c36f20d543167a083f11e95430e10d821904dd43061d983de87cf0f9c1f290bf87fe100421f50bd8e8e08fc32844b780a212da85dc213068100060068001041e071285cc50b0ca142de11d866b216b106c32844b783fa00bc1f144b3896e12cc37350b3880211ea858c053080a022a857c5a30e861c6c37350ad881e1cec355861a8f9f22e43e750a980a242a2855c21900a206b40fe50a78526429a854c1fd0036022a853c051043607fa852c00f0006000403683d50f2220be45b882e901f11bc04547bf901e22fc3df50a3901a20543c7878d1176218427f85010d72188c3aa50a186fa02fc0c9435386a60d54045509f8e1a0e1c3b0509d881e022a84dc8a71166204284cc07f09dd425e38c84e5097d4256465880ca1270b9c3868363212341e43ad508fa10615c2846c78b119941be2cc86f50cba41ba845c2e9063942262d085bea10f19f420a87590d7e13f2842c34d0631420e30a886aa103048c0c8507f878e00c283ac6f30cbe0dc43a7506ba0ea1e3c45d906b101e1e2c83ec8cd20f71d743af86b50c3e1d3a835c35d0d7641aa83cc8cd20ef22fc4075075901a2324839c35d0d821d72838c2e506b541be0e185b0a0db02d4139506b86be18943a750698e8e0da2833c85910b61e3c3c588bb119a41963a6861f0eb1418e11a84ff0d8e0d8a830c7210efd417e33f82310eb618cc4668891917e224282ec3af07fe1bdc1e54615919623221f3c3b307cd184e30980890c29) (ReplayFast.packedGroup 6 0x49c611d82cb04e5442e8858b6b135626bc5c28aa5082a09148f890d50dc645b457985012222218452088c520e949be40d87af0225442e5b5910b24db1bac5ea510b96620e0c7008b85082a02fc280868110be21843f3883f118a116c3a683cd0c4a17940f3828a9c032f3c598838304f207ac70080bf170938068858249049608040648e00a2270b9c889526b8112021427b510ba0d247e48858e00a4d349845e05267864e1ca2932c1a501152b7e1718ade8d9322dc27f862f0d91421637c9084a4c7193c139526190fa20544309257a4ae2e1292fc47f1755497620a80bf0d02115a92dd0a306b949660a6812c95130e0c1bc8a88a4af10548ad5255843a07fa929c39b20d149461249068a49f076c87c524d85d20c62925c39b0ed949262c79245248f3bd40be8e3aa48b16542c78f5ca48705240945241871e1db291fc1db0cd2171a91ec07f09ed48ee1c6922aa473199c1e552378836419a91ac23f20d148ce17486e693cb27942345231919a1e2c3a6522f8cb61bc43a6522d813a0322915c23f21a948a61c591f0a0cf19ac05a84448c53419c27e86230c521d348828758a44f179c1e685dca44b44143a752238d121772910c1b103b9487e1d783dea2c345843a7521d8d0e1c6c20184110bb9486e343871b0bca177410f861ca433087c0fc5217918a1d3290ac1b503f1484e1df881f00d94846455920f8e4a483643888aca417199c1e49088a4130ccc18b46c990c21b22903c78b115d48160819203829604a2900c15709ed47fe37685eb0e4d47f6115861aa3f71fcc3c951f9813603228fbc7930fe60b1a8fac1db062d47ce40c83bea3e3091483451ef842e082444f51ed8a3210fa8f5c1250f6e1e1a8f4c51523cb106c28651e3813645428ecc09b0189474616882cf0115472e07380c6a38b08a430b51bb882a13f28d5c2d705aa022a8cbc103025145c63c987f3059145562678724a2a708d41b151158b4242242e186cd0df60884328826103b9440e114861aa1eb039406350eb8462222a868c3af07c5424e2f58724a10f00cc8cb427b8d0209ea831c37d20c5232e11991e4917f01348f148b98b42472a45bc37922a922ce15c911491630e0c8e848ab8e1e454a454c67f21d50f9e02983e6914714e484348a186f6424a44fc59b23b1225e2cd91aa912b19948dd48938cca4712149c0510525223601b9170911319d4881487d86ee43d2250c4a121a116b62cc85ac8b9b166c2e641c7806e071a0e4c0370391071601b81c4877f00e41df43c180720f02053c033014d02a601980a8815700cc0554125808e0492089c0350225030602280c083df01240f741f1809207c20f6c04903d9045601a8114878700e41e141cb806e072a0f9c04903e5044601a811087af012c1eb43d980960f621eac04b07a9173e2cd85ce90eb22fc43a479991961e62438c8cb10f9005644b80149053225c41447db912e1f6a3e9c8970fa51e8e44b87a28fe3225c3f84847912e211a3c2c8ab0f0920ce4558888904f22ac41347af91561eba410c8ab10651f8e41087e28f8b20843e247c390e21f0a445c8a1112921de450889e90d322cc45847f791661fda416c8b310ed207e40f882c90af207c4464849903e215a41cc81f109120de40f8836904b21a444547f390d21fca3eec8690fb91f5643487d48f0722e43c14819917220923ebc8b91031105e45b84168f0322dc3c0479b916e1f5a364c8a90d911e6645186c88c67224c31944179072105a036c79b00d91e4e3cc806c8f231e4c03647878f2201b200ac78700291e263c480148f0b1e1400a47838f0600528f3c1bb0b6116be2cc85ae8b6316642d851d780a6475a8eac04d23a946962d291a4a1e7013c8795151809a4542306c5a30c1944ee335913aa387198c8e1517380a645ca885c0512215438e10c90e2a1cf014487350e5807a439286dc05321b513c602784f0a23b19f488e50d58e8e4352865c219219512de10f84b6a15b08ac85641f980a207e20fdc05103f507f602881fc8403014410043e380a60f8a1f0c05307c10f7e02983de87cb014c1f2476d8e861db20ffc05103fd077e01f81de8a1b1d1428641b98b4e06e21dcc5a50771032602680c88bcb168c2f2412b809e04aa097c04f025d04b6027812c818f013406340c3809a030a062c04d0189047601e811c8253013c09445c18b4217022e2c5a10b89178e2d185e28bc3168c2f045df8b46177a2eec5a30bb9077601f81dc83cb00fc0f241e1807e07820f1c03f03c50f2e02083ca8b8716842e145c78b42171a2dfc6610b7d44b6028912ca0bb010482e51e586de428c1af47818f0200528f1c0c3013a478604f8650821f01b408787ad0f25477e324824b04921b9c8eec48b091a00c28edcf951f7e0c9c75b51d98cee173a8ebc3b307c1475604f80c4a3a7013402882aca3a319fc2a280bf213e43a414551cf8cba070c12d51cd80a613028e5c5a70c92078413851a5880610241dc44e989d24692812ce2d2056113c81251c98b3619ec38891caa2b30dfc8e448bda2b222f28e5c1eb0b9d472633f86c0a1c304f487051c78de2196c3a750ed8b4643b28e2c2d9047e09c23f0c8a10fc1470e01d804108e611228e0c03d007e314c65f82fb19fd41c611a9070a1db181438b860c8d831d3c87686c0907f228441f51bf8a6a1d62406c019002e)) (q (ReplayFast.packedGroup 6 0x3d041d783fd1e960fa464c8c9b084610bc1f085c90ba617643288f0f26364c840d58f05263b16ec1e5531b849e095478285bb035e077a304c6091d260fd479f83ef1e820ebc02983f91e860ff47a584e307d2326464d914f043e089411582291e1e3c147958f1d03560c9c2188423085e366412a931d1bd60f842e9931b0ca14c76032806b04fe023c98f81ec8c130fd479f83f91e8618242168f468c130fbc7a083f51e7e0fa486d83f91e860fbc7a083fd1e9617242e985d91e1e182423a83ef1e820fd479f805307f23d0c1fe8f4b09c6326464d914f044a08a42188423085e3c1478e8d990ca206ac12a931d26430194035827f011e07bc98fc0a723121f62304c3ef1e820fa41fa8f3f075e4c647a4855d07de3d041fe8f4b0baa174c1f483f91e860fd479f83af26321db42ec8f0f1e92014c271860901ce03cc6f582b11e3a09fc5488545157518268a7860908f54c6625c83de8f771eb408844e389c63d141fa8f3f07de3d041d783f91e860ff47a5806900ca01ac1f483cb086216a42dd83df07c2366478284930b92176478781ab2632395c0a3814f1d263cac19381f10fb21f748c487bb024a002c054531989c63d141f78f4107fa3d2c1f483f51e7e0ebc1f085d91e1e06ac1fc8f430846326c64c842f0ba6194403f810d26320bec795814b1d2603e4302931d9bd64c6e04e80c4a63301a403581c9262a045298bc79b0f994c563ea87b2a6270c9c0d581f0a61f017c02e8781035607f478750d1875e434430083ca8c0b395c0348065086236640478111258602a2271c4e307d24c0c7a1930f1e7e0fdc1f58f4b1e820f9403f86050b1e11ea302c4730c0a131a987d30f005e053474981511cae03e40ab8f2b010a01a41e393130f421ebc08982f505f60784782531389c64c0c7a184311b324c3c014807f00ca02a404780c51bd54c3e1f484e3243e43149818f43029a3a4c0a88e5701f2055c795806900ca01ac2188d99079616a42dd8f0505f6044c3d887a30fa602a400681c8a6070fa41f683f31e82487c79f44e3a61e3cfc249814d1d26054472b80f902ae3cac034806b07d2138c7a183ed07f63d047a583af21b60f2c2ec85a90b763c3c782832703560bec09281c90faa1eea271d30f1e7e138c0a6807f010a0fa4211847b0d56431425684a7075e436c98186830bbe06cc7a48e9303f20a7c988c18b1bd54c3e271807f07d20fdc1f98f4b1e864c36355847aa6173d0c1f98f3ea61312bc983c18b1d254c1639c861aa6070fa464c8c9b08f6198c328869b0d060f84862445187d20fb41fc8f411e8a0ebc1ef84a71e9211446f591f9193632641f68f4107f23d141f483af07be128c1fd8f4b21b6175498086e70ba61764029804101360424018824322a20aaa980c5b707954bfe04980e101894bf63ad92fba0f20d6a97cc27304ea4bde11081e0a237446c3a652f58446077a979c5110a4649f2978c1ab039207c42d485c90c31453e020914ea5df146c83352ed977e14445da52eb8912130a974c8690e4d4b9e80f90170ace3ce2972c61f0eb54b8e06880cf1e3d4b8606e80d31bc911ae10381f288cb1194032846aa5bf0fe46b452dd9aa6337c2e58d70a5b73c8c7f4856f1fc94b668ee84c2a5af1c248978881112d4b5636d86e5098543461ff90d0a5a721a446752d183560712967c26503bd44c663082fd1999428637891308f7f010401d844286bf0df411a90a10f7e0d7a841c75f210615ca364c5190d914b360f588b0a597052409652c981c6031a963c7f706014b163758750a5871e8c3d852c18e021d7295fcbab099e2f5295ed1df20d14aee171832ca57308c488552b78e02497a87ec67f21f94ad60dd85aea567104430e52b183861bd42d7486f870e21ba957c2e3114d4ab61c492aaa0e30db483852ab8cfe1d7a954c37d22a54a9e3128360a54b0df411a886322d20d8a951c23b04e54a8611d82aea53f08ec328529d83860bfa52bc65b0cbe295a94dc1db06394a4e17491df21a9498620a868108b51b263648bb6a3eb1bec8fa525f8e9a44143ae4e01807e00f418a46c996621b241c3870d0a1e49f25f5c5a30e3e1b9a56fc66711971bec84448178c5a13f2364cbd716621b2446587710eea143c40b837916d5205e56f926d17822dac40b916106da2bca465c8cb06d22cc4465838d17d613c45528383226a2eaa5f5c8cb071a1c74920876d0d0e380455246c98a1e2cc43b8929324c22fac936925f0d922daa930d29311962cc438e9260a533024c0185261a482143c93052418d164902930c77524c14a5e05a81db04ed4a4e46587710eea0e3417490d50c8a1db436586ff0e3a4a4a94ac65f0e994a4e287926d24be2f540b784ff17820c6442e8bab066621a42678728a4c32f045b5926115494a4638b85e4a4ef0e2c93b528f87da0f62946c67d213d232e28d88ca95bf0b9c56f4beb8e261c1c5f5528b828e04a2465c8cb0aa94a260ed85c0a50f0e6c89d528591024722941c71f0bbd4a0637c834d05d205bc18c527f86f22de293ec85b0eb943ae34090eaa4f71a0489552798bce177a40bc6230c4a0de41738363102e456a93bc24521a9232e28788caa4eb048c77048cb8ee21dac3b3876311962eda934c23306de2322885c0bf0d020a1a465cb3122160de493488cb154a49cc52046c985ce1b22939c0b50cd6) (ReplayFast.packedGroup 6 0x4d4e434889ca6a31c7c2ee534f844a07929a6c5e726970ad43495349835a07e29a3c6710e0217cc992875aa68b0eec2235081870e4202904c8d1119e46b443485af0e4e06ec9045331a66223429a1c1db0cd209ba9a0c87511354ba697488cea67f17cc2d6533d8d2215a439252b5a35a4ad299dc6150eb54ce6176811906314cde08d91aaa66b09dc13981cf048200c2999c5e90b594cc643b8692a65f1b643a0524f847e493a996c6150eb14cae379836d0e9d4ca688b8758a3cf0eec8f352898cd24a22949c74725254c9688b8690a42b182c90a85e4a63f28ec98dc5111471041e08281070e6e1cbc3735311820e0414373530fa5861e1a985c0f902254a4631a86430885112630b92910c3910f6224863b088110ae21e842b0ca14c26089930786824c1640487b28b730fac1d581110b720efa981c5cb03dd4b0e3cd81ed04f2030a94fc03301b21e1a2e9c5d307c112b62ea84ad07c5446e06a8033008e03e43cb46a38c7a193c222469b8d461a6c32850d180d6019c031885190a21362862c6fb0b8d1ef641b87bca1830eac1df47f38096011c77647cd8d0e1db2162c7930fe60b12232c4650f993d0604284f499370fdc843488d80fe13d23d2c0ed08f5182628c92368c0718d432184448b7b290c2678a368b7719ac94f45b9903e1ed22bdc089010211ea271c6572235128e1f88794839718ec327826e8363109c21a865080bf04fc07c849b0249008e0118f1d00be03cc7a180e51bd60fb47a086091e8a072c25185770361128e1f486091e8a008c78e805f01e63d0c1f98f3f07f63d2c1f68f41075e0ef407580e51bd611142dc90c0877b16cc1e541cb80463c7402f80f31e860fb47a086091e8a138c1f481cb094e13ba0e5c0231e3a017c0798f4301ca37ac1f68f410c123d140d8cf4926124c0a02fc0231e3a0fa402f8f3f07ee0fcc7a58f430d5e11ec02f8f3f07e63d0c304858f1e89017e0118f1d09c6010402f8f4307da0fec7a08f4b045242c202fc04100463c7427183e900be08a404583e90c123d14271931b009a37ac027857b1d25017e02080231e3a18247a284e307d2431402983af011608841de402383623d041f68f43004636641f5805e8363128c1f481b11e860fcc86d8f3e8363138c3048f4507d2072c0118d990362182439c8f448947008c6cc81b1007618247a284e307d2128c27990d10c163cfc85883f301da3d0a251c0231b32128c0d883e909c618247a2803b094e12bc1ee85bb2162180c1e58f3f07e6163c7a145bb9d263d240709310894706c401d86091e8a138c1f484f709de180430583dd21620f2c076930a88cb1e6c0f741b19e960fec1fb8f4300bf10c479f40238c123d1427183e91932326c02f8f05007e008c7a590c507f60fdc0298f431e7e0ebc1e585bd07be12b425186e7036216ec6f587a5013600c2011c05f1e0a00fc3048f4509c60fa4112888d1e7e4c7401183af08ca022a446c05f1e0a089401f86091e8a138c1f583f31e823d0c85880e71bd61ce41f58f410c123d1427183e90b7613ca3d2c025003e039c061808b243e436c34481f5095a177a302c0f9022116ee3048f450b73129c25793071e9113b6112802b02020c4c23cc5b903c111462dd861c80bf114412a805f08f2395c302822b09d9181601e84e307d242c40458f4100a20fac7878f3f03561812034c06900ca01ac0e287d50f661e943cec1130016029a302c06500d60fa402680231bd60f2c04785a9264911e6086845100be095427184790f3a3d041f683eb1e863cfc8a7804f009a3a4c6f580f90c0900360348065001a0044961479d80be1144271805304aa11e41f4808b003218247a280690f3a1ec408880f91d2612bc095479d80ca4c1223cc06900d6087c1158f0f1e5606ac17d8115262a0712228d0c51e960fdc79f83af07f63d0c0dd86091e8a138c1f483bd8796199c2e086f70397163c27b405f837618247a284e307d2017c7a590c507f60fdc7a18f3f075e0f2c33384750b821bdc27b405f877a395c2288f3f07e63d0c0738deb011e0fac7a0808104aa18247a284e300ca0fa40e580a70f421e943ce87d10fe6017c00880f9111a3a4c17d84af1e561cfc27941cb88a23cfc1f98f4301ce37ac0479329077a395c2288f3f07e63d0c0738deb07d63d0404082550c123d14271806b07d206ac78785d9261e072c17d8f2b0e7e13dc23c861aa61f023c0329322877b114479f83f31e86039c6f5808f04aa0194991808108a23cfc1f98f4301ce37ac1de801101ee0954271888d05ea04721dec08f07d63d0412a806500d6029c3d087a50f3a1f443f9805f038e06a400981ab1e1e1764987405f87d63d04032805f00ba01ac1f485a9077a1e040d481ab1e1e17640fd861704f21a34162445184aa019403583e908a200340478deb01ce3d0c1f68f41075e0f2c2d481c70fa21e8405553058f4602aa228c4510c123d1427183e907960ebc232cf4107da3d0c23a931a88a3020412a86091e8a019403583e90b52029c3d087a70fa220e40e381ab1e1e4c7c2ad84751e860fb422884651e821a342ec9304a6530954032806b26494c9e3ea87a4a64b071c991c7d126431e84053457b8af6062c7a4531f8c123d1427183e926371ce427b52c3814e4b0c088460987f23d0c30480ed1b32039c6f580f31e3a02041fa8f3f07de))) (q (q (ReplayFast.packedGroup 6 0x2ee24d804700be00943d587b1105e45341ea80cb0176516a2ebce67026603dc23c946289db04943de83d888f300b498e405f8056080c03581031d6e51c47df820f042e3db47eb8479080a10442058fcd1fa23f2c2768e6728d60bd419a81e10b52017a276d4711f7e085c7eb820f1eda08247ca8203005633ac67684ec88f351c47df82171fae083c7b682091f2a080c0158ceb19da11e4276c4ed0bae07f223cd4711f7e08247ca8203005611e40fe405f8756017c3dc83c088f351c47df820f1eda085c7eb82091f2a00ac10194750bae11e46758ced28ef042408586e681d305540745475805a51c47df820f1eda085c7eb931d1f96399c1048f9500ce03dc17690c90bb216e47e647bb89b61eec427547383023c6aa35c06726161ec4414946aa8e3040c75b83a328e23c6a25ec4bd09b151c60bf83991f9151be2ec81fca8bb0094a2e546d83023f52a35c06b218151a620583caa89b00940bf8189289a3c6aa33c1570e7e10442795465880a0f7aa31c5b91f95518641783d9092604b2a2fc3a31e355176a2b945b818a382aa2cce0b28af05f4a2ac1031d6d50ee20484ee908721144218821231250eca29c3ed07a95146115808aa89f0e747e4544d9c16038c062544ba3b2382aa24d2ff1c15511e20183dea88b1f1c0cf544381f604aaa20c225216150fe1ef8fcca87b10342c884f4a877003c05444a38096128a9dbc0d7276d0c3e00c801f01150c1e18783070dcd50e61f6844d08cd1e768c4879ca76f04f4109825705f20d14984880300164edaa1bc13d05f242ec982d305022950d62069433894e0f7a188c04b0756484a184c22b0c31026608e830906221b9a04bc09701321942a18c4ab24b150be01a819f0f8e1f243d68795000a04428a4c4df22920d1a98ec40b26394e1610c93848f2f00d43cb542d806a04fc1fc879681d300ec074808aa8571bac3a7542985220a7432853f984124fe2a13c4050bb2475a228c40b08a150963c988090681508e3ee81f0a84300bc01583cb010e04728cfc13f0222467c26c541f820643caa0ec20f064a0d0284cc0832131506e10281ab0391506611582230b81505e23d94158cc6111aa09c09d0522030a90fc3ff243d504639e84c6a13b03cc84e540f852a07ec01380c2a81b00e41fa914c90ff16bc43a887ea187430c0fe4d3d9a7a15bc69c540b9ae215946bc54058136447a638c649280930366a18c0d1a02335c6388217006603540a09186a8134f9c65d8cff05fa313aa03c0cf186d501613a92f704e5500e3478ca4a803311c09f8ca8a7ff17bc5e353fd81b202aa9fdc2f9027a044a9fcc32306814f9643b885e961716842d18b07161617bc58453e3a7c6353c1f98d68a35f4f948d78ccca5a30bf496853f78d5a184a9fac143027631729f9c7b102214fc607093d4a7df00fc01d8274a7db45343918807068d4bde2d085a725ed4fae0a884f6a79716842d1872327952c5658a8b10a7d30bf457753e7a7ce314c17b8c48a7cf0be417d8cbe9a4b335417c8c4a9a4334842b78d24a7cb08441058cb6a7c70fec1fb8d46a2ff06ac8bf53dda7ba1e429f0c0d501ba30429efc7950f221e843cec7ad0f394f763d68114a7b70c349d153d99ad215bc6b853d78092011461353d58126030a162c68f05894ee620193b89acb4f546ae85651ac94f562b785671ad94f4e62e856f18b14f460ab840309ed4d1e32a9346a79f113424b8b7ca79b2f2c2f48bd0a7972c445858b158bd22c529e4cb090bd62c3a9e3c0cd22994e8e2d085a727454f162d58c9c8f7320a43dc517181b645c29e1c6d70dc2168c2d283e109894ece6b08cab276632a26b0cd610ade15b46b54d619ac215ac6ae53c18b42169c11281e0a77f147c23f84fea77b16842d283ca917301dc04080ed01e622e29ddc8250f254ee62d185a5094e0f8a162c27f05894ede8c480a6a76b0c9c63153b38ad232929cec03d27394ec620383caa75f01b440f83c2a75b16842d18bcd17ae17a45e953a980764ea29d5ccbb0b56340a9d4c6470082111a9d3c1fd055547ee8fd82c2a74b0c7c1554b8d8a8a2e329d1c22303c14e8637a85ab05fd14fe3ab91930a7d4e7e6488c8505f6311a6abcd571ada126c63f539d81fa025488f539b8b42168c04380850c2d4a9e46188bb10ee42549538690a733103c357939781e611ea9cac16102ba00c29c9c6710e021d6a944c6fb2511451e2029146a1bb437426c5391868a452426d538f8c6a18f415742f3836a0bca9c6c31f270a19a48445147843e451a9c5c3af079512f64148852896b12d425e86e6a7131eb40895387843a07f2872c14721c94e160d681dc94db1bcc3788a6ca4a30bbc92853838bca48642ee53818b8e0894844537f8cce0f1c2e3537d8cd609d299fc6ed267d4dee6da8f8704aa3f529bcc6b1074d1a8635486a10ca14dde386875aa65b4cb445653758e3e4a4a9b8c70b08fe4dc29b9d2250eb14dc628886289157166c455536f831237a2877c74d21de46ea903c74d240e1c929b6c4150cae14443a688bb227214029b5c8610cae485a9b4c54d0ed94846339859b0bde48429b3c14b02594d9643888baa6c7230c43b8690a6c301fc094535f891212fa8dfc70b237d46563ca9194a6bb17cc392535b877616b29acc8cf10d21c928f4c54723d14d5e06b82c3014e46243f653558e4e) (ReplayFast.packedGroup 6 0x442a8b7c0b50b42106c223865102ba05841e3916ea4bb14ec92e546d8df6076c87c937f048208f401882ed02320c7294bd2970cbe28ea94bc657178251c432b8bc105b2196c5de946d0ca651d45b2929728f251ec97e870d165551ee1ba837f15421a1411d82aaa8f30b9c595529786da4a5c57654758cae2f04a39c2d9227551b632b8bc128da51c63b98bc4a8db51b459552fd8c3e189497e546d8cae2f041c3946d0ef22f0aa36cb2b0e1a187c3ad81e71656234446788830ffa51b457682e3066e0caaa36c1e70c3e195c32d865f17822ef451d92890bce17fc2e78bbea8d702fc34083890a8a1d8446887e7107e0a2c318845aa8cf104427b517b844e45eaa31c6890bc1517e11081dca8bb103c357945b84521872a2cc4b102554c062b49300a8af1cc41e55455881a13caa29c7230689513e38f85e29197077446581dea89b082c2d581ab038d478637b85c08183003c0604247848e0a948f0544b81ce4762270c4e10981512610b81450f2950fe33286b280d300e4413879500120efa006c00d00d11e7e3cf819ea437486c30947f18fe21f2aa1cc719099150d607380c2a13b08a484e40a181460284328542d830a374aa0ec0f304521abc16f53bb8d5e440a999c2eb0061460e0a49182a6030fcc25ec4bd077d48ce3a39232a17b42f4978c15f02b6447a932d429117f039445f5239a2321a525f0c40107c122364468b8f0a762f82446c5410a6e2e5a158c08311190aa615886450551484633a8286a3b71a2c3438a94a2eb1a2c1c78245074a0aba8a7c2e92109451e0e881b8a0bb48e4222444188821114333938a9faf447c82e83af0dce0bbc01841939fae064a88dc6552665432607191d8a18312242a6850c9faf1f0c4694fd385a645d27e6c3a50d653f2e05f83891c513e5632b932a9edb1bac9b94e67846a22826d4ce3b209a113c8214ced8d061772421c705099e1bac908460582661812414d439089a210a3e9c0dd23291ef63b9855480bf017ca2a47b9a77617ea39bc08f0e6d017e02f8f1b289a513a39bc0cd01511cc633385c08baf098c328430f8756514a02fc05f010251720f6c1ab03d9017e07e805e81d3100c04540bb8096465202fc10301763f5c1878fd107fa03a4733805f01ee00b475b80470f2e175c249849b1f9a0f7c2008fcf01b2034ca248da88baf04443da884907fa1eec26c8723033a517c7df45b7906e01b223ccfc9064a3efa187c30f1e3611e47e68403005a0f7c25784a728da3ada23cc30f1e3611e47e7802528ae50cc705447981d202ec7eb8e67006a017c1878f1b01ba128c3e484791d6e06040bf8fd51f9205740cf855b095b1dac2aa4479861e3c6c06e80e9033e05342b38fd5095604b21eac7330e564c42187c0e91cce007c00c8155061e3f3493280f70812518a187c1031d6e055400f80190806022c0718e0b061e062c7ea430f88060554253857f09dd03a6733813328a902ee733801f01760c3c09d813f1e3603a47e8430f817611e47b68e67003e006418783d51fa210440748f1b095a022c0709458895b007c0748f1b0822017c07b802b029a055c75b8fbf05f6044c3d587b10f661e6c3e98809283a3f2425681f905465162256cf9523b64bc21eac30f0176175c733805f01ee006408887ab0f621e6c41484ad07aa3f2c1fa940d21820f0c1df8fcd0b52004c20290b1228e18647ca85c903de07c413c85b70292054c8ed45b79e36033c9ea8e0a895b017c07b80cb01da50b47e743d581ee04443da88490bae017c00f843908623f4c7e7942d07f215a406580dd09b2453c78d849302923adc24d921f1f990c3e23c87210e7603dc73381110f6620247b6805f1f7e0bec1a340bb81761cc473385d71b5202ec39b8fd1027e0f5407b805f005a16dc18784ad0f2e0fbca1f43d580be03dc1f4840f07aa1e5a187c4931b5203dc73380bb0e6e3f4409f81110f561edc36886cb0b6e0c3c0938eb7024a131401591d928de382c8ed945702a63c6a2dbc0f7027e04443d885d700be032ca16940d1f9e3f2c2db84770c391cde2eb805f01ee007c00c802d08221cdc9808fcb02063adc09987b9011613cc065879707d60fcc7e68fcf094e43223dcc13300be05543de8f1b1f9a0fac88d40bb9cce33ac67680bb026604fc09e8eb71fa23efc3dc9310817736a405d80cb095b03347058025018902ee6d48e670bae03dc02f879707d204443d887a3004a00b46758ced0152003c0478e0b0206042c0848eb70dce02ec7e884ad1f9a0fb47e7943381ce031205dc0f700be1e5c1f48111006a00b405d8fcd0baa0f82985c7b310120d1a13bc15509ed03a620880e881770fbc05d426d84da18f413b47b98962519a2ebc02b009601247e6946f1f2911e6a2a802d0bae3f3420284791f961ee41fa83f31fa23f3ca1a90c99faa51cc0aa80f1061d1ef60aa8f1b080a00b40c094331fa91ee67338133008e017c07b802500561ee42da87bd03ba43243cb80b51b5209cc066823b0186382a864c133008e017c07b80cb0f2d1ef63dc85a91cce11e47e5813305ea4c2c3d8882907851ee62eb8fcd080a399c0998047023e00d402f802b03c20bd4176930b0f561ec43cd914d01961ee486485c90bb23e548ed81f30172512a3dcc019019642c401581e1080a00b46758ced06a218642ea8307091a0f7a1eac0d91f9d)) (q (ReplayFast.packedGroup 6 0x55f628c94a2aaf705ec04a8164a81f086ca07557986fa41c2abbc21b05bd295e52b874caaeb1b3c2d090cb062d55ce97f82acaae31c74373556f846623229d4c5a50b4e4ea49ca556d8a3a497aab5c03f007a0c72ab4c68b26d31c749b44eb99e3a3ae40be8e0caacf19fc3ad4b8d8a862e32ab1c67f2ac55596338865724494cee99d88ba972355942a2853d172155965f7853b1735558e33e8a9094a314f4528556181420592aafc41b0a324302aaec7430d1642daaadd01f0ed640323dfc07d008200ec03b94170f7d55661749544aaaf38ac771817d1e8d5556166823b20d9554e11f90bd21f2073ca3c55518ada3f8aaa7d4c927055536a818446aa970ad4aa4c1bb04d9551e11d90f8aa8b0e448f855438d0e1772aa0c041007e171aa9fc14d099154f61368179062954ee20d8444aa731c1c58f52ef88364bbaa9bc59b0cf2105444555358f5e2112a7ac44529ea111aa99d3330dcd54c62d583c0a65f1b44997552f8e2e1772144c049008a0a22a96c6d30db61d02a95c66723c154a6340888aaa4f014402985e4aa4b193c138507f8cde41fa0fdc08903f5548e0f58888aa4319bc2f787030b9d06e612181b8aa3f4764157551d8bde1c0c393551b8cce170aa8cc6730d2511be2c0846f294a0f2aa8bc421083e4ccc01881cf062d545605a86a320d9506624486e6a5371bec91f928903b64a6c8fa9419081609b405890cea37f00bc1e391bea68b104c9a25513879610f2a88c6550be61a42a87d33f26834d0434854b78bbe52dc2f2550d902649e63f38877050a1a4c0f39278aa0f146c05a81a32a0d542e343871b0bbd218e07e811c90bb217443188a722d218bc1b15509987e222a0d1c1a30236538aa83c66b0c8a180c9be93ef03aa203aa82cf651bee062c74f55038c76193c13a4441887a0ffc22054b9a9720592a80c03f007609b2a7fc09b25fe53f60b294fb81fa05eaa7cc1e70bbd53de0c28e0ca9eb11bc1e554f3805a059294dc6fb253542d633190b4a55f1c1c95754f18e3e1832a77c1cf04e93a560b6830d04d937b66f6818b1d2953b674c818b1be153ae6f48e9103163cf2a74cdf31d36062c7b0542da9d250b476c54e9830205f471154e5a8f65392a73c1d5062953967988e8f0316379aa3dd47b1d9a06146e854e38a36538605a817a9b83390c72c818b1b8136466ce8d7f03163642a6fc4150a0953760c28dcea9b707ac906507f8bde1a4a21dc6fb20fd10a6214843b0ca1536632a85f3267e535e9a08692a407480c094811b0631535631a8643087d534e20483caa9a319d434954cf8e2e177a83fc667211241fc2e054cd80da20e423347318dee180439847b987f61ee2a65c151023953062f994c0a993014c1ee8030a98f08740fd54c588ba10f2438c8711131530e8ec82a8a98317bc5fa40a38146025422254bf8556454415950d3a1a643cc2645381a702186c844520d8e0619bc2f785cf241a1c9aa5ec65904bd52ee21e84450082448aa5cc029092141fe0e9907ea37f171c9c081dca11b46fc23f853521194ad62f986ed0caa4cc49c982b511a24ad413754b7880a18723ffc23505ce07ac19582850fce1ffaa5ac379166952ce8d688770b5e094c34954b18bce1a4aa57d367025a051c18c54ad8e021c3459954ab8cb61bc42d754a98a2e529e9ca94a5891e107c28654a3883602d43358446a943106c888549f805e0ed4a3e549d88e602d4351843d23ce43e2407c475101d5266a4c86e50a19526e18a816d04d9525e998939305760af446894970fce0124022828aa9331434368848f062e073c9ca48c98e9e457c4645497a72623448d6933f119e21a499885f30e0252543928145281a201c85d54958be6524e9749392a92308ac30e53318ce219549c985f32661523e2f591c8a91b1d3c882886e8ec31bd42f99484832719fc2a280bf03261d828f4c48923d14be633592f8a91319d433f8bd6a6ab4d54349487f8caa17a443f9488a9170e14a4292d32725473e1b88231057241d48e787e38fc6231a912d2250eb541c6995915f20e152262f491c8a90f0b2c16c8aa4a7ff17cc9ff5485866e1c1c393542f827650ba8a4c14522914e460a29390a57b1d1c95e52318cae48c2a3ac65728e912f61fa84bc9053036441447bb827e1eea188c3eb062102660a78098a61304f498452158db64852924c5812491477e3a391dea1231c348485453828a514aa24c3fd28913db63808f6ca103150c840536d8a5e4db2459c675116551fe173947ea8fb1a1ca3e53778ce24dda8c1c04f23054b4610292d0a81f0394a0753a98c6e4ea2088c13b02214c0e10593028d931474364546f8a6221ba922c581248947fe38191fea8b30534a2c53bb881e4eeaa1ec1552879510e0a3944288a308942285349843e51ba45cc63711714cfe32a933e98e318dc63845d3880a174a455c67911554c662009318a59f088496752e381a64b8a970c0df25c147be38491ee94af195c52b528d8a8a4a3244fc709113d225e38488968527086c14944a18762128210cc2192691504e0729412a7170ffc9c5548388124ef23e6c71b0f9948fe37d923ea90310048eb50e3835a438a86dc3ff21b5432e01f90caa1230dec8489164a8ff08cc1bd835aa8fb1c6c9c1547b82fa060470d5231a4624dda999c2ed266551e60ad9122a8eb48949bb50e9a1d2) (q (ReplayFast.packedGroup 6 0x86444a48a185ce46f2433c23506b5219633984612a2120c61fe90dc8f1346a43a64783859a50fa3a5cbb1099e2e8a310c1e72bb5144e11e81f88903118434a44638ce21a4211bc2370a32144a11bc46322ca579c375823706f61c1c289841b09021d2c3c186210c5e189c45047838ab61d5c830448186f60b9c24046218c421d6c33e8a2e8c4323bc479841b0e8a0b9c46888cf114e11f4ad495eb02c2057411789fb223e56b2289c23708c61c1c37595e70ab64c7c289861f0c4a2282289c37b09f61d3445d861506f61d6c33e8a3089071acc21f85e726b51206310847d2b521434312956c88c7118c375837b0e0e1204241850f0f06144c33492890df6179caa08727266e0ccc99d82d9135d1e0e45788ad0f1618549724513a2ca0db49398e6714cd120e241848108c645941b682370ab61d5c39080b50a26076c44a877e8a27399ca51804124e61d143348a71120a561a241c48108c645941b685130cd202d457586fb03b6550444a89cd28d91206383837b046e1bac240865b0f06143c24147838902118c37582370e0e1e0c20d92372946101c1e583b12b5208bc11a948720d91e0e33580b524e60dec32d84fb0b321e0cada88d1235a578c20984472b062eda3c1c4fb153d120628984810a322eca240c5130e0e1202289c37b0e0e4bcc11b44fb8a46144492f44838a62497a231d16506da1bac11b837b0e0e19c49c986572b5e2344467850f0a2221dc4348239267a179c3388463251212064328bb3046a106c91b94a32b52101c24783ca88c724c45758aef12661d1491b866b08ba45bc34a8645056a41b211cd393119e21a49a3856926b908de1bd95ed272623343c58f95047208dcaf38a3a84730decaf682e70e0e4e4c46787fd260208dc23185130cae233483b88d110ee19c47338363045e08e49a18ab888c70b9c1bd86eb2bda56bc32b82372726233483b88d110ee19c47338363045e08e49a18866847349cc5354237846e0b9c1bd95ed2726233483b83630c4a08bc733878b11a221dc338932b269a120a11bc2e706f657b49c988cd20ee0d8c1198237047218c431786251cce120446787070dd656bc45384fb090e121423f87072726233c3fe930111a220fc33888ed0f121e0c3c087dd1062213ca0685f90bee17bc0f783d906560cec517878708c61152a06d393119e21a446888770ce21c1c348872529260fe419d84d8a60301240238330890712041bd95ed09061bacad7886786f64e4c4669077119e21a446891ad0e0e0b9c73383630c5e229c242847f10ca52549a3933f26ba0cec9804483890257b4af38a3d11e223b4241448186f657b49c988cd0f16195c995848110ce0dec9c988cd20ee234443b867105ce399c1b1822f269b4d0c9398a66a6874a249a6934290cf1204af6837b2726233483b82e71cce0d8c11795f510cb49cc55144818dd657b41bd95af2bce1202289c6eb2b5e4e4c467886911a246b43839331292a4d1c99f935d01be0cec19c940d10ce144a240c37b2726233483b88cf0e0e0b9c1b1862f047208dc4538a3911da23c48f48513090228da241c37b2726233c43488d1235a1c1c17385990dda4cc4a4a9347267e4d7445380df06760ce41fa847f21b91206432848309021e12afac66b256957ce0e285b0abe3048c50755ef817e048c6ea55edabce57b451d92731cce2a82af6c77d148249cc7338aa4abd708d4af184132b5157a63be8bbcabcf0dbc8b25337a512076c91f85e708161c9c1998315266e4ceaaf2c643088d578e33f8235111552163779484abc308cc32c888aa6bb1bb49ae55df8dda52caaeec23b04dd4bf611d8685059a0aaa8b2c7070dd618aa455c5ef115511960d58465039118ae173837b25fa1d3c3159164abb71c7c34485deabb3020403f8356a9cf059ca73808aabaf0c340bd55d581fa532a1edc6070e3e1a0c1ed85dcaba71fbc1614e678cfe399a95cc2b92571573e33391232b9e00c244bc5ef112d574605f85451c59573e1e3843eaa93230c27191ad056a5524a5555cd8912564aae5c0bf24c14aee19b92baa2cb4bf4912462b917618ac84a9164916717bc0f588b2ab9308d4a9e425d84620ae412e53518d124d42addc01f2b755696082812eaa7b0d6c8af8754a677076ca9e4621ab4a1884313933b0e99571e2f385e2aa1f17cca8750f1a1e245baae2c67128e953e6343871b29f152ce2f994b2ab871fdc17f47bf8cc61efaae0c0bf08b156f631a95bcab7f195c3a655bd8c06111c203847aab7701c408e55b980fe0b7aadbc471078a10fa963d2c7118156d61c29566ab570b2cad5558984765622ad4c37b05ce143428e95a90eb9205e46088bb114e44e440b518d90fa46348e455b386e24892966c231259956c697f944b088956be3389230ab5b1a1485a55ab84764d0aad4d07906c5569e0f59520a13718c4316909b06c5569645288a7119a2304972485d86f20b9c42e45cd8bde1732ad1c701228556861c4875aab3f0ae43494ab9a4e62ae2aced3690c864302acdc1851c3954a620a9528ab33154c81855978cd20c7aacac64504e5564e28c91e4a5cb4b943a65591878e0ee2ac7c67d0a8a1d62ac6c5eb113d562e3328272ab130b2c13992ff2541561e8b782d921e1561633b85d0a2b30dbc119865f22b1560e8f38894a7a3130c9e884c8ab03143cabfc41b2181) (ReplayFast.packedGroup 6 0x48bc288850f119e21a44688701071208e4af480130bd62da44d28bb5134e0dbc1838a3e80271f9414594e711a2233c43488cd0f16471c917850f0a221c041c482392bd217d42f3865b235a166458c836f2bc6004c4d58bb7135e02f61838a40802708d41c487e50e020a2c17a86e90d961a0c30685dd03ce0f3487e88a928d602f405c82c90fde1fac3e8841700260eb4af955e98516196c8d687e50e02166417a86e90e4e1c94a5585ad0666051426a81bb041e0eec18a91f316c62dac331841b02da111a8f9d5e306820eb48f98802a9cf1f94380875d2b1e0e0458b47e58516539c3f2865b0df21ba4aff948d166541ce1c09072a47b14c495647e5a47a57a4a7387e50df22db41b78a432c0222ec30a96032aaa2a9ab01c67f06fe1d7c2968b86ac031be44d989b52bd20a2c9178511060e2ee291ed5e929ce0a2c37c835910822a9caff92ad119a1e2c9178511247957fea7385312bd1539e37c94e717b157f60b8843e8c570dbc31555f986fe1d7aaf5c231112157a637c8bc30efa1f92af0c2352a51571e2888bc2a9cf1dcc3f2549d8a365272972c8d12559399e165826c8fcb399c37c8bb90fca1be40b18b6c8fcb539c3f286f917aa0a2c32d8e671772166437486d1166652b4ad793772b8a143c468836f2bd64b92a73c7e50df20e041c48841154d44a61c090c69ccf1f9437c8e670516196c5e1851122522e1a733c7e50516166437c86e917aa2e1c32d86731ccd4cf62cc836f2bc2230c8e34e67882a14e44d989b5166652b43ac937311a2399c5b688412a0e2a9c8758a429ccf399c1b792e5954e49cc52152b982da1112908c6710ebd268611882b924211f963f286f9170d1f9637c8bd50fca1be45b689a10df21dd45e186f90dd24db491ec1631771210693b8b6c8fcb1f94145865b13421be437486cf17aa2a9c599868b10822ee485b8a43178f08cc5d3c36f1191210637c86e926da2e0a3f2c28b0cb626842cc86f90da208d442087e516662f0c17392e5177254a440992a890831be45ea47e588c219cc297828b0df61be437486cb017e0df411a87e50bce21049e647e586fa4db45dc865b20c2227444c882d0fca16b495c83bb2afa290a5c1c77517850c1e05a86d10d9e1b34365957d060e18224d0c6f917b10c1ea738407060e0d2cafc428b85161bec37c8bca8fd31c34315428b8df60a2c5e68b2d247a2a8c89988d10fce08dc5b383851342267c5c187e9177a2e9c5e492b92a0e28f25d3c6fb05162f345c195e90fd3151437d923d154602fc596913311a220fc33f86cb174e2f243f486250c4622c422d81e703d60f345e386830bc91fa637d86e9165a48f4551823716ce0e143f44ba78dd21bec91e8aa3165a0e1432b823716ce1fa638384fb02c62eca145c6fb165a48f455186cb0ee62f24145838d245643549288a3d0eea19145de876d0a3a0e0c4598bc727060f345c18675017e4ae423087e885171bec91e8aa316ce08d459683770ee62f2433a86570d961be437488c906de28f499e87752bfa2ef45c180bf0a5e11845d3874d11861f9c41f888310ee0a2c22c95a720c2079c1e695c7178d2e9e5de850f2b3a2e9c263841b0cd656c42678e28a67b1bec5b3923d154608d43748b2d0ee62f2432b88c906de28f417386cf0d9a2ecc954881322d2220c46395a70e9a2f1c2888687267a2ef2afec6d10ed6564aafdc8bb20c744e484a9062a9cf146405a86092afa101ca73817b0626046cafcd1ab04d9539e0d081a529cd57de34290b4a47b1bec596923d176657dc5e6823702c62d9aafbc6fb165a1b2c91e8bb30df249dc920838f0eea2d9c2a68bbd098e2e9cafac3790246133c2788ee0a47b1bec91e8bcd046e49dc5b3523d8df648f42888775177948f637d86cb2bea22ec89c923d2bed57d637d86e92bea1d32afbc501082a2e0aafac6570cbe2f24aaa8a3cab4319fcad055078cd6541aa5bc21903aa52daa83d5072aa54d0e0258049268557b60b383a6abcf0e3486a86450ed9577645d86152a430e043ae52078e06195c2f79206a6cb195ca9093650e99570e07180c2a11b105484655b787020e1c58e52e98e024ba4ad155b597922f542f58bcea79b4ffc9e652ef954a55645b5446f8a2a4bbcabe946d08dd56b633885430e161d62ad4c40307c5562e38c8740aa97195c2f994ab2a961a62992c671264a450aac3c2d920d9561616c958aa42f1bcc9b6512190b64484979875f10c21ad430f9216ab0749049f85575820655b604d8164aac3151489b5451881e5142846c67d2119550e3808758aa631444917517f840a45faa88c12d02521c6498854a38812010402680e522f5521eae188c0a8a7179ca1fd4ab235346a4917479781f21e5a232c20508c9503620c95b6a6e31b8caba535b87ee54c285bc745216d46fe33391bea16b1d1485a534d842e514a8e1c52326e11efe8e187bea6871c24ac2530f80924c3a904c6ed24113f5e0298fd6a5630b2caee48798cba4ac40e18878a67b069c33594e301fa558299dc71b2a854cde20484f2a60306cc10052e58a92564a91ec51d24812c262f785eb161148de1bc8362a1e354043a2851921e146f62ff85c2a2df020c91e516590ee418633984610d212ae61bb8a7290831a1c2ef954303ce0f3414587e988b221043f44a71a45e4d94a474905816a09b2456d273016a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c53c922f16fa143c86051f38fca0a2c2f9865b151a19d43498691057211743048a2ea3db1f9414585f321fa196c12480130dd22d948bbd177235341845aa51778be6227444d88690f1629e4917958116c1455623f8504a2570dbc8bb915f238d43ae29d84152bc2204c42f90eb255143f63ba8012a1d71b1c282424982c6004c3ba90fd0626004caac83590dd20e3486a922b24a208bc31e864f0496056c12492ef15424db454642498516196c2cc86e921d62f045208511252a092446150eb8dd243ac51d936d145d43ae33a87e505161ba436888a90572143c28894d9133a26641dd90eb006143f618980132ab21f9414586e90da22edc4cb8995153e19d41c690d52456494431e864f0496056c51c803111520ae428794d9077643ae21f84470772183607690b286271dcc009c01321d602d44dd89b70c1a0a2c3749273060e2aa45dd90fd17ae52241898bc50a2255249174313802643ac9398aa9051618344dd89b7060e2eec87e948917ae02d432d8599034e541c5c494e316de10541898235225609b444c934aa1fb02d444a877d03762f14a558511235143ae0098a4500260a2c32d86e921fa43ac5b7836f22a943ae00990fd21d62f5c1458163177649dc8f688c3245e14443be8bc4a3db004c554816317760a2c32d85992a522e22875c01321d643f6119823116de49dc55450eb8dd20a2c009860d23da1a3432d859921fa0dbc5b7816324ee2eec554948921d6226c4488415171143f632d91c7118621dc87e51ed8cb60ae4554927716de0dbc119915591922cd287ec6930ce62e22875d4892b3d417e5b78b9786de29125abc8bb238d29e63829154868316641a048ad862a1bee0d7824c8a2b106c28a843e893f048c24f460d85161f942f9801317ae2d5c53c86fb00262eec145865b0fca17ac2f380130b321b2c5e98bc50c1a144491788c3117642545cb88ad14892e5e5c4841521d62aa493b926916dd2d5e0098b3494f31df43f2828b0be6004c5eb46fb85161f942f5801317a6004c3f2828b0be61b2c2f386fb0bba1a0c5eb46fb8fca0a2c2f9801317ae1bec9c5841b0cc647b436585e70c1a106c3668663219a06cc029801314f20f744db939494f31b4428c84730836155c28648b18a5e2e5a454c5f30cea0ae4271481b8a5a14a45ab40138026206c00987e50a8a2c8411b816316a920865b282371655206e29e854516fd1f4629e875d8a862e8a2fac5eb25ad114e5b1851116c9105e2c785931ead0d0632e90ea847305040cf914b0681004e3f2828b05ea1ba42298239002617d45208381082d17d6374828b0fca08e400982f5070249cc2fa44178e021d7446891ad0cb608dc2cc8417266252549a3933f028a084c06f83f900d247ccae945f58bea08dc53c8b31046a525a009c2390dd20a2c3f280130fa2206c41f84530cb61c041c0925f0a1e1df44ce899914765554a8a8307154211745d8925d1701206e380881a8fa308e43f287010fa2206e46895208fa30ad411c84530fce0b641c082d313f608d48858a2e8473114c3f2828b0472288c40d87d116d5206e32d95a30ce217cc46888cd235a21dc3c587eba67e52ac3488693245e0eec0dd845d056a143c0e5866b087d1f4611c80130efa2d92229c2390026114c5b2823908a61f94145865b0e021ba43f587d10cfa563c46894b30efa2daa3f5c23916a91f46145865b0dd21216a468b1888a71f94145870106de57748e3423985161f94380845324560dd43ae88d1235a08fc32d80130dd219ac95a947304722f02229d2770fca0a2c32d83590e020bd4374845313f64ab41c4867f11a223349128883224a2874a47816314720dcc40d8821145e20fc20a80bf24ba1414930847f090a4a3a229c16324ee1f94145865b00261ba42298bb1153e19fc9568f6d11a252cc3be8bb688a749dc145865b0026166422987d111a21fac11895290efa2e023f5c77d15411f463f28701255a563c5464453a4ee1f94145865b0e0217d43ac8f6d08a623422fac6710cfe2a92229d2770fca0a2c32d85990dd252cc5528231049354a45c24239847e43e4a4e803f135e541a009c01308a6144493b82390712058c54f42398a221f942ad8701051608e40b18bb70fca1c043ae88d1110620fc93b828b0cb6143c2cc86fb0d9e1b3436594730cc6058c98f8a9f20be19fc2098b29291e4bb4341865104924e0c1e6938b087e1174ae08b7e88a7004c3f2870105161ba432d922f24be22ec1c486152b1e49dc54644178e02568c969935c875b40d40c18e3c80271f94009886f119a1e2c4688883046e0e1c380828b0dd21b3c32d922f09f608e45b18b6b075a2a1ca478b690d0642d41178b5510de234c3e188cf10d20e1c38080bf1162064c0cb856b24cd0eb63f28013046e21bc466878b070e0a2c380922f04722dac33186d10dd2196c27d8b630a1e05740b0841b0a1a25a446891ad0ab61d5c2cc86cf0d961a1485a822f04860b4c2418b550aae19f444883ad16d2532435585dc875b21bc46987c3119e21a44688883070e1c042f5958d23fe4b5c3928195864e114c2b5819480270a2ca7388cd0f1648bc8e38013163214443f2855b0e020a2c1c0823906de143c1d68a9f176e555498f43ad86de106c20b83ad135e23ccaaa8912882f1efc4d543ad860e2872009d4e7119a1e2c14587e5238e) (ReplayFast.packedGroup 6 0x58266b485cb19b9581e64585cb196558161fb83fd1a91580e2d185a7270d58062d185a507c1550e2d085a32a862f32affc96513de07ac495554b8b563312a99d3c519652ae655c8ae0a68f2b4c1b68b1ea17b1cec85e50fb97a607ac59a50bd8b4608ac2f386490dc616843098619268e42f4208877d07460e6483495332a96291487d81bb287e2f32a99cbc52a660dbc5b755f5845245daaf9c5a10b4e51faaf5cc8f04a632528cdd5eb233543ee324863721f557ae1b8836f15c142f62d085a3045657aa4a3c63f0c8e18dc5708947217a2862af5c40b0c3157a69de851b2881578e287810d02f55786493892b25e157765ff8c8f04aa3212481c90312024bc2ae9c27303bd57062089176ab3f086c896558d8c6e19241378cfb0d9e1b8c18b8d11199a34d417b82531431140620a8500ab031b5c36786ab0e8155762d185a5095e0f8aaa6ccb70b563362aa5c6470c6e143c21f554986e246c2aa3d075265628b2aa1cbd30bd62f629e2d3c5190954ce6908c949c8f1b8c37c86490b4218dc2d386cf062e4ce4723911f015a09ca3c4c5a10b461e22a90c6e30d9e0c62a73c037041e46528bfc6470c6e45faa59c5a70b4a4e52a4bc2fb1989523e33a866f15811e2658685e9162516b63c485ac973f19bc3398b9ea91305dc21f547f8442077aa01ccb32806323a6a5ccc70b56352aa20c6470c6e101c222541984e6501699c80ad223d483e08194048b9f1c0c37685eb241e173a7c2c2f905f63e129c1c2e306554dd6206847aa68f103c8bb5293802655ac949533f944215143ba8a2ca08f414471e844f208d481e3759206a67b12248f252fb8e3a122494752ef80e201d43b784f6a1271c0c84952d38cfa550a8b2c65b22ae17a48b288d0a56b1a1c38d9526a55b3d942e58f4ea553197caf5529b807e5102947c04f00a61322869c6db21a54a2e2b18f4283270e240c95267864e07c2930c0fb251503a602980e881c7038caec83a68f530e1c1c48a8287af1b0ca9440c180da1e5441b87a901820f5a860c67b2181497e1b7823306fe497633f86c0a4af089c16f52258cbe56ca8f9c37126e547b620a845aa2270de488951b384420b7a440d12f1102227a8d4c40107c51c3e35d874e8cf31c3c33c442180261d1432384212a65464632f8bc68a0314ec280517f815e111a3c7c78f06c145de2d185a10c3102c6058826ca297452c0cf46c18d8245dc35d92faa2ef1d6c35a86c0a2cf0dbca3f515f86f64dda87fc6570e9d43f635d8360a1830ddc45081eb23660a1256fc23b15bd391e11281de9b87391c0be8dc2a16f387479a817d1da1385e70b817d1d8542861e384468cf319e487f4adf8d16459a464d28724a1224604a80308fcb196c85047858e8a506237cc013007e00f418d463380260ba4ab593748b77464c8c843138ace409a183d15f10cd0a2e334929a8493179c56f41cb9be2062474c40598f5e1e1402c8112817b01248bf40138026072c87e828b06262f04288922f117644e492b401380261dcc05e81cb166102f60098249039602f43b98b6a817b1ba4145801303960c1c319865b062626ac4d78aa5046a23241b780bc860f0c1c0e580130b7618ce3b98bb68b771f940e590fd0492004c37c86cb24820e3c3b9854d16d6131cafa8baa88a71dac7704307802643f40e587731781072e145865b0492004c3f286e90be6072c183845322ee2d8a229c30703961f9414585f30cb60924288922f118621dc8d443078fca072c14585f30cb60c1c288922f118621dc83088bb212a44e400984530d161b3c366852522b618c420986c70b760dbc51743078396114c3f2828b0be6196c319830716fe28e4830889d105a52ac0dd9546860f072c00984530d161f9414585f30cb61b3c85b8a2f060e4464830463383961f9414585f30cb61ba4119836f238e2324461887720c22c820e5c453051643f412480130d962d94448922f117644e484a81cb147608cc1b790c10c662ec2860d2410a3a1b1e1b086c709fd072e14587e50be6224491788c3235a52ac0dd90fd0026114c34586e90d9e1b342dd8b810ce6138c15a81ca9123092487e8b6508a60a2c44891c706de22a69398a3a912343f42878633176209245b287e5051617cc46188771702196c33984150d261a4499e82b5112118ce12490fd16ca114c145865b00261ba4367955d147608cc1b788c91655114e3f290fd0516092486084530c662e02448c45d2a2a28ea319c28b0fca092487e90c108a62d54448828b0fca092487e90c108a618ca448d0c121fa0a2c448922f238e0dbc98f48918dd20a2c3f2824921fa430422988c3151a21dc2f9865b0cea1a4c44882b9263d22464548a2e8c6717cc33580b50c6648bc46191ad10ee4cfca55954b077606ec22e9503088518ce2888b7e88a717cc32d863320c2227444d882d0f164cfca55922f238e0eec0dd850f0a22114c1b78a39016a1fae335954c8c6719cc2f9865b0b322ec45b28aa1082a578411a933d112218cc4618a3b113620b43f550c18fca0a2c2f990fd0cb647b48f98673060e230c43b90610d261a4455082b908ba182451d430788361f9487e828b0cb6004c374922f238e143c1b790c1244a26744cc8307147548962f99061113a20b4434933f14f20eecabe8a36a3e71f9414585f321fa004c374841b170247cc44e889b10d2)) (q (ReplayFast.packedGroup 6 0xde4545889d0b462da457085a113de2fdc516887f03860cdc677882c93df0de45bb4947866a0dd432486e320d1227631f86490b4642ac97b82aa8df3251c2d185a704020cd433d889d06460c94633804f0df219ec1c18334913b29740dd8649066a0dd486a85a30b4e251c1008bf70cf63344b08889d13de57ca44ec9470b42168c324833506ea435433d85a704022fdc6689611157e2b04538889d2c2a582a538c5a3128e169c1008bf719a257fc7234a5d97ee1b8c3678316928f0cd41ba8bf70c7e192437185a30d9e251c15590ab062d251e19a837517ee0b2c4a349658d26446487f487f945a16845bb8bf70b4e078c43f8ae0928f18fc32486e30d9e4dc418b95f305552276688832319c920b665d8ccd064617b465b467b928e43ec58f867b16a20b6450f95f306de259233dc94721f6168c5a78a5d150a19ec2d08b4b0cb60ad45fb86e30d9e17a4349889d113620b43c594ab238e06ec18b934694bb251c5fb86e30d9e0b2c50f95f321f60c5c9a389658b422d2c5fb86e30d9e0c5c5bc49478b462d3c2d08b4b12ca2d443bc8b530bd6251c52e49658b462d3c2d08b4b0bd2259452eca7119f60cd41ba863f0c920aac672827d150925962d18947a156251a19ac5a3066a2d3c4b189650b422d2c52e877b0ef22d145a885e917ea2dd40dd943f0a2252cc5a14bf5866a29743bc877b168a258c4b28739273629c41cd83a5213a34f464c4a5d8b420cd42d18b5314ba4fdc538ca71128f16845a58bf70c921b8c31b86cf128d2de68d88ad294e325945fb8e47278129762d18335169e1c0c2d08b4b0bd61bc44b1896517ee350c688839b073a2dd469a8cfb196606ec10980db295650fc8d688b50e4a4bc42b58b1f06da08e24a3c26f062e287caa48ad29283168c2d3821b03f924ae52e8c90920700f42d385a5013603f401847898a4a144492d45ed8b46169c2e7c21f03f90cd62e78903125634545fb8cff128e0cd42f691c125e117b65fb85ed19fe251c4a192f08bdb1b8c67f85a30d9e0c5c18c90ab14e10cd65fb86e30d9e1e24637833524c20c6219ac39b19d60cd406880d7185e4bfc605433597ee33fc19a878918de0e6c67582130b422c3432d86f115c217b43f7956f058517b65fb8cff073633ac109926118a604f44a289410b4220143d785ed0f2a0d1c69a83e90e4245dc089808501ee04a22f6c941161a17b43ca4789866a2fdc67f86e30b42168c2d386cf008e0c9c09b8cd503fa080415190a72156080c10f8c2f19d60c5c69a80d112822c343c485ed23ed0cd65fb8cff128e168c2d3833516f2335410082a3214e42ac6178ceb197e50249ce8c0b04aa023c9ab4b7997ee33fc17a85a10b4e0c9c6378b79025202140a381e127cd2de617a8bf719fe16842d185a70b4a03ec9f393c103c234d404485cb07c234724a3c04f00a2494a495c92b0b9e18fc32486370b462de46388bf50596251c1374bf594e60db4af08a8a96f31b8c8cd92292bc12dd65fb8d4307365632495c5cf17ee1b8c367831712561be63678bf70dc60c5c5ba95f316f2168c3678bf70dc60c5c85586f90c7e192497893391516447c04d82ac96f7319c64185cb18e92de63678bf70dc60c5c5ba95f30b4642ac18c86f90c7e19241ac80fd223e026c15683932bd92dd63678bf70dc60c5c0dd86490c6e27bc56182729627514c3594ac38dc61be4367940493df16842d182b505960b6455f8ac32c16196ca4789ee9257168c855863f0c9216842d38073009a24ac0ef82cb055929769da8c8a93df535ca5549038b46173c5608bf70dc61b3c4818cff13de297418c937114e349849294a5d8b4629742d08bf50b4e078c8d88b1293df168c31f86490c6e0b2c1378273128f42acab949038b461b8c9148b6913da27bc5fb86490c6e1b3c1b7836d14ba2c4c165941890ff070c65d45cfa17a168c2d38279040216849d6867b03d6335c1cd839d1916240c5bb95430de206ec43f8b790ef21df45bd8b7514e215ac2e7490399aa333c4a38d251806095c4814d2599aa2fdc66886e30b42169c3678d2502da0c640f18a1904a632da4a3c64917ee334431b824f27de09cc6928bf70d9e251c0b6924c9a4b05b469253ada17a168c4f789ed25e22da2929cc6f064e335287dc6490dc6494a85ed0fb06b2168c2d38279040207ac85e50fba75a168c2d38279040216845fa865b20e22c4cb0785a321f5583e2d189ef17ee339466b839b1c8d550e5fb86490dc618dc3678cd504de0c5c8cd53adaa861de49d650bd8726335a5fbd6030732584cb0790bd06ee2fdc66b50bda17a18fc1d086492c060e6415585a10b46582c5608abf2c2b1de42f58ac4ac1f42f43718649073241a42d085a316ee2da42f58cef8bd22dec3bc8b7897ef584c3718649073241a431f83a12c060aac2d18bf72c2234541cc85a30c7e0e84324960305561b8c8348bf72c265844677827f186207acb07863706de29749f88272ac2742f42d085a316962d3c2f585e916a61de45a8561186ee583a5fbd0bd0c7e0e84324960307320aac2d085a32c162b0455f87790bd62fdab07cb6903d62a2a85ec649073218fc1d09603055642f46728cfb1a8609f454283292c1b4814641560b8b42168c5608ac30bd22afa5fbcbf716a607ac5625609ac123542b03d60719414b7e96f83fd07f6357296fd2df1ae1) (ReplayFast.packedGroup 6 0x168c1ca8a9321b63282549c2c50f4e2b92519ca3306de2d6a1cac2c5072a2a4c5bb461982e605d430c4a9397ea1e9c1e6863f016e19242d1839d1a722a4c4a0960919ba0acc1418a94952734e46b480b70c7e19242d086370b461acc67a82af05022a4c54a85e9152d1e5e099879688d316842d1846896ef32943d3c407277911a635791c4872b0b141f6839516ee32ac5fa845d290632cc65480d3008a10e45ff8033011e02a43d087a7289220e464884690742500a5fac5a10b4a51a25bccd6b093631f23aac36f0ea92dde22e8ae582d205ac30c4395879a11741f682c50a1e0e540b4861894172b541b78a0a872b0e545724b758d1a185a572c50f08ba1866323863708890e5602083948bdb1b5c370876b0aaa15642be84c4872b2244631816d188e117406985a70b4a17b49ca83950a221814a9a84668bdb16842d1807500e601442f689852c0e1ce430c4395992a2244631897f25e22d641b7836d031228c4572839519312d162d190da8a7f435c29f45ad8de2196c2d64ac39aae2b0c24b849918e92b0e6a9849d18f522460278103112117b66528ca9009e014c4818c6323423282162c2c518aa49842f649038dae1b8443fc04f00a613122f6cc7310fe0b1462a85ed0c8e18dc0b9844690ff0b1462a81750bdb17b464e47db809a4a623d8c40d27d51ebe20684f48bdb0b1462a817d061230ca1f1c7db100d0e5e3558612872b0e645614309809a240a163c5a30b4a46a2162c2c5058e340c0868213041e33c44a38cc0858b0c241638d03027a0b1463980f9072a044c1cb80f9008e351c1638d03027a00d42d185a50f561ec43db914d07d24f8c1f68d4507c6124c09283270bda3362162c3091a8e0b1c681813d006a013c3d7887f0f622d145bb8c33008a1e443e782c519820bec08980f7002207144488b75181d22462d385a500762242162c3091a8e2d143d782c716ee30cc08686e30d9e0c64163810d128e33c40228d03027a00d42d085a7063e4f040f18cd91a9e093c1624b77809e2ddc660803f241d2dde43f87b116ee33c41848d47168a1ebc02782c71a0604f401a82fb02260014008920f0f2200ec3e78c0f04aa07125bbc04f058e340c09e810d128e330417d811301ee483c03c8128968b037c06e8cf1074a327243fc309072e21fa4f7c21b11730a54896487f8612351c3d782c71a0604f401a86d70c7e18dc367914d009601240228d4519b230cc43f8089080610148968d491a9e1d0414a872319e21acc3478bd490ff00d41848d470f5e0b1c681813d229a012cb008d448f5f0fa41fc83ed13de35221cac2c70f5e340a184c309193a191c31b83950fdf05ac2234395861205a464e43098612033c43f4309858e340c1ca83090f5f0be468c43958b42168c10182170426353c67886af081e185a184c3091a6e0e543f787af07360b1c08686e30d9e0c6c6608cf1117234641298a0c9173192431b826e8f5f0b1c08685a10b4e251c67887af03c60c7c12788b919b20b0c13c827f018e30ca3d7c2c7021a54821cac2c71a0604f43d78114858f0e541638c9d073234dc184c18310fd0b1e1848cf1072a0b1c8c481691a32303c12b80d7014e023c43fd44b18650c2616387ad0b42169c1848c0f007602549678cc11a320bf40b48c9d0276044c07b80f9223e013c6394309858e4624184887f1866023c053824f2be62dd4660487f861221fc1638b4519820e7c64e813b0f3a2dd612c8d1886130354184487f85ea4e8c43f4a5d8532031a43fccc105fa34621cac87f19e2580c66c803500920e5c1038a5d193a04ec1ca827f18662d4613c91f8872b351c5bb839523ed297643f8cf1058e0e5c8c486470c6e2974a448c0e94bb02ac2d085a7049e095497a8cc090ff0b1c3e7960319b20e5c8c4887f186629c4607808f014e093caf98a5d198129c632386372bf921fe16383970f5a01345a28cc110fe327409d8a710076024c88f80f71a322d2e17e811294e3580c66c82c70f9e0e5c5a28a7119812d160268227058e16842d3803f2746077c96782f5049e303c3ce8133241e31ca43fc2c70f9e580c66c8cc110fe29c66078a5d9a32096496843979a8e036406e8c0f10fe32721cac3e907290b1eb0182c686130e7c64e42c799b20b1c639813314e2012401a83090106032c3c8839501ce03c45a243958b42168c5a88d4686130b1c639863f0c920e841848c3316960aac063430983122d2c69b42c7858e34dc184839519e10c261638d370612036c1cb430999b2081c1638d37009200d41848a5d16ea1e4252eca5d0e76353a184c2c71a6e336402480350b42168c5ba879107d229741848d4e96eb04ec1cbc39719392d461fc93e31a921cfc18442c799b22d4466c87ed074233c41038b751a8e037c1638b778b42168c346868f1a9e1cec3094b7599b20e846788207009200d42d190ad1a9e29745bb879101b62dd25bbc13b16eb0e8c64e4b5184fa0e846784a71840e082c6788a711a9d2d2e8ec8397168b30cc0be8c9c95830124105879094e316842d1873b27ed29761f4960507e227beaae8d44928f1b8c367831925ed043e07c810e913b0fa4afa93e290ff191c31b9488905b033c06d8c288df317ac2f48bd48cf714b48b24335866a19ec4a386f906ea192431b837907062a2c44e882d059609ba416c33506ea1be44a3867b0706))) (q (q (ReplayFast.packedGroup 6 0xe8467a4113816e02ec00582c50b5a10b496f8a150612050c08980350f22462416285ad085a285405b856f1aca156c02086d70dc210e460887370a0e30dc026920f098a1542089c0b7017615bc16285ad085a22e205dc2c50b5a10b405b81130b5a0b1421692df001602ec50a87f1061202dc0a1833316162c3c26d806d10722c440b78c56962310b40b78c5908da113c3478c1b23c63132587c43905892c2e2d682c5085a4b7c0058a15061202dc0a180350f2a2a4e3e4819f016d1fc618480b702860ccc162842d00824ef403a843927c2136c3c8806d231220e42338d51182202a439b90a5186e126c9078c7689b700d401b80330fe22ff2184d60316f1044e21c93e081770b142d190db016e0b142d6842d1ad203740a192df1ab6012c0528c1900661e448c493bd010602a439b808d018a3112052c2c5087216b2005c2c50b5a02ec00580a508723062052c2c50b5a02ec00586d70d9e1d0405b842d0872304c6088c070e4615bc05240bb8c92168431b85a30b4e080c05d82170422082c65d8cd12186077a05dc2030b46169c688820903fa3392005c113016e2c2c16285ad085a4b7c00580b701aa00cc16285a1271602ec6ad400b858a16b4216800b022602dc06a803316164b7c5a280bb1a09002e08980b701aa00cc36b86cf0e822c2c16285ad0b42002c26d8c5d2716354c25187a1061122e60b78c5889b71c8c052c51b1785002e08980b7014a1b5c367874116160b142d6842d25be2d1400587232bd22f0a005c00b1aa5044e05b8b0b058a16b421692df0b424f6445c93d309b6342c005938b1aa5002e10b80b701aa00cc162804b09461e8401987910f5a16842d393bd011202a4843800b049e044c0ef949689b702dc16285ad085a4f646b2855b01aa00cc58592df0ade341c39182170a0e28546a8804b00da212426d84930aa128565a282c4917305bc2d648458b42168c8bb95810c2d0c2639b830918751fc660093db180d1e9e1fc846722fa13622d6c2c50b421694a3485ac8587067c3f882c28b5b0b143d385ac8c33036c06a8c048b5b02dc1628d6125be2c54588884511722fdc2d68c3b18462c3c54945ad816e0b1402086370b4e16942d6814327ea04d463d80fb009e028c01845ad97ee02dc1628b151622211445c85ad25be18641088215074232e230cc2c5162a2c4430c8045016e35848ca46198c3205b450a4bf7816e21142d68c4502fa5832549c143006e2a4a5bcc04b0092336a5a5cb791aa92116323863725fe11122d6c5ad10892c5604493bc9623191c2d085a720ce077a587c04b168a30d2585c143160705046854845908a191c31b92b8952708448ca4a15806e00cc6004a0b840644b48d74845816e358416286470b42169c9fa9067277a4e2c03a808903be502437186cf063618dc16280a30082447c07b864720ce02dc45c92f1288a4e2442248b981ba501a422cc1b18ae314c62c844f1415186601a8037189116b616293bd25fe510209fcbbf0bd62ef205bc2c5027e02dc2d6863f0c92168c2d393bd011251049f883a5073a4e9a2d6c13f058a10b4a41850f108a1b5c31f85a10c6e169c367817702ea4ef404483a507465484359874103c250241ca8cfb1832344469a8ccd04ae16b463043958b462c2c1ca86f90be62c3a05bc845027e02dc16286191172520c2168c3b1836311436b863f0dc618dc36783a5074630bc18c86b318561d0417c93ca91731b5c37088b90b2a164c2c28c37168a30ec62084bf279e30d245cc619188a22e461e8c1b0c9216842d383a5074654846178c2920da30ac0f182f91846094c5088511142522e602085a30b4e16949ca8163185e01440298c27186a172c1d1952112e118663d38618908b2fd4162413f816e0b142d085a5184251a409f45ad8c921b8c2d086370d9e06ec17d831b04e216b450a413f8f4e0c246598ca507f6311c4228bff01b22a4c45c813d027e3244a518ca8917322e464289ef191606ac6598211006e01044f78c8b01ca013404d920f18c64c3c54bc32914ba3262549cca5108a2ffc06c8c4719660fec45c8c8504220134020863f0c9218dca0186b32bba09c447d920f18c604cc8434845988e211409f8a92908b01342d285a70082024c01880f7188e329465988b9190a168442280df191e27bc64581ab27e209e458181130f561e6c9818a9696070e849cf4ac1993232144f78c8b035603dc04980e1188e318c19492c3192a1eac5a54845996622e46428211006e32941fd8ac1229a214c3ca88450872520c65583fb0b42168c654856908da4ffc26f4ac18b42012c54bd38b19412a4ea418ca8917332cc45c8c91042e1e9c65283fb0dae16842d386cf290632a43a081450e462a4c96795f317fe093c9c580d91942012c8434a938c7e18dca0186b317a922e665987a7194a16842d3822327464f6c0ef82f5188e520c654813f152610e401a824f07f6192431b8bff04e603643ce8ac11172322a549c64720cd29be11590ce872b168c58a8b0a816f0b141ca8a93034e0b149de84070b46436c2d285a128d22a5c0449483016e186436b863f0c6e1b3c1d187411f9a18fc32485a10b46169c1d2839d2a420abc0f0940916161be45878b1114de2c0c2308b778cea2d6e32a950e95cb081c12b827f26ad2a5e6b4844f1ab52a4e2d190db1942113c5bb4395858a) (ReplayFast.packedGroup 6 0x23ec47b88c110d226cc2f38951290a24c247dc03f008224b44cf48f780ae197c4d986eb007e010483a874f06de23ec496805720ea24c2406c0570cbe005c4d986eb0e0200f401f880d119e2334434878b20ea1d3c1b788fb11ee1c9c19983151261203602b865f002e26cc375803f008244bc40690750e9e0dbc47d892b125b199c862492b802e015c83a8387125923ee49b927712dd20364d9880d11ee267a406c01713661c04ac7880c91ef00fc02085e70bde170c33089aa901b230443488c31106005c4d9912f0dd61c04393889f0646253202bc05711dd016601e803b00b11fce15790e705510bfe19b82e305fd1b1e02391ea8c2f070ca1f45db8a5a4b4a202c5ef13ad09c612b8f7084d3133c3828728848f195c3a941c5a2b618c436340199e020bf47944017802e1dc44db4017936e07144d9896912f2005c4a882e70eea26641c787730f9a26ac4d286eb048e19cc23085ef254e43fa00bc019002e059403b803b008201f42a4880d0a0e505c21e42678cce5502123c03b007e0dbc73388ee838b07144db41fb8cb6197c47a41c5872249dc0e2816b24e601e400c812900f60d5c4a889b3126223bc19b83711d863fbc0bf8f28838b01dc01e803b02f647648ba4059834e05ea02bc2cb2a0101562a1854512f9002629e854512fd001e02480450fe63ac46f080070012015c6ca80590cc6199c86580551d4e3bf402d8ec104aa23ec47b81c50b563bcc2178ee880b70394abb40598cd6001a02bc009008a4fc46f04055843e10142ec861680133b640248eb1008a378414a8ec10012001c0248eb1049e094c7538667219500260228de100923ac414a8ec104f2000c02d935725fe3652003c0451bc2012475887f3190231fc003808301ca039c7798009053e0a8c1528ee50ca2509c8eb8efd0d661f340e28b31070e27c2004c0451bc2001c0738ef301c236540728ec10102012475887f303f207fc10c81b30bb6176475382711dfa1acc12a81c511f5001e0228de100923ac43f98c81048e07ea002c0550012001c002800300ae0bf402c9320838b07143478ec083f7030c0148027013a027c86681fb07c1091e0228de100923ac46408c7f048e03120e2c0491d6201146f08c7f19021fcc495868d00923ac40228de1052a086c07282df038a0e8476641c584d236540228de1049e000c02b805b2646012475887f3000e320463f892b049e099c76c8ea705ee0712495c295281e176c45f47db806601149e346198d1e0fec8fb4277846e2b5a008c01102da09da276ca0d06da288a13bc011052605a413b8c8f01a24bfc610427785263254623801100160eec37185a10b4e1b3c9678277190a0c742768c208b5b16ac9f444ed85fa034c5778ca5072e54ca13bc5a700221684967829300c2018c065827702d2031c14c8ac084ef00ec2d385a50fb5004614980610016186406b8277142a1fbc163801119e6323c63485ad02ea313407c85b8802318640668293019624ac0088941073e318c6108a97191500464958619019a0a4c00889ef073e3082008c92b142a0e5c13b87ef058e0a4c030806500c6002c52e839f1952322cb038ca10756126c1ec84ed106a0044a114a5d92560a4c1cf8c62925728541cb82770fde0b1c149894112560e9436b86cf0e8232442d18ca91966581c3918b4c925725041d2892a8fdf1b5c37087ef0989285650a861884ef186413b8a1581b20a4c65280d7074a33d213bca150196103452e847b0ef209da538c00b077616acaa693ab064e319252ec40d142a186406b82930196323c358847a942b22e400583bb0c8e18dc2c584469173002c1dd882d8c8e18dc22147ef88024f0a30cc29317fe002c1dd86470c6e1fba2d6c00b07760b163238637088d0a4e06a80cf05264f84a258bfa85270a4c00583bb14e10a4e2d382c5019e168c97f85ad05262244618817f183916b606792ff0b5a11a461a800b058a0e5c62285a70b424b3c61185ab184e172c1d08c3b188a1b5c2d085a30d9e1d04615872317e516b606792ff08d230d400582c5072e31142d385a1259e308c2d5803b0196168c20685ad183a250461385cb13b245ec6158327168d16b6206800b019e4bfc2348c3507560b141cb8c450b4e16849678c230b5600ec065804f029a45ec0458c2b0436309c2e584db10564d6a26dc1ab00ca018c3ee87d5104a07c4a0d83370bf511a62d185a517c10e5e2078468858b186497f882c8227080c10a8211022508e62d085a3072d02ee06d819e816f0fb48a640a5822a1eb4a224067864e08e2005c2c529060b145fa800b0176019c6b8820b2c06337a033c2c50b5a10e405d80a50416136c00582c50b5a10b405b88b919ba15bc03348b9ac06002a089c6490b4218dc2d395d31971019e0338063040616842d396031896300c8d793a303be0bd412788b8814b136c05d806700c6080c00582c50b5a10b405b85a10b4e4f6463081132746077c17a824f014a306445cc79d28891fc60728a5c89b702ec00593db0227580c8d740bb8b5a05bc05d8a151aa6044c05b82c50b5a10b46ae80dd1ae24fd462e803509462a4a089c2c50b424e2c16293bd058a16b421692df01760294609800b0666136c18480b71aba03742d085a7011205bc9fa8791231202ac12781df198a096469040bb80160b142d6842d016e02ec2b7811301b6)) (q (ReplayFast.packedGroup 6 0x219e026804f0ada1c4671c817d1de51ba6029804d1eae37d42278f4e8d2715a47ab466180a60134823465384660dbc87e874e8c03040c9b080c68637004c18d44bb829604a409684bb262101a61fa806886a7005c1a945c5802e51422dfc03301b21e4a281c6eb1771101637586f315e90efe43487fd0e0e0cdca42832b0bce53e21cfc28104fe3eba1b5ce131c0a09f471543178cca09cc136864503762c4a133c2cb25420aa4871910083f72f3432e824f06b2551c1b5823305ca22ec84a836080fb005c36f916d227901ee171833711d101e6009831680ef0fd41df4041902a45a443088c70a06188c3a9403f84da09cc0d781e0807b005c40790668077005c02791a6803700a420e80a32762111a00bc6e90026005c170956a802f00fc378865b002e01dc01d801b120e08d4486801b00ee01041b7893711c9006e03b803d06de006a01ec041126e23ba01dc0770082143c03c836f007a00ec477817b073e540203cc077007e471c45d909500f1006e03b803f238e22ec84a807d118221a4020833300f6005c00d81f90de22284383891d0e4d01f647e8017124222844af4079802e2544450891080ef23ec4b440419c021ba201fc8fb007e1ba44b7801304cd00fe37485bf002e01e403b803d0076006c01f804100f601f430081fb247e278ca8081f912ae0c5444a82b506ee0ccc1a6949113ba542c33a871113ad07ee30086e90b7e01e403b803f008201ec03e81fb080a43144f188f506de255c450881322d221dc463942b13c21dbc4ee867505721712202c6e90026101413388f4880b07ec37491b90809171637480130b7e01e403b807b00fa224c3b889e2880b0dbc3008017003601ec0fc8653113610143308377114245a4463874f0dd617144f0466192ae19844ad44058dd2004c2df807900ee01ec03e868d0cea0ae434988930bce278c4f0950b0809194e83b878b11421d3c375895e8c031ba4009801704ce246a0fdc6e9007e010432990c503f5171601f80410dd2004c2e285e7218a198435d86eb10ce2f5440986011106256c8e489e691f723ec37449019bee09fc78b48fda3721ba23adc6f306da5722374c9011356250c03b807d120224b43ba847b0ee224c400b803b007e0104339894d12422f0c379865708c210f428789490e9a179c461875b10ee278434a91cf056a1ba447e494d925a195c4a685e71202005c00d807b0eb610140fc950a929b24c4377894300ee01f4480892d0eea11ec01d8041087a2526287874d118621dc8308998928701dc03e8901125a1dd423d8771126200ec020898713161bcc32b843d0a1e1d344608869128652144a649438bce17cc3ad8982926f00ec01f83a104d91ba633586e8925b16fc4db492b8de656fa493c6572af11ffe0c181891d191c4638887fe923b16fc00b89270bce17aca85891c92170c947d949018ef226cc2df89010ee6250a480c773007600fc44a85bf12162402486c37d2a79242e2df8371002e249c03c8077003600fc03d807d03f2258c1ab83371eea3e740e181eb13c624344f648e3846a4302202c8e3080923de33a950c91d31bd494e48e38be617ac4f34893807e0104aa085c50ca652c23adc03f0082546a374d525088516fe374875b1126238c2df9159057223dc4a445bf91c6224c3748017121616fc48348e3802e244444989510dd21d6c338803b007e0e1447b9475056a09b4474823711c623f2374c6e90de2099c4cf48f78eb6195c338803b008244cc1c288d12b5e21dc28794c50d29224e00b89110eb6224c47d88ef0cae19c44a889310e1a0e1449b4893807600fc11f937c8f7f0dfc4c8475b925a23dc4d588ef0eb6005c01d803f12220dfc44989688eb7198c00b803f00821d6c32d8911133e170c49585e7134a44bc4688883239225423adc931007600fc37989730eb623343c5874d0a1e540c3df4973802e1c0438489b30eee24444bc8999134a41c48d185a30d0625a4a50899491ef24b447b8972932308d492e48f7807a00ec01f8895062a23dc4724973925a00f401f895b062a23de1a688f6925b25cc49646c186de1b024b9c013002e2444133899f0de223ec8ac8968926f1bccad9492d926e005c4989075117618544d9892d122124de3bc89aa921b1984495475b802e559c3ad867d121924b638095a091c700f401f91b511c524ae01f8041237923ee00991b691ef004c01e803b007e23dc11b908b11d222544b948f7807600fc5ea889511f92036338838724611e5e84a86150a6241ca398ce591d0615bc742462b91a221dc23145bf8e1a18aa02cc6710d25015e0238796802f015c406801700f201dc01f804100f601f44a8899f0b7e1bdc39889ab0b8a171c85486570ce2179c31a863d0cd223bc02c893120ea0dc437988c32b8a21dc1ba915c80b346e4406405780ae016447d850f245d015e00b895111ee254447d88cd20ee015c00b916720ea25a493b893091ef1c3449588f70eb124ae4cc852d12f123ee45d8615002e254438688fb070e1d6a47dc01711ef19f44bc480d802e26cc3758057101a254411b896924ee24c483a837103860cdc1719486901b267c47d88f71176185446088690ffa203400b89b30dd600fc020892b0b8a170c36586d10c6a19843808951134a24c44d585df066e0b8cad181e70e52147419784cb023e126426189909257) (q (ReplayFast.packedGroup 6 0x16ac2218c8702f2352269dc567030e34ea6a7c64b0c7232c46a0844303064fc46214ccb8ab6130c6a283a10d9a18e4208840921120fa4044864b0dbe46745ed804b1962359c6a68d7b01ba15b401c83ab1aea343c0a0821700da207c221935b02f202d46658d49863207926a2c4c30dba1b542ad84bf17b632c46b3856f1add34ae3a287430b75130e26187450e86156c29f84c31a92156c6a28d2b1ade15a40b58d749a8b35143258639087d3516325863902ee110a695c1552875130e261816b0c721d143a3810301460592261c3a51a8a156c695817702ea1b7436a84c30992353c3a186df0c9a18e43a38273073a0e8c18c8d5123361dfc29887211a82320460b8cf91a1e317c19293b69a8b05a46a24d518806156c3bc84f69a5735240b58d310abe34aa6a7c6dd0daa05240aa84c29a93359c2988d671a8f1d143a188b18a4a22c26a2c639231534f6009830b0dcd34e669c8d3d042a081c7d24d3d9a723e4c1058fc69a73082410b82131f3534de17c82fd1eed34960a094e68183011422783ed018107e610d81f89a43363c17c8db09a3b36ec6ce856f1b7125be178896e9a333d14714817d1dc1345638f84c49a174d4ca424d0586760cb409c8728930f062c78a485f930e382c6c182591bf10ee61dc8a5c8d87197c11884150d021b0c445885f118646ec35c92948d871b0c35b90ee8bb7176c882929489fb4f9427e4d0381d6495a387c36f0466197c387835a8b8b2664888415382a603c42e2466984761684334865080fb1b8c03e46c184661b0267fc65f24bd33d6119836f212133ce9429132851748fc94491f50516102c1a589b284c7098c678c1af03b933be01a93de99bf103c98648bf852a22fa3ddc49b01f21eea66ec0852b71336650682b914cd27de4fb8cd883fb06d40fe4cdb9bde3c4413f8f1e8a6b2aac29a8ab099b327e451644df87f2137a66bc0e501152bfe028821f01152bee847921095f319d4339866f1529148e57d85230a522be257dcaff0a6a2bea57ecb051602147c57e4271a6f609c412982591b5d09c61388da299ab085c0a0914b068d333e1c38a189983096465dc5ab147932de041808905bd261e4c38dfb04aa36120fdcaf7148a07ec5b745bb8a6216ea58fc387071229824fbc9f7196d2a2e1c1837d07122c7a53aca8b070e29d24a2c93d268625125c7c52f0a562e3a5c6c531171914fe8c9853e97df022404284ee8a7f14fc2dd8bee93f30e244fc4a638712298a65bca1f06ee28124fbc37f06f627da3f4c6f306da1fa264ec531242131fe7c08fef05f639da63dc38120d531de1c08531224131d617581de98e706ac10281c7262a1812638c0c9018e009c04081f88843084c8ca441f883e108245ec573117a1d4a634c21521b9319673e82fb1f0d317619b87070e51316625384c698af3c2c1938e8c98ab0ddc3ad4adb94220dbc56d4c4d847a451a625c3b107952ae655c837b070a298a289c23b0a25310603c82eb03f130f607c93fa91fb0db447e4c3b8cd2478230cc2150c3130de0a8943a9867088403c4c31894e153a615c2b929a130a60799399241611ea613c0b52a06419a611c4190771303e3958c0e983b199c3a386512222092c8df8030983700cc01b8039006a39846c684391cb9097632c825c93631dec4d84c1181d60b7a607c1012995301e2a1909e98071dec5fec0e323b10976019803704b92fee103832717ef0be49844017802e483a5fac01725e1108600b842081d3005c074446f802e11ba5f9c0172a0d2f8600b954e968b005cae74b15802e52a2589c0172aa52c4600b9516961f005ca64443b802e10ea407c017101d2c2e00b94a695bf005ca4c4ac1802e460a54bc01728f12a4e00b946c94bb005c9994a15802e45ea4f8c0171fad27b600b909c93cf005c99a49e3802e4b624f0c0172579277600b91dc93af005c8e849b7802e477a4d9c01723550ede00b83b689d3005c27449ab802e46124d2c01722d9267e00b91789333005c8914995802e447a4c8c017216100c600b80308117005c045498b868e20242df498784ae094c6c049838e8655c24bcc017081a45aa071c0e501c5197632e95de816f012c05b46538cbe194a3adc2e50eb525ce174929292df1b9486940bd806e02f22ddc55b0b75211620788448eab197c3aa49698dd64d92486c6ed1219258e174807880b70a5402d400584b200120f6c20503d9257e1c78ade92b7198ca064957802649324a8c013246525360099338863b004c18e431980260c6237ec0130df9001e02380069297153497d44838cc6120a4a4c0132411250e0099202926f199c87849318c8656f2496c6ef2915248600994ae90f31bd443c491d8712574248dc6ef255d24463809492921b1c04a4a431180720c42484c017082208a48c24907802e4b3c04a81712b9d02de06e80b691fb1e2c83b82e5265618941ad48fb8e3e549a47ac511132d002600489ba91df060c0c48e9691d303e409985b8801325ec4ce88e9001223d430488ee91eb0e1c1c0894a91df25ac29690c711e523a60b1800891cb050c0a087289143126c6d4489380a6013c2449438801315544dd80091339219e776844f1de519860c1817f1bc10026004805300a20134330804d009e25fc2888e3d1df205f40c48f61073a40d2330c66110ce1ba41d2839d055240941c383891211) (ReplayFast.packedGroup 6 0x10f4014841d20b90ee69d4850b077120b6741817910593a2e7ea8f1b03023ada741c6370c8e10fa63ac31918ea0c5273cc2831f2d39c652e831899331dc43ba84c6981b303464c43b982c214241dc86e69677168c6578c911942318c6459607093a0c9c59d47b3808e1eca733c08300fe13ca72fc4090762515a6c4d4a51c0135fe6bf8d891ed608447e34dc59b8a3d526f1c15706ad2d260448f40968f378c5a385ef169139761148cd6873f0e7c1b54e558282437a729c21b03f909d631b864904e9393e31d926290533d946cf8f5910523d426a0c6352b29321e6438d409c3f19ac2224b9f8ce22e7a2ebc5d726752c2676a8e1f0312402a50bc36f142d175e25387cc88f311e475b426b84d6175a583c68d161217cc5834e4986da28aa00cc0191c9e394c17b8e549c0739247018e7905f63e0a726c9b3074d392670182f905ee397a723c5670ada408a722c187030a389a721c6f321fd380e7bc8e7105fa3fc26cdc04b00920114701482990523a7a656ccad1b3538a60bf817d1c4d1ece02587b29a83350472181371ca538662a681649c0b18d4af24a5b8be6296a0ffc20303fe34e2414c49d105137467028dd09aff36246bf4e05826a050475a868f1d9d32b606d8cac9b3732b406f80d71b35380601494f29bc717a42f98b4c99f739040c08de299d705fc77c4cb9aa66577451e4c05801609b46028ceb19f6330465c4df99bee3a7c0c48f4a9bdf37bc7fb8edf064e3eb26f7cdef1d8e0c8c7564def864a0ca47cf4ddb864a0ca47d04dd9864a0ca47864dd1826a05047634dc59e461a3c7b14d5d808e3572477cddb11de3b7a6dcc0dd07f646526bdc03901ba35ea6afc0471abd1b3606d86cc9b5b0c8c7454d8f97b61b32161c0db0585321e09d8c8699473a5c6518dee97b7037c5ed4d8d84522bf2413c3f70b56209c3db4d89842a08341098d811efd361601c87950f4202a400792129aff36046bf4d83814200c26c0c203271a34e26bfc20f042e3dca6bdc3f3232935d61298a3c9ad33c643478f329acf084c6b2c2f918b5358e01b85ab07ee4eba6b0c15f0061357e02580491d55357602480451b993566028821b0115355e6ab8ea105fa3b0a00cc01905f20bec7814d5785f20bec7514d519c3205fc6e84827904e1e826a7c5670ade3faa413c8270785353631e82430476232a6a4c03527b9351e013802b02c9351610494249a8304f409d81331d1d335e0268cd69a7708247854d2b834a11ea684c3791509338e0ea83490629332e0d281a726e932ee1108227062932d6009834f0e8132b665680d501ba36b2656cd9701b23c7a653cca7196a32b264fcc9f1bdd32d606c80d31afd32b66cd80cd1bdd329e06a80dd019e3622651c18b1ead327e4778f42992f05f40c08e14990f050409a8e4481c30134070808a8d9b4b8c9708e0e8d331a64aa88fe88d3315bc2b58fe489871b342618dbe8d2f3794746818b1e49187e34c861f0d2d259632b86eb12c922f628888bc98f30c9ca124c5f8426316e09e9305068d2f6e0688dee95fb186c95a808a87db0fb48224a3383fa42ac18e49e593ca15b42b7905893cb414c2b5904e9013126c8cf47b784aa02aa3d9c0451bb11eae12a8cba8f2706140be8efc8def06140be8e4c8dbb05f46ca46d5869a1dfa366c17d03063922320c17f1bc517f60be81831dcd17762d386370dc6232c18d41158276045486c80ba814b04ec052452387fa4fb2261c17f1b89000e8c48003014d113625c812e887325340944403827a4c1c08a430f8dee4222092c439024a0c3c2b3844d02de316a187c1250872359c62f856d02de35d2092c439061e156c09284c31ace15bc6b7873d08060e64640817f1a81130e2ad85650ace357c39e84030985049621c81251a1e159c6844125824a34ac09284391ace15bc2b68d6f1aea043436f83190a46496464045239a620be409d864d0c7230f40bf817d0f66350462188090fe205c467c8273182e095caf890ba824b10e409d830f0e861d1c24985231ace15bc6b784af190203e469893fb0f561edc0bf817d024a3504621832707260a8c67145238aca159c6af84af0987060463c44a38a462bf221cc4c3087232c2201c403095e053427a444d8ace15846b1430f861e10e62988d46861f11346a2864109861d0c36a855b1962359c6ac856d01ba012c1f68d750d9a0e846878141146617746bd82170dba1c843c984a30f0e17f43d0882f08c20e6c6a0830f02fe124c2788c80861f0fb418790a51a9a02a421c8c168f2700d40198c5f02f2305a2fec3ed00961e4c4f28825089e17f462185cb281e338a36ec6dd0daa13dca9f84c694671ab439c877e8d9b359c67c86cd1a1e1cf490046cd9ab20fb402586dd0daa1b34264814d09ee1c8439c8d7b146605bc62f4a338282084c06e87430e8e00d48708619070609e41c98d408d9b050406e82131ab20fb402586d50c82131c27787210e721de404281510bba35ec62f868f006a43848fb8bcf03d609e40ff8ce2889b351432084c30e8618e43a3855b0812104422686b30efe139439e919d17b6012c6588d671a9a35ec6878cf901ba00e40a0861904f2192e1c983a6889b351420884090112130c3a186dd0ab60e8466590970efe0e6c16c82d31a9e34ec366863921121b7c3258747194e328c64f8cb5192e157c2268cad1466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100439090910ad63cc474e8f4f1eca0c9424d821727210eb67f5856b1e490d9e80c830f036e3edc76f817b0a7e36ec1cd83ad071647e41b343ad81fa55b41b3d31f06a7095c34b430fa0321a4c187835306ce1e94043812c86cf4d9c9bc4353a03202cc0db853f061e47641d6430fa0321a4c21880b302da3b7c7db81b707320e6c278853f19be0d4c20083e50f4a1a0c2dd8ff106ce0c3a2ddcd6f0ad632c21a9d03d06a639647988f251eca1c8c6b3430f8d2602cc66f853f02da10c498f84351dbe4764abd8e0129ca1e4c2dd894d061e466c3bf905308e21c8c1ef8352a07b15842b583528b7716ecabd8d47129a1a5c0f1903984a637fe6ff8ea702fa3c1a791cfed1fd215947914dbb9b3a15ac6dd4fb7836e02d4939817b1f6e40641cd85bb21ea510c1d6cf63075a41aa80ec01b02c93ede05a817b01fa44ec7db906ca03306dc2a7437f86fe454a7dbc24102c93d8e845901894c7101c22346998d324b6c5318f1e9eb33d647b14cdb99b61a642b58fb704fe38d2531c5691e4118ae3159210943f287c1bc8a2c836f06dc5314f63a4fe2cc27acc387166127963798af68c97412c80e85690ad63d0a2d6c3f1207906e64f28f591ec615a47af41b782c250cc0dc83a1036d0eb67ee856b213906de0dc81b70aae564c3bf9399265d06e60ae81b7037205ec2ab94a51616564c3bf83ad029e1b5408e43ad8dca15ec997840f19be45cc03f811d00f206b40e9931d1c0a11220dcd097036e10c4059816d086a155cac9877f0da21b9484281b90f4a15ec66f920b03c906e6ac986e50efe421436c86d11dbe057420d85c70372021c85f840f02562e3c3a0839906a616b42b583ac86a73a1477a903911d2410a0dcc1632b261b943bf8b0b06a64cbc0dc84f102b106e657f81b90c9542760bf81831bb9425e836823d0aae2c2a848cf5d02fe3bd22d6cf071cb23d942d68f4ca11f0ae4554508ba11615942ae8f46a11740bc2b08f449a133be41948fbc94eb342453a4ab9963e2ae45695087826e3a62822caa7099e2a7277dc6f10de62bba71fcf631c7e05f477d41b782c606da7e9c24507163f4a0dbc1b714c507360e68078836f11c420d874502c2155c5c794a51dbe2c2cac986ab208a1a947ad81b70da21beca2b941502da0c748cd908713f20e6480c508787264de2826c36f06e22b5a7d5c65f1f55025e32880970df5412e80e90270ada3d12156c1f70559298e2ab869293f30e04531837113f1407681790290ade3d1a80bc6eb256d3d5631e82ac9e731c0499687268d271a4c79c4f3ba02e3d5276fcedf1e7540667a490310ad640d27adc2432bed0d4683b878b0e1d0d3e1a8834e9e77407479d856520453d5680e8f3b0ade406279ccf39209a15942b3904a9e733d6c7b085631ea91a4e84386929dbf3ce476f447788ee11c40455089835e41ce11088caa02f41cc2b5856d202d414611e8030a09b41442b790568d2741343498f5ca08b106c3328745161602d411e9044a10f15742b0855f1ea541362b5856d20993ce62ae85611e7141ce79c85691e6d3b7e79e856b203d389e2b68e2702fa3b7a835cdf503123a72352c69d0d49417611b8bd6a0b3159c2b69034a0a7290c8948b6c9987002c6b183111985411e23b80f4a08b111434e86509fef002c1dd80b505893fc621386a58d4a19426c1cd471c02040c6c14fe58cbe08cc3c74fdd9fba05fc0be8e2a9fbb3b8c0c18dde9faf3bcc0bf902a9b5f036c06a8dae9d5710247554fcd80160fdc1f58d5a9f8f14649d44b938a4a14bc5c94fad8de62bb21a7c34f01151d6e1be875a9f57196c51e4fa587123cca7d0c5ab08c93e7e32a93549f3b4754a144419888a1064a894f9b8cae45127c9c28f053619427a8d4e91ea23be40be8e3c9f0f195c91c82469f0710347bfc68d272d3de641783d89eef1a342bd401b815e006a7bad42d29d539ce92a8e728f6f035c3db4b8f8a622e3a63bc51118ed3dce29d95ca985719646154f718cae4182102c20526252f6e06d8bda98771064ac846118c2230ea00bc04d002d3ae633a92789b9f076ca5b41c58a4a071230cc0df0c312f8638f8be09623004c58849f18e8e27c2589c66b16250eb61d694e9030e060477147ff9d721ffc6e7817f1bc93dae1c4838114e93d460c081851bbd2e4698f82b91e650eb61d68f6091632e4429888b08c8337e42fe86409e833f7ca7b8f1c9e672a842888a9e9e2f1a343d24e519e3204f472841b3836606bc1164efd91ea26726c0c73928cd20865e18821178935fe6c08d7e9ddb3bb477e85cb1d613c4619283231d5d1cbe208872f09e53c361fd85fa8b5f4d042d74f038e724aca780d10f222e0162766c141026a3b32767cf651e4a1a3c7ab4ec79d8e037406d8fe69d8f3c9406f8f569ad335a47964ec381ba033c71c4e7b81b6033c70a4e7384320804175807886cb0d941c94e619cf639cc17b8e609d831ccc3bf4c3b83ae30ea756d3290d29325e32a8659147900b601683ca8f271e4ca8246978d2e325ca6e8ec09d57103421e4ea38a1252e2750d49f09213a7e1d884909d3705dca6a4d8f8cd609ca366c6cd1b1d3a5e1a680789cf308247d54df386de2da26c6c0eb1b190e7e03a807109e90dae1cf836b1cf23f7267dc17f0306374a5fdc0f917f5328e74d81891be520a6651868f10511e4e3c98cfa883b) (ReplayFast.packedGroup 6 0xb1c4489603002e2ffc6458c2127ae082c0668d84858f002c65483f50e421fbc63182c70f763282155c2ab02f60aac39d87a51fee088a3d2c77b219a0aac86288910fde1b8c18e82c70f4a1cec62989f9104e0c241499603235e330a4fcc6490dc63fdc514839920d1209e6bb856b1ae10aae1d0873b055605c400583bb0c92168431b8273044632e23d5c00b0b42302c65f87ab1a690aae1d0877b219a0a4c39d81710c7e192437185a10c6e09cc111831d180a0d54b0183990ee2465c83482ab066a1fbc28c88270aa627e463348278016302c65f88271a69323e1498c8f01ae2ffa866c00b07763a0c69fc00b0776191c31b81710885088e00583bb0c6e169c11188ca994b0a4c65280df191d31be1a688628f4b1e940054c678fa234fa629c0111a6a314c65f8c6f0422015a581cc67160632a261ac04b008a30d2862d3f52801430e6428c9517fe330465950c1962242feac0857b1089319e0a28143192109ae024804718cd025e13580969a77084c69d413f827e2f0a85ec4c7036d42ee2e589c093a32f0c4e885eb13a542e603a807322ed31ae6358c91026e318a635c135028231aa825c6eb209526460ac899095132a245984f69842e08241078f689d33050474c50b18e8a42e2843cc9f0d1e37e274cc137028a3a62788c0f1216538be79583271e1d385e70b8f288bfb38bc2fe8f4a86af021c044835686cf0d9c1b54de3a57e2f026a9c76b074d1e961f583f51aa50fb61fd83f907d91a663d28699210e3cba5a4cb491bc53b2e85f83e099e333c488681e4969f1c1c5a74e79842e39e26edcddb1e223b2a418c56b10612d36380870d169941e637284c4969f1c0c5a74139828a04e475a5043a5ce41e482149e38982014c4f14b4d8e122d32856c0e7216542a69358de2817b0bdc05e50a78ac63c82236c68f08d9429658782009e4f3c843918f268f4b050c3d2509d88c22d5284bd00d1fde1c8c8084e6f9bca1a3c6fb4e5b89ce13940454dad9b5a3a3a69bcd371cb60bdc7374abd8bde17cc55e508f87f24372845c3f909b941e62b285631e6d415e80f849b1db1414e9e48bd4a033101c695403f8cd600fa166c68504760b3480c4c5d899e3172825c5ef2b7e44647b85043a03615bc79e481788fe147c40b503d8dde3172811d08f1489127624b849d1dad16be32a85aea03319ac21582729f3317bc7cc50158dd656fa809c4730cc611127f8c68900f9182e5dc82371651097e32c82b90462097a156c243055907d60fa860b299d3fb637587249fbb1bac5b64fb7846e2c82769c7012acd126680a901309323b4a7d2c6f116cd0efe17183be9f33569c4388c2a9ec717bca424f2390e21a42789d50b03ce0cba77dc5ef12c93b7e06994cc9d471cf41d3437fa0f20dfa6ded169118e091a632cc651fe915767fd8ee5064e3ec2140c28105063e621d6cf230aba0eb26b9c21d14660d5a572c08f15c935be0858ea29a8b2e1c2678b7c99d73bec52b41dd8446077266dc08719b532be5b684cf16c12f9e17c83231a892e464ab8e011ce119a6334823b27492c4636786d70e8106be0d7947e875b0eb47f641cba13a072a215c433024a10aa56fc2d321e92b7637b8dc8836f2b740db8bf515be14fc2a98d2f1ae63fdc5f34adf836e2b7429f85531ae632bc2b58d6c95bb4ea40dbcadd036e1cde0b1853e836f2b742ab81b715be408c7b0905702862c440b694431b7a3be406a819f0f8e462439b80ab1c7a095c7f6817f0fe240d2588cf6116220e2c81a84f119d52c460bd93f109e23d4256fcadd02be058c2ab81b7162205b4a218adf24ee3ccc6b78edf263e03247ba8bc51f4a3b241cd86971722095c89f8b989dbf44ec5898d8b85ae24c26b7d27702c63ccc0af9473178a032498f929717622e047d29563226e08c420a80bf2a12234256fcadd1622510c0af815b02c61d1c2ab81b71ade362c1c592290db61b9404c931f074e454456f4d8b836e155c56e81631622510c6b7815f02b6047498f807f01862b7e56f8f748dbb367436e8d8a9d9338b4772817d1e9135be588816d15ba08fcac2815b227619ac9be82d7023a021c23d841903a252ea588c557036e05ec6b78b11203e3cf473e8ec9203603b427891d91ee93b260a180dd07f202940cf942f0f8e1f243d6918f0c0a137c76c833d26ce3fd26b7cadd02c6155c0db927712ae4d9c7998bc5174a2cac1c4812307323b92588cadd02c606dca70931f15bf0dc45764add95be14fc58881b715b92f9e98f836f16c92e6e0ea890496232b7c7008d47162202d43358a9302f6006c07e803096232b7c29f81b717352b7e0db8be70aae06dc4108d6f069a05745888ade9adf155c585823d1ade074487c4d6f816a55f4a10817a97cf2e3456e4b9b978a35bc5b24b8d971a2f9c2a08b9a9be317cc4a44dd18dda17cc33895a325d22344199887726960e9a651cfdd1946555a6ddc6f3101931ee6e8919495bb2d9451d836f18f528a656e837114512b7656e836f142531ee5b28c7b17891e3e37982e50f1d35be63d8b6506da2bb266dc07f08f51e9609c81451d1d1a660a081351d9116ee2f3862a86cf1a6466d856d0ad237c413f8f12861f1ac49cb41b7a03206dc278869328963d420dbc30f02f6510c18790190d263b7c7db81b706ce3d8c29f8dbb263e095c1d686b107424e649cb877f07d2)) (q (ReplayFast.packedGroup 6 0x240c00b90b900a6014402780030b4635dc6708d55169642ea089c23921990016002858f219900163be80050006191c2d086370b4a05b4a7a4005802e168c2d086130ab6002c862822d1ae243342c08d7908d2356c1d584970979000e0b580030a36005c038807509ee000c28d8d3f000a1dcc006c06f00ea11ea002c51b0006001448185070a9d001600b90b900a6014402786d70dc216842d1928f073e2b0c4e289bd137e27042f5940b2c0d000e0bb86d7001a146c00b863f000a1eec00140058d620012006c00302ea003400181770a36005c005803907761b5c37086490b4218dc2d385a5191e09cc45c87b10422044c9ed88cb03c6432c581820305ea0464018808d08d23f3425f8b790f22510c0bc879523121f240548b3b033e159460941138c9218dc13985a10446301413587ab17fe28f40898a3a842300342c84179801600e46bc8d0d0a4635b2089c00b28161594aa5400d82f2000e0b581710a3605dc00181130dae18fc00689470556211492582ab04ea005c00583bb0efe2b7c16986b12b3e282c44e93d708660c6c39f821082270e5c45c400d8742000a002d24b0efd000e00580390c92168431b858702e209cc6478309044630143d58bff147a00141fb811304de16ac3468c0118920b2409d87ed000645c2002cbff199a318460c9131041a001409d800d19dd08e600b823882ef05dc1d2816f055e05dc69f8397002e54844a386b1073650241ca8cb31a86512c0c18c44855f0e840bb426f802e16842d18a3d0df2296c52c417782de05da111c6490c6e09bc00583bb0b421e920bbc2230a360abc0bb8155002e0cd445c43098dc616842d384a303c50abe28d8309002e146c11182af02ae34fc19ac40d09ed088e28e851b17ea088c0bb86490c6e09cc0cc850f0dc616842d185a707460c640f1940915da164460287ab117211742b9886d10d61e2c30a85b90ee60cd48ab8a1716d116e62d08cea8b2318dc00b800b0776191c11c84428447146c00b8223055e0c2628387bc855f354c3bf42238b0e431431f86490b4218dc2d185a702e234fc1398c8f08d2512c1118309180a1eac1cc82af298e282c66186b28b0f005c11c8d3e845b005c2d085a3279a08b2251c223063110ce00580390526465218dcc95185e0614697422d802e16842d195b4802f0c6c00b822d01e210342c8831d8ef211ea18dc017045a03c4219831b063910ce1168595002d0c7666f8b1086370e8c00b426b842234ba116c9ef002e05dc45c4211801616846bc8c151982332200bc017045a0844037826b0d62163c9ba426b845a3084371826b00f216842d392cf117109ae1168c21002e1ce41088051063a014c7e6800b0072010c027801118d61e443d695bb00a6014402786e30b42168c4a3831b281224bc49d893f14e22dec6888d35187a3182108c0170ef608b4135821113dd0c7618e82170416334218ecd1104123392108c16f042109ae07986b126e9084600b8739184208b43908947281225048d78211188e316c64842118ef6308411689470dc60c6ca0490cd0422192400b90f917ea1ce400583bb058a22440088c6b128246bc135831d14521dc439f839b01e61c842c382cf018e2ae42618d651a010c760058cbf1ac634d2108cc21045a251c00b8739219a10cc079840d28121b8c18d872100162fd43b8839b0422139c6ac89d7018e2ae48cb93d7181a0fdc6a14211845a308400b87390ef64334219894705561b8c18d94090ee2146407985a30b4a56a45f784a30aa61fbc6648587042235e2116c6e3063a3084116831900f2002c1dd85a10b4e3fdc8bf811903be01cc4ca422d863a002c1dd82c502da0c742d085a7045a3fdc0f1422d80160eec61086cf002e1ce46bf8721045a311c6488d65192908b618e8c2100160eec36780170e7235fc3b88335074e0dd4a048c0b1d06163c16280ed0e4200e42d185a70b4a0a4c422917f112208b40f3805100623f1c07b92ed225e1c2433b888111a20fdc44189450ba239542dc8c4e845b002c1dd86cf1afe08b41358aed0ac224cc2c3c2930e42002c01c85a30b4a3f1c72d85532b5234347e68e54863b005c00583bb0c921b8c31b85a7063a161c219827318421ce43f2807911961de42bd47e582de1de418e84331842005c2d386490c6e09cc2d081e32812161c22e850f09960e9c3b88375066a2bb439f8afb15e51cfe29883348d6730646308ccd19ca1edc12b932725a10c7600583bb0dc61acc18e882d06310c7635988b9002e1cfc18e80b504450c7600583bb0dc620b418e46b3917216842d386b3016a078a359cc210f76502400583bb18421b3c00b87391afe18dc31f86b30a1e1c841d3877106ea0cd43f28af300160eec9f18ca50072500c72a89f88fcb16842d189390fca24f2610c73d002d302e324863704de002c1dd85a11a5233dc6bb8cc71a9635d25ffc25304ae30024fccd0719ce1a3c688484582760504627401780160eec00b8b1113f22ffc4228c0b1d052ffe3718085044a01e443149f9802e2c443bd89f917fe302e00b877b218234fa5ffd0bf276527e600b8b110ef61b8c18c93c128122bb24f7c00b07763a0a3f7cc3513de2de23ddc00b077620b200bc017029e31ba3d2cc852a6657ac51e42c7869a28a2155c27500161684861401780164314866873b055632a46238cb307ea) (ReplayFast.packedGroup 6 0x96a198c04f23990cbe1458bc50ee21254550833116ca2cac1c185c50b622f041458bc5065e2e048fc8ba509e257ba2e2c28b178a0cc41c68b648b6351c4145c33116ca125455083890cfe4a5c4ce85c517820a2c2878163176214f43af88d1235a21dc3178a3b047e02d483690f9056a06ec10c869508ba419c301843d134a2a5c58983bb189a3eb42d88bbc8c5f17143178bc0851717145e0828b147618be595849515420ae4118878f17010a2e2e28bc106622d944ce8b2b101a3eb437882e905162ef22e2c33116ca058c5d8853d0eae1714468833116ca058c5d8849515424a5ca398a3b046215545c091f9017e30fca9445c5892a2a8433f909f165512de22b883f25c91256595849515da0cc45b28163096e0dc445444b7896e2f145d8853d092a3eb494b948c896f0cc45b2877102c60da43b98bc1065e154224ac33124ee2d92198c7bb17822cac1988bc50ce233d451d927306622f143dd8bc11656457c466907710fa2a82198c331174a1c743f68a3b0ee22cac1bc87bb17821ec4576929724e62a8411a87bd10fa2efc409868710410cc63f68a3b16561dc45e1870706f20b9c3dd8bc10f622bb4249812319321714108862f046a1bac550838f2b56257c7708bbd03ce17cc1988ee70ff612dc45284951db917163b88bc30f762f045c088271026204444186870b89209e0e08b2a90232cac94b87710fda28ec3d88aed06f21eec5e0881310221ff488981e712be2a843de8bbf0e36208675c8dcf0fdf0ad448247ed8ee22f0c595929704661bac5d347e58196031a3dec77117862cac3dd8bc10bde46323ddd4710ef21d5c1ac88208f630b9417a92971f5a0db48b083791655168e38c85a28b8b22ac5df432f96562f0c1c68b810ce6267438e897315da1bac346870705c60cdc2e288c3118220fc3fe8869290a54742f38bbf2a164cec34387cd077e079c1e693690a3a0cbc5d8818923d917169289297133a41d43a68a3b0a1e48d411f82f120da02d46c585c48f5b033c06e84568f5722bca4247a58e0237c49c9478f870e43a494647878a36165a3c2c53107020db43cb88fd117641f20e2c51103891e0e2cc85f3111d1d769c28c64839f0bac0e7475b8432310239fc6f320ea0dc496347038cbe1d3a37ccbdb2999090612090508dcf10bc21184a2843b0874a6146e3951629d2370c88d0eba14f4446431187120c42276d04d09d9073e0e780788daf2d8c54f875b15d51b3e0ad8d608d831c1c95d46b58e3227742c346b38a762a6a305c60b16c50ab61568bd48d4b0ccc488449d96462e740f58a988933126424e90568d430e1c764469b8de22f2a001c003216119be001869a8ca3000c67842cd80060b32215c003085519260018d3c8c8f000c7ad463f800657da31bc0030d49025e00180968bdb000c6c145dd80063e4a2e2c0030b89174600188be8b9b000c60745b98006307225dc003097510a600184288b4f000c4c145a5800649922d1c0030f09168600195108143000c0504591800642d22c3c00312a115ce00194288a9f000ca3b43d580060f5204cc0030131148e00186a0896b000c25a44bf80064c42083c003020d06c600181b08203000c08044b3800612ca254c0030951128e0018650892f000c373446d91ca4652234c3ab07b110ce1c1952287cf1bac5ec43b992562baa1d6c0dd211d0e7e35a95be872f1a143c14395870e4dda1a0c1831d890cd63938c690e510c6e5e68a4506822aa2188c38714f90c2609184f11d390aae38182aa859314f47cd42c5a6d61402157cadd1b81039687a800301ca3e72156cb3120ba2daa155c66f0b990a4e14994ed030a06046ee4293a48e3d7213ac7930d2e421c3478e451fad09be3ab8f6a84d708548fd4261aac22c8a11cc3fb08d908b61b6878e8447132c1d64211ab4a24820fad2152a5d07061739236835f1c045a741798d120ab20bbc6d11cbd05d634481f4822709840d740c18e8a0ee201ec7071a09005e10984028023034c060400b8a3600f2002c65f0d81000e002800300160eec0b482c4800b000c00b800b077616842d185a7022601cc028805321720014b038cb313b24f147fb81de800b044c00b90b900e201cc03a80050006002c1dd85a10c6e168c2d3817713a200442b58ff7119613dc00b90b900a6014400585a10b46331496e85ab13b100460898005002e05d40088493073d05de00b81132172013c0268c8302fa3112008c0172172014c7e6804f002201440218003001600e463e8ce11aaa35dc09a820b0756172c09fcf790f0d044e0028003002e002c1dd85a10c6e169c0898e83081a3fdc9f5817724d613dc09f88cb02ae32cc2ee93c5273e2bba0bbc00300160eec7fb93a902263a0c2068005002e1b5c32386e10c6e168c2d385a502ee131c93584f70bce232c0ab814d0bba50241ca8ecb26f217b42644177802e002c93584f7027e05346308c83030223a46bc93b91ab504fe00b95c0822705dc00280170b46000c2d08113027e05e49d492ed0bd646020bcc003002e571c9d48bb882ef000c00280170b461684089813f276632ac6b58293028611a46aa8003001608b418886b1042a33da089c1130006001400580390b4218dc2d18d77196635c4149882707ea050c5de899b27523fdc98f817721ba0c4424983e71ab505de2d085a7040607040ef8ccc82eb))) (q (q (ReplayFast.packedGroup 6 0x144026802105520e9419781b91e7602f42f789ae817b37cc47c402180e21c8403a877f0a9a13d430485190ed6058c037807315fa1d9c95a86eb00a6014400e802105be0934001866703be117c1b383a30a0a05a40b3843d18ea0eec25b846107da27a44ef8a890bd602f225bc051009e380c6f7861e88bf27544e9895511de24621b3c051009a0d9c0dc8abd123d0c2612880090ee60c22227c5190aa90f46029804f0db641e21e7c93b13750c860048251061324cc2aa425180120c2419084b704a2147432b9157119e21a44688877110616142be855b0086013402783cf0dd622ac44b951d0bde41fc46c83d11d3247bc37c8462879f1dec4da425180120c24190877b096e16142be85790a3a094403983090b920024190877b00ea12dc346861b0cae14748ab88cf10d2234443b88830e1216142be855b00860134027845f0dd6225ca8e85ef20fe3a643928463056a2f6c1e783ef0a8e25f446e844f084239ba1e7c043009a237c4bf83cf0842113c6fb42518ab626d48ab8657119e21a44688877110619dc3848043009a013c375951d0bde41fc7b68e9923de1c9423182b517b61e9ca8a908f2a6e094446b44b78efa26ba22fc9cf0a8e2712190c77513750c264bd845f134e002495a8309064219f42bc851d00a601443bd877d17aa2584386875911a221dc25b85e7289e048c4e244b78cae19f4a8c82b52a2a23fc6158cf5124625dc122868923a50c863bd89f286134ad402980510612179ca2784b68613147495a85850afa014c02783091a2a23ec23e866d1376254c37587070eb2233c028804d1e720c8419388a7184a05f46444309a56a0c2225bc7bb12a625ac11b8123138d117e3be877b0a66264c00485330a7226bc4dd89a700a60144a2788fb0bce1a2400485470b0a156c28e8043009a013c46d89b5132e244c38084150cae1bac05f8389096e3c049748dcb08be219a29cd2b50a962702299c9b500121dd424983099376254c11b87bb12d5002600487750611121e4e185ef13890c2600492b5009a01440278487130a2604282830912ce058c4bf8525129e0da448781eb1c0e1d7c7584309809e01340298981256a26140388051003e007403a835902ca252c4be852b129e048c1848eed1de615bc149873909e9141695a898500e201bc028804d00e601d41ce83a50ee21dcc154898f15fa26244a7890f0dd623ba243c009090e141495a8053009a14bc2998e331c7211843b9891d07a627a2299c04d00a6013c40a817d03121ba41ce90248a0b014c026804f1392252c4de8541102a048c4aa4487801201c403a84870a4214cc4de833109c31dc427b448780124ad40388053009a0cbc2438da909c2118481f8d81134e24bc49044e1a5de26ba243c009090e014c02784cb0982264a243c32f009a014c02788150926121c2308c99114240fa243c32f135e014c026876f25de36a426789b4801325ec3298487001224f44dd40099376264c329897b0a72121c038805300a201d419880090a1e449c27b8d810e32513c947847d0c521c34384895880130024243c65312f610540298051009a013c44989930662138426585931376236c4da85390dd61c0496988150dd2233c4668ec3026a21a489287290e4a14142f38487289e05fc4d385b1125e1b1c7da48938ca625ec44989ba927b42342878008912714e420a911d08fe233489285048ca7194c4dd8997112626d40b1893b92d608dc4a9465392f626ec4cb8993223a233483b878b0c1223cc0b1865312d524e644984f692671464004492f80a201342e58e07089e3ee2490c053009a4124720844f20a924764e1894b1399242e4da84cf1325195632a8dd092071bcc8f948ef8bde014402781eb29b6242c75944818ce61202474d5d502f5232e6f681850302375a464c70126b24e4a111c2231fd23fac2b08f20917f3afc7e183271f2d22b64ab88ac90e3159c853461f94c22b445678b7715990aae2f782ab10e2187a45cc01314ba125a40bcfd51fa2159478d435b84660dbc6de835a8e271c4c288881684d70ff413544b78a8a19f405f84b6916f032448e48a98a4a418a452c36f140d2276304957d080e02d42bd9397126e00fa448c38b1fe247c2447c68b071e5622446cf4d1c6205f4774488181aa033c6da93f11c45219e0a080db084112fe64f8e2911dd09be13786e2817b40b48198fb31fc23ff47c5901101be051412980bc896312fc2589258860f0c1c3a748458a9a3262252c16712ad0bb6176831881f703ec095945909491b1e10483270d8d0a8e15181ad243120b617c930b1879209e0a491968cd309b46a08e4f0cd1129625280989043103c57f433d8bf20cf49aa481590ce3782409d00305f23a12408c56f20051fb62b385651ffd033606a80cd1be91b3e464913b016a19ac0ad823f25f22a5c367947305ae057c01883c708861fb436890b318751fb61e3866b1852110a367ca97220e02d428d8e05078e1b3a3f1c23105723ae227ec5110a4a10549b68f710d7213f23dec6750bde3c8cad344fb8e1a13ea3ddc1630ab1173e2e793870e811ec634490da8ebf05f44c3475b82461b02317c4072af917c6292851105ce08d445b86b90a4a14448319153117620543a688610c46456a25fc4bf21e5171610d875a8b630f3c2f892d6892b2b6c1b8836d144d096e32f87030fc6) (ReplayFast.packedGroup 6 0xcbc32b8aeb0de62dfc33984610a5e2ca419b83bf153e0914914868b0212057ca5f81e7241a2ed458793510bce342c34843bf965219cc13c80bf07061ef45da947d077e0f3441e84588827104c5dd838d0dae1c7418446d78ee22ee41c69277153e32643a58ba3165213c41c1927488271ebc51c9277153e0ae41188797071223443f3910b16fd08b657586f30ee22eec3cb88cd0f1641d4adf880f1471002e93986570fda002c287851b0e9a0cbc4618877045a13045d9886516fd08b61ac86570dad002e9398a9f046a195c209800b045a2baa209d273153e08d433a83590cae02d4335832f101e1f8c3c18bb309821b5a005c54116c62dfc05a851b09822ecc3f685990cb6002c5db95552026527454f841310e608d493d400b8eb22dfc339851b09822ecc32d85990fda068c2a08b6310221d3446188771116104c833800b08ba07543f786948eb315045b182350eb120463ac83590cd6143c0d3892729c62bac08c84c12039203e2878657065e19ac05a87bb24e62d8c54f870f046a19d45dd87e3124e2bac3b884c117722ecc3c1cb5b268a1e0a24fc6570a062ee43a688c110d2212c1978ba30e961c142958a79240e179c5da933b16520f3424f47ed8de21bcc5d984c115d51f8e2308b7e8f77150435087afa4761e9c5dd45418a821a823d3d24f1766196c378823f0f2e234446691ad0f1648bc28780b509fa43e48f38e048f2f1e9c1974759a4e62a7a387c32f07021e142988aeb0f5e1e5c3ac88bb176641ec46690770e1e130451c47af865e1e14575836f14721304197878515d60d641b78a390f4e23343c5860b069a25345d9922f0a1e19ac80e47a7a8de2ca23acc79716ad1c96377870124491be66d78f2501ae3672374c56f0ac63b3a36ac3f907fa41022c6c14d0b61162e33f95f88af315e42c5858d0b121e1a367c4c70d25002600488b88d8f002444e46b580122242350c0090d9d090600482408cf3002435a41538012054a33bc0092179194e0048e5a8c6700245c8434f80120d3a0dbc009036d11de00484768bdb00242f64629801252ea30fc0091ce1030600480c08be3002472645b9801216e2005c009001501f6004807c8b6300244bc45938012241a2c7c0091211152e0048a6e883f002420f4547801218ca237c00908dd15060048bf28a73002449b453380122d12282c009162913f60048b128877002421d44f58012203a274c0091615134e0048a968983002454944b78012297224cc0091429121e00489ec88bf00244f3442b801227821e9c00913b90f4600489d6879f00244db43b7801226ca1b3c009076d0d6e00484e8866300244d543218012269218ec009133d0c4e004899880630024018408b8012022a184c00912e50a2e21581b10d2509466a78fe2817b02f46ec8e2e817b36b474940719a9e3f9a037c7ed1022400202ac055206215bc81540558aca0c4a029d02920b23d1a028c2e706b5013e32c87e2809b3c944388f1e80871b541d3401da6c650aa006c1811bd500260068009003a01347e98042801b0024006806f00e225d44ae82370ef62f52004c28b003a0134028800908ba003402a82510e16195c03a82b505520e2c02986710eb2234443b84630bce518c037804f0b1e16043bd8499017a17bc776812312c10a2e939801c80eb19c47564043803a015403781a7001a0134027838b00ea1a844ae401d80de0024239800d04a21c2c02a806f00120074026804f0516238448f89890b021dec88e8bd5119e1bac43488b7249202fc1cc839b09a6385470d8193001a0944385805500de156c021804d11ca39ec210428b801a195c338800908ba0154128870b2286234443b86910d2a01bc3bd8309131e243c2f782b905162612184c06f0ef600242c0800d0cae19c422e805504a21c2c8a188d110ee1a442f38695056a220c48982b905160c244f588f91eda17cc89d89d9251225c2184c25100aa014c02683d30cf209fc719428b8012003432b867108ba0154128870b2286234443b86910bce014c02885e10c8a003432b86710012117402a82510e16450c46888770d2a0ad483688f284a3015403781a704a20034004845d00a6014400e804d009e16043be877b2492270c4e286710cae568c4be88d110ee1a442f38723090e53944e0839928c622dc48a407584a200343ab87ba80e30024239806e80ab094402a406f80de002403a831d00e200343ab82510aad01c6128832f121601c400487af001a0134027853105263bd471d839d031240c2128c00904a2014c0278309098201c403a893906420a2c0064321801201bc03a847b001a14c4190886d10d6449430a915706621a0c47d43319396261428888a286430024006853100a6013c18484c10996117477e8570861300240378075061211ec3bc8309001a1d5c2aa8163079e26d2184c00904a3163c2c0833080ab0154006c00d1375077e1bb85f0801b1dd43b9800d001101cea0d931703d900862b481ca8013002419087711369007e1b68af48013094400483090e421dfc95a8021065e007c36489a712f6265c2f784fc803f008403880750e4213dc2a8806f00e61c843bf87630ed61bac28e8051003e007402683d110fe11f447a89af2b7e386445d91f1246a44e416f84ff06d6245a010c0710e4201d43bf854d09ea182428c876b02c601bc0398afd256a)) (q (ReplayFast.packedGroup 6 0x207c3da803b18da059c3028c508077209c64980ed009600ec68b80fb07ea124440c884f09b2124c278404ba4c2314401d8d170b36012c69183f50aca12446968823103e20bc3da811101ee13c4226849308d2346a025c04b1a3e156c5fc814d081a43cc1ea84f6809715bc2b38d23286234b201dd26118a200d401d8ce90096347c06f80fb104e4814a0f84f1192633f469184930ade084c1fc833110aa214c3ea8825016e45340e484a51a36012465e8d3319a606b49a4404b809603b6a0f8d228097012c06ad44b1859012e01d8ce9080e209c02580d5232e052c67e82131926036c07d8045020604bc24980ed1a360ebc98c847c81db16742cd83ef027d035601a803318a230240a380ed0115012e04291968077012c203803b19fa035464981491582121c10182211a6632f40778d23094a221c3e781c924c23142077c14917f203bc09583d528790356278804b007633f420380ef1a4603542b5842d1a4d03be079814d0b1a121c6ac8203044234cc66981ef197900ee113803a81ab012c24980d506620ff46998487024e03ba198c0fb09b103be0258bf907de346c22683af0ba634b421781850846169461640d58996124c07d918f0f920354032819e81ab0664025833101aa10c4604404b81de012c27884931926347c691856f07f20374198cd23192603ec4284107a43e346a025c0ef19260e8467e8d1f17f20534204804b1a66397461683310256041c2794331895611f2025c14d01ba03ec2cf859d042e0fec1988cbd0442022c66b80eb185a30240228033253e023c025878101ee04aa198c217006e012c92c40ef874233f40778d230812163c19883f11a6639e41108cd3197a49640f7c0370b3616641cf804b09b620d2077c0ef02920e8467e8d1f01f6167c2cd83f907fe35640458cd3040608a411080491a6632f42528037110a215c412806d0f3616fc06981ef181230b413c93d487ff0fe40a4859d0b36102c1ff8d331a361294a3088848077101c079803a8393167c2cc82fb039112962cd85990e46085c1fe85fa892316742cc83c088fb061469643f184360cc2025c4af1a36012c07d839f07e216da1cfc59d0b36124c2578d1b07e20f6207dc39f192604d4636813b18a2050467e81431a4604c45fc80fa873f0e8c67e813d026e31449308c6c864b05cc604431b8ee2155a182d00f1da2062c70e41fb8986395a0f2c07b1799070e46188d1073e450a086c489094a4d7a03ec52514a901ee03d8b6f0cb616a40fd8599092243ac5c4407b95ee1a8452283710e8e1bd42d48599166a0b8c086866303862e2420a877917b21bf42f5807b0e0e2f4c3fc87f50f321a0c18d847d08fe01f45f58bae83870b8c1b8861710f2144419b8bc50eee2f62086caf70d422cd41718a4506e2043430b88790a220cdc5e2877b17b104365eb8af70d422cd417184f9148a0dc40e186f50b52179c2f485f317a62f6438b9075239e230c4608aa9235a1fdc0ba922320de4e8418281e5066604341c5922918fe54b43bd8325283e30c44588ea6802b00549f945158a6e4552281c4610e1214b499244bb8912058400444b58a9e55ea259c51b09ea1454a9d83c90166022a22fccdb0d250dfe1bf858a847b08f4a7740ad80520094056845e894b12ec262449f960e2bd2248d273155111661c08c9c88271a3436343b5a05641647a443859026407a037c06f1e5e3cb42b18f30860f040408e42678c8a1da486a422d870200120f3ca1d046e290a005cb29045a2eec0f38b630ee21dcc5dc8503176e195c0058a9f178e28e4335888e8017195c0f38b6305ce0ddc183836f001628e2116c1e716c61c3c3bd860a83cf1eec1338a9f147208c432f822d1772079c5db867505720e14575837120ea259477d88c30bce17e42fb8bb50fc221dca5e869501b22ca483a88bb0c2a23043fe8267153e1c1c171833722661cfc5dd80571e250e161338a9f16521a447cc8bbb0dae2ed20f3ca39045a2ee428183b506e22bac1748267153e2ca438383830ee62eec76988cd0f164a54287877d077e19dc1c28e730d061d6438f81e719d90efe1d184a4870b28e41168bb90efa099c54f8503076a0dc45758b2907061dcc5dd8ed3119a1e2c94a850f0cee0cbc1c294f1077d0ed61338a9f0e0622ec30a8b2922661dcc5dd422d947208b43bb83b505d2099c54f876f1d2e2eec594821921da0efe5da92cd16fd0ed65759075117618543b78797177508b65db877b045a104c5db426784ce48a493b8aeb16522eec3b887730eea2ee45db83bf174656943a5849f1932048c4078ed706e228e2133c38b24ee1d1c133927707161d1c32f8458870b156c3878b6324ee2a7c17487a70e02179c1c28bb50eb21e5a1c2d277153e33cc59441e7a4ee2a7c17480130e8e079c2ea85d90b0e153c1da84910a8e12cc25a8b290dae2dfc8fc8bbb017e15147038de1064e0e6470d41e7879a2ca436b8bbb0e1a49dc54f838517464a0c5bf81e728d50e1624983848eb3234443b8a390bce1d646158bb68eb3179c2ff8bb31f5625221c2cba3165249dc54f83850cfe1f4460388d30f862ca45d18123153e065c05f8b7e8daf49dc17480130e8e0e3438d90af0a8e153c7504691a4ee2a7c15c82310f1e2dfa22ccb7f16522bac3798545291a0dc4133ca390596099c97f8668877f0e34928822d1772) (q (ReplayFast.packedGroup 6 0xa7c0d84229a70a098c8a08cda844b1364145806100ca018c0658cb10ab608a479286f901a237d42188f4d27e209e41508f4900760a64390835b1eba466439d884f1e6220648a483c305ea0ca42d4934e80773d2410f822b044a3c547988f07065200ea150c2a7054206c2194cf071e620bdc79e429984521be479280d11bea0a2c21893f104f23d34239840f00ca018c65880e10c3618742e486890b5206c414f8f15029607cc3ec88190785052e19483231d3a052c798422989b20a2c030806500c6507424386af04f21deca2e93bb045216a42e48d9d019a0a5414c8f151e920e847988f3d064607cc3ec879b103220049fc84b31e0e11441e18f4c84530a2c26c8427283a09e41148487081e018c0658cb128ba4eec2d485c90d12136c78a84650b6a17743288f4905ea11a408d8f311cb20c8c20144659e0e11942598f3c89b750749dd8689051b0a340d844d989b2033405a8d9c89b312ec97f86f889770b2c3f2428b81a63b1c25d829d1eae03646ce8cb105220b4c26c878705160cba26cc22919623c0c33380e489773d5c06c8d9d27e2034a259c2fd05ee39640a78f3081a73b0c7ab80d31be912be0b58d88895b15bc2b3868f20b501c60388f24894b0e1c1c08b1889433edc5aa4491947a01ec529409981fa02620e6c2eb039904ce8258a80821f04cc087447d9c9605f46e3446986960d24045446782ce0fc2140c2811c0e09f470a445b844e30ca217c5f31f3d043e0238035021d10b646088cf20c9108e3468cda8843063c0c68dde881318d47aa4273a06a062c715421d8102087211dc23b04e618e433443ff9f0a3dec17e8ff287ef3be47de8327200d0fd674482f9200d0fc60b781b687d708fc6c743e3893e414a1ecc0f9073d0f56413926102f50abe6e086f71b7e060415743b58cc6110a074c16f0efa054418e82db05ba0b4c3bc83a507361dcc35384c7065e05442d880e907aa193c1da850b0aa90ed6029826f12de41a2029c053076a157c2b08f4287ab10240a885b1087d02f605e8def0ada01b21dec3b728fd015602a8f4525163d221cfd26f06e50cc676d8e2502fa3cfa119cd871b2605f46cc41c584660dbc29290a3038a0d8443086bb118a1d52192d0a3117644e40e242ff8bca51942ef41e783ce288a176cfb11fbe09fc71642a381f22fda093c0b5024d04363a2810c84731d1425d42058cce12ca101c6ef05fd07be37690928393102c1de41c787de1b520d6c5831e2105ce27e86a0809301245f340c1802603020a9c3130b71052639985cc828f057c018413f82c61552095c12b06e20db450d412b914a2b1a093c66b0626298c833411194e60dc4502410786f20e0c543406d9bb601b2082cb1f15a503ee1c4838316a503be69b8c7e81db4984176924281ab06340c78dd2816f04a4096848d020a169a047c0b504da309c3f58407076d02360a8933680db3ebc6ed8ee3064e3fe2025d44d262e4c0a01dc32327f20f8c0f640398b2a34aa00ac0390096324c07680b718a200e40258c9301e200ec63680f900da011c07d859f0b3a0054046808f018a30b205dd4130a4502de01c816701a901b601c803500663144604817301a900e601d8c6d016e324c0c08d2d0072349c283806d1a4615dc0bf84ad1a2500e607780b7192600ec636817f1a261fc4674806d1a4600e468b81811a5a12840838c091a3e03ec2b6811118a203f4a6580bb002601b469181511a3e02dc64980dd17f21f1c3e59189108e1edc11c8cbd1a660c2c32484a90e5d044605b95e2820f4bfc077c0b7192600ec0888c6c816f00e468b806d1a46059c628803502aa102468f803b18da011c07d859b0b3202dc2bf816909ee302439080d90e7a36040778cfc816f00ec6368d2d03164324616406d807631b40368c93016e03e40b38c50816f01b464981071a3e0fe401d8c6d008e167c2ce80b7025630b40938331109a1e0404780ec824f15a4093412b80da4324649412782d6349a083c03500660c9462840ed82d23022036cd1f07f215bc0768c51006a01b405b80fb10921362076cd1f02da302407680b78072345c01d80b718d903b601d8c6d02fe344c0be8c2d0fe233a40c0856f01ba0fe402380fb0d7a189c31686b7006601b42108839106e2124233823901da422c22d872710d220f2076c59d0b36126c1ec40b78926126c08340398b3a166401c80b71a460fd41e040d58096324a05bc0390b3a16641e080ed1a3e10340938c9302aa03c4045820301aa31441fb83eb016e34cc68d87d902a64a6c3e78cfd039232f2093c0ed0096347a077cd33042e1ee2076c59d0b3200e41f983c081ab00e42ce859901aa34cc1fb83c081bf215c3ef40d5807216742cc83c102a2167c2cc806b07e60fac68f8d1b090e33a40258c93016e03c43ec929b0f9e32f40e382550649012e01d8c6d02fa035201cc039007631b441588230fba012c64980df07d201ac1fa83f307ee348c68f8d3301de314407680e7022305f461640ef807631b4023859f0b3a03e43c0817d011a50cc61640ed807631b42cf859b02a2152c57f8cfd24ce334a06fc04b1926207c01c806d807631b402380fb02fa05fc6168d130fe233a406d806d040e08541068cd31a660a8c65e40b7807631b42cd83f507e60fdc1f58d231a3e34cc68d815501e220840a9929b19a633f41028cbc8097) (ReplayFast.packedGroup 6 0x22d42b48fec83db1c541c6871b0e3a1b6c1528b3f17d248a48348aaf2602058c0f5838303da1d8c7d842a58e361c745d486eb0ee61c7415282a714f62cf433a82b90bde138c0b18511166d0a9e3b982a5071a1c6c38e86db20d24c040b182a7155a2f741c181eb0a221494154cfaf0d923ec2153c71d1f322a72152c6db2a890a860868740853f028c299429d96020db41b88b730d42294a14dcb9317da14ec5cc42998de6470a0e2c511038901ae03582f91aca1354052418b827600d41d6400d8316003214bc24524590a562be8c3885230f7468a428f986e0fc2146c0451dbd0a2e465888c85031d140b18098821b0d34086427b85e200c2086c74506aa1cd413d877b0ee20e841d183990ef21cb439e85570b46043428c8163060e1d140bd854f25fe183417982a904de192c197427b8e8a0e8c39e877b0ee21cb41aa87350b424bac28c81b684ef3cd42b7900a84cb0fec1fe85ac84c73cec283904284a32d7c2938b70845714bc2988b2480e708ac57b807304871dd4197407395ae08ac57b80730e3a090c3b9924115e6299c0a595cd0015090e57a822b15ee01cc375854d15d62b8c9b6877315e501ce57a8acb0e0e2b5c1158af70dd62ba4039800b0eea464450687730d8d08d62788ef484572bd413b8aca84530ffc73042259362268c2f585ef13b502660bd8d6f013107de28895bf118621dc41f86570a421184877827b07ad07d60fa81f71b56094c6d041f784b2095c7b741f59f023f2412a8db283e712240f98d470dca1b4438c83cf073a41a20f9c3d309ca1de40b4816b00721072038c047026e31e2026c04d00e21594128407b80f62c320f6c52b0a4a2f7a0d8cb8f171906ae31a94be8127153404941a9924e2b2c32b85110a1e156c1be800b03521efc59a957f0ee232645938b330a56133caad41a98cea143c1be823504f20dbc3a4801306b22874304957d098211741dd938b080e0f2c5968b5b18963624599851d035245a41b182e1210a168c0b38c370ee20fc20d4c87b11aa446c9088b2f166a1a1c0fa90ae8297144429288a9117656fc35c86bb254a13fa072c4610c55008625f864b0042328a025c04b1d1e379c0c48f2a81af102c90d40d3abb64d440fb8b0e81a347e434b40cd8ce2195c7b68af50de6390c9b988bb0d7e1c3489c8b4129be2c8a020c7510ea61ae435d862500820d8205dc40f01e2022a049c71d294a08e2039c2e706f201ca03ac8fd0ff61b02039c47f2136145423f885c80cb068c33580b509ea08f4314401d8cae0072031c28105d90186345910880b73d0402d818f030e379202dce1503063c92025cd5102fa0d0201dd0ab0c0e17fc234831e802f005c02d80d2805f253421d401789b2018400b8f15007632c40178df501a23c9410d8c11052e0a32017c0171e2a00ec0658cb1012608ac061401780b637d40688f250d62018c65880170076016c6fa80d11e4a00bc0328f0703563d9406580731e920a0c03a8401080e32dc7a78f4d049e012a03bc803068d01ce02d8df501a20e6c792406380b637d40688f2500c60a0c1cd8f4880cb099411084271822148c35484312111018e017805b1bea0344792803b0196018403182652365018e030802f00b637d40688f250076005c7b28f0703da1f643e780651e9a16aca26941b049e340c194406180b637d406886b11e4900be02d8df501a23c9416980611e6200bc13c805b1bea0344792845d00c6032c039829b1e920c8c0f9879b100201dc7ae841726e901de00b934d1ec901ce02d8df501a23c94658803b00c200bc13c801700ca3d3403982211a9a06c2039c0171eca3c1c1948fa080cb10c401d406180b637d406883a11e4900be02d8df501a23c9400b806101961724956840100ee18d43d8829b0d0a0f841f290b31e9a3d2401783a90926156c03a807309320192039c2791bea034479282cb1e9a005c7b290731e0e16ac783832900e501de02d8df501a23c942e48017255a520401d8cb108023d940658431036210d47a68243051e44547a492cf1e0e16ac59680758646052c79882270115019625e8f5c80b74bfc01dc03b00ee1dd401d877b0df2367406680bb00b63c5406c8f570076156c06b80171eca01840328063074249141cd8f311e921c8c1918bd5068a202c42484dd16a61c2c32b80748177367406684bb0df100ee6ce80cd00761be4658866b01c900ee6ce80d91eae1be43588d9d019a00ec06c8f57196218ec37c86430ba23c5400b90ad08361784956842525da3d8201dcd9d01b23d5c06686f9019632c401d80bb0af60b7a03bc6f91b3a03643588f568077367406c8f57019a1be46588279052a0a7414885731e2a148c6ce80cd01b23d5c8568f4f0df2005c7b28cb10dce199c7a683ab007610347ae807710561f7498181a9035651fc783403b9b3a03647ab93970df1005e1458225002e4e6437c401789b20a2c65880171e9200ec79280d11bea0a849f8403b884e507421a85dc802f0a2c112939905163c940688df5012650d414586ab0516103c79280d11bea018426c837504f200ec0708cb104563c540a580cb044a109c131864508623d3403290ad1e9e11241d585a9078220ac3ee81ed08d63c1c2e48229002e186c1a78f3084c7103c337847a84570a94115401781c23c941ba8cb104520bd408d8e59002e0c8c78a90e30457))))) (q (q (q (ReplayFast.packedGroup 6 0x29045d58bd70a8603a2082c00b1662557c8f4832f17ae51bc2988387119a058c5b582e706a22904074d27306fe2a9204bc66b1c3e4064223406fa3b2026c00480e280a70324638802905fd012602482f31c46060c80740499e6a37a40c78f3c80070a940394001800605bc02987470d3e198c1cd925109a6128c12580030a1e0b6416d83a112ae194460d82d303f20b7406385190efa0cbc35686b10ee60e940b8815b194e0ed401883c5078e0ebc18e8d9b026215544588001029a3b241528b1f03f9000602a904300de1cc40e38f6900921e447b380011b4d014e00185190efa0cbc34f86b10ee6198c04b80530bd9025e16980030a320e941cd87730efa09bc87a855511623b22029c5550249000e16d82d90d5a198c35880a307420b4c3be832f074a000c34980e9063e05ec1cd80530ee6507c137925102b6164c0fc82df017a0412001c7730efa155433186b101461de41d2877d065e1a7c1d082d905a60e6c3a28163083654ec001809702da22b416f8072863f00bc63a42fb865e16f41b78cae85e7061cacd42dfa6f20064701856d04510a9e4ab839283fb01ec58040d181a207f2152c21b1ee9096600c8e171b860bec6ab817d1bf5086ea7282f9055d01ae17c806b1a91029e50c8a0706e6284438687d725e65112000c7cf23120bdc12c8001014d07f67248af4836b086c08186db036a07e40fe844d244509061208d8e850b095c1ec4273870e0e0c50242659db2403c0bf8f3c80471a34011425f800e476403f919684431bac8c8420995ce1b0c58041f1865e378c5998b21164e210c5974155834e0554277816902d63aaa0dfc5510ed901de3ce8076837b28941b68a0e806700cc75841a985de09920bbd0db02ee132207dc36f1fc903ce74d929081cb14b407240eb8342069404540df84e63b8a065ca190d82297a054c52b2269024623a80b30c51019e4728db880bf466c11b812a80b70dc4724404f956a485c54c403384fe3782007c00f05722a9a007c04f0d1a003c011c5790efd003e02780fb0d1a017c04880df00b60e843bf855b21ea03441278cdd196e0bd42e284390096003c16f82211976051412c816d0465003e06580f301d612fc0338145046600cc00780231d263c3c038c20900e1003e0a08cd5033e17f43e3845128b6462440c83310b5202a41f9800f0781019e12c820f1b4a364c0338d98828b3c14752817d1bf9016e06f809100be013c07d83a700b64fc40fa83712bae2bd206fc04f0d1a069c3bf4091873a0e6c027839300be0e64048926112ae03461b88af48123013c346877f07320e4c02f80911e323a3406885810afa3c7c79083f901be0dc40b6895715e9037e09b8047195a365c01982591dfe08647858d3b230d02460688399009e1a343bf85810afa1a640488ebb02fa47e47074091809e1a343bf857d01223af40be91f91c210246027868d0efe156c06e819f0f92463c26f405f809e03ec127868d0316037c3bf85810afa16141cc839b0ab63f3c7e88fbf00be3c6c06e8145033e1f24402918f2116124c0978eb702462d4c54180910685062e34681a880b71a3402d87ff1e3a38343bf85810afa498427880450ab63f647ed8e69092643440c541a99f9233741d290f5232e42da07dc7a901f62b1206fc39d07363c6c7458fd50c0206147054091846219d415c865920ea1bcc8e788c304b655943f38877037a06fc384828518561a5478680df03e1013e553804f0122097c15282b903522cca152c231057219643438b3306ee23dc87b425f86de013a048c04f06de1c6c0278aa705721dd45e180910353238c5e84091964619d423081a91f0d013e55382a5054e097c07a809106122bd4591907511861f9c02784331739097e1538b5c81231dd4048830715e90246152925119322eb455382310cea0ae43ba8bc30cb241d43798371239e230c12d80150fc221dc01b81bf1116097c61586950122036405483fb0f4220cc78685c90402263424e879509a23e9a153caa705720a943ba8bc30cb2120444d878b16da0bcc153830781ea579c0b1855085e71c7418482a7a0ea2bd2152c38d07361dd43b5839d17862a9c15c82a506de2db2152c81700be43cc745404f90ee1a1c32c82b9009e0e0c3ba8bc309022c8a14bc5312105099637282f1184600c20e3c3ed04ca071c82740f58eea03d20f6cf351d221d8c0c68f3c81eb0cbc07a829703da1c5415284cf16650a960f6852b0db6551438e87630eca40c42788ef502fe06247ae92c91c750a5e38e8c9881eb1c740b185510db60e340b190690c7a494438d922904021c7427882a703da1c543658773054a143c0b7816b01ea255c1d38cb72206517c2e08ceb117644e49df800a81eb0e341d0871d24a21b6c834824b02b600c40f6922909e21c6c10082a502d605c40b1800b0a1e0e343b9864f0c7a1b6c15381ed0e2a1c7428f93bf10c244e4462886b05e60a5c22180f500c60f1c1e2846914da295a179c45d239615c40319044854b058c005851f0a220a92176c51100150a96684903483db1c7436d81ed054a1dd452382a7871a48d2152c6db2a8a0a92040c081059e547a152c1ed0e361c5438e877516722f0c5f18aab070622cc3b98be483db1c6c38a871d0dfe1b6c1c692350ee607b450e8a4d1492292c152954513f90a962f786572b4e1ef40f5888312d2) (ReplayFast.packedGroup 6 0x62471142dda6de3a420c7c00d030e063c6e542478a4a0c94123428d823613d20f4c8770d2a0fec3f382890fc208c412e88891342003c0f4828c85b719c400289fa851b019c6468f1911160cec225828c85b3057c05e40b78cce028c928815b0a65010e346804280331a3400c40978d1a02da01ec68d012d0006000803c83e31a340f842d3872e00f2112c68d044900ee01d803c859b1a3476041ad8d1a06b2162c2cd00790ade3468d2a8567191c01e42ada08e00f2154c63f00790a7e31b803c853711dc01e42998d1a332a14ac68d28b50a463469374851f1a3466e42878d1a32da141c317007909f61ed803c84f71a346e74275ab0e00f2139c4830079099e97e803c84b3256c01e423baaaa00f211ac591007908a634691fc844f1a34881421d8d1a4712100c895007907e63bc803c836b1aac01e41838d3a00f20b9c6850079054e332803c8293198c01e41438ee600f2089c68d0c2503d63be803c81d311c401e406d8ee60062030c2731439013e0b180610ef61de4027803d0ee23ccc0b5816701d208a4413821900da2a147cd8a7c80c3058c1d3877b0ef2013c01e877102be4944030923528be33740ad8f33023a03a41148183192e047409480f480c30e9c3bd8779009e00f43b8815f0e8e1b4c36d80bd0d4233742d0806124a2517c0af874701ae052479991bf192e03d687a80e901de03d4088825881eb19c442c831081d329cc7cd8a6881af15544f140438032010a030c061157629fc5358a010ce214d432b870d120501860058aa914ce0a6454e404f809e14f40b18545151d013e00c804f02c62ada027c0190d65007617882ef161e25ba00cc061071a1dd400c80f5007a035c0b18551061200f400c806101ae090c3b8838d0eea154402780e915f2195c375801d14ca2a5454785ef0a221d343c587ab14ed0076375801d26da2aca00ec461209617bc288801d0d4227fc1b88a6881af0e343b8877501ea050c3b681630f9a3ccc06b811315222f0c55886eb0589044e3e6804f0dd656fc46088bb10d244e4089904b0a022aca027c04f15e904ce0078a02822729947b191da81af29fc53b8133150501861c6815f24ee1dc40898060816f16cc06b4061aa8a0e3417886d324a2091493b83690d161dc403082b302e602dc22681b5010e054a0b9d5450d1609141c682b300c2394c0af80bd02c60bc4369925124ee0da43b887750aa207ac58785d7243a054e0a9921a8227038c06240bd85de09ea01cd2ff0475006601c83a10ee20e3413c80f50032004c2c382e902c648ec18490d500f225347508cb71d3e18f49c0811280330e3401c925104f207e41d083a50ee205cc05e815b21ea1a8466e8cb728be04a4a2d950b03720f8c025801904b20be426141b98c8217f205ec0bd00720e340af925104f2060e0ad817100621a842698667078e3374a2f8443090e170a05ec039071a057c92883a502e6056c13c83a102f61dd43b8832f03f200f43508cdd196e04a427b8d8d2a164e5c0dc8533017a2d1a0b9c039074a1dd4197817302de575422f886282e700e413c876710c605cc66e403983060e343ba80f5034a00e43b6816902d624c201cc183007a00e415c838d04f20694063913b24a21dd40b1816b043a080498f836a843b058c074855083070e34078821d00721dd407a877102be058c0ad9251074e089c3b38279007a15441848be106ae576410091fd08f612fc3478df90bfa05fc0c1827d1b99089e0a187cd0ee200f41d383572bb247f423d8274843b1dc413c877501ea031c0718309060d06fe7e08eb50312382201cc38d00722d443ff80f1a40a0e9a01cc2792592058c0df877502be056c413816b02d24944018821d007203c40f1c3b3088103c6928827928fa08041b586a118764c7c0f181f510be06241418ea880731dd40b5816902b6057c9288031043a03c4203803881e303c423d84011845087692886e506ce0ec4834863d088d06fe3ba80f500260ba40b18267071a10ac0df41fd82ce0a3a02fc35900bd0636113821c801b063400641eb89160a42030c39100c1050e07a95e6824704f442840c1828620c203ac507018100f601e8bd700ea1dd40918511065d048e3b88bd5024601d496288bb227214045c24123846a1dd4091836f06da0cbc5798a4100ea149428884c124e62f2455295fb2a61048e01e8bd7024601d42888242824707f411a8b6b0eea1dc41c681eb2ab22bcc1b8812283d72cc49288aa5070607ac5e787cd28fa03a43648c591bc640ba074d25128fa0f7407441eb96620e0c2e481eb04020aa211ac03d17ad07f601e80750a762e8403a84f90eea0a6a0a3c53d10b648f201ecb31007a2bcc0a380750a7a21bc3f488cd16d61e2c2a090751481051e57986f3070e01d419787e909f62dac32f81238d42290201ecb310e1a0e1c03a803d25e60cba01ec7570ef60ab493b8aa524da2f540d3855b135226b4598838700ea14f443788d1119e23343f3883f0ffa21a45c28541082a19f48fc8a41255202fc1188f730d8a307c61f8295050e0fbc01e87ad056e4652082c66703a60a7a074c15b028d01d60748075029a1dd4156407581d20cbc0828de3098e2eac5ea8b31024614ac0a682ad16d60de403a8af3046a084422940e981d205360b1800a81d31dc43bd8b311eb204145b58bd7065e0b9ca3788cd06a2)) (q (ReplayFast.packedGroup 6 0x15f403d84c50ab101ee06685810a3601ec0b6922902be078c05e407b819a147406480f3059e0b2c93b922924421b9436d86d307420b441d2800100da05d43bd815f017a4dfc03d91d9027905d68b185530ca6562c4c884c4819b03240798375074a478c00640c981e60b3c16592772452488417886e50db61b4c1ba925107420004122806d0e8e13c41799197010e03248b18741019a25bc9a4815f003a27c45ba81ab0b8d0336278922909720b64014c029232e021c16782cb24ee48a491086d3000209143a3937f0352087434486b5085210dc1ea40c981e6465c04392290e8e0bcc27882cf059649dc91082f10da6000432b82d1074a0ad4036877b23d2057c05e937f23b20a5406981750a3a01ec06480cd11862e245ec88772982546203dc177053a12441b8807a82ef0dd41c38a1d165a0dc432a8af482eb2e7c32b837500921e1c22e8695113218540ba8387169a563c50e8371159105d60f2829c81e70dd407980e7a4ee1dec9288245034e039a079c18d24520b841ba925124ee01b40b181cd03f202041d381fb240a077439e92d50e6e06dc287817104e228741c382eb199e294c52a86f30e2624aa040d251048a074c89d9277034a530c9c29251048a209c0fc92290db61b4c0ba821f0b9e055414c808102ee03ca0e6c375048a01b40e6822522c605cc0404225a4a209140e9d0c90fe507369289277048a039a0c6c37500da056409f4179848a1d1c2144159a4a249dc122877b0b0a039e1d380e72bb247620abd2771805053e8f183a681cf039c1d3410d821a0e9a097c6ef0679039e0c687f2819310143a74027a96a058c5b74003834e47a43ba80030a0a009c09780c9001a058c1c940038a2e000c2828027018a039c2cb877b1ccd000e097814f02c6055c431800d0ef60e640014157825e145ca528157288e1ecc2828027096e00340a7855b07361dec34b817928aa13cc36680f507320fa420894e5063201e43c9821302da074c1128c7b1051055e28b8505025e00340a785970732073427a414f8a0a009c03f80c5001a053c13681590a2e52942828027096e055c18c426d8a0a009c03f80c5029e058c006815909d6055c0014159873205620a7c163001a05b408d814f1eea53943bd839b00e609b402d8337025504be282802b025d0a0687a800c848f22f4005423988c219cc41f887708aa489c830414b8eea002c0c2832f0dd64db40e2814b145e49cc5464185970600645b6800b0a220614123836d15ea13045c3830726d90616288824706de290a0c0cd910dba06040c28d7c813f15343b18280813b027ca1a809d053d0036006823886234244818429385260bec7ba430982f64bfc7ba43078dd61a6a182c7012a710bfe176832e83e71c640f984c885e71b4c25842eb941e36ec527418f9fb61a3c819400d831e00320e5c1cb1a3100360068dd5030a3a4a16fc38b23f10b3639582cd092d08fe29f855304730044764409f813e50d20e8c1d10a65085e24d8bac83f71a8411f928721a905460f5855882030e6416f40ff963e2b4c1c18a7281bb12fc3ff868f0371024e09b8ecd1e6100d675182b0801306c42ab80090023198483540058022507c04991e31f061cf439c8721009606e416e800909ce139401a83d1076e0374431816d000a171430194ce81bb012c10b82dd097e328c64381fb105a3a4c71380dd19a900d617a82f910c607ea008d41f02de478c7c1873d0e721c8402581b9097e0b7464381fb042e0fec17c834702e2201c11987db105a3752002c3a723c63e0c3b8872105ea00140b8816f197628cca0f8d5d009606e425f8233190e085c1fd898a800b1caca0f80090612001428e88b11b1208e2002d41f00121cac7648555094e01d41dd80048013155c0d88ec8800b024c8b1873d129a1caca0f8739059a001493b81630b0e057c8fc855505160ec421d94d2800b2534004800502c2026c04a8eab083a155498f86dd1efe0d4c7ba400980120e6c8f18ca280132534080816500121b942848489063207f481d4009929a0e9c08081650e8a0e4c13c841f092e002428691a501fe155c18590ab094e05ec6438d5f1a724bfc78b8dc508fa38fc01a80111c6e1864709401182fa3bac7788eaf0b960042080c161013615547a840ff862a05b40a882eb0dbe53f4004841f09d246942ab84a702c205740b180ff074e17c41e885c504de178c00240ff82c205740b1837507360d94a4d9223000b2e7c21d8c97065e03fc002912b020228fa002ca3d000a2f32080d12b0bd229142818a2e81ff2da45b38b550cf62dba049cc990e3a006407f959d01261534aea817b2b06507c7ba87710732040207fcc9905e61dac255801901fe53fc65142f38032040ca7f82f282074984081957a85e7326400c877505e61dd47ba871d0e8655ec25a848d00261ccc9e88101843601ca07fc77501fe326438e80190e86040400984b505e705440b68eab09c1040647480b51452144424a40ff99320404255876b01fe004c16e92ff11d1040664c871d00324904080801311d24fc4177d41f1ee9040638e8743267a12d493081012ada3dd207fcc990e3a00643a1884509561dac25484b501fe55b416ed0b7027b33ec16e4137828204dc09e8e9d24c2396216fce1b05f23722136d2a304da565c20440df81be108471e81891df1035618280d51db2) (ReplayFast.packedGroup 6 0xe6c37c8a1d006601140b1806100da0d6405382f7009e08641fb805d00d21f1c98d819e80d34624055405d9b2a0c9c6d340459b6251ec80391cb008a4002027cf911b4637fc8e58f8d008b4ff42b6879e806700a41cc839b00623c947988e9d1e7a0c9c0198f1505ee4e14783404380520e640b1838b006201b40228043002e3cf2021c05d00850116014839902c60e2c018806d009e011402ec2a527e205ec2bc805d00fa294a02ec53114a1013e01483990062321c50e816307360e2c030806d06b2005c76c8ff511020c9c027875d1f51013e50e8a191422029c386927d0a223f5408a8e7c808b01b40b180450d42010a022c0290732255a021ca190a7a2842019d261006200a40b6816307360fac030806d06b200cc50c83731422207429e87a30df202ac6ce8d95026a029a019d261006200a41c5816d04ae47e40c04017806200a41cd838b00c201b41ac839900864fc402780171cb239b46e48e7501b605040b180a704a6398c10c806b1cc9005e01483990086013c1c593f100620e6c00b86971e4a39ec0b8941f0446029200bc02900620e64021838b27e2013c034813700c201b41ac816302e2005c7a8804501b6029c1298dff043200cc0be8bfb1c0d00ce0198a690a220452022ce9d1bea2fec07c875f073e4e1481c4017808605c40b1802900620e641c593f1009e01a4109813700c201b408f941f09e2017400b81911eba37d43e087c5286e359c02287fd11aa1c846a492c1019613540888b05057203d202ec493042600a4018813707160184036835901b6029c129805d1f1e38ec10c8fbb00d709fc533405d80d6011402e89351c7a144409140699e6251ec0b8941f01b6401c801856b0149013e014838b27e200c41cd821b0202013c17c82fd1f8a3cc47be8171283e04ec10c83f5070a3e8c2b5820704fe0dc4161404f806200a41c593f104360e6c72c8e6d1cea036c0a0821305ee398c0b18171283e08641fa83851cca15ac13f819f0f9201a47998e8108621e1a021c02907320e6c1c580430c02013c0808d2100f639b473a8ae505ee399410c8e6280f70be417e8fc51efa2b9410c8fa2809f00a4018838b02f615e4287816300c201b405e804f14d204448908a6a809f05ec287816300da197c10480610cfe4aac80b8859119a2bd43c583b903f1010e018816300520e6c37c839900c201b41ac8093009e010c36e8697054a095c053404f9cb23c947988d9d1d3a0be4142404385be00a2018c39d005300c40b1801d00da0e8c2aa806d003a057c0b1925102b600a4018816700861c6441380d7229e0e940f98081214a4b2402788b100c5010e1d2872100c201b42a88737201e3f7c7fd8d671cfd00c6014801d00c201b4018804302be058c92883a703f61cb4902873b0e7a01ec06b85510e6e3d248078fdf1f123b94818903701b608341fe84671cfe0bf40874043808607e2018c029003a01b40009251006249dc86a922b21ea092c079867902c608fa018d1e3003a4944030806d03f6517c0b18555116200340248f491c5a3e248cb920524c2507c02280cf02623fec73f9031041e01aa014c01d00da00a48b1800080530074036802900620e9c90280ff24ee47e2018cbfd0052007403683a7240a03fa014c029003a49440af815b02d60684018809104b213da048d25102be0efc0d2816303f605a4413801d00c201b404892c9298648a49c286db03ea035c0d8832f0b7a5662048c16b02c6209c00e806d0aaa0bfc06f402980da458c00ec06d0a360074014815f02c6056c0d380f524a200c404883a70ef616042be9205016e031c06480e2816f12fc3ff868f0372054405b8112812307ec01490f524a2057c0ad803101ea069c00e8061050e03cc066809100f61dec1d0857d009603bc0e581eb15ea089c39181b8812300a407a8287051e49440ad851b05d2435422d863d0122022a066c163019a0072014c01d02b20b3c1659277245248841d280f50a3a146c030815f0ef616042be83a10052039c0b680d881df051416e82f70095036692882f100621b6c369855b023a0c848df8087052a11040e392231ca6357c9e6902d1e963ff47c58db701b23492073d25124520bc40af8031059e0b2c93b92210da60e9407a806100da03bc57a91bf15ee19545774029803a056428d83a10ef6494491482f102be00c416782cb24ee488437282b501ea0184036926109e211341ea80ef15ea30ec6118029192e0eec0bc80d30cda06bc24f94d91e022c3200ec061034e04f4006920524c213c4a0f877b01ea255c3c381fb08ba49440af80f301ce01ec91482b501de25bc00e8af5079a0aac578413d82ae47e205eca11142628640a389f480f70774a2f83a680c301ec8fc806100f60dd405e9197240a0e9c0fd828f000102f6036837500c202f407fc13f0019018605e807b06ea01b441383bf02be03fcae181fb02c601841b8855501a902f60d380f5017a01ec1ba813d0f0e472c00681fb01e504f6a0f8375017a003403d91f8819b01b42ac40bd8ef607ec2c080f50af2069c03d806d00c2033407f837103f601ec1ba80bd027a03ce9029197051e0e9a066c5790b020dd4928815f02b600c4064d0d50c9e18f40ad86a3087e02440b683c508d2255a05ec07b06ea4fc406380e30d46435203dc163019a01b42aa80cd019248a437286db00da))) (q (q (ReplayFast.packedGroup 6 0x118432b8531005e2da425285bb01a500be1978b550cae140c33d85e7065e2b5c1768b67069a05840174069865e1bcc034865f06e2011403685310f0a1212037cb1725a62c72036c0690de601b417280fa80db00640228b6e80d30cbc939804500d214bc17a804880d300645108785146901260198045003200cc9398a45065e00cc3c29273144500ce019804900d200643508a4480d300645c4801907261b8c05f80690aaa47e47164069803202fc197851923f238ac5b780bf0d0223f4838836d06be20ec311856d08ad012600c8033065e281454282e300921b8c543836d0f122adc1ae9169118e3e548e380010a722afa024c0190d422812019c32f0f0a01240198a870d42058c4ff403380320cbc3c2804900d221bc466878b11a61f0c1c3870d00da01bc0b18555146202fc0cb811f006501be1978785144501b600c832f0de61e14350839300da56fc031c019016a000413a8201245a0864031844f06d501b605a86a1065e143c8fc8b55032606642b588e91f9501261978785009201a650e86a116310126386838725e5010e00c8007036d00e600c855680470b8c19b87070fee1ff41018301065a31cc1954021869a076c9448611062a183c08d808b076e02c200cc1430086008c01c877500320e3c3b580210486410c2119196804347e47ba40198eea0cbc010876700321dd43b88043004600e403b936905ba098c211812c804300640118039009100663ba877100321d0c8fc91d928961a2c041807f004255d4700956d01ee042c07e80690e3a01ba034c7750086008c01c855107be09943b68069030e07b2010c02300720084ab4900b1e6e04b40bf8ed480d33b44805900d201239dc13b83f91011010e3b8877522de326438e80230072010c92080c705dd010e3ba877122de3264011803909561dac8ec82dc8047010c3b580390ee20e8c02181a1034e0064864806d193215440108075035a01a499d812d065e008c657807b1da2402484b821680f7069c1bc81f080eb04b4584406d80da010c2a6851d034e066401c832f0cae091a036c771008615340d38019065e052c84e4043873a209c01c90c901a900e63ba8043073a0e8c01c40538a5614bc5be4039807201b403e8211008643241978019095e059c0b5861f01be05841764043807201f43b8832f04223264036801900a60d2c03a804f23f2512c8f191d9071e013404187cd045235cc021895f05f601ea03ac05300fa00e41088771193201b400c807505260e8474a407580720464036801923f2490436c956d02de4792029c07d007208443b88c9900da0064029807523f20e3c0a74075852605bc7a881cf09d20bfa029c03900fa1dc41088c9900da004c00c874306320c5436d86e52482024c03a868700a609ec1494093a3ca12d203ac03900fa01b418c86e50ee20cbc287959300e901f6aaf8771048601de00c814b00ee0612036c01900da1dd43b88185065e052c03bc00b0dd64db45aa40758032052c6578185240e2da2036c76b007215343b8884500da008400c807701260bec03d82b7035a101c3b1807480f7409c03d807c812701b430480918c5e0ada03bc54d007208443b8884500da008400c8077074e023417d82d70596031c25f862f061d02368f181ca80ef00e4036854d0ee20844422801900ee0bec0e592ff0a0e027a03bc039016a0e842838e9502f500e603b803900da104a040c52b0a4a14bc5c540398ee20614121855b00ee00e400c87210dd6052c0408a8680ef00642764035837a0dc41b78ad88047403476b81891c41001e64c8009000e15f42a94017a4b20032003c00902aa32643709259006a0e641cd8093000e343c6988cf919623204109817d18864bfc8fc944b182e09e409282570585001e0aa80350732002464c86e124b2024c1cd84cb0122001c8b180232492005c0bd808d0879005e7ba809502da18cc152801700e5001e0aa94e50d2e084c7ba87210ef61cac39987390a9e1e4c03b8007012a05b40b28633002f07ec00b40079eea1a5c00386f9030205ec12b81fd19360a2a03bd4e50d2e084c7ba817102de1be40c082a5055e095c03b4091a5fe47e404d804502ca53f40858109004615e41664035a4b200240aa8029001a47648f1809b25fe00d42c494fc8013024484c8161018a49640489099012e055464c87390362155c00482910f260e6c34b8ecf0d1e1c4204bc4c7012315f4001408180160cbc0fb8b5480831444192804080fb13c4777407b82fe06247a990c91c6900e6345838f059600e4950406d8a92000a035c149088901a67bb80ba80bb206c128404f87320032022c38b0051010e34782b508ba1ba42568f5e8043557c021814308ba106c28c802102d2111421e83a5065e118490f90c902ce4b2c64c801907461dac3b8938f012e4cec0ff8d45031e041c022868f037e3f4475e82a31cd5011681090051dee0a8c743402189e2010c3b587630a32050c64c845d00321d14197802123c64bfc04c83a68087564c22e86d90a32010c19786cf02d2180c1ce876c8087050c64c85190c12123c36c86e50da20064150804302d205b43498045058e0c64514404589e20c22021c41b088a072421e4033808605bc0188029071605b450e83990736024c37c8033008a3dd46da91cb2036391c3cf93fc808b00a41c583990062010c0b6816f0126) (ReplayFast.packedGroup 6 0x541c48023119a1e2cadf807f022a011c2f98a3d0bce009400a8389004623343c590ff00be2822012c0150712008c466878b2b7e143c46888770cae04540d38013007a00b4905834b069200942348205016653f2023c389034e244419980c5074d00de00a8389004623343c595bf00fe233c43487fd0fee234443b81150ab62874044808f141a0aec15e8701071224b43ad86c1066e0b8c2fb80470242015c19a80370605023eadf850f0cae069c174815b0f4a28f4016803d0bce1a92044c0150712008c466878b2b7e01fc4688a1d022a007428788cf10d221dc3f3867105120e6438086571e0217e49988a3d0ce21a540d3855b007a2834476833700ce3c6203fc00f0056290a00fca1d03f6006c00f8b1c8047005408a956124224e4c28e853d00062e5200ac657022a005407b8023008a007403081fb05d20e6c067807f00ee033403681130cea0e642bc894d12c6255c04489430376086408d809f116a02bc047807a815f1c1c0d3855b0be64d7421794d90b5e04e419c8d7b18ad027e43b865d0d2a01ec22e8104811f076427a8104804701d4067807f05ce005407b919106f201dc00d901511764254939915300d900562028015008a008c0478098804700549398015008a01fc20280d921fe230445d90950046027c03a402390d2039c0118a1c813f49a406740938132032c9348096811f032c8c89273012d005603f801500f9022e08a82b90e0e19d432b81a70ab621dc0f48c2a8113045415c87070cea195c0d3855b21fe259446188c110d207a200ac1150112058c00e839b03f6018420281a7011602f405f80c901fe024c04f833721fe005446085790732246c4348fbf1e523fcc23f9485207a0afc16080c08117022c1b88076811719d41cd8657022a069c2ad90ff118623041cc8869019e01dc089870703d25212044c07506b201cc32b957900d9021e97f82dc810b08dc50e40799d9e35a42be8f26807f17e40d3855b057a1a3c2368f430b023d2201ec94d0026069c333802d0bce118c22e8105014601e49bf84b6805b199c009843b0b8202bc05181d9051a05ea011c7610dde008a015c0b50056143c0428089003603f416a808f03ae00b408e817b1c9e00f405a850f00560214044801b0d4203f416a808f03ae00b408e817b048212bc28e9273049e07e40198072805b19ac05a8e4f005a111a015c0b50a1e021c015803f29f619ac05a81a5074a022c72783c9088d00fe0d081168057021c01580b50036143c01f81e1074a023c08bc11702f5021e05a850f02320e940bd800101fa006c08e8087084619ac05a812481fb49cc33580b50036143c0d394e321ca03f44318087010a04641cd82810b02049620c8c270146074208cc66b016a006c2878e4f0482428401f4065816a3804006839b0481006e287801b03460084047811903aa019200dc50f0036024605a866b047a008408d8119011e18a40ea81150535008633580b519c605ec0d081a5074a022ca8a8e4f14c5006e048850f069a0084335801b0c66042e1a681cf129a049c010866b016a0c4c2238c4b0026046c04783b7061641b432684970e32042a091cb9b05350246237850f0246338c05a860902f602440d0829a8247046c287816324e655f405a866b0c1213040478167018a101c11e830d077a0e9a00cc01913c9047e00c830480bb006402e40278032009a08ac01922c5044e00c902282230064153410f8032417a085c01903f9017e00c805e821300645cb4107803206c2080c01903c903fe00c811081f7006413740f980321b8a07bc01907cd03be00c867681cf006450f40e5803206da071c0190455036e00c89f681b300648cd40d7803252d2069c0191459033e00c8b34819b00644dc40cb80322b4a064c0191509031600c8392817f006449440bd8032249205dc019153502de00c8b5e816300645f840ab80321552053c01914e5029600c8b7281430064580409f80322ada04dc0191685026600c8ae0812f006450c40958032297a049c0191409020e00c8a5280ff00645ec407d80322bda03dc019179901de00c8a4480eb00645b7406f80322e22036c019155100be11d832f0a620114004802f2b6e01bc03688cc80df21bc130402f801201141978531005e233443792c1070201ba017c6eb0012011411d832f0a621e2c03a886f005e1c0c50e40758032000419785310dd605240b988750e42234446788d300ea220c43487c30a1e0bb425084a503ce1d1420d82a9056619f432f83510142057411784e91632155c03b8b670b3209cc44581b501a62da42fa91ff0bd6227c0ca81ee80ef10ec0da853280eb23343c58009008a01b4375929503cd01b600480452b6e290c1a88840805f21bc50e836f00dd00260fc832f001200bc9398a2f0a62070c43b8657008a09e42308f71090219c42988a2311e223b41c0829715f6066c0ce826a805f00bc1a6894d0012195c1978531008a0bb49398161144628bc1c0845901ca234446685e720ee10ec51e867b143a28fc0e086890e2e18c411c402f801201a49398a0c80130cbc338822d0cae14c4022806916aa468c00481c310ee3dc42f38ad7069a2534005816108763e944068b18801319c4116804500d22b5c00c832f0a1e0d341768161005e00242ab8467294a187a017c32f05da05841a6894d0ce208b4022806916aa)) (q (ReplayFast.packedGroup 6 0x40098183036a0274039959301d208d40b0851d01f6031437d824d00920054001800100321ffc0a2825304aa021c1194019800600040784015874606cc07540138006002400381f900020cbc28c841b00d603ec0628169074e42a4325400f8006093c0048007091207e4ac9851d009201ca004c0070012002e00181f90a320242004c0030016001c0b185190292106cad8802f018a003c380802d065e14c40fc81e70942431c58c8a87259a064c5b4819904fa0022007c00303f2079c5538cff16d9002e00181f901ee001c0b18519012201d403b9191019d00260018001074e11a405982ac800f002c003832f0a220024014839903f600c402280ab001e255c930816f23f23d42007c32f0a221494007806d0d8601ba007c033012d00260018007065e00240159273018a002c036852500c500260038009000607e404d80a5016208840414009865e149403a81090081001e0038003065e14c40fc800b094a31dc7ee8b1909f6196c32f8b6703ce1304939803315ad001e001832f03f2018400594ad25e5001607a8003800a00740038101001e00140368003002a004c002800700fa0dc400c82b9046219d400e851109c6096c2f381bb2a56000a003c01d00061dec1978511069a003c003800500120e6c062811112c64a049308219022622fc0674009803a000c3bd832f0a22003c002802901f2002200ec14d0026001403a800f018a001407c800706de044c0c54013800e001403b400f80060054002800f0032011400380d921fe22ec84a80930ab601a2007c045000e0014001877b065e003c03a807705da0dbc009839d074a000c1a682f5000a1c840b38827019e009c73b847918be3fba009c0030ef60cbc0028045001e01d4003807705da143c009804301ae033c2d18351232201bc0b0889b0de212dc7b8807b078e0922007c0030ef60cbc0228007000a01dc03a81c50016009c004c007000a01dc067805100e9001e003801d0006002428c80ab24e60d344a6832f000a4a0407c80c5001e03b4879812908460152007c51924e605ac8fc80648013042c0104007803a00ac32b80050d42001c197824f24e600cc29780e3016e315405d4007800a1a8400e832f0196026400380a103be49cc0534007803a104a002c0090ce2008c0028007003e156c28c800f2b5a234c3e18025045a010c0cc90811439009601286710046001400380030ab6003cad688cd0f16007c28c8163144641d456b821100860e7458c831b015100960b184a4803f49cc0168024801f058c5b0800f07020092007cb61045a28da002c009000a058c00780c4800b0014004c01f0015001601180090009003e01180098ab6002400140058cae008c2ad8671000600a40168c9d11a221dc0078037056a1a5422e8519000a192a007c02300061c64338800f08ba11845aa8609045a28ba007c199004600b43388297005605840b3800e805b0e24016400f804614c432b86710006327431588d1119a234c2f388770f161e3434a8575001e132c1a68cb5063d00de0868002804b156c28c802b0c12039422e8199052d008e00a8002803f00741978511059100763bd8002802b1dec197400f89da390c66c4003801e49cc00e800f008a00543388115003e009400188d1119a1e2c87f803f16ce005408a800f008a007c01180250cae000c468801d119a1e2cadf8b19070e143c43b8013034e00dc01e866706660d2c1a4891109ea179c051920b02060e641d094fd01c2037201bc115002a003c022801f0046009432b800311a20074466878b2b7e2c642878877006e00f201fc65d144500de1c3833306960d24486820516cd000e1ca95a30a3a14f40018b1a804b007c00a8671045a0212011c015003e00740078115004623343c590ff00be007408a8015001e007c01188cd0f1643fc46787fd0e020114338812b070e00942f385ef16d200dc50483370eb64e0c31081bc806f1c940394025802a007408a800f003e008c02288cd0f1643fc46788690256521403940238e0201149c995a32b1e0e0428e853d00062d6200fc01d001e011400a8671148608b401180d121fe22ec30a801e804700543388a43045a2104007401f872a2c7200ec00f008a005433886eb060e10147ee95ab045a290a007c01d0dd60c1c202800f0982290a00ec015006e0e2401188cd0f1656fc0158115006e00941cd81a7002a0e2400e8023119a1e2c32b82b511a221dcadf90ff00b241dc87a80f305020e84025857d011a1c8c007801f10fa28aa01bc015022a00b401188d1119a21dc3c595bf0a1e00dc00e81fb02660e6401f89fb20ea299a01fc02d0cae0ba401e87a5154500de00a802d150e00ac16d402d80c20e045434025802a0e2401188cd0f1656fc016802b004900b600a8389004623343c595bf00fe1c04467886911a221dc3f387e10ce2195c08a81a70ab641d412e82b91112268461582890d2a082c05c85f700ce3c741cc808b1e3250940388e5124c23a32012c0150712008c466878b21fe56fc03f88cf10d2234443b8657022a00dc01282f52af24cfc47588e7005a179c496812a805b0e2401682bb057a0bd438081a70ab600fc231891111920cfc17b83f90fa61e5478487a1270a4ff448093f11b3d00fe2fb80c5007d00b63808671034e156c7808695025e179c22e80671e3a0e6403c4025806e) (q (ReplayFast.packedGroup 4 0xa40078153001207e41d19367009e2d24aec80c700260392005c003001200040058011001a0e9a008c003001600a400780010342048a005c0030052003c004821102a60004056801b03f20cbc0088091120a002c2608275016a0b140ea80810a260a0c07d80150aba2cb2008c003001207e400081550562005c1d3801101850056001815300120e8c02780e523f2004e0b892708023000c0a9826705a600ec958400f8006000400783a700124b2c86480d5000600240fc815525960cbc02982fb1c7640c40c48ef4801f0024a08800f00120e8c006d44b26ce0032007c003074600241978055208600040268011001e036c9f8836f04ae017468e40118746002408393670021003e001827907460024072832f2086143c02a8013001e0d2c0fc8015020e04b418884cd09aa2eb200ac00303f200545b6836f143a0dec04a4015800600041d1832f009a143c00a836f143a0dec087401580061bac1d1833300120004197811f00ba3b1c12f8015115e21a43c5842d252a034a00ac00300120cbc394872704d2135c10a896d23ed003e00181f901a2017c202800e8027000c00481f9065e0bd402d803501b204ac3778c5d0e0a14a4434842c801f0cbc56a80990bb62822004c00702c6000c00481f900e601a4001800f0012001c244874503f2) (ReplayFast.packedGroup 1 0x2800300020e740fc800901de14640034001801200e40018009000200a4007800b074e4b2c0b590c90056037a005c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32483 : (runProg 6 (evenMask 217) (s32483,get4 s32483 0) p32483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h77 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s32483 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,Z7720,(R u1 Z4 1)⟩,⟨(R Z969 u91 91),Z5066,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),Z5974,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,Z6962,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z169 68),Z3787,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z5217 u91 91),Z1137,Z1137⟩,⟨(R u57 Z2097 57),Z6224,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2822 53),Z7149,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4186,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,Z5396,Z1311,Z1311⟩,⟨(R (R Z2319 u13 13) u61 61),Z6498,(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,⟨(R u57 Z3000 57),Z7400,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4528 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1569 15),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2488 128),Z6717,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3317,(R Z7522 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7761 u94 94),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z5104 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6042,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),(R Z6996 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3830,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1169,(R (R Z5270 u42 42) u106 106),Z1169,Z1169⟩,⟨Z2216,Z6322,Z2216,Z2216⟩,⟨Z2895,Z7204,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z499 15),Z4242,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1344,(R (R (R (R Z5454 u42 42) u91 91) u103 103) u106 106),Z1344,Z1344⟩,⟨Z2403,(R Z6546 u94 94),Z2403,Z2403⟩,⟨Z3052,Z7429,Z3052,Z3052⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4568 u42 42) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5749 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6797,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,Z7821,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5153 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1972 102),Z6090,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2743 117),Z7034,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z3876,Z304,Z304⟩,⟨Z1198,Z5306,Z1198,Z1198⟩,⟨Z2237,Z6370,Z2237,Z2237⟩,⟨(R u57 Z2922 57),Z7235,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4309,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),(R Z5485 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2419 15),Z6592,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3102,Z7454,Z3102,Z3102⟩⟩,⟨⟨Z877,Z4604,Z877,Z877⟩,⟨(R Z1736 u42 42),(R (R Z5770 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2608,Z6886,Z2608,Z2608⟩,⟨Z3463,Z7634,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R Z5193 u91 91),Z1103,Z1103⟩,⟨Z2038,Z6162,Z2038,Z2038⟩,⟨(R u117 Z2780 117),Z7091,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3958,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z5339,Z1235,Z1235⟩,⟨Z2274,Z6434,Z2274,Z2274⟩,⟨(R u121 Z2942 121),Z7260,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z4360 u91 91),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R (R Z1472 u13 13) u61 61),(R (R Z5542 u42 42) u106 106),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨Z2458,Z6658,Z2458,Z2458⟩,⟨(R Z3237 u61 61),Z7483,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z914,Z4682,Z914,Z914⟩,⟨(R Z1814 u103 103),Z5795,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2662,Z6914,Z2662,Z2662⟩,⟨Z3531,Z7658,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3586,(R Z7734 u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),Z5074,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),(R Z5989 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,Z6971,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z173 68),Z3795,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,Z5231,Z1154,Z1154⟩,⟨(R u121 Z2121 121),Z6297,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2845 117),Z7167,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4196 u91 91),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1317,Z5404,Z1317,Z1317⟩,⟨(R u77 Z2334 77),Z6512,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u57 Z3010 57),Z7409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4540 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u128 Z2492 128),Z6725,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3325,Z7536,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7783,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z5108,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1957 102),Z6054,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2728 53),Z7004,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3840,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1176,(R (R Z5276 u42 42) u106 106),Z1176,Z1176⟩,⟨Z2221,Z6330,Z2221,Z2221⟩,⟨Z2901,Z7215,Z2901,Z2901⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4251,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1358,(R (R (R Z5465 u42 42) u91 91) u106 106),Z1358,Z1358⟩,⟨Z2407,(R Z6554 u94 94),Z2407,Z2407⟩,⟨(R Z3075 u64 64),(R Z7434 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4573 u42 42) u106 106),Z811,Z811⟩,⟨Z1659,(R (R Z5756 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2560,(R Z6819 u94 94),Z2560,Z2560⟩,⟨Z3385,(R Z7594 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,Z7830,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5160,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1976 102),Z6114,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2748 117),Z7044,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3880,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R (R Z5316 u91 91) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,Z6390,Z2241,Z2241⟩,⟨(R (R u57 Z2929 57) u61 61),Z7243,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4314 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R Z5496 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2430,Z6610,Z2430,Z2430⟩,⟨(R u62 Z3177 62),Z7458,(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨Z888,Z4624,Z888,Z888⟩,⟨(R u102 Z1750 102),(R (R Z5775 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2613,Z6898,Z2613,Z2613⟩,⟨Z3471,(R Z7643 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,Z5200,Z1118,Z1118⟩,⟨(R Z2053 u38 38),Z6186,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2786 117),Z7109,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4134,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R Z5373 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2285,(R Z6453 u94 94),Z2285,Z2285⟩,⟨Z2946,Z7269,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z4382 u42 42) u106 106),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R Z1495 u94 94),(R (R Z5546 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2465,Z6666,Z2465,Z2465⟩,⟨(R u128 Z3246 128),Z7499,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z922,Z4696,Z922,Z922⟩,⟨Z1818,Z5808,Z1818,Z1818⟩,⟨Z2667,(R Z6936 u94 94),Z2667,Z2667⟩,⟨Z3542,Z7678,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7739 u94 94),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z5080,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z6006,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,Z6977,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1158,(R Z5261 u103 103),Z1158,Z1158⟩,⟨(R Z2131 u106 106),Z6306,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u64 64),(R Z7192 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4214 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1330,Z5409,Z1330,Z1330⟩,⟨(R u62 Z2351 62),Z6526,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u57 Z3014 57),Z7417,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z4554 u42 42) u106 106),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨Z1594,(R Z5725 u103 103),Z1594,Z1594⟩,⟨Z2498,Z6749,Z2498,Z2498⟩,⟨Z3351,Z7561,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7788,(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z5140 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1963 102),Z6066,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2735 53),Z7013,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3860,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1180,Z5285,Z1180,Z1180⟩,⟨Z2225,Z6340,Z2225,Z2225⟩,⟨(R u128 Z2905 128),Z7224,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z546,(R (R Z4274 u42 42) u106 106),Z546,Z546⟩,⟨Z1367,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1367,Z1367⟩,⟨(R u15 Z2411 15),(R Z6560 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3089 128),Z7441,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4577 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z5761 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6836,Z2585,Z2585⟩,⟨Z3417,Z7602,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,Z7837,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1078,Z5165,Z1078,Z1078⟩,⟨Z1986,(R Z6129 u94 94),Z1986,Z1986⟩,⟨(R u117 Z2752 117),Z7070,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),(R Z5324 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2249,Z6406,Z2249,Z2249⟩,⟨(R u121 Z2933 121),(R Z7248 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1436,(R Z5505 u91 91),Z1436,Z1436⟩,⟨(R (R Z2449 u79 79) u103 103),Z6630,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7472,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z897,Z4652,Z897,Z897⟩,⟨Z1773,(R (R Z5780 u42 42) u106 106),Z1773,Z1773⟩,⟨Z2639,Z6906,Z2639,Z2639⟩,⟨Z3491,(R Z7647 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z5204,Z1125,Z1125⟩,⟨(R u102 Z2068 102),Z6198,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2808 53),Z7122,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4151 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5377 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u106 106),Z6462,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7279,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z4404,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u62 Z1518 62),Z5558,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2475 u64 64),Z6682,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7509,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z941,Z4719,Z941,Z941⟩,⟨(R u4 Z1828 4),Z5836,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2674,Z6941,Z2674,Z2674⟩,⟨Z3548,(R Z7691 u94 94),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R Z7755 u94 94),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z5087,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6022,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2716,Z6983,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R Z5265 u103 103),Z1163,Z1163⟩,⟨Z2196,Z6314,Z2196,Z2196⟩,⟨(R Z2885 u64 64),Z7197,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4228,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1337 u94 94),(R (R (R Z5421 u42 42) u91 91) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6538 u94 94),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 Z3028 121),Z7423,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z758,(R (R Z4562 u42 42) u106 106),Z758,Z758⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5734 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6784,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z7575,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3661,Z7809,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5149 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1968 102),Z6081,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2739 117),Z7024,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3868,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1186,Z5292,Z1186,Z1186⟩,⟨Z2233,Z6354,Z2233,Z2233⟩,⟨(R u57 Z2917 57),Z7229,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1403,(R Z5474 u91 91),Z1403,Z1403⟩,⟨Z2415,Z6578,Z2415,Z2415⟩,⟨(R u128 Z3095 128),(R Z7448 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z859,(R (R Z4587 u42 42) u106 106),Z859,Z859⟩,⟨Z1706,(R (R Z5765 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2601,Z6871,Z2601,Z2601⟩,⟨Z3427,Z7620,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3733,Z7844,(R u4 Z145 4)⟩,⟨Z1093,Z5183,Z1093,Z1093⟩,⟨Z2002,Z6146,Z2002,Z2002⟩,⟨(R u53 Z2757 53),Z7079,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3930 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),Z5331,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2264 u42 42),Z6418,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2937 121),(R Z7254 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,(R Z4352 u91 91),Z595,Z595⟩,⟨Z1447,(R Z5534 u103 103),Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u103 103),Z6644,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7477,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z905,Z4676,Z905,Z905⟩,⟨Z1789,(R (R Z5787 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2649,Z6910,Z2649,Z2649⟩,⟨Z3500,Z7654,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R (R Z5212 u42 42) u91 91) u106 106),Z1129,Z1129⟩,⟨Z2076,Z6212,Z2076,Z2076⟩,⟨(R u53 Z2818 53),(R Z7131 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4172,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5382,Z1300,Z1300⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,⟨(R u121 Z2976 121),Z7287,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1565 15),Z5583,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u128 Z2483 128),Z6702,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7516,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R Z964 u91 91),Z5059,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5914 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2684,Z6947,Z2684,Z2684⟩,⟨Z3568,Z7701,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,Z7724,(R u1 Z8 1)⟩,⟨Z970,Z5070,Z970,Z970⟩,⟨(R u68 Z1853 68),Z5978,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2696,Z6964,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z170 68),Z3789,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z5219 u91 91),Z1146,Z1146⟩,⟨(R u57 Z2099 57),Z6226,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2833 117),Z7160,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4188,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1312,Z5398,Z1312,Z1312⟩,⟨(R (R Z2320 u13 13) u61 61),Z6502,(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,⟨(R u57 Z3001 57),(R Z7401 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4530 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1570 15),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2489,Z6719,Z2489,Z2489⟩,⟨Z3319,(R Z7525 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7763 u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z5105 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1951 102),Z6046,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2724 53),(R Z6998 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3833,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1172,(R (R Z5271 u42 42) u106 106),Z1172,Z1172⟩,⟨Z2217,Z6324,Z2217,Z2217⟩,⟨Z2897,(R Z7205 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z512 15),Z4244,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,(R (R Z5461 u91 91) u103 103),Z1346,Z1346⟩,⟨Z2404,(R Z6549 u94 94),Z2404,Z2404⟩,⟨Z3072,Z7430,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4569 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5753 u42 42) u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6803,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,Z7585,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7824,Z88⟩,⟨(R u117 Z1062 117),(R (R Z5154 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1973 102),Z6092,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2744 117),Z7038,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3877,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),Z5309,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z6374,Z2238,Z2238⟩,⟨(R u57 Z2926 57),(R Z7238 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4310,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1417 u32 32),(R Z5487 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u15 Z2420 15),Z6594,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7455,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z882,Z4608,Z882,Z882⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5771 u42 42) u106 106),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2609,(R Z6891 u94 94),Z2609,Z2609⟩,⟨Z3465,Z7639,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,Z5194,Z1108,Z1108⟩,⟨Z2040,Z6174,Z2040,Z2040⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7092,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4126,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2275,Z6440,Z2275,Z2275⟩,⟨(R u121 Z2943 121),Z7261,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4366 u91 91),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R (R Z1473 u13 13) u61 61),(R (R Z5543 u42 42) u106 106),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨Z2459,Z6660,Z2459,Z2459⟩,⟨(R u128 Z3243 128),Z7484,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z915,Z4690,Z915,Z915⟩,⟨Z1815,Z5797,Z1815,Z1815⟩,⟨Z2663,Z6915,Z2663,Z2663⟩,⟨Z3534,Z7673,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3587,(R Z7735 u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z5077 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5990 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2701,(R Z6972 u94 94),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z174 68),Z3799,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,Z5234,Z1155,Z1155⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),Z7189,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4198,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1322,Z5405,Z1322,Z1322⟩,⟨(R u77 Z2336 77),Z6514,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u57 Z3011 57),Z7411,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4542 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1581 96),(R Z5717 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2494 128),Z6728,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3331,Z7537,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7784,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z5112,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1959 102),Z6058,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2729 53),Z7005,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3854,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1177,Z5278,Z1177,Z1177⟩,⟨Z2222,Z6334,Z2222,Z2222⟩,⟨(R u128 Z2902 128),Z7220,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4252,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1363,Z1363⟩,⟨(R u15 Z2408 15),(R Z6556 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3084 128),Z7435,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4574 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5757 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6820,Z2576,Z2576⟩,⟨Z3412,(R Z7595 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,Z7833,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5161,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z6118,Z1981,Z1981⟩,⟨(R u117 Z2749 117),Z7049,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u96 Z1210 96),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,Z6392,Z2242,Z2242⟩,⟨(R u121 Z2930 121),Z7244,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4316 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),(R Z5498 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2433,Z6614,Z2433,Z2433⟩,⟨(R u62 Z3178 62),Z7459,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z890,Z4632,Z890,Z890⟩,⟨(R Z1762 u106 106),(R (R Z5776 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z6902,Z2623,Z2623⟩,⟨Z3472,(R Z7644 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,Z5201,Z1121,Z1121⟩,⟨(R Z2054 u38 38),Z6190,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7113,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4135,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5374 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2287,(R Z6454 u94 94),Z2287,Z2287⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7274,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R Z4384 u42 42) u106 106),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1505,(R (R Z5547 u42 42) u106 106),Z1505,Z1505⟩,⟨Z2467,Z6674,Z2467,Z2467⟩,⟨(R u128 Z3247 128),Z7501,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z935,Z4700,Z935,Z935⟩,⟨(R u4 Z1822 4),Z5811,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,Z6937,Z2668,Z2668⟩,⟨Z3545,Z7679,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R Z7749 u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),Z5081,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨Z2713,Z6978,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z202 65),Z3805,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R Z5262 u103 103),Z1160,Z1160⟩,⟨Z2189,(R Z6309 u94 94),Z2189,Z2189⟩,⟨(R Z2881 u64 64),Z7193,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4216 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1334,Z5411,Z1334,Z1334⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R Z6533 u94 94),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u57 Z3015 57),Z7418,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R Z4556 u42 42) u106 106),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5728 u103 103),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u128 Z2499 128),Z6755,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3352,Z7567,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,Z7789,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5142 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1965 102),Z6070,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7019,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3861,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1181,Z5287,Z1181,Z1181⟩,⟨Z2226,Z6342,Z2226,Z2226⟩,⟨Z2908,Z7225,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4276 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R (R Z5470 u42 42) u91 91) u106 106),Z1394,Z1394⟩,⟨Z2412,(R Z6561 u94 94),Z2412,Z2412⟩,⟨(R u128 Z3090 128),Z7442,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4578 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5762 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,(R Z6839 u94 94),Z2598,Z2598⟩,⟨Z3418,Z7603,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,Z7838,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z5171,Z1087,Z1087⟩,⟨Z1990,(R Z6130 u94 94),Z1990,Z1990⟩,⟨Z2753,Z7071,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R Z5326 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2250,(R Z6409 u94 94),Z2250,Z2250⟩,⟨(R u121 Z2934 121),(R Z7250 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),(R Z5507 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2450 u79 79),Z6634,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7474,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z899,Z4656,Z899,Z899⟩,⟨Z1782,(R (R Z5782 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2645,(R Z6907 u94 94),Z2645,Z2645⟩,⟨Z3493,(R Z7648 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),Z5207,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z2070 102),Z6202,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2809 53),Z7124,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4152 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R (R Z5378 u42 42) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2292 u106 106),Z6466,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7280,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z689 78),Z4406,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5565,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2478 u64 64),Z6690,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7510,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z942,Z4728,Z942,Z942⟩,⟨(R u4 Z1831 4),Z5854,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩,⟨Z3550,(R Z7693 u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R Z7756 u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z5088 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6030,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2717,Z6989,Z2717,Z2717⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3827,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1164,(R Z5267 u103 103),Z1164,Z1164⟩,⟨Z2198,Z6316,Z2198,Z2198⟩,⟨Z2891,Z7198,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z478 78),Z4230,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1338,(R Z5423 u91 91),Z1338,Z1338⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6541 u94 94),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 Z3036 121),(R Z7424 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4563 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5737 u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6787,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,Z7812,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5150 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1969 102),Z6082,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2740 117),Z7028,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3873,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1189,Z5297,Z1189,Z1189⟩,⟨Z2234,Z6358,Z2234,Z2234⟩,⟨(R u57 Z2918 57),Z7232,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4292,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1404,(R Z5476 u91 91),Z1404,Z1404⟩,⟨(R u15 Z2416 15),Z6580,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 Z3096 128),(R Z7449 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z864,(R (R Z4588 u42 42) u106 106),Z864,Z864⟩,⟨Z1712,(R (R Z5767 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2602,Z6875,Z2602,Z2602⟩,⟨Z3428,Z7624,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3735,Z7846,(R u4 Z146 4)⟩,⟨Z1098,Z5184,Z1098,Z1098⟩,⟨Z2003,Z6148,Z2003,Z2003⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7086,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3934 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),Z5332,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2266 u42 42),Z6422,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2938 121),Z7257,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z4354 u91 91),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R Z1469 u61 61),(R Z5536 u103 103),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2454,Z6646,Z2454,Z2454⟩,⟨(R (R Z3233 u61 61) u64 64),Z7479,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z908,Z4677,Z908,Z908⟩,⟨Z1799,Z5789,Z1799,Z1799⟩,⟨Z2658,Z6911,Z2658,Z2658⟩,⟨Z3503,Z7655,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3783,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R Z5213 u91 91),Z1132,Z1132⟩,⟨(R Z2081 u103 103),Z6214,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7133 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4175,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5383,Z1302,Z1302⟩,⟨Z2296,Z6486,Z2296,Z2296⟩,⟨(R u121 Z2981 121),Z7288,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z4516 u42 42) u103 103) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1566,Z5585,Z1566,Z1566⟩,⟨Z2485,Z6704,Z2485,Z2485⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7518,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z966,(R (R Z5063 u42 42) u106 106),Z966,Z966⟩,⟨(R u4 Z1837 4),Z5954,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,(R Z6949 u94 94),Z2690,Z2690⟩,⟨Z3574,Z7702,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3583,Z7725,(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z5072,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5982,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,Z6967,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z171 68),Z3793,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z5221 u91 91),Z1151,Z1151⟩,⟨(R u57 Z2100 57),Z6294,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2836 117),Z7164,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4192,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z5402,Z1313,Z1313⟩,⟨(R (R Z2321 u13 13) u61 61),Z6506,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R u57 Z3002 57),Z7402,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4536 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1571,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1571,Z1571⟩,⟨(R u128 Z2490 128),(R Z6721 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3321,(R Z7527 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7779,(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z5106,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1952 102),Z6049,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u53 Z2725 53),Z7001,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3835,Z228,Z228⟩,⟨Z1174,(R (R Z5273 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2219,Z6326,Z2219,Z2219⟩,⟨(R u128 Z2899 128),Z7206,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z517,Z4249,Z517,Z517⟩,⟨Z1347,(R (R Z5463 u91 91) u103 103),Z1347,Z1347⟩,⟨(R u15 Z2405 15),(R Z6550 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3073 u64 64),Z7431,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4570 u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5754 u42 42) u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6809,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,Z7825,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5156 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1974 102),Z6094,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 Z2745 117),Z7042,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3878,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1205,Z5311,Z1205,Z1205⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,⟨(R u57 Z2927 57),Z7239,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4311,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),(R Z5493 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2421 15),Z6602,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7456,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z885,Z4612,Z885,Z885⟩,⟨(R u102 Z1739 102),(R (R Z5773 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2610,Z6892,Z2610,Z2610⟩,⟨Z3467,Z7640,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3745,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R Z5197 u103 103),Z1114,Z1114⟩,⟨(R Z2051 u38 38),Z6178,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u117 Z2783 117),Z7104,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4130 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5365 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2276,Z6442,Z2276,Z2276⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R Z4368 u91 91),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨(R u77 Z1485 77),(R (R Z5544 u42 42) u106 106),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2461,Z6662,Z2461,Z2461⟩,⟨(R u128 Z3244 128),Z7486,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z916,Z4692,Z916,Z916⟩,⟨(R Z1816 u103 103),Z5798,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2665,Z6934,Z2665,Z2665⟩,⟨Z3536,Z7674,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7736 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z5078 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z5994,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2703,Z6973,Z2703,Z2703⟩⟩,⟨⟨Z175,Z3800,Z175,Z175⟩,⟨Z1156,(R (R (R Z5258 u42 42) u103 103) u106 106),Z1156,Z1156⟩,⟨(R u121 Z2125 121),Z6301,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z7190,Z2859,Z2859⟩⟩,⟨⟨Z440,(R Z4210 u103 103),Z440,Z440⟩,⟨Z1328,Z5407,Z1328,Z1328⟩,⟨Z2342,Z6522,Z2342,Z2342⟩,⟨(R u57 Z3012 57),Z7412,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4543 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1583 96),(R Z5718 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2496 128),Z6734,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3337,Z7554,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7785,(R u65 Z32 65)⟩,⟨Z1018,Z5114,Z1018,Z1018⟩,⟨(R u102 Z1961 102),(R Z6061 u94 94),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2731 53),Z7006,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3858,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1178,Z5281,Z1178,Z1178⟩,⟨Z2223,Z6336,Z2223,Z2223⟩,⟨(R u128 Z2903 128),Z7221,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4254 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1364,(R (R (R Z5467 u42 42) u91 91) u106 106),Z1364,Z1364⟩,⟨Z2409,(R Z6557 u94 94),Z2409,Z2409⟩,⟨(R u128 Z3085 128),Z7438,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4575 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R Z5758 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6823,Z2581,Z2581⟩,⟨Z3413,Z7599,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,Z7834,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,Z5162,Z1070,Z1070⟩,⟨Z1982,Z6122,Z1982,Z1982⟩,⟨(R u117 Z2750 117),Z7050,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1212,(R Z5321 u91 91),Z1212,Z1212⟩,⟨Z2247,Z6394,Z2247,Z2247⟩,⟨(R u121 Z2931 121),Z7245,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4326 u91 91) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),(R Z5500 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2439,Z6620,Z2439,Z2439⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7465,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z892,Z4636,Z892,Z892⟩,⟨Z1765,(R (R Z5778 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2634,Z6904,Z2634,Z2634⟩,⟨Z3488,(R Z7645 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),Z5202,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2056 u38 38),(R Z6193 u94 94),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2806,Z7115,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4149 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5375 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u106 106),(R Z6456 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2948 57),Z7275,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z4385,(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u62 Z1507 62),(R (R Z5548 u42 42) u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2469,Z6678,Z2469,Z2469⟩,⟨Z3263,(R Z7502 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z938,Z4706,Z938,Z938⟩,⟨(R u4 Z1825 4),Z5819,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z6938,Z2669,Z2669⟩,⟨Z3546,Z7682,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7751 u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z5082,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6018,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2714,Z6979,Z2714,Z2714⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3806,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1161,(R Z5263 u103 103),Z1161,Z1161⟩,⟨Z2191,(R Z6310 u94 94),Z2191,Z2191⟩,⟨(R Z2883 u64 64),Z7194,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4220,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1335 u94 94),Z5412,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u102 Z2376 102),(R Z6534 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u121 Z3026 121),Z7420,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4558 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1637 96),(R Z5729 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2500 128),Z6761,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3353,(R Z7568 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,Z7791,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5147 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1966 102),Z6074,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2737 117),Z7022,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3862,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1182,Z5289,Z1182,Z1182⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨(R u57 Z2914 57),Z7227,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4283,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1396,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1396,Z1396⟩,⟨Z2413,(R Z6562 u94 94),Z2413,Z2413⟩,⟨(R u128 Z3091 128),(R Z7444 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4580 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5763 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,(R Z6845 u94 94),Z2599,Z2599⟩,⟨Z3420,Z7615,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3730,Z7840,(R u4 Z143 4)⟩,⟨Z1088,Z5177,Z1088,Z1088⟩,⟨Z1998,Z6138,Z1998,Z1998⟩,⟨(R u53 Z2754 53),(R Z7072 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R Z5329 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2259,(R Z6410 u94 94),Z2259,Z2259⟩,⟨(R u121 Z2935 121),(R Z7251 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4344 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6638,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7475,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z901,Z4660,Z901,Z901⟩,⟨Z1787,(R (R Z5783 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2647,Z6908,Z2647,Z2647⟩,⟨Z3495,(R Z7649 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1127 u94 94),(R Z5208 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z2071 102),Z6206,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2810 53),Z7125,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,Z4166,Z384,Z384⟩,⟨Z1288,(R (R Z5379 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2293,Z6470,Z2293,Z2293⟩,⟨(R u57 Z2955 57),Z7284,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4408,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1553,Z5571,Z1553,Z1553⟩,⟨(R Z2479 u64 64),Z6692,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7512 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z950,Z5057,Z950,Z950⟩,⟨(R u4 Z1833 4),Z5856,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,Z6943,Z2681,Z2681⟩,⟨Z3563,(R Z7694 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R Z7759 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5092 u42 42) u91 91) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6034,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2718,(R Z6992 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R (R Z5268 u42 42) u106 106),Z1165,Z1165⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,⟨(R u128 Z2893 128),Z7199,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4234,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1339 u94 94),(R Z5428 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,(R Z6542 u94 94),Z2401,Z2401⟩,⟨(R u121 Z3037 121),Z7425,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4564 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5744 u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6790,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3372,(R Z7578 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,Z7818,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5151 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1970 102),Z6086,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2741 117),Z7031,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3874,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨Z2235,(R Z6361 u94 94),Z2235,Z2235⟩,⟨(R u57 Z2920 57),Z7233,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4295,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,(R Z5477 u91 91),Z1409,Z1409⟩,⟨(R u15 Z2417 15),Z6582,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 Z3097 128),(R Z7450 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z869,Z4596,Z869,Z869⟩,⟨Z1715,(R (R Z5768 u42 42) u106 106),Z1715,Z1715⟩,⟨Z2606,Z6878,Z2606,Z2606⟩,⟨Z3430,Z7627,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3737,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1099,Z5186,Z1099,Z1099⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨(R u53 Z2760 53),Z7087,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3938,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),Z5333,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2267,Z6426,Z2267,Z2267⟩,⟨(R u121 Z2940 121),Z7258,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z4356 u91 91),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R (R Z1470 u13 13) u61 61),(R Z5539 u103 103),(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨Z2455,Z6654,Z2455,Z2455⟩,⟨(R (R Z3234 u61 61) u64 64),Z7480,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z911,Z4678,Z911,Z911⟩,⟨Z1805,Z5792,Z1805,Z1805⟩,⟨Z2660,Z6912,Z2660,Z2660⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5214 u91 91),Z1134,Z1134⟩,⟨Z2083,Z6218,Z2083,Z2083⟩,⟨(R u53 Z2820 53),(R Z7134 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4178,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1305,Z5389,Z1305,Z1305⟩,⟨(R Z2316 u61 61),(R Z6493 u94 94),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z2998 u106 106) u126 126),Z7290,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4520 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1567 15),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2486 128),Z6714,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7519,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R Z967 u91 91),Z5064,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),Z5958,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,Z6950,Z2691,Z2691⟩,⟨Z3575,Z7703,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3585,Z7727,(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R Z5073 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5986,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,Z6968,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z172 68),Z3794,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,(R (R Z5225 u42 42) u106 106),Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6296,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),Z7165,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4194 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨(R u77 Z2325 77),Z6510,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u57 Z3003 57),Z7408,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4538 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1572 15),(R (R (R Z5714 u42 42) u103 103) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2491,Z6722,Z2491,Z2491⟩,⟨Z3323,(R Z7528 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7782,(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z5107,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1954 102),Z6050,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2726 53),Z7003,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3837,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1175,(R (R Z5274 u42 42) u106 106),Z1175,Z1175⟩,⟨Z2220,Z6328,Z2220,Z2220⟩,⟨(R u128 Z2900 128),Z7212,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z523,Z4250,Z523,Z523⟩,⟨Z1349,(R (R (R Z5464 u42 42) u91 91) u106 106),Z1349,Z1349⟩,⟨Z2406,(R Z6553 u94 94),Z2406,Z2406⟩,⟨(R Z3074 u64 64),Z7432,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4572 u42 42) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5755 u42 42) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6815,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,(R Z7592 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,Z7827,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z5158,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1975 102),Z6110,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2747 117),(R Z7043 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3879,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z5313 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,Z6386,Z2240,Z2240⟩,⟨(R u57 Z2928 57),Z7242,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4312,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z5494 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2428,Z6606,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7457,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z887,Z4620,Z887,Z887⟩,⟨(R u102 Z1744 102),(R (R Z5774 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2611,Z6897,Z2611,Z2611⟩,⟨Z3470,Z7641,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3746,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R (R Z5198 u42 42) u106 106),Z1115,Z1115⟩,⟨(R Z2052 u38 38),Z6182,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7108 u94 94),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4133,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5372 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2278,Z6450,Z2278,Z2278⟩,⟨(R u121 Z2945 121),Z7263,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z4380 u103 103),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨(R u77 Z1487 77),(R (R Z5545 u42 42) u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2463,Z6664,Z2463,Z2463⟩,⟨(R u128 Z3245 128),Z7498,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨(R Z1817 u103 103),Z5801,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2666,Z6935,Z2666,Z2666⟩,⟨Z3540,Z7675,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7738 u94 94),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z5079,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z5998,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,Z6976,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,(R Z5260 u103 103),Z1157,Z1157⟩,⟨(R u121 Z2126 121),Z6302,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z7191,Z2878,Z2878⟩⟩,⟨⟨(R Z461 u14 14),(R Z4212 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1329,Z5408,Z1329,Z1329⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,⟨(R u57 Z3013 57),Z7414,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4544 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1588 96),(R Z5724 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2497 128),Z6745,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3341,Z7558,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7787,(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z5138 u42 42) u103 103) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1962 102),(R Z6062 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2732 53),Z7007,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3859,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1179,Z5282,Z1179,Z1179⟩,⟨Z2224,Z6338,Z2224,Z2224⟩,⟨Z2904,Z7223,Z2904,Z2904⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4256 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1365,(R (R (R Z5468 u42 42) u91 91) u106 106),Z1365,Z1365⟩,⟨(R u15 Z2410 15),(R Z6558 u94 94),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3086,Z7439,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4576 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5760 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6826,Z2582,Z2582⟩,⟨Z3415,Z7601,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,Z7835,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,Z5164,Z1076,Z1076⟩,⟨Z1984,Z6126,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7068,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R Z5323 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨(R u121 Z2932 121),Z7246,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4328 u91 91) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1435,(R Z5502 u91 91),Z1435,Z1435⟩,⟨(R Z2448 u103 103),Z6622,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7471,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z895,Z4640,Z895,Z895⟩,⟨Z1771,(R (R Z5779 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2635,Z6905,Z2635,Z2635⟩,⟨Z3489,(R Z7646 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),Z5203,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2067 102),(R Z6194 u94 94),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2807 53),Z7119,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4150 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5376 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u106 106),Z6458,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2950 57),Z7278,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z4398,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R u62 Z1509 62),(R (R Z5550 u42 42) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2472,Z6680,Z2472,Z2472⟩,⟨(R u128 Z3295 128),Z7503,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z940,Z4708,Z940,Z940⟩,⟨(R u4 Z1827 4),Z5822,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,⟨Z3547,(R Z7688 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7754 u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z5083,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1893 u38 38),Z6020,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2715,(R Z6982 u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1162,(R Z5264 u103 103),Z1162,Z1162⟩,⟨Z2194,(R Z6312 u94 94),Z2194,Z2194⟩,⟨(R Z2884 u64 64),Z7196,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4224,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1336 u94 94),(R (R Z5420 u91 91) u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u78 Z2378 78),(R Z6537 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3027 121),Z7421,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z4560 u42 42) u106 106),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u96 Z1638 96),(R Z5731 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2502,Z6781,Z2502,Z2502⟩,⟨Z3355,Z7574,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,Z7794,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5148 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1967 102),Z6078,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2738 117),Z7023,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1183,Z5291,Z1183,Z1183⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R u57 Z2916 57),(R Z7228 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R Z5473 u91 91),Z1398,Z1398⟩,⟨(R u15 Z2414 15),Z6570,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3092,(R Z7447 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4586 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R (R Z5764 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z6854,Z2600,Z2600⟩,⟨Z3422,Z7618,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3732,Z7843,(R u4 Z144 4)⟩,⟨Z1090,Z5179,Z1090,Z1090⟩,⟨Z2001,Z6142,Z2001,Z2001⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7073,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z346 4),Z3902,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R (R Z5330 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2261,Z6414,Z2261,Z2261⟩,⟨(R u121 Z2936 121),(R Z7252 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4346 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1444 u91 91),(R Z5533 u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6642,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨Z903,Z4674,Z903,Z903⟩,⟨Z1788,(R (R Z5785 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2648,Z6909,Z2648,Z2648⟩,⟨Z3498,(R Z7650 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1128 u94 94),(R (R Z5211 u91 91) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2072 102),Z6210,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2817 53),(R Z7128 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z4167,Z387,Z387⟩,⟨Z1299,(R (R Z5381 u42 42) u106 106),Z1299,Z1299⟩,⟨(R Z2294 u106 106),Z6478,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2974 121),Z7285,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4412,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1564,Z5576,Z1564,Z1564⟩,⟨Z2481,Z6694,Z2481,Z2481⟩,⟨(R u128 Z3307 128),Z7513,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z956,(R Z5058 u91 91),Z956,Z956⟩,⟨(R u4 Z1834 4),Z5867,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2683,Z6944,Z2683,Z2683⟩,⟨Z3566,Z7699,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7760 u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z5101 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6041,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R Z6995 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1167,(R (R Z5269 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2214,Z6320,Z2214,Z2214⟩,⟨(R u128 Z2894 128),Z7200,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z493,Z4240,Z493,Z493⟩,⟨(R Z1340 u94 94),(R Z5430 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2402,(R Z6545 u94 94),Z2402,Z2402⟩,⟨(R u121 Z3039 121),Z7428,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4566 u42 42) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),(R Z5746 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6791,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,Z7820,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5152 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1971 102),Z6089,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2742 117),Z7032,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3875,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1195,Z5302,Z1195,Z1195⟩,⟨Z2236,(R Z6362 u94 94),Z2236,Z2236⟩,⟨(R u57 Z2921 57),Z7234,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4296,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,(R Z5478 u91 91),Z1410,Z1410⟩,⟨Z2418,Z6590,Z2418,Z2418⟩,⟨Z3098,Z7453,Z3098,Z3098⟩⟩,⟨⟨Z875,Z4600,Z875,Z875⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5769 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2607,Z6884,Z2607,Z2607⟩,⟨Z3462,(R Z7633 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3738,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1100,Z5191,Z1100,Z1100⟩,⟨Z2036,Z6160,Z2036,Z2036⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7089,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z353 4),Z3942,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1231,Z5336,Z1231,Z1231⟩,⟨(R Z2268 u42 42),Z6430,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2941 121),Z7259,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z4358 u91 91),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R (R Z1471 u13 13) u61 61),(R Z5541 u103 103),(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨Z2456,Z6656,Z2456,Z2456⟩,⟨(R (R Z3235 u61 61) u64 64),Z7481,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z913,Z4680,Z913,Z913⟩,⟨(R Z1813 u103 103),Z5793,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2661,Z6913,Z2661,Z2661⟩,⟨Z3506,Z7657,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5215 u91 91),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),Z7142,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4180,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z5390,Z1310,Z1310⟩,⟨(R (R Z2318 u13 13) u61 61),(R Z6494 u94 94),(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z711 15),(R Z4524 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1568,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1568,Z1568⟩,⟨Z2487,Z6716,Z2487,Z2487⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7520,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R Z968 u91 91),Z5065,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),Z5970,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z6956,Z2693,Z2693⟩,⟨Z3577,Z7718,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32483 ok32483)
