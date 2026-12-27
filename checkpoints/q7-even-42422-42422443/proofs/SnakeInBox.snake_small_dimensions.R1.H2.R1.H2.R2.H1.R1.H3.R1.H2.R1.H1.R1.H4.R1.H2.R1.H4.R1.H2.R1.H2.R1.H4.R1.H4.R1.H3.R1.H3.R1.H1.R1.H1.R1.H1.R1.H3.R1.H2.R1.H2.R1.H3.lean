import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s11891 : Store4 := (node (node (node (node (node (lf 548869) (lf 66524279136309) (lf 13651140118577370775602) (lf 981897974907617358)) (node (lf 7600842271574581174406) (lf 7047028807) (lf 3342663) (lf 720660604922314772)) (node (lf 6241394709) (lf 114912791167120) (lf 15436128358) (lf 103365904662576)) (node (lf 11879653543) (lf 843875) (lf 12482723892) (lf 11879653543))) (node (node (lf 1155205) (lf 103366643761306) (lf 2089087) (lf 13959454800)) (node (lf 11879587985) (lf 13758980291) (lf 3441009) (lf 936856480001851412)) (node (lf 2080595991) (lf 118761685827734) (lf 119855693889626) (lf 120958896275516)) (node (lf 33538124849165) (lf 15638249672) (lf 17046683702) (lf 33538124849165))) (node (node (lf 1384581) (lf 34638576148527) (lf 3293455) (lf 87970325725196)) (node (lf 1677910037) (lf 8117504253868195217548) (lf 3441021) (lf 127553416003606)) (node (lf 720663361889681550) (lf 8389369947) (lf 119857371365406) (lf 720663361889681550)) (node (lf 34637904994347) (lf 130857723052202) (lf 139651802185806) (lf 34637904994347))) (node (node (lf 13624270987) (lf 11953832472922519257092) (lf 3522861) (lf 6789095451536813932558)) (node (lf 120409073901723) (lf 1071971074416656526) (lf 119855693643828) (lf 8560136014899087638560)) (node (lf 88255274378863047984037892) (lf 8523620383) (lf 9371927861033094037534) (lf 88255274378863047984037892)) (node (lf 97318524526737) (lf 17114718439) (lf 17046683744) (lf 97318524526737)))) (node (node (node (lf 286739) (lf 1515688) (lf 8523800631) (lf 981902372954128470)) (node (lf 3288473615) (lf 5973352521) (lf 3178841) (lf 10334978068)) (node (lf 4093812749) (lf 1777861) (lf 17046741118) (lf 104465953177656)) (node (lf 3154485291) (lf 108203214782563847118798886) (lf 786484) (lf 3154485291))) (node (node (lf 188423) (lf 68723570860085) (lf 2089150) (lf 846753699786293260)) (node (lf 1812127763) (lf 14698537163) (lf 3424627) (lf 15570108436)) (node (lf 4228112407) (lf 12691900403601495359512) (lf 8926396516) (lf 114362363281476)) (node (lf 97318390243469) (lf 909421) (lf 12483264570) (lf 97318390243469))) (node (node (lf 1646737) (lf 69823216672815) (lf 3227927) (lf 6936804511016068513804)) (node (lf 2214797333) (lf 8707854109071898083468) (lf 3383707) (lf 87971265249306)) (node (lf 6509830175) (lf 8389369933) (lf 10604183582) (lf 6509830175)) (node (lf 97318524510351) (lf 8389501029) (lf 14362280022) (lf 97318524510351))) (node (node (lf 918813498284261508) (lf 98530627489893313900199942) (lf 3424567) (lf 7674593210272011567118)) (node (lf 981886983751221386) (lf 62127843434573) (lf 139646903238708) (lf 118757993938976)) (node (lf 88858040197222780681601030) (lf 8523571279) (lf 86869472477214) (lf 88858040197222780681601030)) (node (lf 97318323159184) (lf 17114718383) (lf 15435956326) (lf 97318323159184)))) (node (node (node (lf 1597579) (lf 94905178124558541550665770) (lf 1693419988264353848) (lf 1144034160576036954)) (node (lf 5436088337) (lf 14564270279) (lf 3342681) (lf 1044923081459761172)) (node (lf 1302559) (lf 48934106587159) (lf 112159112298572) (lf 127555697705016)) (node (lf 12550774955) (lf 130857387475110) (lf 112156629106740) (lf 12550774955))) (node (node (lf 1237127) (lf 68723570810925) (lf 3383707) (lf 5903651734897633214476)) (node (lf 84023517438318590189256710) (lf 44535388872717) (lf 3408249) (lf 87970996813846)) (node (lf 105014166282395) (lf 14765744330) (lf 126452763689062) (lf 127556637229126)) (node (lf 103915460010125) (lf 811051) (lf 13690994764) (lf 103915460010125))) (node (node (lf 7379454317793767374980) (lf 140200551768223) (lf 3244321) (lf 114358605185036)) (node (lf 10805780631) (lf 5302181903) (lf 11543814188) (lf 114359544709146)) (node (lf 10805821592) (lf 6510305359) (lf 8043708244528061857822) (lf 10805821592)) (node (lf 131403519221903) (lf 15906480301) (lf 14630649946) (lf 131403519221903))) (node (node (lf 81604190059559036492267526) (lf 7896134315035445444742) (lf 3440955) (lf 103363622961166)) (node (lf 6241394715) (lf 62128917192781) (lf 8926265398) (lf 96768029491236)) (node (lf 1035923583082487942) (lf 8523538463) (lf 11543150636) (lf 1035923583082487942)) (node (lf 33538661720085) (lf 13577312605488510992464) (lf 1015920) (lf 33538661720085)))) (node (node (node (lf 106501) (lf 94905178124557991190806554) (lf 1711436586065690716) (lf 126452159676518)) (node (lf 14026940559) (lf 15638077641) (lf 3359083) (lf 12348489748)) (node (lf 2214846487) (lf 5839052823) (lf 117656670470230) (lf 7969930291925018607676)) (node (lf 1417261) (lf 66528037642343) (lf 13825065014) (lf 1417261))) (node (node (lf 79791760605869320014184452) (lf 12685099180) (lf 3162383) (lf 84671790792716)) (node (lf 7895918115861830975622) (lf 114912724033677) (lf 3219847) (lf 103364159832086)) (node (lf 87421577519247) (lf 68725987057755) (lf 10603642910) (lf 127558113624156)) (node (lf 8707709976289488486540) (lf 1941675) (lf 13825212494) (lf 8707709976289488486540))) (node (node (lf 10403029131) (lf 1597507) (lf 3162407) (lf 6789077437138304417806)) (node (lf 1269787) (lf 114912858267791) (lf 95666437881902) (lf 6936804522011184791584)) (node (lf 2617548835) (lf 8523620439) (lf 963857188119035934) (lf 2617548835)) (node (lf 1450033) (lf 7584210991) (lf 15435874400) (lf 1450033))) (node (node (lf 113811198828687) (lf 1646665) (lf 3195205) (lf 120955809267726)) (node (lf 4093861901) (lf 114912791199944) (lf 102263507845178) (lf 120957285662756)) (node (lf 7046766631) (lf 6510321697) (lf 117659421818926) (lf 7046766631)) (node (lf 31339772698647) (lf 13577312604388730732592) (lf 927853680135880780) (lf 31339772698647))))) (node (node (node (node (lf 155659) (lf 66524279119913) (lf 8523817079) (lf 981897976786665550)) (node (lf 7600842271574514024582) (lf 5436416069) (lf 3457359) (lf 828746997589819412)) (node (lf 4093911053) (lf 114912656949392) (lf 1089648) (lf 120958090969136)) (node (lf 15637749927) (lf 57731139018789) (lf 13825065012) (lf 15637749927))) (node (node (lf 1351813) (lf 104466155389082) (lf 14093884496544902529086) (lf 693631310173995020)) (node (lf 14027071633) (lf 14698520779) (lf 3457393) (lf 13959299092)) (node (lf 2080595983) (lf 14430027926) (lf 8926298208) (lf 127555966140476)) (node (lf 90673421238059478307651620) (lf 15638249640) (lf 113262180548666) (lf 90673421238059478307651620))) (node (node (lf 1646725) (lf 69823216705591) (lf 3195157) (lf 7674584201973245181964)) (node (lf 2214797335) (lf 8707800064226900869260) (lf 3473789) (lf 6789122479731647971354)) (node (lf 855771900802187414) (lf 68725987057741) (lf 10603986974) (lf 855771900802187414)) (node (lf 26941189349391) (lf 7584194661) (lf 119861129461846) (lf 26941189349391))) (node (node (lf 81000834017446539126980612) (lf 13758931139) (lf 3260721) (lf 6789122473134578204686)) (node (lf 981871590588432522) (lf 1071971074416623758) (lf 8926265396) (lf 103364830920736)) (node (lf 774711505958748292) (lf 6107619407) (lf 86868130267166) (lf 774711505958748292)) (node (lf 97318457409704) (lf 16040911055) (lf 15435874404) (lf 97318457409704)))) (node (node (node (lf 1138821) (lf 1515672) (lf 7986798647) (lf 9371927891819419615318)) (node (lf 5435957263) (lf 7047159881) (lf 3211609) (lf 828750296124751892)) (node (lf 6241296397) (lf 14765719748) (lf 17046757502) (lf 114361557975096)) (node (lf 3959791659) (lf 130857454854342) (lf 1015860) (lf 3959791659))) (node (node (lf 319495) (lf 4094124077) (lf 17114710206) (lf 936825693675880460)) (node (lf 10403111059) (lf 14698504387) (lf 3539315) (lf 5903651740395191353366)) (node (lf 4228112399) (lf 14564384969) (lf 8926462052) (lf 127556503011396)) (node (lf 103915728511117) (lf 892971) (lf 139650460008506) (lf 103915728511117))) (node (node (lf 1384601) (lf 105015911243935) (lf 3277079) (lf 101164465455116)) (node (lf 3825410069) (lf 1695823) (lf 3408255) (lf 96767358402586)) (node (lf 10625756950164884619280) (lf 14832853197) (lf 10604216350) (lf 10625756950164884619280)) (node (lf 105015240155303) (lf 7315693613) (lf 14362312790) (lf 105015240155303))) (node (node (lf 7527046280383705464964) (lf 98531217821735768226848774) (lf 3309881) (lf 96766553096206)) (node (lf 2214813717) (lf 62127843434569) (lf 1089590) (lf 8560280130087163756576)) (node (lf 88859811084653856798556166) (lf 6107553823) (lf 86869740912670) (lf 88859811084653856798556166)) (node (lf 3959857203) (lf 16040714415) (lf 15436021862) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 94905178124558541550665754) (lf 1024123) (lf 126450683117664)) (node (lf 9731956877) (lf 14027399365) (lf 3318163) (lf 10737680404)) (node (lf 2214846491) (lf 7986683991) (lf 112159112331340) (lf 104466221613116)) (node (lf 11745452195) (lf 1908841) (lf 113256140750900) (lf 11745452195))) (node (node (lf 1368199) (lf 8389107765) (lf 3178761) (lf 6789095450437302304780)) (node (lf 84023517546404981246148614) (lf 51132458639373) (lf 3424633) (lf 96767089967126)) (node (lf 88521357582479) (lf 14765744282) (lf 8926494832) (lf 118761215164496)) (node (lf 130304812884109) (lf 109412288176133264657432618) (lf 139651667968076) (lf 130304812884109))) (node (node (lf 1006739467) (lf 105015844126878) (lf 3277089) (lf 120955675049996)) (node (lf 14563877015) (lf 100949364581849158054887438) (lf 11678031918) (lf 120956614574106)) (node (lf 10805821584) (lf 8523620443) (lf 927828391100006430) (lf 10805821584)) (node (lf 105015105904783) (lf 7584211047) (lf 14630715482) (lf 105015105904783))) (node (node (lf 81605370651179753903570950) (lf 8486430125394151096454) (lf 3522875) (lf 104463134605326)) (node (lf 1812111373) (lf 101553310987325458780586000) (lf 8926462006) (lf 103365099356196)) (node (lf 1035923583015338118) (lf 8523472927) (lf 11543740460) (lf 1035923583015338118)) (node (lf 11363464596172608782372) (lf 13577312605488510992432) (lf 17046683760) (lf 11363464596172608782372)))) (node (node (node (lf 172037) (lf 105016045559963) (lf 1711436586065690684) (lf 936826794463068174)) (node (lf 10805715085) (lf 15638143177) (lf 3457387) (lf 990895278289027092)) (node (lf 34636831121423) (lf 119311441649815) (lf 117656670568534) (lf 114361826410556)) (node (lf 33538393350181) (lf 62129454243881) (lf 14362001462) (lf 33538393350181))) (node (node (lf 1384583) (lf 12685099180) (lf 3211535) (lf 6789122472035066576908)) (node (lf 963853893275631750) (lf 130306960662733) (lf 3375485) (lf 104463671476246)) (node (lf 105014032031895) (lf 6510321755) (lf 112160789856286) (lf 105014032031895)) (node (lf 8707709976289488437388) (lf 1958091) (lf 13825343566) (lf 8707709976289488437388))) (node (node (lf 13624254603) (lf 4765294659) (lf 3227943) (lf 6936651389728249266190)) (node (lf 3959676955) (lf 131405666967695) (lf 95666437914670) (lf 7010591498306157215776)) (node (lf 11208532131) (lf 6510272543) (lf 9371909846634584522782) (lf 11208532131)) (node (lf 62125695688749) (lf 8523735119) (lf 917600) (lf 62125695688749))) (node (node (lf 6420178585566483398790) (lf 4899528773) (lf 3162439) (lf 127552879132686)) (node (lf 6241345549) (lf 941365585509941392) (lf 13691297868) (lf 127554355527716)) (node (lf 3825541157) (lf 6510288977) (lf 11677728814) (lf 3825541157)) (node (lf 93696104730989123407855654) (lf 974947) (lf 927853681478058060) (lf 93696104730989123407855654))))) (node (node (node (node (lf 286731) (lf 11511025036863824265240) (lf 8121147495) (lf 113258019946574)) (node (lf 1140973581) (lf 5973286981) (lf 3244369) (lf 846761396367736852)) (node (lf 6241394701) (lf 14832836805) (lf 1089656) (lf 127555160834096)) (node (lf 11879653541) (lf 1892455) (lf 14362001460) (lf 11879653541))) (node (node (lf 1613957) (lf 1548349) (lf 2089198) (lf 720652908340871180)) (node (lf 14027202705) (lf 13758980235) (lf 3482023) (lf 1044956066809085972)) (node (lf 34636696838159) (lf 1777753) (lf 9060515936) (lf 127556100358206)) (node (lf 97318390292621) (lf 128108541313192) (lf 117660227125306) (lf 97318390292621))) (node (node (lf 1253521) (lf 34638576082975) (lf 3162391) (lf 90169349013516)) (node (lf 3825410071) (lf 8707854109071898132620) (lf 3539325) (lf 6936696432321592819738)) (node (lf 855771900802187406) (lf 6510321741) (lf 126454441230366) (lf 855771900802187406)) (node (lf 26941189316623) (lf 8389533805) (lf 14362083414) (lf 26941189316623))) (node (node (lf 112711552868493) (lf 918844288368394372) (lf 3309873) (lf 8560009904213916385294)) (node (lf 981886983952621714) (lf 1071970524325265550) (lf 8926396468) (lf 104464342564896)) (node (lf 94569275629700) (lf 8523571287) (lf 1144001175227203614) (lf 94569275629700)) (node (lf 97318457409680) (lf 16040911023) (lf 983140) (lf 97318457409680)))) (node (node (node (lf 1335429) (lf 12416516248) (lf 1693419988264484952) (lf 1144031961552781398)) (node (lf 2214731789) (lf 13490512069) (lf 3227993) (lf 846764694902669332)) (node (lf 6241624085) (lf 1761367) (lf 927853682350473292) (lf 118759604551736)) (node (lf 3959808043) (lf 130857454854310) (lf 17046683700) (lf 3959808043))) (node (node (lf 581639) (lf 8389107771) (lf 17114710206) (lf 990868890009632780)) (node (lf 10182836929063844724740) (lf 1679437) (lf 3252619) (lf 6789122477532624715798)) (node (lf 88521357615255) (lf 14564384921) (lf 8926494820) (lf 114362497499206)) (node (lf 130304812916909) (lf 909411) (lf 113263388508236) (lf 130304812916909))) (node (node (lf 1646745) (lf 140200551866543) (lf 3293463) (lf 8117414146134136815628)) (node (lf 3825475609) (lf 5436465223) (lf 3441023) (lf 101165404979226)) (node (lf 88521290481808) (lf 14832845004) (lf 139648580960286) (lf 88521290481808)) (node (lf 97318524477583) (lf 8389501005) (lf 139652339056726) (lf 97318524477583))) (node (node (lf 918828891447050372) (lf 127007486173379) (lf 3359035) (lf 7010591488410552565774)) (node (lf 2214813709) (lf 62128917192783) (lf 112159112134710) (lf 120957017227296)) (node (lf 783718705347707014) (lf 8523571231) (lf 1035914783767707678) (lf 783718705347707014)) (node (lf 3959873587) (lf 1144045712428351662) (lf 139653412798566) (lf 3959873587)))) (node (node (node (lf 1597603) (lf 94905178124558541550600218) (lf 1040507) (lf 126452159529060)) (node (lf 10805715087) (lf 15638012101) (lf 3359079) (lf 11811553300)) (node (lf 18144022421519) (lf 5973401623) (lf 112159112495180) (lf 107764756545596)) (node (lf 12550791339) (lf 62129454243941) (lf 119855089664052) (lf 12550791339))) (node (node (lf 1630343) (lf 8389107757) (lf 3260681) (lf 6936669403027247153164)) (node (lf 118208171548823) (lf 114912724082829) (lf 3449251) (lf 7010591492808599076886)) (node (lf 105014166282391) (lf 14698496154) (lf 8926494840) (lf 120960238452816)) (node (lf 6936768500368374268044) (lf 1958125) (lf 117661569302606) (lf 6936768500368374268044))) (node (node (lf 1812062219) (lf 139650796044446) (lf 3178789) (lf 127552744914956)) (node (lf 12416458905) (lf 114912858300559) (lf 918829990421299246) (lf 127553684439066)) (node (lf 88521290481808) (lf 6510305311) (lf 9371873817837565493278) (lf 88521290481808)) (node (lf 8781505959783715651750) (lf 8523751535) (lf 14630748250) (lf 8781505959783715651750))) (node (node (lf 81605370723245044590043142) (lf 8486466154191170060422) (lf 3350935) (lf 108861181181966)) (node (lf 4093861909) (lf 101553901350691461298454544) (lf 8926494774) (lf 7674728330355460833316)) (node (lf 1384489) (lf 6510321753) (lf 139649520484396) (lf 1384489)) (node (lf 11363464596172608782356) (lf 13577312605488510795824) (lf 17046683768) (lf 11363464596172608782356)))) (node (node (node (lf 303109) (lf 104466222637226) (lf 1711436586065559612) (lf 936839988602601510)) (node (lf 11879456909) (lf 5302231115) (lf 3285391) (lf 1044938474622779412)) (node (lf 2214846479) (lf 14497276102) (lf 119855693725786) (lf 118759872987196)) (node (lf 26941055082509) (lf 66527500754985) (lf 14630469686) (lf 26941055082509))) (node (node (lf 1187973) (lf 1548460) (lf 3244303) (lf 6936696424625011425292)) (node (lf 963857191877664902) (lf 121510062301325) (lf 3391869) (lf 114359276273686)) (node (lf 105014032031887) (lf 68725718605901) (lf 113260301500446) (lf 105014032031887)) (node (lf 1433647) (lf 1958059) (lf 13825409102) (lf 1433647))) (node (node (lf 10403045515) (lf 13356277955) (lf 3260711) (lf 82472901722126)) (node (lf 120407194820755) (lf 1071971074416656582) (lf 95666438078510) (lf 101165807632416)) (node (lf 93469629776035) (lf 8523620431) (lf 981871586628550686) (lf 93469629776035)) (node (lf 11215841098488869093392) (lf 8523735087) (lf 983136) (lf 11215841098488869093392))) (node (node (lf 7600770206283894702214) (lf 5436416071) (lf 3211591) (lf 720658405899026452)) (node (lf 2214764557) (lf 941365585509941392) (lf 13825515598) (lf 103365233573926)) (node (lf 3825606697) (lf 6510288929) (lf 139649654702126) (lf 3825606697)) (node (lf 93696104730989123407855638) (lf 974899) (lf 981896877275037772) (lf 93696104730989123407855638))))) (node (node (node (node (lf 548875) (lf 12416516248) (lf 8121147447) (lf 1144027563506270286)) (node (lf 2214731791) (lf 7047028805) (lf 3260753) (lf 990876586591076372)) (node (lf 6241624097) (lf 1810649) (lf 1089660) (lf 103366441533496)) (node (lf 15637815465) (lf 57731273252903) (lf 14630469684) (lf 15637815465))) (node (node (lf 122887) (lf 4094124085) (lf 17114710206) (lf 828739301008375820)) (node (lf 1543675923) (lf 13893198019) (lf 3359091) (lf 14764703764)) (node (lf 2080563215) (lf 12691792317210438467608) (lf 126452763508836) (lf 108864805060676)) (node (lf 103915460059277) (lf 15638003880) (lf 12483035194) (lf 103915460059277))) (node (node (lf 1384593) (lf 69823216705583) (lf 3211543) (lf 96766418878476)) (node (lf 5972893719) (lf 8707854107422429315212) (lf 3359103) (lf 8117288053041151606810)) (node (lf 855771900802154638) (lf 8389402717) (lf 10604118046) (lf 855771900802154638)) (node (lf 34637904994319) (lf 7584194637) (lf 14362214486) (lf 34637904994319))) (node (node (lf 774698310208405636) (lf 1630279) (lf 3424565) (lf 87970459942926)) (node (lf 981886983952621706) (lf 1712209) (lf 8926494772) (lf 114359947362336)) (node (lf 56628540203047) (lf 6107619359) (lf 1035914782559731742) (lf 56628540203047)) (node (lf 97318457376912) (lf 17114718415) (lf 17046683748) (lf 97318457376912)))) (node (node (node (lf 1204363) (lf 1531963) (lf 1693419988264484920) (lf 119855089713242)) (node (lf 3288604689) (lf 14027399367) (lf 3277145) (lf 990879885126008852)) (node (lf 6241624077) (lf 5973401683) (lf 981896877879017548) (lf 120958627840056)) (node (lf 11745468587) (lf 127558852591782) (lf 927853678659469364) (lf 11745468587))) (node (node (lf 1171591) (lf 4094074925) (lf 3416479) (lf 9395404812)) (node (lf 84022336846697872777953286) (lf 42336231399437) (lf 3375481) (lf 8560009908611962896406)) (node (lf 88521357615247) (lf 119311374549144) (lf 126452763656294) (lf 120959567364166)) (node (lf 130304007577741) (lf 909355) (lf 117661435084876) (lf 130304007577741))) (node (node (lf 1646761) (lf 140200551866527) (lf 3326231) (lf 103363488743436)) (node (lf 5972959257) (lf 5436465167) (lf 10604290078) (lf 103364428267546)) (node (lf 88521290481808) (lf 6510305367) (lf 7600977379558972555294) (lf 88521290481808)) (node (lf 105015240155279) (lf 8389500973) (lf 14630518874) (lf 105015240155279))) (node (node (lf 918828891648401540) (lf 127008023109831) (lf 3391803) (lf 101164599672846)) (node (lf 4093911067) (lf 62127843434513) (lf 119855693643830) (lf 127554087092256)) (node (lf 8486285992611741450374) (lf 8523538511) (lf 9371981904228622581790) (lf 8486285992611741450374)) (node (lf 31339638464533) (lf 62129454063665) (lf 983152) (lf 31339638464533)))) (node (node (node (lf 7158066364012550996100) (lf 94905178115550791936065562) (lf 1007675) (lf 8322482276)) (node (lf 11879456911) (lf 14564335817) (lf 3457383) (lf 846777889042399252)) (node (lf 34636831121431) (lf 48934106488855) (lf 113258624122958) (lf 108864268189756)) (node (lf 12550758563) (lf 66527500755045) (lf 7516979252) (lf 12550758563))) (node (node (lf 598033) (lf 1548474) (lf 3195149) (lf 8117261023746805940236)) (node (lf 711652314142883974) (lf 121510062301381) (lf 3187075) (lf 101165136543766)) (node (lf 105014166282383) (lf 1810525) (lf 10603626526) (lf 127557308317776)) (node (lf 8707655931444491223180) (lf 1941707) (lf 119860592590926) (lf 8707655931444491223180))) (node (node (lf 9597722763) (lf 139650795946142) (lf 3309861) (lf 5903633721598635327502)) (node (lf 14563942553) (lf 131405666967751) (lf 981880385204600878) (lf 96767761055776)) (node (lf 10805772432) (lf 6510272591) (lf 8043744273325080887326) (lf 10805772432)) (node (lf 8781505959783715651726) (lf 7584211023) (lf 139652607492186) (lf 8781505959783715651726))) (node (node (lf 113810124955787) (lf 8486466157489772093574) (lf 3547567) (lf 114358739402766)) (node (lf 6241345557) (lf 101553901350691461164236816) (lf 12483338298) (lf 114360215797796)) (node (lf 3288670247) (lf 6510321745) (lf 11677368366) (lf 3288670247)) (node (lf 34638441930775) (lf 13577312605488242360368) (lf 17046683772) (lf 34638441930775)))) (node (node (node (lf 565253) (lf 104466222637210) (lf 14020088513050138345532) (lf 936852083230507068)) (node (lf 14026940557) (lf 13893214411) (lf 3408241) (lf 12616957972)) (node (lf 4228128799) (lf 14497276054) (lf 119855693824090) (lf 8560280145480326545468)) (node (lf 33538393350157) (lf 66528037642341) (lf 786486) (lf 33538393350157))) (node (node (lf 1253509) (lf 1564735) (lf 3260687) (lf 8117288045344570212364)) (node (lf 963857191810515078) (lf 121509793800333) (lf 3416479) (lf 120956346138646)) (node (lf 105014031999119) (lf 6241869901) (lf 117658348077086) (lf 105014031999119)) (node (lf 26941189349415) (lf 1663147) (lf 13825441870) (lf 26941189349415))) (node (node (lf 11476787339) (lf 111063963566275) (lf 3309863) (lf 5903651735997144842254)) (node (lf 120407194820747) (lf 936862535504150670) (lf 1089588) (lf 8117414157129253093408)) (node (lf 55528894341157) (lf 6510207007) (lf 981871586896986142) (lf 55528894341157)) (node (lf 97318524526761) (lf 7449731119) (lf 1015904) (lf 97318524526761))) (node (node (lf 7600842263877932630150) (lf 5973286983) (lf 3260743) (lf 828744798566531092)) (node (lf 4093911061) (lf 114912791199888) (lf 1089636) (lf 101166881374256)) (node (lf 11342766245) (lf 6510223393) (lf 442420) (lf 11342766245)) (node (lf 31339772813353) (lf 811059) (lf 112158508318796) (lf 31339772813353))))))
set_option maxRecDepth 524288 in
private def p11891 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18a23c5c0870f151f4606080a7015d178e1cc85e28f3301343cc47cf812e073c0f347cd80ae01fa3e5c44b01611f261ca85ee8ecf02c43b383268bd70e542f547c7810a126a3e2c2010b3d1f0e149809f05720c0a3e0c09f05f51efe15e87bd813e0c0a3ddc13d05c91ee605283008f6f0f54201875881cf039c1934459876a0ee40eb416381a611620adc15b02c51ed60c08187071d1df6051877c8f6708841df83348f6302843ba47af87ce0792206c419096210323d6c4c309260fc218ec26f06391d763ae80e1077e088a3d5c39f08191ea6070820a8f4f1d641d782108f4b103c250c491094112b606b84ac8f4708a420d478180ae024c3a3806900fa01ec1f2c29f07d61e020eac3e503a90e1e05380ac85930ed41dd82c285830b241db82c085c70e1c0154165886e018c0cc816485bf0b7c171404b874a012c19747a1814a0c0a3cfc045065d1e7604f83008f0f012c3c34009815e00240b444c9854613223b9c3e70ee51e6e06b87950f3301240ab43e987d209442154797876a0eec162478187a21e023cac0d7065d1e4e0278047060112f605584bc8f23026c3ba475b878a1d6a3c7c04f03cd00760bd801d0052031424d4459863602ea22ac05900d10ffe22c845480fb015c049807c87f70fec1ff878d8eb21cf4108475b8eb610623c5c11501860154054843d089202c202ac05500e5095e0e78256893b0a3424e44478886111a071c05901c51e26049806e8f0f01140f340b9815602e23c2c3e304de0e2a3c1c29b074d0e261148388831f063c0eb4781831e0f023bfc233083910ce21984ba817b034c05e477d81360b0a0a7c0470096053a3bdc04902a91de6022830281b7036c10947658436003a05bc0d1016d08760c8821c8eaf0f84212473b8eae106a257c41b0ec2084a243c487095d191602e807a896310bc2584637872e103a041c05d01050f3e02e83ce8a47017403e44c986960cc225cc3e9084912de1f4842a896b0d0c259c3cd083112b6051814e822f199c08b865c895702ac05b44a7830e0e92252c3e70849128e04b808085bf0eec16f449d84ba09d224ac02f0ef111b60808636882f03fc2364389882e1cea130c0290ec9085620b821482c300740b0416b803e0982031c01900c502ce01480b2816300a405840af805202ba056c01b015901c6013807080e7009c0394075804e01d2015c02b02d505a6015816884d300b4134426b805a09aa1c0c381071110ce2648432890f132424a445d893a1172231c49d08c510fe24e843e88ff12742434477893a11fa22dc4ad08b51126256844888c311dc23043b3894a0eca249c4a50945124625a84b288cf12d4233447588ea1242240c47509011196249846488bf124c22f44578926115a23cc4b908f1116625b8458880312ac2004433894e100201cc4330071084620b82108433105c10c4213882e084a10bc417042d10662098418883f104c20f44bd8062148a1e7c02f097909361f4824c80cf0274033419587d6065205fc031017d05b6019816c82df00cc0b74173806605ca13ac03504e909ce01a827284e300d41384277806a09da0b8c03302e101b6010806c80d30084034407f805e01fa041c02f010502e601880b8817700c405d40bd806202f2040c02f010101ee017807a80fb00bc03e406b804201aa037c02100dd02de01880b682c7008c0b1416580460592132c02504c9068e20983ce833f00bc0d1419b833e066c322477980f6017c1e5c0610781068e04c82d500c201f20afc3cb02be068a3bbc69901d61b323bac0d702ad18de07580fd0c6d1dce14f82e08ee3152c0a485de8863104c21843fd88260ff23b7c3c90837104c20d476d832206da3a9c6f30d3e07bc383441d8826107239dc18d0e751b16349864101e61b221fec41b0ea60ff2241c4a5090518d6236863d01e61b12236c0eb01fa18d2218c43108d91dae20b818d048208423b4c31b028d1d9e2448445896e1112221c4b908851106232849308811d9605380b08a4b17842e783650b89148e06980b688d312d423444a9896a12a4200448d895a123221cc4b7087110de25c8436890b148c2928050886b028c0ab40e7807210d424740e5891a12b4242400f81ce003c072476387ce10b2213c3e1084d1d560508154898f0294028447388ee11ca24bc4a5092d108e20b82430ea90ff6263846d082a108c1fe82108ec30bfc25d44bd812e01f224dc435007111ae249846a849b093421543b389360eca217c42f097910c621884bb08351d7e03c82e0817f02ac05f41e5849e10b20f1c1e5008e078a3aec0e1066910261ee841508120924211439187c609bc1c8474f853e1d3a24cc43109320eca150c2a50542005a0e5c1cb03cd1d6e1f984bf897a12fc24f474f87a21d3a3acc4150845065603c81950496075a3abc753098d1d560f682108ea7132425d4435893a10d23a8c0a102ad019e01081ab00cd1d3e0c883c08e9b0f8c14f83c084a7094c1f482548e971bbc1f786e68e93026c0a647478042019a3a2c0d502a911ee25b847a8e870a6402840df87d60b9206ec0dd01be005a17fc4c908d90be617c804905fd1d0622484ad08791cfe1548330879f0f3c118841a8e7b132c237c4bf08dd1cee0f5821087470a541d2420b85520cd2104c20b009608220a9c4c9098d05460a8804502a50e861d0804f0745) (ReplayFast.packedGroup 6 0x3b434244e389ea139c100853489c314441a9850e88c713a4271835309c1009e04c8026851b118c0a541f5851a07d2013c28f05b20bf200cc019004e1f1a25fc4a50eae09da12dc1ab047905a612d8268815f05a405742f3812e12fa072c28905e60394193446388c60772054c0a901b5168605183008b2f0b2c1ae836a8b1f026c0aa45758aea18041a086048aeb0d1c19d8602867f0d0419d833f0bfd15b615e87e8868b0d141a385fc899b04cc3ea44bf839e1e5206ac0d50d5d12ce1cb87c887e70fcc25f83e48963086c11b44a18356078a24bc0d50ea107ce0f985f4881f16ac11685f687b70f6c2074471869e175a237c297060111a623486c901f61902234c0f1020a18e2233c4670d26041431744678202042c32044618dda0dfc39a421f8c62087a22fc3cd07321eb4259445b8cee0b44396443187ce0a7c17244118ca21b4407986a28817118420580de84e30a440b1831b002609c21fec031006a0c8a17dc2a907ae0bea1eec3dd07f91036104870888170a3c13a41678816059a202c431042d0f961e2841a877304bc1dc41f383e616821edc4b108350f5e1f1826f084604e417243c3872a15b21dfc405078a0e6420643ad897e1dba1c0c399072a185a1a4c3e705b90b26148827484870aa406f419383261e920ebc07907d6028c05081d684230c1416440098892116c004420f83561f820f9c5f7005616ac2f983c50486083c2ba819107a2084420c81f30986170424b874d0bda0e041f2857c84230d1c2f041f38be60f1420c84c3092617cc1e281f304221782107c2350be60f14107841a848716cc1a484b3041f130424881f3005a1632015c02b0bee08b4107824304121fc2188c0fd0ebd099604587e283db1fd404b814682cf07b40b381fa848708042c640df80f2037a10cc3c3073e1eac250821187ae0bb41f841fd87a60fc20fdc1ed0ed507ce2f3839f0be505e62ed83530ba105862db83530b7100ae0fe8337048600ac3db84070eb20ea40f681fb02f20d4c0b082a903e617c20b0c1610ba907f601581fb06a6090c3db81790e7e17420fdc1610bbd05e6121840700561d641ed87b70b7500ae0b084cb08de0844266849108d2090c20381ed0b16080401681fd03f605e401541f584ba09920f9c41909760cd40a982ff0eb2036410c40db818e1d9a015c4cd09221044265846f08ce089c06d83bf03e60eb40fa802b062211341304161845a058222bc2ed05e217e2151c2f10b1d00ae0ac802a82c3101c151402b88be115c015863702c1108e1378322863b1e142f442a383da090c151841b063a108a07cc0f90c81108e151873a863b12ec1d782ff084508ae1da822a858f0f1420c422b8f2e0b1c1498300842308ac108416782ce11c423481fa85f70c74105429985320bea18ec26f063a12f41914219875e08621c0c1670701164639e87b6877f091c1ee818d0f19075e23083bf03ad12661ef829d0931051634b81448ab30d942ac4553831a085a254c39f0c2510ce0f584330f4509161228388880310042c8447386620eec21244018b2e0ba42c943b181c20cca1b8c3710c110eb620a83ad080212a423984cd0f4d0eb61d883ac86d7154c1b5837306da18021b5c61106d6181a3fac1470286017403f47f38ce2047437145538aca15741b485528fe308dc383478f80921e3a3f7c6ed0d4e03f432947ed8ce2049c35c46318fda088a1dec24f01c20ef2128c2510ec50f86084863082ab035c0aa438b87c20e2a3f6c19104791176079863e82d305a422e844a87030f4c1cc840507011ece15484608f4b0fac15483c08d5f04c40a6438d87c20e32332c665024e1aba36fc023004206d2213c42707411a6e08e86da80d70274035464d8d36193407e86de8ebf042408586de8cb7046408e865a8c33186435681270cc5186608c811d0cb1121e0b38486885b0e7c30c43bd84460ef421644c581fe040c313406f813a01ba103c09f040d121e20283d307320e04243840e88c30fac3af406d80b201b2155c0e10f65068e155833083131e941f9415f846206240ed81a302be1184262473b8e761d621c4c7a30ec20e2206dc1eb044e036a016c201080e103a000c02d0001012e14d804a87f70a4c17d43ad875a0fea108c1ed0421018e04580628fd7031c1c342e382f20b8a31bc4050c6d061604e81848f9b035c0bf4295852a0992130c0c104c11d0e02b874280bf025c02f469781261f32108c18b048608421d5c0fd0d2d0a8e1d483ab0f1907a61518330830b06140d481e88fd3027c03747e78272148a3f2c179070605640b043cb812e01fc02f83ca8fc70b3c0938074876f0edc17047e1813a081a322c0970c891f7e04f82bd08a9118e23184528fbb028c3ba4417830e105a3edc0a306051e7e04b84948e8f12fc1fa449b80921e7a1dcc0950a45081e02c8746803f007c141849a8377035410341b5836a0ee40dd47d9825e1e023ebc0d70fab02540aa446b88d611323e9c053010a01ca05dc0ab01751eee02b809300d105fe14b832e82b705fc0ad4795827a19123bdc1ad03c5018e02982b100c502e606980b88e87024c3a342d585aa0b6c1e04479852e0c0a0b5c27b04b609a40b5847908f907461f387bb085507260e481d10781188e06b877b0f29000623b849b000209a202fc05f039201fa20bc0a50e8503be20b862301de)) (q (ReplayFast.packedGroup 6 0x434188863e852318f4188868c8197093c0a340c38186032a13bc29104ed0a860a48230853b0c2416042998f0e1e3c197427587a20b1200bc25f002d02ee06980ba84c70e0421686148197032c33e80c50d15020620082ed054501ee13185e30bc9004604b817703be01ec040801100c209d41a4424585be0a44122427b85da0bc42d6426784ce15a41cc856684e7158c2b585690abe159c19c83be84cf0e7c1e14263873e17aa120c2410a8509161f382e105be0a9c13a40c38192030a019c0330302014208ac6d70cd604543594117822e19cc37281150d7507960f2823184621772065c0cb019203043564177805e05da120c2f105da153a11ac677022a1af2061c0cd018619fa118c399095107960f2839f08ad08ae1fc83a907ed08662d8833d0b9d085617485b8841b0ae414a40b3814e02ca102c6c1022a19ea0e1c099038507de148831b01a60cba0f8c35106ba175a035c1a900d5003606081f7001a11ac10240ef838a040c07741e58bde0bc417685fa838b18d42734003838a000a0edc0ed01d618ba058c2d1016106860d0812309d1068632f81270d55066e16782cd0ce905b60d0819b02d9074e131801683870a4c18141c18dda03dc34941bf857e11520dbc0a5053106d6209843282ef025c028416982d205dc2b2860d06ce18420cec033030601420c6c37f0d4505de0bb83710ab905de1b6855882e71b2c36883ef0da905c603c845882d305a41b0835b06aa182a0b4c1690ac20d3c2ad416986b20d4c2ab416786fe0df439940af82ce0d4c1b0855080e3074c0cf83c0809b063412382148013042431d4005809a1de2001c177001210f40388003000a02ba027c7410fa500560b88173009e005413940dd867e05a4307400b801603720c4c00b082d05be00582a0802f002c00b4051801601420b6c64f033a1bca092c49b08f1046e0058297098d045e08b812502361ac20b4c33b0689059e210859682c709040b3415f84f605a2010c2910041031e1dd822a8163049c06080a70632001c3e5407380e61b94095866680e7047c08e8672809301242a6835f0b8101261b0835d0a79010e11a82330ae1010604c8300807f0b2c2cb836b06a21582003c43f08ee01cc0038268807b012402383a4805b0a5c3d040258d3e03f432740138022004c0744023818e02c2010c31b02c6004c13a400d83ee1f42005c20d001a01040e080230726002c299852d072a0864298400b801613ec01084d1041a134c26f850302be13fa011c503072e002c26f83d90a0e13ec1e2802109a208c40ed83f28043083401e804103ce06dc163400b805a13f41cb85030a0e0ba41e3803d008600b415682fd09be008c01284130016106c20c802105661bd40f886a080430084011862b03e2190a005c2e9078e0f7c14e803d008600b415682fd0382002c106807f001a010426184bb0906124c1fa83f1072600fc169861b04ce12641c581bf02de19a201fc2e9078e083400680410386071424c816d0c3900b601f8509041a134c0c4850303b6002c106803d005a01ec0ec83e709be010c28384cf09a20f1412284f7036e0abc18183b6805b141c016850307ce137c1e281e5041a1374279831d09f100b6283820d09a6140c0c481d903b60f1426f8021004613440da8225083613fc260839f092200b4275431d84820e220c4c5030a0e137c106850509a60f14106800d00820f640b684eb0402101c24381890a020e4c1c642c7846e1b7a157c02100461db20d0c7010c8e0684378421982da0e320e0c509007f00fc28341b7841a00f4010802300820f440c881e7036d054e12383c8807f08340e082af0976054c01f84d5081213b201fc2af0976054c106803f0432136201fc03f06960b1c106835309ad0b1e15784bb02a6102401f834b06a613ba157c03f066e0b1c28141c1863a070426184b4838300f40218503055a0c0c010831d05e219440128729055e008c37b862107aa0d0c1e28415041a124c1d983f107ea0e0c29584db03821eda1a1c4cb085e12d218ec20d09b200fc19b8503058e12ec0a98219881213c201fc503007e00f4020804304320ab418183a706ca0c741ee85dc863b0d0c178873484330c74288802506160c9428185150806144c10c850d0e7e138218ec50307aa108401e8021004a010402182c105ce0c0426483a708c60c741ed43dd873e12121edc3c500460fc435486fb093e07c421783e4879306341ee439789a608361cb820d09f50e5e27f8505072e0e7c2814397841a00f40208043074e0c0c1b2c021004a195439582b10e6d0bee17d820a841b13d410683c9063a0d9401e8021004a010c18084b306960b021b2c4f506d213f218ec3c907260f6c2598365063a146429487850732149a18ec393073e0e5c18e851a8967147c1cf851c87b70d2c39f43c9872600fc01280430bba14ac1e484b30a5e1e14197835306160d2c29043c9807a008401280430a2e0da4290834b06020b02106c04100860e9c27a803d0042009410685dd0a6a0f24160873906020ce439f852087930d2c1a98520841b008c0208043074e1bec35484f508060834299852907920f6c272420d80461bec354850f09c60832287c4f508060f141ed84de841b00fc020820d0e210f6e0f881ef07b513d625c8508883f0f1420f44e98242195a22ec68f08ba1b1a273c6290d1a) (ReplayFast.packedGroup 6 0x11c2918073007d031e0a882348103004c04040718f1619ea032c01302a2019414b808106320ad43ce807105ae0c8a032c29700c902ce1d087830f2602be0c1839081030544078406d82a20082032c7bd063100fe01f836b015e155202ec18103950166060838680a30304059401787a6117a009c20900261e4400b404f8e6205ac3954017802e03c201dc5e10b720da42e740138076005c0278775008e1e0c009404f8fba00ea01ec2df0636050201dc021002f005c097813d00ba00ec3dd8743034e06cc195803d0e9a0b541d08234807b045406382348077005c0978318802f005c1d88236802f013c3c88017009e0cac01d84550f7a0afc16f826f007900ee195832d053e0f5c1d08235053e0f5c1d082cb0222027c103807103320b5c1fe832300a204ec0ba807b0e0a19ec02c8724802f0cac027879d00761e4400b4059838e049201dc06d01ba06c4353870f0df2020439a40178656013c3ce8059065a03e401880ab0636005c07480cb032e08f40d88065007615d415940f98962051a027c0f9059604441868319025a108c02783a1038a1aa4085865481f30cac18c8133008e028c1d380f882670c64096832b02220c34180813306560c0414e80dc8267013c33c82cf0e690496044807508820772027c6530d4e19e435f804f04c1045604c846e81f707c40b085c081f303e4159403b833a1e0c0ae803a81f30b0408582c4818f0e9c1d080470306075403f40bd83c2077c02840b984f60852038c2af040d008623480f880270acc16280fb02e500463ab801300221d8c05e8021027e10c418840118026049414c8013002201c408a80b9018e066c3ab83a104c5031e00980c7024b0fa405e40c78532031a08ac4b7017a02ec0a240c78026034c0bf87570742004c05d80c680970a6c2534013860e129409981150eae0e84009804b068a0794118814900590456008804b022a083c3ab83a10266004c1338290822b04cc0784107823a046432e404b8266004c00881070096049408a84a500f904563ab83a10229041e2528106824b0af409241078022012c0cd801300fa1d5c13b81a08097012c14b84bf094a012c14b80110266126c009875700fa0bf41d082b9056a03c40b781070202086c214404b82661d5c02582348343032c29e419b857a0be20b7c331001d04ce008809b01ae004c0a640cb8336116a009c3e9053204cc0d0816f002201c406581d30eae1d8c1f3829f027a074417082c9057a068c00941d382de1d5c1d0807107d2004413b86970202074c15e82b9020d074e17481d28343004403883e90282129434b4133802201c411b80cb87d2093c09980ca820f068435341018202041c349410182020c0a0d0c7390dda1c0c33c86bf0e5e0a0404780b082df00443dd801100e2126c22a814082671d8c34b40c785820acc07b817280e31e44008c071017a004403880c70eae0e841f480d301760cbc14b82990d8a0b040758172818f1f3409981350ee610ac0b780c680e30044038820503de1d5c1d084c905320cfc12684b7001e073c11381a080e30044122820503de1d5c1d0849b067e0c24113846f057600b43b183e700e1091618c82058c4607be1f4829903de1e6c3ab83a106120a5c04c84a5060107be3cd80cb02821d5c00883a10936132400982c9086211bc18441e5840a1992016c6b1024e199a008c1ef017a07bc18e81e50ec61d5c0168245039e078c3c7878700210d1616384b709450d0e039826683cb04943ab831d0f3607bc0258299096e073c0f2431d824a0c72038c07109290c763cd875700960c220f7c757009607ba012c0250dc50c46092824483df0c443ab876303de0fa424d829908f20c220f7c7cd026e0912040c1ef01010c461f487570f360be4025829906130c440e94083827a020a150c10301fe18ba143c0d70ea90a0614382810e4d03b615080ed01d6189a0e0c34d03810bb632d86e285d30b0407f82e905da0fbc38042358566074c08082c083cb0c2418e826703ca08d218ec20504821cda113c227063a195219fc267067b1954377831d81fa1aa218cc4670fdd0c4616280fd05810c2637781e50dcd04560e98205022a0fbc11a4107820e1a7a181c10d0dc508d611a86e685db1c6c07f86a285d31c8c07f86a885871b9c32880fd0d45070606e87ee81e30b0c0e086a701e21a22169c0eb01fe1b3a157c3d1034e0f02131c1d302e6098c07582ae8587070407581010da507060e086c884eb0f4413a8305058503d607980f50c9d06e61e881b884231aa437780eb0da9031e10880c6807700ec00b416f87760ed4051809b02de1df210ac2150b610b1e0e784a2858b191c32a83ef0ca10b0634a86a907de1a8a15fc0dd05671cd438183ef0e7101be0d5806e855f1a541f786a881f303e422e42a781ba1a9c37680eb0da5098e0b981d301d61a8a0fcc2230471074e3a586d6818b0c1c14e4003818a000a05cc13b01710716118834704c505be1828796802f05bc0e98016800707e400140f988da1a1c076862c81df03bc0e280f907c21a02150c63301fa1a0a113c2a104cd05de0c381768433089c11985a881bb03741a3821885470dfc2a1429185220a8c07f81070d490a8e38f81010d390a463708691021a1baa082c10505220a8c312810f0d1d0416082810301fe041c31641058c9a040408286288547))) (q (q (ReplayFast.packedGroup 6 0x36408880730e0e1c04371817d019a023c03d85db0bc2169c2ef85dd0b1201341e2806703160a3203dc6e300f60de404b8720817302e4010823700e601a205cc0b3046e027c038c1f300ba029402e87a900e102ce03480af80e600fc0c88220814b0d4c018409f8eee1b7204bc7df01030094150864102121a4a02dc18d01fe016a03dc6e300b70dfc38d4045808a016a037c06f0af501e60f9807186ba00ba030c03103e60d4c02ec5dd0f8a1622025c2b101c9002603884c500121b6201ec453029500ee16b8320806b03ec01d400980121a2a017c02f0b7900160028434801700d42c2802b06ae002c2c18035801600f42da802b009600f42e585c9046600d41de82370b360824030404b86a2170a01ec02b06ae002c2df8233001600ac01a803d09920d3c2db403d8b5a0f341a785b7077a08dc2d185bb002202e417c87190c3e0c4c0404035801600f4015400b805600d400583370e7e012a005c00b006a162c2bf87af04a216042bb822d03f61d8420e40358412017411b8219006a17242cd806184021c1a01ac05d043208dc005802b006a0824383834f006100d62648219046e082c3b18131006901763d7800a80970d1c19d859480170184025800b00ba00aa025c4c9009501ce10c8581045a162a025c04b0056002c02e806180560d64005404b8016082c070802b00960d642c2404b846e036410c83590b4a172c2d785c703d60f341788153095e1c6c01a8579047e00140eb81568017012c00540358dc60dfc38d80610049002e01585cd08e216ac2c681eb005617dc1a382370a16103c2f987210efe12ec17f820b069603642d985530426085c178857d047e0ebc03d803503b2002a025c02b0f52012a038c64907561b62018c5870b3a08042e9402d8ca61c8408486a6805700ac01683bd049e1d8c038402d8056177401883e90eae00b202fc71d062a1ae2015c52500560384039400b82e2064c121826d001501361238591009900d6264873f0552090c3d9840b006a001414787db00be01e411d802481030c3c0da400b8016082a03bc0ed00ed00b62d385890b3e1764016857a80ff03ac367407980f20fac05e818e80e7082c03940778d1618ec07986c280e717142f0836f0b71019608080650e4101a637182d30d3d016e264845500d2016c19a40038112000a038c5c50b720d8c2e7406f8492167a036c06f02ce01b2037c1670dd101b61bd86e6807b00f42e683570b81017e02f87be80cf07ac202406582021bb407f86a680c3027c22a405f85260a3c12f405d86a6170a025c4710b99010e2ef82330b1100fe0218573045e162a01ec35d06b216d2019c34706761752015c02b0bb900c62ef85a704521622015c59f0056169a017c5990402160a016c20102c5008612784288027019434c400f801e0cb41958013005e00b401080610c89004e0098033094a003c0168287059600c40ec830d00e60b7c18d826f009601b401e80710dde083c3b884670eb500f616f826f0685004e01984a5001e00b412b8033001e00b414382cb00620c3403f82df04160c6c137804b002601bc063402d806600c400787b1007a00b404b807900ee079c0f180670302061c1c8803f00ba1cfc04080dd04621ce202ec34d0eba08da01fc29f04e900f600787b1006600c401f803d012e0bcc3e7805d030e0e44362841106fe076c11886d4807b003c3d88033006212c401e403f83561284125823880670cb4195800f006600fc01782c700be0f3c057403f8066003c3d880310042083c03f842900e600fc26480a480ff086c129842504a9008600787b104b60c1c0104033801e1ec4196832b016600bc04b803305e61f9c0f68061817a08f2019c00f065a0cac059802f012e00cc0bb805f0f6200c4062806f00c210a40a181f9063606b405e838f07da0f2a030c097039e01fc0308335018f0d3401040c580be025c01780c503f206ac13a80bd054a01fa062c097039e078c25080c700fd02ce00787b1006202cc10780c5046e03840e040c5841e0312063c2a504e902ce00787b100620c1c04081410636032c2dc40af894602f40fc40a580e60904161408188c20ddc1bc86e68063029400782970f7202040188225016612b414b87b90f420a7c17381d9064a045c05784c900960d0c13986ef04560eb43b840af84de0f8c17240a5801e0a5c3dc8081006202cc3ee814681031f7400782970f72029402e839100620b2c3d0830d010202bc025801380261324133876500e31b0437780710da902063ee800f052e1ee4052805d072200c404080b385b20c8a040c00f009605041078080815f073c16d877b0f3d01ee1e28747083d00c600780d30062046c18d87b503121f7405784bd00f60842057c00f052e1e843dc829f0636037c0f181ab0fba034c018811b0f6a0624040c07b067901b61ea83d30add019607e864a801f0c1c007404784c2001c225402d8ed20b7a009c1070059003e009800f01a6011c032858f09560ccc1534047801e011c00981e9053a013c2c780f0809f02ac0714047801e013c14b87bd008d013e00781f7052e01943e1879d01660b2c156830d0f0a01ec0274065801e011e00984bd00d9003e032801302a2003c19580c701e20c6422a8047074d003e0f4801302a2019400782350f0602bc1d0400f802605440328081001e086c0638783084e) (ReplayFast.packedGroup 6 0x5433880070e3a000435c869f04fe02c200dc0150ce2001c38e80010d721a7c165802500361c5c18b87ed008d006e16580150ce2009c003871d00021ae434f80a7051e017c3f6837500461c84225843f0fa61efc3274015804e001c38e837b0e36005413c827f00b6010200ac0070e3a009c1bd871b0006067c1ba872106fa1b8c000805f00620b2c16c82db0e2e0c8400a826b02be0e1438a82b700390056003800100be1c7435c869f014e030400d802908fa11ec24084430912113c0568329004600543838203007100c634f83b900fa00ae07a86ce804f001c000805f000e1c7400086b90d3e029c0128027006205d406d801503760bb200ac111002a000401586b880630094003871d00021ae434f80c1003600a4073402b8fda048409480950d9e03543894027804a001c38e80010d721a7c060801b0052039c38380070e3a000435c869f01820c9c244848b088a110c02881ff0fd50096003871d05120a14145804d0e361c543918295041a0adc00740078006001c38d80010d7200943718119054500963eb80070e36000433887ed01160b3c2a1837f06ee1b8c39080d70e920554327814f0142014c3e9843b060a10dc38a8063056205940b640158f020092003c7dd00290006003800100ae02cc03087f30061001e02b86e306fa1c74000869f017601fa000c0070e3a015c37180cf061a0df40138715050a0c9c2468451005600d4000871b0122039415687bb0fe6052a000c03500021c5c14787bd006a001c01382bd061500d602b86e3000e1c741be80cf061a009c38a8285064e122421c80010e2e00ac327808d00961c6c01a82d901321f9c07740358056015c33887f30fa5009e02b86e3000e1c741be830d005600d4156803d004e1c6a01ec0cf0122039201ac00103ea1c5a000c0570dc6001c38e80cf06fa0c34015827f064e122423d815f0e2a00d438d802700021772013c2b9056e0412000c0350e360c34003871d04fe00ac02b86e3019e0df4193848908f609a412c815f0e2a09ac247803d0002023c04680870e02193c0138670807b0e7414a8722806b0c3401580070e3a09fc02b86e3019e0df4193848908f609ac1c2815f0e2a123c23f8091006a0bd40ba839b07461c8a003c0570dc6001c064869e800f015c37180650e360dfc048805906361c5c186802b00d2018433887f3000e00f2030c1390f02020202cc31b0e2e015c13e806a80ab023402a864e80570184033802b00b2019e03080570dc6019c1bf806b802a1c6a033c0570dc6150c08980bf0d9d018616580570dc60184033871d06fa150c3f9811f02260dcc38986cf010612e42f0406785960c6c38b82cd05a21c6c08a867080b31a7c02b86e306fa1c7402c8671027201fa030c05700ca1c6c167806080cb015c00a40618ce204e4059405780061a7c068814d013603d402b405b85b21c5a02cc2cb05a209c438b4057803e1b3a013c7890332015c049806b034a06bc37982d50d2e06dc0de81cd0e460fec01386fd0e2a1c5c0ac87e507fe0b8a02ac091011e021c38d87010ce21eec3a183d1056a069416a81c90d2d013613f82850e2e097438a40438a86150419c854a8077049c336403581220b34000403386a60db42a14015802a0192018c02b0a8500b63c2839103061e0a00ec49d0039008606884cc803f02ac09680b6801b0034130401d85ca070c16e4015812e02ca009c1290d5900362238058801714dc2a482010a71001614782bd0f81000e10480050006002c11b8021001a02d43a88071002500160058003001a02d43a8801d00420054021801f0009007603980158006004c0268068801b000c005800d0f620c7a006c003002a08dc11e8021035601c400640158186000c005830d0222005425280130102061404e801d00e6010c00fc1f300660d4c0708030803b019404080690dc61ae434f86f30fbe06fc014826102f61c6c38a844b0122007a00ac065000600740108013002a01e4021401d800601cc00ac00b061a0444009808100d21b8c35c869f030a02743ef82610de61d4c00a805b0e36112c2c982eb05de007200ac08100ca1a7c37180690d72098422a81bf0fbe112c156871500b61c6c23f828301220bda009c005013e00341078706801f00b4007810f021a18ba007c64f02161a7a006c0130db9001636e80ff0d31000e088800f00060fa43ab84a50852008409a8137046e0052001c00f0f32002c1868111000a04b4098812f00061bfc35b87090d3219bc1308089038e112c21f807504ca0b2c2d0870a8007000c11b800501c20182002c003047a08dc007800b00661b3437f821f0f320c340888135026e1adc3378089001a1c2c00287dd0b4200ec3a7400d859e015421e844904c21a62001c00f000601cc01f800d02620872006c0af0007003c005830d02221c1c380817d006604b4098812f0d721c4c34f867104c200340448003038e11343a986fd08ca056c0cc81dc806701740f9835306ba00c4105802e801f044405c800f07d21d5c2528429004204ec09e84b1002b01cc35c86710e0e1c04001802f0dfa0b4400a8716801f02e40058033046e12c407081f3006a065403086dd0e1205e4007870d06fa01ba019c0b900661c1c026c07b00b900ce05c804d01c2010c01980670dba1c3c081837f0c961f7c3854067808602940f9404d8172)) (q (ReplayFast.packedGroup 4 0x13a003c21b0f02001a00cc00b0819000611b80730001002e00c805d00160d7c252802e801707cc001800b06c2017200cc0030015001e1798006802f08f401f8000802b1ad408c86da80230474361400f8246044c331400d8a8e005429e800f064a00342a58011005a152402183bf0a8900460088168802b00342a083510a85003e2a481510a86005400784c30926152c1e2806d0eae0b9c2a2839903f900562a583c5001a15041a08418801f153400680330a81003600684730a8e0d2c29d8337001a150c178854b0a92005c007400d801a01242a1400d8a8e150c2a685490a961cfc19b834b001a14ec29f82f1002e0bec2a2400f8eae1512006c3590a85001e00382ab02a20202003c00f032206e41a6400580761ad2000c005000201543714001800a005433880890e020214327808b0e3600dc003871d00021ae434f80a70182017c3f68023089e11d400c87210ada06a424b8753001900661ba8326802b001401b80070e3a000435c869f002a1f643c087bb0d9e044402f80f70e420af438d837b0151005634f8151025e00aa002c0070e3a009c002837b0e35001600a8671004e001c38e80010d721a7c05380c10036007438b805f0fda0df41ba80230dc61c84225844f0146001423a800d0c9e009419480190406000c3a28706803b) (q (ReplayFast.packedGroup 2 0x2c006800502a20022002c191001608240038005001a0084007811f0db9003e0038018800b0034002800f00221a6c33640118256047c331400f803e088a002c005025604a432c4009802a047c00940078412002c001800d02a2003c25880070012006c30c400f801a01dc3c0800f0022198200dc4ab008a) (ReplayFast.packedGroup 0 0x2005c00180070412)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11891 : (runProg 5 (evenMask 217) (s11891,get4 s11891 0) p11891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s11891 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1398,(R (R u57 Z2929 57) u58 58),(R Z5725 u112 112)⟩,⟨Z332,(R u4 Z1828 4),Z3651,(R Z7053 u74 74)⟩,⟨(R u14 Z665 14),(R (R Z2081 u112 112) u120 120),(R (R Z4450 u32 32) u96 96),(R (R Z7651 u64 64) u128 128)⟩,⟨(R u68 Z1002 68),(R u57 (R u53 Z2518 53) 57),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u68 Z1002 68)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z1498 u89 89) u125 125),Z3211,(R (R Z6669 u64 64) u128 128)⟩,⟨(R u68 Z377 68),(R u117 Z1903 117),Z3828,(R Z7146 u74 74)⟩,⟨(R u47 Z718 47),(R (R Z2240 u111 111) u123 123),(R Z4638 u124 124),(R (R Z7765 u64 64) u128 128)⟩,⟨Z1093,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z5442 u32 32) u91 91) u96 96),Z1093⟩⟩,⟨⟨(R u68 Z166 68),Z1564,Z3388,(R (R Z6792 u64 64) u128 128)⟩,⟨(R u4 Z548 4),Z1972,Z3876,(R (R Z7292 u64 64) u128 128)⟩,⟨(R Z753 u111 111),(R u14 Z2358 14),(R (R Z4983 u32 32) u96 96),(R Z753 u111 111)⟩,⟨Z1131,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5607 u32 32) u96 96),Z1131⟩⟩,⟨⟨(R u65 Z214 65),(R Z1734 u42 42),Z3534,Z6921⟩,⟨Z641,(R Z2027 u111 111),(R Z4282 u90 90),Z7451⟩,⟨Z887,(R u47 Z2411 47),Z5035,Z887⟩,⟨Z1211,(R u117 Z2843 117),(R (R (R Z5637 u32 32) u96 96) u112 112),Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R u57 Z3012 57),(R Z5789 u112 112)⟩,⟨(R u4 Z340 4),(R u4 Z1836 4),Z3725,(R (R (R Z7067 u64 64) u74 74) u128 128)⟩,⟨(R u14 Z669 14),(R u122 (R u106 Z2176 106) 122),(R (R Z4466 u32 32) u96 96),(R (R Z7704 u64 64) u128 128)⟩,⟨(R u53 Z1027 53),Z2635,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u53 Z1027 53)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1507,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z6738 u74 74)⟩,⟨(R u1 Z398 1),(R u117 Z1911 117),Z3837,(R (R (R Z7172 u64 64) u74 74) u128 128)⟩,⟨(R u47 Z724 47),(R Z2266 u42 42),(R (R Z4678 u114 114) u120 120),(R (R Z7807 u64 64) u128 128)⟩,⟨Z1114,(R u53 Z2721 53),(R (R (R Z5519 u32 32) u96 96) u126 126),Z1114⟩⟩,⟨⟨(R u68 Z170 68),Z1571,Z3425,Z6829⟩,⟨(R u4 Z557 4),Z1976,Z3881,(R (R Z7306 u64 64) u128 128)⟩,⟨(R u14 Z762 14),(R u14 Z2368 14),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u14 Z762 14)⟩,⟨Z1158,(R u53 Z2758 53),(R (R (R Z5622 u32 32) u96 96) u124 124),Z1158⟩⟩,⟨⟨(R Z276 u78 78),Z1787,Z3575,Z6965⟩,⟨(R Z650 u78 78),Z2033,(R Z4310 u90 90),(R (R Z7482 u64 64) u128 128)⟩,⟨Z938,(R u47 Z2415 47),(R (R Z5044 u114 114) u124 124),Z938⟩,⟨(R (R Z1234 u96 96) u120 120),(R u117 Z2847 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1469,(R (R Z3075 u58 58) u64 64),(R Z5822 u112 112)⟩,⟨(R u4 Z352 4),(R u68 Z1853 68),Z3732,(R Z7080 u74 74)⟩,⟨Z705,Z2193,(R Z4486 u112 112),(R (R Z7732 u64 64) u128 128)⟩,⟨(R u117 Z1058 117),(R (R Z2665 u113 113) u123 123),(R (R Z5356 u90 90) u112 112),(R u117 Z1058 117)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1518,Z3341,Z6764⟩,⟨Z515,Z1937,Z3859,(R (R Z7201 u64 64) u128 128)⟩,⟨Z734,(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z4702 u126 126),(R (R Z7832 u64 64) u128 128)⟩,⟨Z1119,(R u53 Z2732 53),(R (R (R Z5591 u32 32) u96 96) u112 112),Z1119⟩⟩,⟨⟨(R u68 Z174 68),Z1599,Z3471,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u68 Z577 68),(R u47 Z1995 47),(R (R Z4138 u32 32) u96 96),(R (R Z7387 u64 64) u128 128)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R u47 Z2403 47),Z5004,(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1165,(R u117 Z2789 117),(R (R (R Z5628 u32 32) u96 96) u120 120),Z1165⟩⟩,⟨⟨Z302,Z1813,Z3593,(R (R Z7000 u64 64) u128 128)⟩,⟨(R u14 Z656 14),Z2044,(R (R Z4342 u91 91) u112 112),(R (R Z7511 u64 64) u128 128)⟩,⟨(R Z968 u91 91),(R u47 Z2420 47),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z968 u91 91)⟩,⟨Z1305,(R Z2880 u64 64),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),Z1305⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1473,(R (R Z3179 u58 58) u64 64),(R (R Z5866 u124 124) u126 126)⟩,⟨(R u68 Z367 68),(R u68 Z1863 68),Z3801,(R (R (R Z7127 u64 64) u74 74) u128 128)⟩,⟨(R u47 Z712 47),(R u47 Z2207 47),(R Z4598 u114 114),Z7754⟩,⟨Z1076,Z2671,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1076⟩⟩,⟨⟨(R u4 Z158 4),(R (R (R Z1550 u78 78) u96 96) u126 126),Z3382,(R (R Z6778 u64 64) u128 128)⟩,⟨Z541,Z1963,Z3868,(R (R Z7256 u64 64) u128 128)⟩,⟨Z742,Z2351,(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R Z7851 u64 64) u128 128)⟩,⟨Z1126,(R u117 Z2741 117),(R (R (R Z5601 u32 32) u96 96) u112 112),Z1126⟩⟩,⟨⟨(R u65 Z206 65),Z1659,Z3498,Z6906⟩,⟨Z599,Z2010,(R Z4226 u112 112),Z7434⟩,⟨(R u1 Z814 1),(R u47 Z2407 47),(R Z5022 u112 112),(R u1 Z814 1)⟩,⟨Z1182,(R u53 Z2810 53),(R (R (R Z5633 u32 32) u96 96) u112 112),Z1182⟩⟩,⟨⟨Z327,Z1818,Z3633,(R (R Z7033 u64 64) u128 128)⟩,⟨(R u14 Z660 14),(R (R Z2077 u112 112) u120 120),(R Z4410 u124 124),(R (R Z7563 u64 64) u128 128)⟩,⟨(R u4 Z980 4),(R u47 Z2458 47),(R (R Z5238 u32 32) u96 96),(R u4 Z980 4)⟩,⟨Z1349,(R Z2885 u64 64),(R Z5657 u114 114),Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1409,(R u57 Z3000 57),(R Z5730 u126 126)⟩,⟨Z333,(R u4 Z1831 4),Z3684,(R Z7057 u74 74)⟩,⟨(R u14 Z666 14),(R (R Z2082 u112 112) u120 120),(R (R (R Z4454 u32 32) u96 96) u120 120),(R (R Z7684 u64 64) u128 128)⟩,⟨(R u68 Z1006 68),Z2576,(R (R (R Z5341 u32 32) u90 90) u96 96),(R u68 Z1006 68)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z1499 u89 89) u125 125),(R Z3233 u64 64),(R Z6732 u74 74)⟩,⟨(R u68 Z378 68),(R u117 Z1905 117),Z3829,(R (R (R Z7162 u64 64) u74 74) u128 128)⟩,⟨(R u47 Z720 47),(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R Z4650 u112 112) u114 114),(R (R Z7768 u64 64) u128 128)⟩,⟨Z1098,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z5510 u32 32) u96 96),Z1098⟩⟩,⟨⟨(R u68 Z167 68),Z1566,Z3413,Z6800⟩,⟨(R u4 Z551 4),Z1973,Z3877,Z7296⟩,⟨(R Z754 u111 111),Z2362,(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z754 u111 111)⟩,⟨Z1132,(R u53 Z2754 53),(R (R Z5617 u32 32) u96 96),Z1132⟩⟩,⟨⟨Z251,(R u106 Z1743 106),Z3548,Z6935⟩,⟨(R Z647 u78 78),(R Z2028 u111 111),(R (R Z4286 u90 90) u112 112),(R (R Z7452 u64 64) u128 128)⟩,⟨(R Z911 u90 90),(R u47 Z2412 47),(R (R Z5036 u112 112) u114 114),(R Z911 u90 90)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u117 Z2844 117),(R (R (R Z5638 u32 32) u96 96) u114 114),(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R u57 Z3014 57),Z5795⟩,⟨(R u4 Z341 4),(R u4 Z1838 4),Z3726,(R Z7071 u74 74)⟩,⟨(R u14 Z670 14),(R u106 (R (R Z2184 u74 74) u105 105) 106),(R (R Z4468 u32 32) u96 96),(R (R Z7722 u64 64) u128 128)⟩,⟨(R u53 Z1032 53),(R (R Z2660 u113 113) u123 123),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),(R u53 Z1032 53)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u14 Z1508 14),(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z6742 u74 74)⟩,⟨(R u65 Z424 65),(R u117 Z1914 117),Z3841,Z7173⟩,⟨(R u47 Z725 47),(R u106 Z2270 106),(R (R Z4682 u114 114) u124 124),(R (R Z7817 u64 64) u128 128)⟩,⟨Z1116,(R u53 Z2725 53),(R (R Z5520 u32 32) u96 96),Z1116⟩⟩,⟨⟨(R u68 Z171 68),Z1593,Z3427,(R (R Z6838 u64 64) u128 128)⟩,⟨(R u4 Z560 4),Z1977,Z3882,(R (R Z7342 u64 64) u128 128)⟩,⟨(R Z783 u32 32),(R u106 Z2379 106),(R (R (R Z4989 u32 32) u96 96) u126 126),(R Z783 u32 32)⟩,⟨Z1160,(R u53 Z2760 53),(R (R (R Z5623 u32 32) u96 96) u126 126),Z1160⟩⟩,⟨⟨Z277,Z1790,Z3586,(R (R Z6981 u64 64) u128 128)⟩,⟨(R u14 Z653 14),Z2036,(R (R (R Z4318 u32 32) u91 91) u96 96),Z7484⟩,⟨Z940,(R u47 Z2416 47),(R (R Z5045 u114 114) u126 126),Z940⟩,⟨(R u57 Z1242 57),(R u117 Z2848 117),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1470,(R u57 (R u53 Z3110 53) 57),(R (R Z5838 u112 112) u114 114)⟩,⟨(R u68 Z361 68),(R u68 Z1857 68),Z3756,(R (R (R Z7081 u64 64) u74 74) u128 128)⟩,⟨(R u47 Z709 47),(R u47 Z2195 47),(R Z4490 u114 114),(R (R Z7740 u64 64) u128 128)⟩,⟨(R u117 Z1062 117),Z2666,(R (R Z5366 u90 90) u112 112),(R u117 Z1062 117)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u14 Z1519 14),Z3351,Z6768⟩,⟨Z517,Z1942,Z3860,(R (R Z7237 u64 64) u128 128)⟩,⟨Z736,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R Z4714 u120 120) u126 126),(R (R Z7836 u64 64) u128 128)⟩,⟨Z1122,(R u53 Z2736 53),(R (R Z5597 u32 32) u96 96),Z1122⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z1600 u91 91) u96 96),Z3472,(R (R Z6880 u64 64) u128 128)⟩,⟨(R u68 Z581 68),Z2000,(R (R Z4202 u32 32) u96 96),(R (R Z7394 u64 64) u128 128)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R u47 Z2404 47),(R Z5005 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1169,(R u53 Z2807 53),(R (R (R Z5629 u32 32) u96 96) u124 124),Z1169⟩⟩,⟨⟨Z303,Z1814,Z3596,(R (R Z7008 u64 64) u128 128)⟩,⟨(R u14 Z657 14),Z2052,(R (R Z4358 u91 91) u124 124),(R (R Z7530 u64 64) u128 128)⟩,⟨(R Z969 u91 91),(R u47 Z2421 47),(R (R (R Z5125 u32 32) u96 96) u126 126),(R Z969 u91 91)⟩,⟨(R Z1310 u58 58),(R Z2881 u64 64),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1476,(R (R Z3180 u58 58) u64 64),Z6077⟩,⟨(R u68 Z371 68),(R u68 Z1864 68),Z3806,(R Z7133 u74 74)⟩,⟨Z713,Z2224,(R Z4606 u120 120),(R (R Z7758 u64 64) u128 128)⟩,⟨Z1087,Z2673,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1087⟩⟩,⟨⟨(R u68 Z162 68),(R (R (R Z1551 u78 78) u90 90) u126 126),Z3384,Z6782⟩,⟨(R Z543 u91 91),Z1964,Z3873,(R (R Z7264 u64 64) u128 128)⟩,⟨Z743,(R u14 Z2352 14),(R (R Z4979 u32 32) u96 96),Z743⟩,⟨Z1128,(R u117 Z2744 117),(R (R (R Z5604 u32 32) u96 96) u120 120),Z1128⟩⟩,⟨⟨(R u65 Z208 65),(R u1 Z1663 1),Z3501,Z6907⟩,⟨(R u14 Z602 14),Z2013,(R Z4230 u114 114),Z7435⟩,⟨(R u65 Z840 65),(R u47 Z2408 47),Z5028,(R u65 Z840 65)⟩,⟨Z1186,(R u53 Z2820 53),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1186⟩⟩,⟨⟨Z328,(R u4 Z1822 4),Z3642,(R (R Z7036 u64 64) u128 128)⟩,⟨(R u14 Z661 14),(R Z2078 u112 112),(R (R Z4422 u32 32) u96 96),(R (R Z7566 u64 64) u128 128)⟩,⟨(R u4 Z984 4),(R u47 Z2459 47),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z984 4)⟩,⟨Z1363,(R u57 Z2920 57),(R Z5660 u124 124),Z1363⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z1415 u32 32),(R u57 Z3001 57),(R (R Z5736 u112 112) u126 126)⟩,⟨(R u4 Z335 4),(R u4 Z1833 4),Z3691,(R Z7058 u74 74)⟩,⟨(R u14 Z667 14),(R u106 Z2173 106),(R (R (R Z4458 u32 32) u96 96) u124 124),(R (R Z7687 u64 64) u128 128)⟩,⟨(R u68 Z1008 68),Z2613,(R (R (R Z5343 u32 32) u90 90) u96 96),(R u68 Z1008 68)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1500,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z6733 u74 74)⟩,⟨(R u68 Z379 68),(R u117 Z1907 117),Z3830,(R Z7168 u74 74)⟩,⟨Z722,Z2242,(R (R Z4652 u112 112) u114 114),(R (R Z7796 u64 64) u128 128)⟩,⟨Z1105,(R (R Z2717 u120 120) u124 124),(R (R Z5512 u32 32) u96 96),Z1105⟩⟩,⟨⟨(R u68 Z168 68),Z1567,Z3422,(R (R Z6805 u64 64) u128 128)⟩,⟨(R u4 Z554 4),Z1974,Z3879,Z7297⟩,⟨(R Z755 u111 111),(R u14 Z2363 14),(R (R Z4986 u32 32) u96 96),(R Z755 u111 111)⟩,⟨Z1135,(R u53 Z2755 53),(R (R (R Z5618 u32 32) u96 96) u112 112),Z1135⟩⟩,⟨⟨Z270,(R Z1761 u114 114),Z3550,Z6944⟩,⟨(R Z648 u78 78),(R Z2029 u111 111),(R (R Z4298 u90 90) u120 120),(R (R Z7460 u64 64) u128 128)⟩,⟨(R (R Z916 u90 90) u114 114),(R u47 Z2413 47),(R Z5041 u112 112),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u117 Z2845 117),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z3073 u58 58) u64 64),(R Z5801 u112 112)⟩,⟨(R u4 Z345 4),(R u68 Z1848 68),Z3727,(R Z7072 u74 74)⟩,⟨(R u14 Z671 14),Z2189,Z4470,(R (R Z7726 u64 64) u128 128)⟩,⟨(R u53 Z1038 53),(R (R Z2661 u113 113) u123 123),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u53 Z1038 53)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u14 Z1510 14),(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z6744 u74 74)⟩,⟨(R Z464 u42 42),Z1924,Z3854,Z7191⟩,⟨Z732,(R u106 Z2272 106),(R (R Z4686 u114 114) u126 126),(R (R Z7822 u64 64) u128 128)⟩,⟨Z1117,(R u53 Z2726 53),(R (R Z5587 u32 32) u96 96),Z1117⟩⟩,⟨⟨(R u68 Z172 68),Z1594,Z3428,Z6844⟩,⟨(R u4 Z563 4),(R u47 Z1982 47),Z3883,(R (R Z7352 u64 64) u128 128)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z4990 u32 32) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1161,(R u53 Z2761 53),(R (R Z5624 u32 32) u96 96),Z1161⟩⟩,⟨⟨(R Z279 u78 78),Z1803,Z3589,Z6983⟩,⟨(R u14 Z654 14),Z2038,(R Z4322 u91 91),(R (R Z7485 u64 64) u128 128)⟩,⟨(R Z964 u91 91),(R u47 Z2417 47),(R Z5048 u124 124),(R Z964 u91 91)⟩,⟨(R u57 Z1248 57),(R Z2857 u120 120),(R (R Z5646 u32 32) u96 96),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1471,(R u57 (R u53 Z3116 53) 57),(R (R Z5855 u114 114) u126 126)⟩,⟨(R u68 Z365 68),(R u68 Z1860 68),Z3784,(R (R (R Z7117 u64 64) u74 74) u128 128)⟩,⟨Z710,(R u47 Z2196 47),(R Z4502 u124 124),(R (R Z7747 u64 64) u128 128)⟩,⟨(R u117 Z1064 117),Z2667,(R (R Z5395 u90 90) u126 126),(R u117 Z1064 117)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u14 Z1520 14),Z3355,Z6769⟩,⟨Z526,Z1954,Z3861,Z7239⟩,⟨Z737,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R Z4722 u124 124) u126 126),(R (R Z7839 u64 64) u128 128)⟩,⟨Z1123,(R u117 Z2737 117),(R (R Z5599 u32 32) u96 96),Z1123⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z1602 u91 91) u96 96),Z3488,(R (R Z6883 u64 64) u128 128)⟩,⟨(R u68 Z589 68),Z2007,Z4206,(R (R Z7397 u64 64) u128 128)⟩,⟨(R (R Z809 u96 96) u112 112),(R u47 Z2405 47),Z5011,(R (R Z809 u96 96) u112 112)⟩,⟨Z1177,(R u53 Z2808 53),(R (R (R Z5630 u32 32) u96 96) u126 126),Z1177⟩⟩,⟨⟨Z306,Z1815,Z3613,(R (R Z7021 u64 64) u128 128)⟩,⟨(R u14 Z658 14),Z2055,(R (R Z4362 u91 91) u126 126),Z7540⟩,⟨Z970,(R u47 Z2455 47),(R (R Z5126 u32 32) u96 96),Z970⟩,⟨(R Z1311 u58 58),(R Z2883 u64 64),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z1495 u89 89) u125 125),(R (R Z3181 u58 58) u64 64),Z6425⟩,⟨(R u68 Z372 68),(R u53 Z1874 53),Z3823,(R Z7135 u74 74)⟩,⟨(R u47 Z714 47),(R (R (R Z2236 u105 105) u111 111) u123 123),(R Z4626 u114 114),(R (R Z7762 u64 64) u128 128)⟩,⟨Z1088,Z2675,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1088⟩⟩,⟨⟨(R u68 Z164 68),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z3385,Z6783⟩,⟨(R Z544 u91 91),Z1965,Z3874,(R (R Z7282 u64 64) u128 128)⟩,⟨Z745,Z2356,(R (R Z4980 u32 32) u96 96),Z745⟩,⟨Z1129,(R u117 Z2745 117),(R (R (R Z5605 u32 32) u96 96) u124 124),Z1129⟩⟩,⟨⟨(R u65 Z212 65),(R u65 Z1689 65),Z3503,(R (R Z6916 u64 64) u128 128)⟩,⟨Z638,(R Z2024 u111 111),(R Z4242 u124 124),(R (R Z7443 u64 64) u128 128)⟩,⟨(R (R Z859 u89 89) u113 113),(R u47 Z2409 47),(R Z5029 u112 112),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1203 u32 32),(R u53 Z2821 53),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R Z1203 u32 32)⟩⟩,⟨⟨Z329,(R u4 Z1825 4),Z3644,(R Z7038 u74 74)⟩,⟨(R u14 Z663 14),(R Z2079 u120 120),(R (R Z4426 u32 32) u96 96),(R (R Z7596 u64 64) u128 128)⟩,⟨(R u4 Z987 4),(R u47 Z2461 47),(R (R Z5246 u32 32) u96 96),(R u4 Z987 4)⟩,⟨Z1364,(R u57 Z2922 57),(R Z5685 u126 126),Z1364⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z1441 u90 90) u91 91) u96 96),(R u57 Z3003 57),(R Z5737 u112 112)⟩,⟨(R u4 Z339 4),(R u4 Z1834 4),Z3692,(R Z7064 u74 74)⟩,⟨(R u14 Z668 14),(R u122 (R u106 Z2174 106) 122),(R (R (R Z4462 u32 32) u96 96) u126 126),(R (R Z7696 u64 64) u128 128)⟩,⟨(R u68 Z1015 68),Z2623,(R (R (R Z5344 u32 32) u90 90) u96 96),(R u68 Z1015 68)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u14 Z1506 14),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z6737 u74 74)⟩,⟨(R u1 Z389 1),(R u117 Z1909 117),Z3833,(R (R (R Z7169 u64 64) u74 74) u128 128)⟩,⟨(R u47 Z723 47),(R Z2264 u42 42),(R Z4674 u114 114),(R (R Z7802 u64 64) u128 128)⟩,⟨Z1110,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z5514 u32 32) u96 96) u112 112),Z1110⟩⟩,⟨⟨(R u68 Z169 68),Z1568,Z3424,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u4 Z555 4),Z1975,Z3880,Z7303⟩,⟨(R Z756 u111 111),(R u14 Z2364 14),(R (R (R Z4987 u32 32) u96 96) u120 120),(R Z756 u111 111)⟩,⟨Z1137,(R u53 Z2756 53),(R (R (R Z5621 u32 32) u96 96) u120 120),Z1137⟩⟩,⟨⟨(R Z275 u78 78),Z1765,Z3566,(R (R Z6945 u64 64) u128 128)⟩,⟨(R Z649 u78 78),Z2030,(R (R Z4306 u90 90) u126 126),(R (R Z7478 u64 64) u128 128)⟩,⟨Z935,(R u47 Z2414 47),(R Z5042 u114 114),Z935⟩,⟨(R (R Z1233 u96 96) u120 120),(R u117 Z2846 117),(R (R (R Z5642 u32 32) u96 96) u114 114),(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R (R Z3074 u58 58) u64 64),(R (R Z5821 u112 112) u126 126)⟩,⟨(R u4 Z351 4),(R u68 Z1851 68),Z3729,(R Z7078 u74 74)⟩,⟨(R u14 Z672 14),(R u47 Z2190 47),Z4482,(R (R Z7729 u64 64) u128 128)⟩,⟨(R u117 Z1053 117),(R (R Z2663 u113 113) u123 123),(R Z5352 u90 90),(R u117 Z1053 117)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u14 Z1517 14),Z3331,(R (R (R Z6747 u64 64) u74 74) u128 128)⟩,⟨Z514,Z1931,Z3858,Z7200⟩,⟨Z733,(R (R Z2293 u112 112) u124 124),(R Z4698 u124 124),(R (R Z7829 u64 64) u128 128)⟩,⟨Z1118,(R u53 Z2729 53),(R (R Z5589 u32 32) u96 96),Z1118⟩⟩,⟨⟨(R u68 Z173 68),Z1595,Z3430,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u4 Z564 4),(R u47 Z1986 47),(R (R Z4070 u32 32) u96 96),(R (R Z7361 u64 64) u128 128)⟩,⟨(R (R Z806 u78 78) u112 112),(R u47 Z2402 47),Z4991,(R (R Z806 u78 78) u112 112)⟩,⟨Z1163,(R u53 Z2762 53),(R (R (R Z5625 u32 32) u96 96) u112 112),Z1163⟩⟩,⟨⟨(R Z280 u78 78),Z1808,Z3591,(R (R Z6991 u64 64) u128 128)⟩,⟨(R u14 Z655 14),Z2040,(R Z4338 u91 91),(R (R Z7488 u64 64) u128 128)⟩,⟨Z966,(R u47 Z2418 47),Z5050,Z966⟩,⟨Z1302,Z2878,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1302⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1472,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5860 u114 114) u124 124) u126 126)⟩,⟨(R u68 Z366 68),(R u68 Z1862 68),Z3789,(R Z7118 u74 74)⟩,⟨Z711,Z2198,(R Z4542 u124 124),(R (R Z7753 u64 64) u128 128)⟩,⟨(R u117 Z1067 117),Z2668,(R (R (R Z5399 u90 90) u112 112) u120 120),(R u117 Z1067 117)⟩⟩,⟨⟨(R u4 Z154 4),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z3373,Z6775⟩,⟨(R Z540 u91 91),Z1961,Z3866,(R (R Z7247 u64 64) u128 128)⟩,⟨Z739,Z2348,(R (R (R Z4939 u32 32) u90 90) u96 96),(R (R Z7842 u64 64) u128 128)⟩,⟨Z1125,(R u117 Z2740 117),(R (R Z5600 u32 32) u96 96),Z1125⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z1604 u91 91) u96 96),Z3495,Z6902⟩,⟨(R u68 Z590 68),Z2009,Z4222,(R (R Z7433 u64 64) u128 128)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u47 Z2406 47),Z5021,(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1179,(R u53 Z2809 53),(R (R Z5631 u32 32) u96 96),Z1179⟩⟩,⟨⟨Z322,Z1816,Z3620,(R (R Z7026 u64 64) u128 128)⟩,⟨(R u14 Z659 14),Z2056,(R (R Z4370 u32 32) u96 96),(R (R Z7556 u64 64) u128 128)⟩,⟨(R u4 Z976 4),(R u47 Z2456 47),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u4 Z976 4)⟩,⟨Z1347,(R Z2884 u64 64),(R (R (R Z5652 u32 32) u96 96) u126 126),Z1347⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z1496 u89 89) u125 125),(R Z3182 u64 64),Z6545⟩,⟨(R u68 Z373 68),(R u117 Z1900 117),Z3827,(R (R (R Z7136 u64 64) u74 74) u128 128)⟩,⟨(R u47 Z715 47),(R (R (R Z2238 u105 105) u111 111) u123 123),(R Z4634 u120 120),Z7764⟩,⟨Z1090,Z2677,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1090⟩⟩,⟨⟨(R u68 Z165 68),Z1553,Z3386,Z6789⟩,⟨(R Z545 u91 91),Z1968,Z3875,(R (R Z7289 u64 64) u128 128)⟩,⟨Z748,(R u14 Z2357 14),(R (R Z4982 u32 32) u96 96),Z748⟩,⟨Z1130,(R u117 Z2751 117),(R (R (R Z5606 u32 32) u96 96) u126 126),Z1130⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z1706 u105 105) u113 113),Z3505,Z6917⟩,⟨Z640,(R Z2025 u111 111),(R (R (R Z4262 u32 32) u90 90) u96 96),Z7449⟩,⟨Z882,(R u47 Z2410 47),(R Z5030 u114 114),Z882⟩,⟨Z1209,(R u53 Z2822 53),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),Z1209⟩⟩,⟨⟨Z330,(R u4 Z1827 4),Z3647,(R Z7042 u74 74)⟩,⟨(R u14 Z664 14),(R (R Z2080 u112 112) u120 120),(R (R (R Z4446 u32 32) u96 96) u114 114),(R (R Z7642 u64 64) u128 128)⟩,⟨(R u68 Z999 68),(R u47 Z2463 47),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R u68 Z999 68)⟩,⟨Z1396,(R u57 Z2927 57),(R (R Z5691 u112 112) u126 126),Z1396⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11891 ok11891)
