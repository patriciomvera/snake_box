import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40438 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902529086) (lf 1153035864554209312) (lf 90117)) (node (lf 53328528793617) (lf 7517011973) (lf 53328528793617) (lf 53328528793617)) (node (lf 33539064504365) (lf 954858786031042606) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769429) (lf 7231916387398939181068) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1138699) (lf 3326241) (lf 7969930285327948841008) (lf 1138699)) (node (lf 11879653543) (lf 15033172022) (lf 11879653543) (lf 11879653543)) (node (lf 55531042086981) (lf 1144052852273938486) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338129) (lf 7674674275065304383502) (lf 6510338129) (lf 6510338129))) (node (node (lf 14026940557) (lf 3359055) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169870) (lf 126458870415456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167947789) (lf 1035944470044786772) (lf 5167947789) (lf 5167947789)) (node (lf 109412288176133264657432618) (lf 6789095455934860443670) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 3449251) (lf 12416393367) (lf 12416393367)) (node (lf 103915996995749) (lf 1144001175227154462) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107603027) (lf 124806381682736) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1153009475872096282) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204357) (lf 17249059040) (lf 7674728330355460833316) (lf 1204357)) (node (lf 11476967587) (lf 10604183582) (lf 11476967587) (lf 11476967587)) (node (lf 4228341791) (lf 8265060178308352278580) (lf 4228341791) (lf 4228341791)) (node (lf 1008925627905638552) (lf 1153029266142167052) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9887797105876965343236) (lf 3359023) (lf 7674728341350577111096) (lf 9887797105876965343236)) (node (lf 11611234467) (lf 12483231802) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1135009369001230394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140752589553824) (lf 6493929535256949604372) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 14161207443) (lf 3227993) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 17046683760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784583) (lf 1135024762163953750) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 1153009475603660822) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930791) (lf 783720900679024684) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 103360737558588) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 7969849208440028119066) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1220741) (lf 3195149) (lf 7674701309857208188966) (lf 1220741)) (node (lf 99517413531813) (lf 138550008840236) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 1144013269855060020) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389402709) (lf 6124994650483552600078) (lf 8389402709) (lf 8389402709))) (node (node (lf 81605370723245044590043142) (lf 3522871) (lf 1153029269363392572) (lf 81605370723245044590043142)) (node (lf 90673421184014633310388236) (lf 13825163342) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416071) (lf 1035940072535146572) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087250813060) (lf 3277151) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 91882494582086001678942224) (lf 1134993975837900830) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 936862535504150670) (lf 1035951067114553440) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523751535) (lf 1153018271696814102) (lf 8523751535) (lf 8523751535))) (node (node (lf 52229017165839) (lf 14362001415) (lf 52229017165839) (lf 52229017165839)) (node (lf 66524279136281) (lf 7896161321232462676012) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098995421161226388) (lf 1152999579327774732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800663) (lf 747685505382268960) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 335897) (lf 3162391) (lf 7674692308155511570480) (lf 335897)) (node (lf 783718705347707014) (lf 113261777895476) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 3825606689) (lf 116555749425206) (lf 3825606689) (lf 3825606689)) (node (lf 69825364451415) (lf 6936696425724523053070) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 2214731791) (lf 3473729) (lf 140750642462788) (lf 2214731791)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1035941171509903438) (lf 5302231115) (lf 5302231115)) (node (lf 7584129065) (lf 6936804515414115024916) (lf 7584129065) (lf 7584129065))) (node (node (lf 963853893275631750) (lf 3391851) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824099) (lf 927828392173748254) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 140754333941786) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7583965233) (lf 855766398881218582) (lf 7583965233) (lf 7583965233))) (node (node (lf 105014166282395) (lf 86870479110174) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559979) (lf 7822230230848925761582) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441748119) (lf 6493947545257412608012) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 7305757417884556427296) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 90119) (lf 141304358953199) (lf 7674593222366639472676) (lf 90119)) (node (lf 123705863954585) (lf 98966650126366) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658900734477227950124) (lf 1035923578652672046) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 103972048106303450790821912) (lf 1153018271025725452) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 9597722763) (lf 3260709) (lf 1153040263674527792) (lf 9597722763)) (node (lf 12416589993) (lf 983094) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115943860034904068) (lf 918836586618650682) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 846754801579950094) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7674638256168252850316) (lf 3490127) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524510351) (lf 139653010145376) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1135023662652391508) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 7969687076654419230742) (lf 1941707) (lf 1941707))) (node (node (lf 14563877013) (lf 3187075) (lf 14563877013) (lf 14563877013)) (node (lf 103916265447573) (lf 86869472477214) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 140754334122032) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 7231916395095520575514) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204363) (lf 3293443) (lf 6789194543922755797030) (lf 1204363)) (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 8523341879) (lf 927840487338524724) (lf 8523341879) (lf 8523341879)) (node (lf 6376087635) (lf 5534689832924518449166) (lf 6376087635) (lf 6376087635))) (node (node (lf 112711552835723) (lf 3522863) (lf 7674737348549831868472) (lf 112711552835723)) (node (lf 12550791339) (lf 116561923440716) (lf 12550791339) (lf 12550791339)) (node (lf 118211393167559) (lf 927853681478058060) (lf 118211393167559) (lf 118211393167559)) (node (lf 843875) (lf 7305586274501646270484) (lf 843875) (lf 843875))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 9297933719155262193694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 126450683117658) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194605) (lf 7674584207470803320854) (lf 7584194605) (lf 7584194605))) (node (node (lf 102265185853586) (lf 10603446279) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638307680295) (lf 810742496966901804) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704818709) (lf 140754334236734) (lf 5704818709) (lf 5704818709)) (node (lf 7852564533) (lf 1153035864151556122) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 188423) (lf 3162383) (lf 7674737338654227218470) (lf 188423)) (node (lf 810742502000967812) (lf 112161863598126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139650796044462) (lf 98964100382772) (lf 139650796044462) (lf 139650796044462)) (node (lf 1567320846488993868) (lf 7010438366023221690382) (lf 1567320846488993868) (lf 1567320846488993868))) (node (node (lf 96217938927759) (lf 3359035) (lf 1153040264479834172) (lf 96217938927759)) (node (lf 97318390292621) (lf 13825343566) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 963883575995449422) (lf 5973286981) (lf 5973286981)) (node (lf 1071983720075411622) (lf 6789140490831622602772) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 47830836371475) (lf 3375461) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318457409704) (lf 8264979101420431556638) (lf 97318457409704) (lf 97318457409704)) (node (lf 1071970524325265550) (lf 1135033558256975974) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 7969822184643240591382) (lf 7449927759) (lf 7449927759))) (node (node (lf 52228882915351) (lf 917509) (lf 52228882915351) (lf 52228882915351)) (node (lf 101716906541208) (lf 963864884297777196) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106587159) (lf 6789068428839538032652) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 7231916398394055458848) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1187975) (lf 3293463) (lf 7231979457584931782704) (lf 1187975)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (node (lf 1441185969377509408) (lf 1035945568885194806) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 69825364451359) (lf 720654012013346830) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 3288473613) (lf 3195205) (lf 972891875030270032) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 14362214486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 963886876006727764) (lf 13893214411) (lf 13893214411)) (node (lf 8121098281) (lf 7969822183543728963604) (lf 8121098281) (lf 8121098281))) (node (node (lf 1677910037) (lf 3408241) (lf 1677910037) (lf 1677910037)) (node (lf 33538661834773) (lf 954849990474891294) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858316945) (lf 1022420480244023328) (lf 114912858316945) (lf 114912858316945)) (node (lf 958547) (lf 936831192174034966) (lf 958547) (lf 958547))) (node (node (lf 87421577519247) (lf 95666571755566) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399583387) (lf 954858784151748654) (lf 103916399583387) (lf 103916399583387)) (node (lf 118211661586583) (lf 6936696424625011425292) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389500989) (lf 1153024869437767712) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 1153018272636338212) (lf 155659)) (node (lf 123156108132504) (lf 113260301500446) (lf 123156108132504) (lf 123156108132504)) (node (lf 139100905971885) (lf 1135002771931398190) (lf 139100905971885) (lf 139100905971885)) (node (lf 119311441764553) (lf 828739303558807564) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 10403045515) (lf 3211559) (lf 7674692312553558081592) (lf 10403045515)) (node (lf 3020251171) (lf 113262180548666) (lf 3020251171) (lf 3020251171)) (node (lf 918844288368394372) (lf 954865383637680186) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332287299617) (lf 7674728318260832927758) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812127763) (lf 3260753) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 16912449636) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 117655261102166) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 6493974572352735019030) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 140749837197368) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 6936804518712649908250) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1153018272770555942) (lf 1597587)) (node (lf 55528894341157) (lf 113261241024556) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 954862084565925940) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825607806998102042) (lf 6789068429939049660430) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 7527046280383705464964) (lf 3391797) (lf 7969930289725995352120) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 13691027532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023109831) (lf 963882477154910284) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 6493947549655459119124) (lf 1859779) (lf 1859779))) (node (node (lf 10182981059645284720644) (lf 3539291) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3288719401) (lf 810734800385507358) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 126451891093594) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389500973) (lf 7674593214670058078230) (lf 8389500973) (lf 8389500973))) (node (node (lf 18144022454295) (lf 442375) (lf 18144022454295) (lf 18144022454295)) (node (lf 93696104730989123407757334) (lf 94566053494828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 17180680286) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 6789140497428692369440) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1237127) (lf 3326223) (lf 7231952435987167510576) (lf 1237127)) (node (lf 30239724199971) (lf 11677761582) (lf 30239724199971) (lf 30239724199971)) (node (lf 4228358193) (lf 102261292744758) (lf 4228358193) (lf 4228358193)) (node (lf 53332690034719) (lf 1153003977508569102) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 113811198828687) (lf 3506491) (lf 936853182406590526) (lf 113811198828687)) (node (lf 103915728511141) (lf 117661971955796) (lf 103915728511141) (lf 103915728511141)) (node (lf 729161) (lf 1008919572671840334) (lf 729161) (lf 729161)) (node (lf 8121016421) (lf 6789194534027151147028) (lf 8121016421) (lf 8121016421))) (node (node (lf 84023517546404981246148614) (lf 3539303) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 918821192918990878) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 140754333827084) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 7231970436092025864214) (lf 7449731119) (lf 7449731119))) (node (node (lf 34636696838159) (lf 983045) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416516248) (lf 94565516918828) (lf 12416516248) (lf 12416516248)) (node (lf 52232641470487) (lf 5903633720499123699724) (lf 52232641470487) (lf 52232641470487)) (node (lf 139654554501334) (lf 792721501656055840) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1253509) (lf 3244315) (lf 1153025970023153712) (lf 1253509)) (node (lf 335911) (lf 138550545711156) (lf 335911) (lf 335911)) (node (lf 13356277955) (lf 7516930102) (lf 13356277955) (lf 13356277955)) (node (lf 69825364353055) (lf 6789194530728616263694) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 5436219409) (lf 3342661) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 15033172058) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 116555749474388) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 1153024868632461332) (lf 893027) (lf 893027))) (node (node (lf 2214797333) (lf 3359091) (lf 2214797333) (lf 2214797333)) (node (lf 64325255864341) (lf 963857189192777758) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008921229322191048) (lf 846767996055027750) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974899) (lf 6789122479731647971354) (lf 974899) (lf 974899))) (node (node (lf 720663361889681550) (lf 6711328775) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227824150620029082) (lf 95665565122606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108004270019068054) (lf 720652912501719052) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653501) (lf 1153025968949411872) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 548883) (lf 141304359002337) (lf 1153022670682914852) (lf 548883)) (node (lf 2617548835) (lf 123155906297886) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 98962086740020) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709622493385) (lf 1153024868095590412) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13624369291) (lf 3326247) (lf 7674701319752812838968) (lf 13624369291)) (node (lf 3154468875) (lf 123157785346106) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 1008908578629353530) (lf 1630279) (lf 1630279)) (node (lf 141302345375905) (lf 140747018584078) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (node (lf 105015105872015) (lf 138553901154406) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 1035945569556414550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056395) (lf 7231844335302459260950) (lf 2056395) (lf 2056395))) (node (node (lf 10404224882845061103626) (lf 3359103) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9002839869819446395028) (lf 7822203208151649861676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 882808887701962812) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389599349) (lf 1153022670011826202) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 172037) (lf 3260681) (lf 7010609516003201613862) (lf 172037)) (node (lf 88255274414894044026257412) (lf 11543543852) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638307647519) (lf 98962758123572) (lf 34638307647519) (lf 34638307647519)) (node (lf 6107603021) (lf 666610816484802574) (lf 6107603021) (lf 6107603021))) (node (node (lf 43433863667727) (lf 3359031) (lf 1153040264211398712) (lf 43433863667727)) (node (lf 33538393350157) (lf 138552156323916) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489772093574) (lf 9298167931624653324364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 6493974571253223391252) (lf 1892455) (lf 1892455))) (node (node (lf 810731505810817156) (lf 3342685) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3288702993) (lf 954849988058726430) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 139646433362010) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906480301) (lf 7231916392896497319958) (lf 15906480301) (lf 15906480301))) (node (node (lf 18144022421519) (lf 13825064967) (lf 18144022421519) (lf 18144022421519)) (node (lf 31339772813353) (lf 918828889500385324) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098997070630109380) (lf 5903597691702104670220) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147495) (lf 6789149504627947126816) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 204805) (lf 3227925) (lf 1153022671488221232) (lf 204805)) (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228259873) (lf 113255738097718) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701903) (lf 693632414249074702) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 7600842271574581174406) (lf 3350935) (lf 140750239809598) (lf 7600842271574581174406)) (node (lf 130304812916909) (lf 126458065109076) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 1144027563506221134) (lf 14027399365) (lf 14027399365)) (node (lf 7584145449) (lf 7305703368091958116372) (lf 7584145449) (lf 7584145449))) (node (node (lf 118208171548823) (lf 3260777) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 927828390697353246) (lf 3691405347) (lf 3691405347)) (node (lf 101553901350691461298487368) (lf 1022420479572934678) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17114718415) (lf 846759199626461206) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572614550798358) (lf 16912449541) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 94565517000748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511405016791359471638) (lf 6936651388628737638412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 7674674284960909033504) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384601) (lf 3211553) (lf 7674737344151785357360) (lf 1384601)) (node (lf 3825606697) (lf 13825065014) (lf 3825606697) (lf 3825606697)) (node (lf 14161600707) (lf 1144040757645852726) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664121374) (lf 792711606051405838) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 11879456911) (lf 3260743) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994319) (lf 983130) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921869) (lf 9298167936022699835476) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 972858889681436692) (lf 909387) (lf 909387))) (node (node (lf 5972959257) (lf 3252619) (lf 5972959257) (lf 5972959257)) (node (lf 93091568007182266614972436) (lf 1035914782559649822) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008921229322158224) (lf 1022420481317765168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669))) (node (node (lf 855771350710796430) (lf 116555749425157) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 9371783754641110941742) (lf 1548349) (lf 1548349)) (node (lf 53332287348821) (lf 1153012773467504652) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606910140) (lf 7674737335355692335136) (lf 1153060609606910140) (lf 1153060609606910140)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902398014) (lf 972865486751203360) (lf 155653)) (node (lf 6509830175) (lf 7517011975) (lf 6509830175) (lf 6509830175)) (node (lf 4094074925) (lf 954858786567913518) (lf 4094074925) (lf 4094074925)) (node (lf 66526426865737) (lf 7305703363693911605260) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1006739467) (lf 3178789) (lf 936845485825196080) (lf 1006739467)) (node (lf 12416524455) (lf 819254) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 8265060181606887161914) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338081) (lf 7969822180245194080270) (lf 6510338081) (lf 6510338081))) (node (node (lf 11879587985) (lf 3408207) (lf 11879587985) (lf 11879587985)) (node (lf 91277957943850287122137102) (lf 15033303136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 9298194957620464107604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958125) (lf 6936669408524805292054) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 3473785) (lf 14563877015) (lf 14563877015)) (node (lf 103915996995733) (lf 9371954882630858309662) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 140749300326448) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 6789194537325686030362) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335429) (lf 17249042656) (lf 7674737337554715590692) (lf 1335429)) (node (lf 12013838499) (lf 138549069316126) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 918833286741590068) (lf 8523341883) (lf 8523341883)) (node (lf 977398781112287384) (lf 936825694615896076) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 81000834017446539126980612) (lf 3408175) (lf 7969876246530466807864) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 138550948364346) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1144016568390189114) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214162190496) (lf 6789077440436839301140) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 12013756563) (lf 3277145) (lf 12013756563) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 16912449656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1144031961552912470) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 6493992586751244533782) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776331) (lf 3506559) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638441930775) (lf 783720901215895596) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973385285) (lf 140750105632828) (lf 5973385285) (lf 5973385285)) (node (lf 8389566549) (lf 855768597904474138) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1351813) (lf 3244301) (lf 855775194974240806) (lf 1351813)) (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866527) (lf 1008905280094470196) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402701) (lf 6493929531958414721038) (lf 8389402701) (lf 8389402701))) (node (node (lf 81605370723245044522893318) (lf 3211577) (lf 1153030368875036732) (lf 81605370723245044522893318)) (node (lf 90673421238059478307651596) (lf 123159127523406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 7896161339924160348238) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 720657310548230164) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 1144001175226859550) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 126451354222692) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 6936804516513626652694) (lf 7584211023) (lf 7584211023))) (node (node (lf 52231030448159) (lf 1089636) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120639541) (lf 8486457131592242069548) (lf 8120639541) (lf 8120639541)) (node (lf 1098997070629994644) (lf 5903624713299868942348) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800631) (lf 6789194540624220913696) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 598041) (lf 3211543) (lf 7969840213335401267248) (lf 598041)) (node (lf 1035920284480454790) (lf 116560312827956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441185969646010416) (lf 116556286296118) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 52232909938719) (lf 7010483402019495477262) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288473615) (lf 3522881) (lf 936857580453101638) (lf 3288473615)) (node (lf 130304812884109) (lf 14362034262) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 9298194954321929224270) (lf 6107537483) (lf 6107537483)) (node (lf 8121000009) (lf 7010591491709087449108) (lf 8121000009) (lf 8121000009))) (node (node (lf 963857191877664902) (lf 3457387) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550824083) (lf 927828392710619166) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 1022413883174158368) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 1153025968278323222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88521357582479) (lf 1035914784774340638) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559963) (lf 810743596478529582) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415303) (lf 693631314737446924) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 7674692299359418548256) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 155655) (lf 141304358953151) (lf 6789194542823244169252) (lf 155655)) (node (lf 123705863954577) (lf 10603642910) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399665325) (lf 95665028546606) (lf 103916399665325) (lf 103916399665325)) (node (lf 103972048137830297584074776) (lf 6936804511016068513804) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 10403029131) (lf 3309861) (lf 140749300285488) (lf 10403029131)) (node (lf 828759099802173604) (lf 16912449590) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117111747289283) (lf 927843785336537146) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510288977) (lf 1153024868229808142) (lf 6510288977) (lf 6510288977))) (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (node (lf 105015240155303) (lf 15435874404) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 1008923970718351446) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 693636812295585814) (lf 1941675) (lf 1941675))) (node (node (lf 12416458905) (lf 3219847) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 1134993975838277662) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 846777891659677752) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 7674638252865355120666) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335435) (lf 3416479) (lf 6936768496512700645414) (lf 1335435)) (node (lf 8338730055520019054755) (lf 11543167020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 7896161325630509187124) (lf 8523341871) (lf 8523341871)) (node (lf 6376087579) (lf 5682263785514463297550) (lf 6376087579) (lf 6376087579))) (node (node (lf 112711552868493) (lf 3260721) (lf 7969885253729721565240) (lf 112711552868493)) (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 118211393151171) (lf 954875277229064268) (lf 118211393151171) (lf 118211393151171)) (node (lf 811075) (lf 7674521155976508391444) (lf 811075) (lf 811075))) (node (node (lf 10182836929063844724740) (lf 3391835) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1450033) (lf 7527055295275178770462) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 7517012058) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501029) (lf 6494001593950499291158) (lf 8389501029) (lf 8389501029))) (node (node (lf 102265185853578) (lf 10604306462) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638307581975) (lf 810742498443296812) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 124808529166416) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 140747823890458) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 319495) (lf 3211535) (lf 936839988267057190) (lf 319495)) (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 139650796044446) (lf 1035926877858742324) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332690034775) (lf 7305586271203111387150) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 113810124972175) (lf 3391803) (lf 140750105591868) (lf 113810124972175)) (node (lf 103915460059301) (lf 13825409102) (lf 103915460059301) (lf 103915460059301)) (node (lf 598085) (lf 963883577471844430) (lf 598085) (lf 598085)) (node (lf 1108012517094375590) (lf 7231862348601457147924) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 47832447049751) (lf 3457381) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318457409680) (lf 837756399626174494) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 1135033558257041510) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 828744801116946454) (lf 7449927727) (lf 7449927727))) (node (node (lf 34636696870927) (lf 1089648) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416614568) (lf 963864885774172204) (lf 12416614568) (lf 12416614568)) (node (lf 52232775721031) (lf 6936642381429482881036) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 7305703374689027883040) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253511) (lf 3326231) (lf 7674701315354766327856) (lf 1253511)) (node (lf 2751782949) (lf 12080414772) (lf 2751782949) (lf 2751782949)) (node (lf 1441184869865881632) (lf 117655261069366) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 69825364418639) (lf 1153009475066789902) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5435957261) (lf 3227973) (lf 1153040265822011472) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 14362280022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 963886876543598676) (lf 13758980291) (lf 13758980291)) (node (lf 13282160192310947151912) (lf 828743701605318676) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 2214797335) (lf 3441009) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 9298113863140357341214) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573321) (lf 1022431475360464928) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 1153035863883120662) (lf 958515) (lf 958515))) (node (node (lf 105014032031895) (lf 98963563118597) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911276699) (lf 95663551856686) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 7231844329804901122060) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 7674701306558673305632) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286731) (lf 1153061709118619838) (lf 6936804524210208047140) (lf 286731)) (node (lf 123156108132496) (lf 116558836432926) (lf 123156108132496) (lf 123156108132496)) (node (lf 103916332548268) (lf 1144009971320356910) (lf 103916332548268) (lf 103916332548268)) (node (lf 119311441764505) (lf 1153022669072302092) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476787339) (lf 3227943) (lf 7969840217733447778360) (lf 11476787339)) (node (lf 3959791659) (lf 116560715481146) (lf 3959791659) (lf 3959791659)) (node (lf 954873085387358340) (lf 9298113878533520130106) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 141302345441489) (lf 1153030365788028942) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5570224147) (lf 3342673) (lf 5570224147) (lf 5570224147)) (node (lf 131403519221903) (lf 17046683748) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697860) (lf 1135024762163773526) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958059) (lf 6789122477532624715798) (lf 1958059) (lf 1958059))) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (node (lf 6936804533563976614036) (lf 6862972516317008347180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 963886882651390098) (lf 140749837393976) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 7010591495007622332442) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597603) (lf 3178761) (lf 6936804525309719674918) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 116559775957036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576082975) (lf 954862085102796852) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510305365) (lf 7010429358823966933006) (lf 6510305365) (lf 6510305365))) (node (node (lf 918828891447050372) (lf 3424565) (lf 936849883871707192) (lf 918828891447050372)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 1008918473160212556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 6789095454835348815892) (lf 1859747) (lf 1859747))) (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719377) (lf 810734801861902366) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 1135033558256894042) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 6789194535126662774806) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022454287) (lf 12482723845) (lf 18144022454287) (lf 18144022454287)) (node (lf 93696104730988573316399126) (lf 837764096207568940) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307415701) (lf 17181925470) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554908508340) (lf 6936714450018637217824) (lf 138554908508340) (lf 138554908508340)))) (node (node (node (lf 1368199) (lf 3408145) (lf 7674674293757002055728) (lf 1368199)) (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358177) (lf 102262634922038) (lf 4228358177) (lf 4228358177)) (node (lf 53332690001999) (lf 5903651735997144842254) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 6420178585566483398790) (lf 3522875) (lf 1153035866567475262) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 14227816532) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 113257214591054) (lf 13490512069) (lf 13490512069)) (node (lf 6913040457) (lf 6936768486617095995412) (lf 6913040457) (lf 6913040457))) (node (node (lf 84023517546408279848181766) (lf 3178857) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 918821193455861790) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 846754801915494414) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 7305757412386998288406) (lf 17114718439) (lf 17114718439))) (node (node (lf 52228882882575) (lf 1089656) (lf 52228882882575) (lf 52228882882575)) (node (lf 101716906541208) (lf 1135001672419590188) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641372183) (lf 6051207673089068548108) (lf 52232641372183) (lf 52232641372183)) (node (lf 8120901689) (lf 1153018272367902752) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1253521) (lf 3277083) (lf 7674728336952530599984) (lf 1253521)) (node (lf 3288670245) (lf 139650057355316) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 8053801014) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424664186958) (lf 6936768483318561112078) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 82209907429036952849072140) (lf 3162439) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941189349415) (lf 819290) (lf 26941189349415) (lf 26941189349415)) (node (lf 927853687049044106) (lf 116556286345300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007725) (lf 7674701299961603538964) (lf 1007725) (lf 1007725))) (node (node (lf 3825410069) (lf 3391859) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 9371909846634584522782) (lf 33538661720085) (lf 33538661720085)) (node (lf 8265082710607389065360) (lf 828759095103651888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 6936696432321592819738) (lf 811059) (lf 811059))) (node (node (lf 855771900802187414) (lf 1035940071326973957) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150619963546) (lf 1144009971319881774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108004270018969750) (lf 1153009474932572172) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606975724) (lf 7305793446681575456800) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548899) (lf 17249059068) (lf 7674692301558441803812) (lf 548899)) (node (lf 2886000675) (lf 10604019742) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 98963563135028) (lf 1564735) (lf 1564735)) (node (lf 123709622493337) (lf 1153025967607234572) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 7969849224932702535736) (lf 7453250302387237781643)) (node (lf 3959775267) (lf 12483067962) (lf 3959775267) (lf 3959775267)) (node (lf 47834057990211) (lf 9371954898024021098554) (lf 47834057990211) (lf 47834057990211)) (node (lf 140752589619408) (lf 5682272796012252938260) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 139653412798566) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027648652) (lf 9298194958719975735382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056363) (lf 7674566193072293806102) (lf 2056363) (lf 2056363))) (node (node (lf 10404368998033136959498) (lf 3383707) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9002857884217955877012) (lf 783720899202629676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 891816086956720188) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 7231970438291049119770) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 303109) (lf 3293449) (lf 7231970444888118886438) (lf 303109)) (node (lf 88255274414894044227608580) (lf 126455380754476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216672815) (lf 1035926877187555380) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389353557) (lf 5682272792713718054926) (lf 8389353557) (lf 8389353557))) (node (node (lf 81604190059559036492267526) (lf 3408183) (lf 140749837156408) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 139651667968076) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489704943750) (lf 1035940071327170636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 6789122476433113088020) (lf 6912794663) (lf 6912794663))) (node (node (lf 954846693886673028) (lf 3162463) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7583703085) (lf 86867458834462) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 138546787582042) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371571884) (lf 7305703369191469744150) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 34636831121431) (lf 14227767301) (lf 34636831121431) (lf 34636831121431)) (node (lf 66524279136309) (lf 918828890037256236) (lf 66524279136309) (lf 66524279136309)) (node (lf 972894631594852500) (lf 6493893502061884063756) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147479) (lf 7010510433512864399392) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204817) (lf 3277077) (lf 7010609521500759752752) (lf 204817)) (node (lf 88859811120685952419553286) (lf 12080037940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4094107697) (lf 113257214492726) (lf 4094107697) (lf 4094107697)) (node (lf 53332689936415) (lf 1153006176531857422) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 7674737355146901635140) (lf 7600842271574514024582)) (node (lf 130304007577741) (lf 14227996756) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 1008919573745631310) (lf 14564270277) (lf 14564270277)) (node (lf 8121016393) (lf 7674638249566820237332) (lf 8121016393) (lf 8121016393))) (node (node (lf 118208171532435) (lf 3309929) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 8265069173412979130398) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 1130506870629826582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 1153024868766679062) (lf 17114718383) (lf 17114718383))) (node (node (lf 86441664369572064459407374) (lf 16912449543) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550600218) (lf 1035922479812231212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215052822) (lf 7674521151578461880332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007707) (lf 7969822190140798730272) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646745) (lf 3244321) (lf 7969885249331675054128) (lf 1646745)) (node (lf 401449) (lf 14227767350) (lf 401449) (lf 401449)) (node (lf 14161633475) (lf 138546787516470) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424395685918) (lf 1153018271159943182) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 14026940559) (lf 3293511) (lf 14026940559) (lf 14026940559)) (node (lf 34637770711055) (lf 16912449626) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448837) (lf 1035944469373681748) (lf 5436448837) (lf 5436448837)) (node (lf 909355) (lf 140747421237268) (lf 909355) (lf 909355))) (node (node (lf 5973155865) (lf 3375481) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447603) (lf 86868935524382) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229187940496) (lf 846773495223779376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 7674566195271317061658) (lf 2056437) (lf 2056437))) (node (node (lf 1318945) (lf 116555749425159) (lf 1318945) (lf 1318945)) (node (lf 4094124085) (lf 8265060175009817395246) (lf 4094124085) (lf 4094124085)) (node (lf 66526426882133) (lf 6789194529629104635916) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548161054703804) (lf 891800693458386976) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 286725) (lf 14093884496544365527102) (lf 1153040262600785952) (lf 286725)) (node (lf 6509830161) (lf 138546787418117) (lf 6509830161) (lf 6509830161)) (node (lf 8389107765) (lf 963865985285799982) (lf 8389107765) (lf 8389107765)) (node (lf 66526426865689) (lf 7674638245168773726220) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1812045835) (lf 3195173) (lf 1153035865627951152) (lf 1812045835)) (node (lf 11879653541) (lf 15435874358) (lf 11879653541) (lf 11879653541)) (node (lf 97926681079912863791333380) (lf 918836585276473402) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 828740403070435342) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14027071633) (lf 3440975) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943849737030778894) (lf 15033368672) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082885) (lf 116556286525524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 7010456384819777716246) (lf 1941731) (lf 1941731))) (node (node (lf 10805780629) (lf 3506553) (lf 10805780629) (lf 10805780629)) (node (lf 99517816152213) (lf 1035914782559731742) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 140752723509296) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 6936768489915630878746) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1138823) (lf 3162371) (lf 936838888755429412) (lf 1138823)) (node (lf 11476983971) (lf 139648580960286) (lf 11476983971) (lf 11476983971)) (node (lf 4228309039) (lf 918833287546896436) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905540248) (lf 1153035863212032012) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9887797121270128132100) (lf 3440943) (lf 882806688343162936) (lf 9887797121270128132100)) (node (lf 11611234443) (lf 139650460008506) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 8265069198701746569292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1153045214162190496) (lf 6936651393026784149524) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 14161240211) (lf 3293529) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 17046683768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784527) (lf 1135030259721961562) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 6789140491931134230550) (lf 8389533805) (lf 8389533805))) (node (node (lf 837756402512576650) (lf 3539327) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385237) (lf 140750105829436) (lf 5973385237) (lf 5973385237)) (node (lf 8389566517) (lf 1153025968546758682) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1613957) (lf 3260685) (lf 1153025969352065062) (lf 1613957)) (node (lf 774711505958748292) (lf 98967723868206) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551768223) (lf 1035926877187637300) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389304397) (lf 6789077437138304417806) (lf 8389304397) (lf 8389304397))) (node (node (lf 96216999387275) (lf 3277113) (lf 1153035866433257532) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 13825245262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 598087) (lf 954876376740692046) (lf 598087) (lf 598087)) (node (lf 1108016365720846534) (lf 1153009475469443092) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526737) (lf 7600896314765679738910) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071971074416656526) (lf 126451891093604) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210991) (lf 7010591492808599076886) (lf 7584210991) (lf 7584210991))) (node (node (lf 17044242358287) (lf 1106020) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 954857686519414828) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 6936768493214165762080) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598057) (lf 3227927) (lf 846773493277622320) (lf 598057)) (node (lf 1035923583082487942) (lf 117659824472116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1441185969646010400) (lf 1135023662652096566) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 69825364451407) (lf 7231844330904412749838) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 5435957263) (lf 3547567) (lf 1153035867104346182) (lf 5435957263)) (node (lf 6936768500368374268044) (lf 123159664394326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 9371981930616901648462) (lf 6107553867) (lf 6107553867)) (node (lf 8120999977) (lf 7231952420594004721684) (lf 8120999977) (lf 8120999977))) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 837768498751226002) (lf 9371873817837565493278) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858317001) (lf 1022418281220735008) (lf 114912858317001) (lf 114912858317001)) (node (lf 974965) (lf 7674728322658879438870) (lf 974965) (lf 974965))) (node (node (lf 105014166282391) (lf 86870479274014) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399648939) (lf 810743597954924590) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441649815) (lf 6493974566855176880140) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7969840204539308245024) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286727) (lf 141304358887615) (lf 6936768495413189017636) (lf 286727)) (node (lf 88521290481808) (lf 102265185058846) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021045) (lf 1135002771931217966) (lf 139100906021045) (lf 139100906021045)) (node (lf 103972048137830297449857048) (lf 7010591487311040937996) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 11476770955) (lf 3326245) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 1400875) (lf 17046683702) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 954865382295502906) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510288929) (lf 855762000834707470) (lf 6510288929) (lf 6510288929))) (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 917604) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 117654455795798) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 1153006177068728342) (lf 1958115) (lf 1958115))) (node (node (lf 14563942553) (lf 3375485) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025317) (lf 1035914783767707678) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1022420481854636088) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 792718203121172506) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7010555472807673069606) (lf 1597579)) (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 954862083760619572) (lf 8523341855) (lf 8523341855)) (node (lf 6107586587) (lf 5903624714399380570126) (lf 6107586587) (lf 6107586587))) (node (node (lf 774698310208405636) (lf 3309873) (lf 891813887597920312) (lf 774698310208405636)) (node (lf 12550758563) (lf 13690945612) (lf 12550758563) (lf 12550758563)) (node (lf 127007486173379) (lf 8265096220299510841420) (lf 127007486173379) (lf 127007486173379)) (node (lf 811043) (lf 675621314274443284) (lf 811043) (lf 811043))) (node (node (lf 10182981044251920580612) (lf 3473755) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3288719405) (lf 7600842271570151194654) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 139646433263706) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 6936723451720333836310) (lf 7315693613) (lf 7315693613))) (node (node (lf 102264984453258) (lf 11543085061) (lf 102264984453258) (lf 102264984453258)) (node (lf 93696104730989123407855654) (lf 954857684640120876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 140754334384208) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 6125057710773940551712) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 581639) (lf 3244303) (lf 6936804530807277813808) (lf 581639)) (node (lf 30239724216359) (lf 11677679662) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650795946142) (lf 1144013269855305780) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690034767) (lf 7674521152677973508110) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 113810124955787) (lf 3440955) (lf 7674737351848366751806) (lf 113810124955787)) (node (lf 95119232770189) (lf 138552290541646) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 3408231) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457376912) (lf 918821192113684510) (lf 97318457376912) (lf 97318457376912)) (node (lf 44535523156041) (lf 138001326563388) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 1153022669743390742) (lf 8523735119) (lf 8523735119))) (node (node (lf 52228882915343) (lf 917511) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416614552) (lf 94564711612460) (lf 12416614552) (lf 12416614552)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 7674638256163890004000) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1384583) (lf 3162395) (lf 7969849220534656024624) (lf 1384583)) (node (lf 3288670247) (lf 12080513076) (lf 3288670247) (lf 3288670247)) (node (lf 1597507) (lf 1135024762163740726) (lf 1597507) (lf 1597507)) (node (lf 52232641437727) (lf 7305658328797149446158) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 3288604689) (lf 3260741) (lf 140751447769168) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 138552827412566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1008922871206723668) (lf 13758980235) (lf 13758980235)) (node (lf 13282196221107966115880) (lf 1153022669609173012) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 3825410071) (lf 3457393) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 963857187716382750) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573265) (lf 140754333990944) (lf 123709085573265) (lf 123709085573265)) (node (lf 974947) (lf 140747555454998) (lf 974947) (lf 974947))) (node (node (lf 105014032031887) (lf 98963563118599) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 95664222945326) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004270019068102) (lf 7305631306099873546252) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224719085) (lf 7969849211738563002400) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 548875) (lf 1153061709118554302) (lf 7010591500505180471332) (lf 548875)) (node (lf 1008894837821472912) (lf 117658348077086) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 138551150198964) (lf 1135002771931463726) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622509769) (lf 7010609501709550452748) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13624270987) (lf 3260711) (lf 846777891324133432) (lf 13624270987)) (node (lf 3020251147) (lf 117660227125306) (lf 3020251147) (lf 3020251147)) (node (lf 954875284410613892) (lf 963872582355566650) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 936826794127523854) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 105015105904807) (lf 15435956326) (lf 105015105904807) (lf 105015105904807)) (node (lf 936861435992506508) (lf 1144031961552732246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859787) (lf 6936696430122569564182) (lf 1859787) (lf 1859787))) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 7527055302971760164908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 140754334187576) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 7969822186842263846938) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7674674288259443916838) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 117659287601196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 963869282344288308) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510305357) (lf 7231790287708884205582) (lf 6510305357) (lf 6510305357))) (node (node (lf 918828891648401540) (lf 3473717) (lf 1153035866164822072) (lf 918828891648401540)) (node (lf 33538393350181) (lf 13691125836) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 1035940071327088716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7674539170375017906196) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283283) (lf 3244381) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703087) (lf 918821190502891550) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 1144040757645852762) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 6936768487716607623190) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636831121435) (lf 13690830853) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515577) (lf 837764096744439852) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 5460875833932270125068) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 7674584212968361459744) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1630343) (lf 3178773) (lf 7969822198936891752496) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 11677859886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228325425) (lf 1144016568389681206) (lf 4228325425) (lf 4228325425)) (node (lf 69825498701911) (lf 6493947546356924235790) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7600770206283894702214) (lf 3244349) (lf 972881979425620030) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 113257751461966) (lf 14027399367) (lf 14027399367)) (node (lf 8121098343) (lf 7010555462912068419604) (lf 8121098343) (lf 8121098343))) (node (node (lf 87421443301523) (lf 3211625) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 7822347315643144585246) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 846758100450377748) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 7674692293861860409366) (lf 16040911055) (lf 16040911055))) (node (node (lf 52231030431767) (lf 983047) (lf 52231030431767) (lf 52231030431767)) (node (lf 1531963) (lf 1144008871808548908) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 6493929530858903093260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 6936804522011184791584) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384593) (lf 3490079) (lf 882802290296651824) (lf 1384593)) (node (lf 3825541157) (lf 12482723894) (lf 3825541157) (lf 3825541157)) (node (lf 14161584323) (lf 1035951066443415606) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 7010555459613533536270) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9731956877) (lf 3211591) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994343) (lf 15435874394) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 1135023662652145748) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 936830092662407188) (lf 892971) (lf 892971))) (node (node (lf 5972893717) (lf 3424627) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 1008893184392773662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 1022418282294476848) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 855771900802187406) (lf 113257214492677) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224218816401005428890) (lf 837765195719196718) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108003719927611542) (lf 7674584201973245181964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 7674728328156437577760) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304291885280) (lf 846766896207855652) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 126454441230366) (lf 3422871587) (lf 3422871587)) (node (lf 4228341815) (lf 98964100005940) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627905638600) (lf 7674728317161321299980) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1155085) (lf 3391789) (lf 855785090578890808) (lf 1155085)) (node (lf 3959775243) (lf 126456320278586) (lf 3959775243) (lf 3959775243)) (node (lf 56630687948871) (lf 102262098395194) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709555343520) (lf 5903633724897170210836) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 10403111059) (lf 3178841) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 983152) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9371981935014948159574) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 7969714098252183502870) (lf 1663147) (lf 1663147))) (node (node (lf 10404369013426501148690) (lf 3408255) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 936852083230507068) (lf 5704933445) (lf 5704933445)) (node (lf 8121131093) (lf 846761398649716762) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 565253) (lf 3326217) (lf 846767995719483430) (lf 565253)) (node (lf 99517145063587) (lf 11543642156) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216672799) (lf 98963563429940) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389353549) (lf 5903633721598635327502) (lf 8389353549) (lf 8389353549))) (node (node (lf 81605370651179753903570950) (lf 3424567) (lf 7674701321951836094524) (lf 81605370651179753903570950)) (node (lf 90671650296583557193433100) (lf 116562057658446) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 112158239916108) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 6936696429023057936404) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7822230218758660702340) (lf 3211615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703081) (lf 1035914782559354910) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 1144052852273938522) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165847) (lf 14227767303) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825655833) (lf 9298077842039919706156) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070630109332) (lf 7674485122781442850828) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 7305658338692754096160) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 335889) (lf 3293461) (lf 7231970450385677025328) (lf 335889)) (node (lf 127005338443943) (lf 102266661453876) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094107681) (lf 113257751363638) (lf 4094107681) (lf 4094107681)) (node (lf 69825498701855) (lf 6493974567954688507918) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1187857) (lf 3408193) (lf 936856480941473860) (lf 1187857)) (node (lf 103915460010125) (lf 14228062292) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 9371954909019137376334) (lf 14564335817) (lf 14564335817)) (node (lf 8121098341) (lf 792714904586289172) (lf 8121098341) (lf 8121098341))) (node (node (lf 711652314142883974) (lf 3342697) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 927828391368441886) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 140754333909014) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 7674701301061115166742) (lf 16040714415) (lf 16040714415))) (node (node (lf 88521357615255) (lf 17046683653) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124557991190806554) (lf 1035922480349102124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038389123694614) (lf 675616916227932172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 828750298675085344) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646761) (lf 3277089) (lf 891809489551409200) (lf 1646761)) (node (lf 466985) (lf 14362001462) (lf 466985) (lf 466985)) (node (lf 8338874188302428700867) (lf 138546787582006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 7010591488410552565774) (lf 1843297) (lf 1843297))) (node (node (lf 10805715085) (lf 3342663) (lf 10805715085) (lf 10805715085)) (node (lf 91276186993368266130636814) (lf 17046683738) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 116555749556308) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 101716973740197) (lf 86869472395294) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1130506872374657072) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7969714100451206758426) (lf 2007267) (lf 2007267))) (node (node (lf 2214846489) (lf 8926396506) (lf 2214846489) (lf 2214846489)) (node (lf 4094124077) (lf 918829989012013102) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769431) (lf 6936768482219049484300) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 7969930276531855818784) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 115457101795695841518534718) (lf 140748226543648) (lf 548869)) (node (lf 10625756950164884619280) (lf 94568603549726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8389107757) (lf 95664223240238) (lf 8389107757) (lf 8389107757)) (node (lf 103971162662587912732344344) (lf 792710506539778060) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 1812062219) (lf 3227941) (lf 972874282844225584) (lf 1812062219)) (node (lf 12416524453) (lf 917558) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115941660810297348) (lf 918836586081779770) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 1153022669206519822) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14027202705) (lf 3457359) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155307) (lf 138553498501216) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082829) (lf 1135023662652325972) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 7674539171474529533974) (lf 2056429) (lf 2056429))) (node (node (lf 12416393365) (lf 3539321) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447589) (lf 86868935606302) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 140749300523056) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 7010555466210603302938) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204359) (lf 3195139) (lf 140748494979108) (lf 1204359)) (node (lf 12013854883) (lf 95669054717996) (lf 12013854883) (lf 12013854883)) (node (lf 4228309023) (lf 927840486801653812) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627771322520) (lf 140746884366348) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9887797121270329483268) (lf 3457327) (lf 1153029269094957112) (lf 9887797121270329483268)) (node (lf 11745452195) (lf 113263388508236) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821735768159698950) (lf 927853680135880780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827491) (lf 7010438369321756573716) (lf 827491) (lf 827491))) (node (node (lf 7748434236364146507923) (lf 3342681) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 1144037459110920282) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194637) (lf 6936714444521079078934) (lf 7584194637) (lf 7584194637))) (node (node (lf 86871821664394) (lf 10603446277) (lf 86871821664394) (lf 86871821664394)) (node (lf 65424767508519) (lf 7527082324569524437036) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 140754334220348) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 936833391197290522) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 122887) (lf 3326221) (lf 7674728331454972461094) (lf 122887)) (node (lf 810740302977712260) (lf 11677384750) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 105015844126878) (lf 98963563511860) (lf 105015844126878) (lf 105015844126878)) (node (lf 1567305452923551820) (lf 6936651389728249266190) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 113809185431691) (lf 3309881) (lf 972880879913992252) (lf 113809185431691)) (node (lf 103915728511147) (lf 126457662455886) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 954876378217087054) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 6493992585651732906004) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 30238650327059) (lf 3514795) (lf 30238650327059) (lf 30238650327059)) (node (lf 797232803100295312) (lf 7822257243650597011486) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416623758) (lf 138546787582052) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735143) (lf 7674674279463350894614) (lf 8523735143) (lf 8523735143))) (node (node (lf 34636696870935) (lf 15435874309) (lf 34636696870935) (lf 34636696870935)) (node (lf 94300641405253634983526424) (lf 954857687056285740) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232775721043) (lf 6493920523659648335884) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798647) (lf 7010555469509138186272) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 79791760605869320014184452) (lf 3277079) (lf 1153024870511509552) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 12080332852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441185969645944864) (lf 1144030862041055286) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 52232909873183) (lf 7674566188674247294990) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 2214731789) (lf 3178821) (lf 140750776680518) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 14362116182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521091) (lf 8486466160781729382484) (lf 6107521091) (lf 6107521091)) (node (lf 8121098313) (lf 7674674278363839266836) (lf 8121098313) (lf 8121098313))) (node (node (lf 1253401) (lf 3375473) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 7896161313535881281566) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 846764697520144416) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 7674737329858134196246) (lf 958563) (lf 958563))) (node (node (lf 105014166282383) (lf 94565516541957) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399648923) (lf 837765192095285294) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415255) (lf 6789122472035066576908) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566525) (lf 846764697184600096) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 548871) (lf 1153061709118619886) (lf 792723700679311396) (lf 548871)) (node (lf 1008894837821472912) (lf 112160789856286) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139100906021037) (lf 1008901981559586862) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709622509781) (lf 7674674273965792755724) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13624254603) (lf 3162407) (lf 7231970454783723536440) (lf 13624254603)) (node (lf 3154485291) (lf 112162668904506) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 954865383100809274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510223393) (lf 1153025967741452302) (lf 6510223393) (lf 6510223393))) (node (node (lf 1812111379) (lf 3244369) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 983140) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 1035945568885227606) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 6125039690877872898070) (lf 2056431) (lf 2056431))) (node (node (lf 14564139161) (lf 3391869) (lf 14564139161) (lf 14564139161)) (node (lf 134702591025301) (lf 1144001175227334686) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 855785090914435128) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1153018271965249562) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335443) (lf 3547567) (lf 792724800190939174) (lf 1335443)) (node (lf 55528894308389) (lf 112161729380396) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148527) (lf 8486457135990288580660) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 6493920524759159963662) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 918813498284261508) (lf 3375413) (lf 1153030368606601272) (lf 918813498284261508)) (node (lf 12550758539) (lf 123158993305676) (lf 12550758539) (lf 12550758539)) (node (lf 127008023044291) (lf 9298113888429124780108) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 5903651739295679725588) (lf 1892579) (lf 1892579))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 9297942726354516951070) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 126451354222682) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 7305658333195195957270) (lf 8389501005) (lf 8389501005))) (node (node (lf 1302559) (lf 442373) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 94565516623916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 140751984681048) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 6493992592248802672672) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1171591) (lf 3260687) (lf 7010591507102250238000) (lf 1171591)) (node (lf 56628540153895) (lf 123156980039726) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228358201) (lf 9372080995515052818484) (lf 4228358201) (lf 4228358201)) (node (lf 69825498701915) (lf 675618015739559950) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 113811198697611) (lf 3473723) (lf 891817186132803646) (lf 113811198697611)) (node (lf 103915460059277) (lf 139651802185806) (lf 103915460059277) (lf 103915460059277)) (node (lf 663625) (lf 9371909873022863589454) (lf 663625) (lf 663625)) (node (lf 7584145509) (lf 7674593213570546450452) (lf 7584145509) (lf 7584145509))) (node (node (lf 84023517438318590189256710) (lf 3457383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318323159184) (lf 8486421095098641645598) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 846753702403866636) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 7010609507207108591638) (lf 8523735087) (lf 8523735087))) (node (node (lf 52231030431771) (lf 1106032) (lf 52231030431771) (lf 52231030431771)) (node (lf 101716906541208) (lf 1035922479141044268) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 7674512144379207122956) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7969786161343779700768) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1646727) (lf 3195163) (lf 855780692532379696) (lf 1646727)) (node (lf 3825541159) (lf 12080578612) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 126450683035702) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 1153012773601722382) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5436088337) (lf 3293509) (lf 140751984640088) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 139652339056726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 1035944469373599828) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 7674692292762348781588) (lf 909421) (lf 909421))) (node (node (lf 5972893719) (lf 3482023) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 8265105202209998159902) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 846766896543399972) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 6493974574551758274586) (lf 974931) (lf 974931))) (node (node (lf 105014031999119) (lf 6711328773) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 95665028251694) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972895731106496662) (lf 7674566187574735667212) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719037) (lf 855771896439357472) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 286739) (lf 1148555360443678910) (lf 7674674287159932289060) (lf 286739)) (node (lf 123156108083344) (lf 10603937822) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198956) (lf 1144009971320422446) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709622509721) (lf 846753702068322316) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11476885643) (lf 3309863) (lf 1153024871048380472) (lf 11476885643)) (node (lf 3959808043) (lf 12482986042) (lf 3959808043) (lf 3959808043)) (node (lf 954875284611965060) (lf 102262098313274) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 141302345441441) (lf 1153035863346249742) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904783) (lf 15436021862) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027697804) (lf 9371954913417183887446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859755) (lf 7010483406417541988374) (lf 1859755) (lf 1859755))) (node (node (lf 50031738707979) (lf 3539325) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424759956) (lf 7600842279266732589100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385299) (lf 855787289937690684) (lf 5973385299) (lf 5973385299)) (node (lf 2007157) (lf 828747000140202010) (lf 2007157) (lf 2007157)))) (node (node (node (lf 106501) (lf 3227913) (lf 1153022670817132582) (lf 106501)) (node (lf 88255274414891845003001860) (lf 11543461932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 963869283820683316) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402715) (lf 7674512145478718750734) (lf 8389402715) (lf 8389402715))) (node (node (lf 1171471) (lf 3522869) (lf 972878680890736696) (lf 1171471)) (node (lf 26941055082509) (lf 13691191372) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 1135019264605634636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 6051252713483388846100) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 927828389891850270) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858267791) (lf 138546787516506) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 7010555464011580047382) (lf 16980484269) (lf 16980484269))) (node (node (lf 52229017165851) (lf 13690830855) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825655861) (lf 918828888023990316) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 5534662810227242549260) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523817079) (lf 6494001599448057430048) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 204807) (lf 3195157) (lf 828759094768107568) (lf 204807)) (node (lf 88859811084653856798556166) (lf 11677925422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228325409) (lf 954876376337989686) (lf 4228325409) (lf 4228325409)) (node (lf 53332690001951) (lf 7010456380421731205134) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7600842263877932630150) (lf 3277117) (lf 1153040264614051902) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 14227898452) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 1135020364117262414) (lf 14564270279) (lf 14564270279)) (node (lf 7584145481) (lf 7231916391796985692180) (lf 7584145481) (lf 7584145481))) (node (node (lf 118207768879251) (lf 3228009) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 7896134291938117009438) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 846759199962005526) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 7969840199041750106134) (lf 16040911023) (lf 16040911023))) (node (node (lf 52231030431759) (lf 1106040) (lf 52231030431759) (lf 52231030431759)) (node (lf 94905178124558541550665770) (lf 1008900882047959084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 6789077436038792790028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 7010591498306157215776) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646737) (lf 3178785) (lf 1153029268558086192) (lf 1646737)) (node (lf 335909) (lf 13690830902) (lf 335909) (lf 335909)) (node (lf 13624729795) (lf 7517012022) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664186910) (lf 7674638246268285353998) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 10805715087) (lf 3227975) (lf 10805715087) (lf 10805715087)) (node (lf 26941189316623) (lf 917594) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448843) (lf 1008922872280514644) (lf 5436448843) (lf 5436448843)) (node (lf 909411) (lf 1153035863748902932) (lf 909411) (lf 909411))) (node (node (lf 3825475609) (lf 3539315) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 86868130218014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322190992) (lf 846773493613166640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 7231844337501482516506) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 855771900802154638) (lf 113257214492679) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9224227823600260169882) (lf 837765196256067630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 738667311011233804) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975676) (lf 882793494203629600) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1138821) (lf 141304291885280) (lf 1153024869706203172) (lf 1138821)) (node (lf 11208532131) (lf 10604118046) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 1144013269854765108) (lf 4228341807) (lf 4228341807)) (node (lf 8265118743802991411352) (lf 882782499087351820) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9887652990688889487364) (lf 3457325) (lf 1153025970560024632) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 12483166266) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1135009369001164858) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140752589619360) (lf 6051207677487115059220) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 12013723795) (lf 3211609) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 16912449648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 117655798153302) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224444023323630321834) (lf 720658410059857942) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10404369013426501148682) (lf 3441023) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 31339772796967) (lf 8486285994806401679404) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933397) (lf 972880880249536572) (lf 5704933397) (lf 5704933397)) (node (lf 8121131061) (lf 1153024869035114522) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1155205) (lf 3178765) (lf 1153024869840420902) (lf 1155205)) (node (lf 99517413499043) (lf 11543707692) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911243935) (lf 98964100300852) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510256205) (lf 6051207674188580175886) (lf 6510256205) (lf 6510256205))) (node (node (lf 81605370723237347941498886) (lf 3473719) (lf 1153025970828460092) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651620) (lf 117661569302606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 1135019264605716556) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941383) (lf 7231844334202947633172) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 954862087049461892) (lf 3244383) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7583703057) (lf 86869472100382) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656582) (lf 1035951066443448416) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211047) (lf 792716004097916950) (lf 7584211047) (lf 7584211047))) (node (node (lf 34636831121423) (lf 14362001413) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639543) (lf 927836088755142700) (lf 8120639543) (lf 8120639543)) (node (lf 9002984002601856041108) (lf 639588119208902668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 7674593220167616217120) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598033) (lf 3326229) (lf 7305757426680649449520) (lf 598033)) (node (lf 127005338427555) (lf 112162266251316) (lf 127005338427555) (lf 127005338427555)) (node (lf 4094042145) (lf 1035944469373550646) (lf 4094042145) (lf 4094042145)) (node (lf 52232909938767) (lf 6789122473134578204686) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1140973581) (lf 3440961) (lf 1153035866970128452) (lf 1140973581)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1035941170838798414) (lf 1663051) (lf 1663051)) (node (lf 7584129097) (lf 1153018271562596372) (lf 7584129097) (lf 7584129097))) (node (node (lf 7895918115861830975622) (lf 3359083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 8486430102297896402974) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487312) (lf 846761398985261082) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1144045712428351662) (lf 7969849206241004863510) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88521357615247) (lf 918821190502694917) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559987) (lf 1135001672419770412) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441748167) (lf 1153003977374351372) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 1153022670414479392) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7379454317793767374980) (lf 3293473) (lf 1153030368069730352) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 737334) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 139646433427510) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 7305739393590442262542) (lf 6510338137) (lf 6510338137))) (node (node (lf 11879456909) (lf 3375437) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943850287122169894) (lf 15033204832) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448781) (lf 116556286427220) (lf 5436448781) (lf 5436448781)) (node (lf 614443) (lf 6493947550754970746902) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 3424633) (lf 10805780631) (lf 10805780631)) (node (lf 101716973740181) (lf 1134993975838195742) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 96763667791920) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 720660609083113498) (lf 2007251) (lf 2007251))) (node (node (lf 2214846481) (lf 9060614234) (lf 2214846481) (lf 2214846481)) (node (lf 8389107771) (lf 927837188266770478) (lf 8389107771) (lf 8389107771)) (node (lf 66526426882073) (lf 7010555458514021908492) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529118) (lf 936836689732173856) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p40438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c38f49998fd645f44cc490792de241a929c6610ffd49464cb88e308c5493e3418a18a49b177c3ca524b86aa0dd2924c3650f29252e4a5896f1169491e14983fd23ed48f6196923ca48b0d4c1db83aca487229c4675127a24e1dda450c99b114133b66768066a4831c4c174523fa23e236a91ec28f05fd48ee4b7894a906f25e441b80669103244c10388d9110148660339219046536a622b8da8a473060403f52378bca07da91ac91d10c326244305221831648824b9c99112e61dda914c20724522192692c91f10af262c42b4cf989921832676d225106932e631b8cb8996733b43228cb2997318f431d8cac996f04340a74caf996e32bc65c863919f132be3198635195d32de6928cb70c7e33d25bfc62b16fd21060c1815c833f067c4205233875e267c45ec981117948c63d48975930225d43bb48b1932222c2490c979124148be43b884993122122916c20724572484914c97910f533369148ccd1a2548a6330866b19ad489e486922593162102911c18d2443040c03f521f820a01fa90ec04910c6053a90dc067046a48664428834a42f18ec57952158c1a20e603388391245484e0278328910f25e4443521181f601fa907d0f908c506ae0c7807e835306ac01481a8999b1994666520d82da05ec2eb45c387b624c431845bb8b761dfc2e1520b88f211c42dc520980f615e2903c36306c246c2408c7e10eb62042498c8d311ca24c2902c7dd0862471a8f5c7c923d546063ef9180a407040c10a49179302245a882c7410cc21f048825201820e01fa8ffc8e511a5253e4b7894ea30b1f742189184a3fb0cb4180499993322324400c7d910021dc41eb51fba23e26328fcc32b064147de3ee841d230947d6083857b23e701f41a751f1884243f28f7c7e30fea1e041f751978e52465a480c99b1201462e354918aa3db03e406a51eb82960eca8f4d0f123cf0a241e951e589d2144a8f1c87710db262443651e19072019a463c943118d477e2c185d6a3a3183c8e851dd8fc6110440a48319062226a4b1c7410ffd1c064b18700a3b71f34407498f8fae1f04401482b9056263a8ecc5510ec5475e154871ea3ab1f8c15484410eb6205c3c483f6a3a703442a251bda37a245a8e8c5890be1473e3c087930b7947363f182a908821d6c1f78789102d24a64cd8928900b1f6440251cb8e9a20123fdc7e30ff547264c7899111b9471e3e18802a38b04740d351c3823a0592310c7ad0b79187630e807b0c4147062c5858d006917ce3f18443102d0d2e8be88a086930d2c03a83488bdf17cc3c385eea37f1d3c3ec87c3087620028dec981133d46ee27884ef006946e63ec87bf0e8e200235ec6a90d7946de357875509621f3c36651b589d24672408c4411021441688287fe92bf20c44af870092c31c0417f89611322228a497c701131a266c4af482d905a24ba8d9c991125546c627684eb006915de2bb892aa35f00c40d3447b813211ec0928034a35b0c2c1a651ab8f5a183c2de51a98d621acc01a51a78e6a1fe28d2c54b0a89468e4c7899112d1405613e8277202946861de83b102d611a28cfd0f712cd467639c9156a3371d048ccc7d91001465e19d8762a32b0344154843f0649464e1548324915345f44cc482f905e22a28c8c45b0759463e14b82fea31b0a3c19782fe879b0f34380518b893a1af28c4c54b0ec5461e07f834ca30b0d5c1eb5183852e0d5c1ee47ff8fb21ffa8c0c7ad0fe545fe14b833505fd45f64cd898c914f25bc453517b914e25bc4d0517984c21d5c131517780a609843ab9134a2eb00fc8b48138a2e7019c462883992ca20e28b8c47109690e76021827f043e091a1c9c3930f020e728b7c103042d45b6029828106160982056c03f05ae02b28b5c857033f262c43c419d833e00440ce5169823604643ca516786b60fba8b2c27b04fa3f0a8b1c041030e01fa360c6af0d821c7a8b0c21f0489457e02a847709d212ca8aec28104fe0b9a7f9cff3098212fc7fa4ff39ff2131c7f9515b899e132c7fa515989a6135428951578fc60a8c38f51558eaa454e274871ea2a3005400085a909053eb613882771f59453e01f82e10a1e02c28a6c053050601fa8a5c11702714526223875b0895451e08b8187027145160c5820ca2871d848005141824a069a89fc6af0fc21f2c3ca513d822e0e2c09c513ba26e02bc89cc73905cd44de01f80ac910b262c442513584fe014c10f8262a2670c2c899402380a60a0c131802300fd44ce029828104c944c600a80090002019c24f883311e72624479512f8fb21f0c21e8806a25b263441888c912e20f5c37e8776a2571bc437a91298eee0f5c893c97513022332892c115027d448e039861ea2431d742a4511f933623222bbc82b133915c62b880770aed44762558034a2370a7c0688324a2171a9c3d4872d221544661db8464a22f0d6c1cd47fb87e20fcc3c0870b0ff544564d2846711c720bc471511382960762884c3d90ed64422888c99d11972644465510f86aa0f5a886c7df0ff5442e11886b6a2130f6c37a87eaa20f21244c4890aa20b1c044ce83cd932225821e5c3cd00f20f2a881c7990e5e1faa880c5fd0f7643fe3cf83c30fa943f63ed819307b543ee196874f0856118c40090f991b643de4cd8998a1eb1eb43fd4213905a268a108c21100e6084a879c477097543c60398079069d) (ReplayFast.packedGroup 6 0x16242de52ef83160f42976c48b0b714bae039857aa5d30d6c1cb52e787c606a2964c67125914b960bf815ca5c701cc31352e187fa0a4c1ed52df8eba1c7a96ec94311994b6e15183eea5b30d6c3ca52d78552113296ac09301b54b4e1519166a5a30ab4967c2af23814b360469136a5871edc96152cb847e0b9a964c42d23954b1e3e58753101d4b1639884070fd54b0e2168802a37b46f42eb52c191ca243a95fc2111fe14886271819324414af624c86c4a57722a43f552b98eae1b1295bc73b0e3d4ad612584990d994ace23884b2a56306c42eb52af8fd647ec1ec52ad8ea61f2c26b86c4a5571d4c3e586c4a55316242dc52a783623d8a062c2ab018a0c92952c4910b714a8e1bf8138a543120c4788066a53f0aa4194529d8122034a94dc28707a14a6608e9297830205722c8c591006212d294ac18f0c4d4a4e1928327054e098a948c271106d4a3e15483ee91a710dc4698770a51b024406d528ba2d204e2944d26921154a1e2b386a0a50b209c425528390c220a2940c09123d949fe04880d4a4430a4c2e151c78ace13a429f518d8eb6476a8c1c0fb01b145d63ac91daa2831cd43f9513d820a083a89dc7350a2d44ae73581bb1ca1443e08e815c8b2317bc2f6859102b931c631d8c70a2131d644074905920a245c2ea510581f2036287dc28f0e0115063888540996f11c425b499b904a20a22e1c7dd0b8526463ec910493170a1c1e74989809e49fa4c0c18522e925fe01f913a8de71bcc89549798fae44224bbc7d921f525c63ee910e92df012465b496d851248824b2c74523192576217918292b71f648e34959830e44f24abc08b22810f6e3ee83da825700e40954239807608e211ac03b046908de01d8236846700ec1194485807a1212241c03d0905121e01e8486814700dc05140a5806e029204fc037013d028601b80a0814f00dc0534151809205420a7c049029d054e0248152829b01240a6412f807204ba05dc047017502fe02380be817b011c05e40c3808e030a060c0470181095e025825684b3012c12c425580960952098c0390261122601e8488847700ec11d425b8096096a096c0390259128602684a089470134251449f809a127a253c04d094d129602684a490071f64401489d9322227241dc99b107524564cd89149173266c45c48ed92ca23b244ac965112922264b28888908b2594422494792ca2562455c9651155213e4b2884e9223259448848f992ca23e247bc97912ad23ae4bc88ea912725e4449486592f2219242cc97910b123964bc88f69183239446048b791ca22da48dc947123521d64a388748e0325bc380494592de25b24a1c98112fd22ce4c088b291b323644a2493991b224e2478c8d911e124ee46c895c924f2364493491391b2244a47ec8d911f923a64a1895a915b250c45648979286225a445c9431115209e4c58826911f262c474486f931621ba412c9891049214e4c4893a907b2624447477792ee1dda41dc9710eed03ce42980f280cf20f403348359076019a419c83500cd20a64198066803b20a400e4827904e0072469c8d311ca269440347718cd210dc0c983d90eea1f641ed86ff0ee21bec403892b933a26444958630a3971f648e543d78fba0f5a1eec7dd07b90f663ee83d8a2071f5c88148078fb2201a318c7db0c611ade35386b6a4e30154938526f809e49ba420c051108147b602791eca3bb1d6c8ee51db8fc2476a8bbc27f22ed45e60299178815b03fc05650f58fbe43d28b8c05522e146563ae9194a38701448e151a78fbe469a8b3c7e322cd458613f9160a28f01048a3514b8082452a8a7c101229d0986029826084c7014c131426780a6099a25bc055096d12ee02a84ba896b015425a44b380aa12ca25cc055097143ce02a90f290271f8440948158fc22052407c7e1101d205e3f0881684cb014c1324245808609121fbc7e307ed1fde3ef87f6816700fc05940af807e02ba115c6b3045511f6358847c827f010409f413b808204ea09cc0410271035e02780d681b7013c06d46cd8d5e1b32892c0412249057e028815e82c301440b0416580a205920b1c05102c5036602780d881a7013c06940d5809e0352058c03f016102d601f80b4827b010409e415d80a205720a0c04102811b2e35786ca8d931abc36446c78d5e1b1a362c6af0d89090e0218242848f010c123424980860922248c0450921123e022848e892b011424a4493808a124a24bc045092d0fbe3f183ee87e31f8c1f843f38fc60fca1fac7e307e91fe63ef87f88feb1f7c3fa47f38fbe1fca939c04f24e52096412801ca4ff034c0498c11812a1c7a5efc0670256215c41a4ba597be0cd419d8ba497bf30441968bdea4fb12dc35884790f2949ee38b82af055a1e5493cc58f0b2200d293bc7170e2a026c8d45275a05641341d28f3492133fa484b846120cd084e3ec874d0a5a201c1098908a4e703ec299926ea4e311dc25a526f812a0352936c04f00a60c8a935c72d04620afa934d0bb08c2401a822ce8f05ee411266bc6590c9e335a933c18d042d497692e8ab8a4cb063c1e4526389d21512930ce8d21a2148c867525f804a009c0d3525d95be18e457d49999446080c58348c98fae2662418c8311191496e3d0872b0fd71f5c3f548b5916a227e4b7889ea4b343e4232525790da066292ac29723ed443e14b910ea2fb)) (q (ReplayFast.packedGroup 6 0x52c635787cf265952be4278872a95b1034991532d8b124cb2a55d2bb0ffd52a611892faa94f1d642f954a586a61f2441d4a4b8c66292aa51c02f04c1486e13b921aa9433f347f584551fb1527e0c08162a93b01cc0ae549b89621f3c2f652538f82494aa4cc82b0fd545563579154a92f47fc4d29198a92b10a48cc5493850a0d1aa48d1990df60f5a2cdc8b3128625d41bb859b0fa9523e19d82bea4970f0c925548d8f9e1b12a45ca5514ae1b745285489a6d64662a43c3cb20b14bee9cb835325f552161a9883aa19f127486754838e82108c9cf54818326052c786547f877e1074923947da47e118aa3dc33b08c551e614983d6a30320648c052cf8f26513c96783f4a3cb159c8f2547781560d32a3ac43d222551ce3c48394a8e30d6c88b8395030e04eaa37c78907e951b60c6913ca8d70bbc175823f054a00d28cfd19f0ffd51a60f28840a8cf15c42bd80fb0a91519634a820ea7bb4f742475463838a4ed2a30c02f0052055c9b9545fa2d2512a119c36f04654d4e25b84b322be4d4aa2ec16128b7048408f8794a8b3022407a9137015e4e84069945789d21d74a0f5455893e514e47e8850a8a31d5c190451b8a361c2428a488181de22042ad544f86c20ab41fa544d897e11bc096941d0905512e0c2813aa8931aec12b544781ce00dc0b8813110b621148f094458012028244cc6bb04ae129447e8898a88700dc0758828a883142c248543f81ce00dc024810d287b20cc42b812ca8771c2c38e8516a87300bc01581aca86f23f443545478b4e11bc24145418a82151aa1ac753102d50ce41a88ad06813156215841f084a3152877c68d21dd486e025803b0432486c12b883d110620a436f8234a7cb4f944415431820215e2a17c07d00f2189299ec079267950b60a6801704a950ae0c58216a82f505c84552638eb2498aa14c7790f0e16f2a13c18d2836509603b8216a8471d6c2228814a8431c0c3888516a83f1ce498f53a58c564e92a0ec8f110bd506e0c68624a833236c23254178ec243b290dc03b0dae1b3c90d5415831e0f42a09c461216a1a24934541180fa01d42bc540f823a2102a06c0fd24cd502e8458689210950262628836a80f041c2bc940580fa0d32a01d1192392500639287a5080a1faa9ffc94511c14ff6384871d05cd4fee39b93f98f5e44329fbc5070a1e1c7a9fac275007601240b691e0a7e705d408685cf02a14fc602d805d0fa60f1a9f7c5ab0b621e529f1c169021a074c09693e301794fb629b80d6a7d718ac0e48b3aa7d3048c04593e787ce06b29f2c83d04ad4f8e42c884ca7c311c424792b30c1e15ca9efc62b15814f7630f856709654f6e0918794a7b3043409653d7825a4d544b753d5896615b431253d38446091a9e8c38502714f3e13f8260a79b16cc09d53c780c6017c0098017278d4f2e2f28160a793045c09d53c7813e4f169a0812ca787043c09653c1909e25029dfc05f00ca0bdc04182570146489444853bd811602ba9ddc62b27514ee641e8882a76f222c42e53b5810602f405093b3a44a212a9d8c12b26aa053a9d7c083017d4eb62bc93ab80e618929d4c1110336053c4328870a74f16c424953a5810a027c9d1c19b10da20fa9d0c08901ea0352400d0f7223e20029cfc7dd0eda1c0446789a110011db63b68773273b46649cdd11107ad447693c93730bda056c88e5399850e09129cbc353076e0dd29cac63d155d4e4e0dc816b270604444268865029d261622480d10895246e48d8984a723164c3ca4c338f4e1ea43cd8c3299eb160c2bf8cf4a71f1eec2fe864b0ba94e36377919898db1ef43dd8c6ca71720ec4bd5389822205329c3c0e301c23f329c2c18707120f4a9c1c08701793b2e07780e51cb9157e01c803d00763b2a2acc55900be157a9c0c18707354dfe187844ca6fb1694096537b911620d29bcc07b00fa0f429b7c07526dd4dde03a807307a54dd646c886aa6e749e42f853718f121e4c2f8536f80e60f429b6c297060132de2698cb6a6d7250c4cf536987f6100c51650d7a1ae42e422a9088a6c715fc4b952d786b60fd496b83f0a66f0a8c9b19336a6cf06240a0536585460fca9b1c78107e94d861b183f4a6bf0cac191535d81fa02d29adc17f02c54d6607b80d8a6af04ac9aac85710c54d4e3aa871ea6a3022c0d3534f8122069a9a6c0f501694d2e3a788069cc7071473153498f5e10341ad87f50e160fd268fc4271a3d4d1e13b91e0a68b110415488110f120fda9a1c09f2683211442d533f86aa0fec1ec533d80e60d3299dc7b710054ce60928593005a069a68fc14b0f924cba682cd0519d2180468f4d058bfa17e468253378e6e103c3fa533584960c0a999d22701454cc608e815ea65f0edc1a983ae92f30ffc4bc532d8f621e52995c07302754ca63aa87cf09621b12993c43d12b54c961a98974a6471ebc3fa5321853e0c9298fc29f0e3d4c7611883748e631cbc398531b8eb6110440b5119880a446298cc28506994c5e1df87d4a62b0f9c3ca5313a4f60fd2988c08900694c3e0be815ca61b094c17f47318e622ee2985c35b07e143ee3a890faa6130abc1f9530792861f527afc1b1036a3d7a982c83710994c0e38e82eaa603052c3e491dea5ff0d5c1ec52fd8306058a97dc8b70eed4be603a8079041d4bde0c6862700ee085297ac6ff0c614bce1968462a5e3) (q (ReplayFast.packedGroup 6 0x4e8421f95348017183cadc8fc52b7e571433e820710f2223c428860f2b72571430c861b0b2a570482e800b1da60104ae58009002a57247398083010e37f47c293bd09ea132c24155c9807a21ec02795c8ab97010401e887b1f8a56fcae58e73009e01fc13484cb106e0134024905f1e6a04549e555cb807a21dc424887b008e02f4293905f00aa5722005c03d10f2215c912887b025a002c008810d2b563cd46fe8051007e572603f8269099620daae0c87910ae21dc424860f2b723f14adf95c50c32186c2ca85b31da604b4acb810b002204347c28f3502be07a473980bd0a3a149c959905e90a3183cadc8fc52b7e571433e859501ba214407a80fb1bfa418427f820710f2489405080112aa63b4c2d9905d098e56caadfc1af036e06f4adf55b3a44a223cad9485181ba56e47e28e730382570408090610a4a2142ae3c55b121e242c47588490906005405e4851ab8a56e47e2867d0b2a081c43b8851109213ec05e905d002216ccaa98ed290a35714adc8fc50cfa165442880bd0022554c4408ed3098e16cc82e55c5ab723f14307861b02e205ac7698f352b8704540b0485190a2212448988772b86156aae0d5b91f8a39cc0e080dd0c32183c33e85951bfa0424041856d2b82149c82f84b3256611b482e85012b56210c91288eb10f2120cae1c063040d570604195b91f8a19f49da80bd0a02212482e88770b66081c0b88ed2ab7f3cd4abf8f84ab7b18ac0e68a16ab771d6440a55b98d2e419aadbc5d327ad56d626e86950c4956ce28084832b63005405055af84de09ac826838b201925fe045897ea8130134a0443658042009c03f402584460d9200fc01f004a01fa1c6d16902750df61c6837d0f2956b626085210ab556ae28080a0ab5301cc03b86250b12189aad3d37724cd56962398490ab47004405055a1809a11bc95053c780ca0adc9e38235110e2224421885b013e0044096559f86fa091a09ec13d06fe0e3c3ca559d837a544aacdc471196e12ccaccc7550d8d565e0b893c2ab2b04940d6408f8712451a046c08d011e1c7aac9c525038202f2ac8c2fb0175533e13f94ceab1f148c05e558d838a4e0aac5c07902c550f601c943cab13078ca2c558788de1aec250558583da4a729e6c1172799560e04184fd014556063d687f6aaff060c998557d9422285c3328a24aaf703d489b55798b1217d2999c03f01fa01fa2aec4c701ca13f404193330ab955de29985390e3d55d626e86930af555ce25f846f093e120cab8c88f11e955be3ac8816aadb1504274853f28421d74aa2556b87f6107c4b853fb888a098265cc7990fd520062118293100132ce3e18429076e483c8cc4caf88224fea655ccb9195e32cc3208643195532e665c8caea4bb4974ab5956d0c8a2ab2ab6cad32ad718ec31e8aa8aad314ec29e871e86270c24189871ea89b043c2d4944c8a8f12f403b88e70a8e13d405755678b9e053a904c10f06de04aa162c07324110af615e86f50589559634685a52457081c9158606aac700cc123556182d604440d892290299557e08781750b4a55760968d250c0d448e03b9122aab709ac10c8236a7af05a408681c927ad55669aa812caaaf01cc03b8622800f23e48f08007093d5556049830901ad554e103916b0259385601e84c923c1383604380ba9c17382c22e84571c29382e70584531c19554617382ed01fe02baaa7c0e7014d2c065808afeaa9b43dc4014d6b8ec235aaaa5c1692a9304340a64cc18d9e3302aa3c0f52a8b022406954f98e2e1e44359877d05d60b9ca7c95449b1b021404f4d75aa8e363422f8d74aa8f11742308d78a84b01eca125545872e091aaa1c17d022a04eaaa0c185042d54fe0c280fd042d35a603c8241028135966b28d6908b6358a9c0c3cb27020f4290cc219243154f6a9e88329a833504582553d90ae04c2a9dcab30da22ac2a9cc02500d202baa9bc28907a154d604480d6aa670e6c1e5553190ce053aa97c07b00fa0f4aa96c6990fe554ae0bf81e5041954a63e9860caa4f06140a0552582de173491ac14f246a181aa91c117027d53a60be94e8aa43039c04281b1013e547e0cf82069a831abc6a0551da23e22ba6a0caff0da21b746a0551b8a26546601480aeaa2f1b44535551382d6053aa85d50b2a261abca8acb150da22c32a89c6af16171b5436e8b0aaa23032c2a2550f91d220d2a86c4d9092131ce61f83b718e553e602094f8aa171abca84cb0f163a1b3c58b53ad89ba4eb2a83c18702815416357950395b6540656c86cf15ad53fe26c81010a1a15ea580cb010d9e2c0aa7ec263064153ee41e8828a9f3045c04591a8a9ef01d410b54f5820e15e2a79c41d248e48fc23354f18e821edc8cc48399072181aa77c7030e160c92a76c4c308de169c251860929d723e449153cb83064f2aa74c1150271539e2c68160a9cb060c2f294dea9c711c424954e191da248aa6fc4d70c4553763618262a9b717a42f58794a9b339ec2308e86a9af21e442b812aa9ab0a0c13154d3822a53460be8160a99f087c12154cd8f5a4502a65c0ff226d532614086caa71f160c9c754c7873a1b1aa62c361055a0fbaa61c1850271530639c82eca03b06248a54e179c2e407415b9064a97f03dc94e54bd80a2013c0fc54bb8206499aa5cc5830c6152de214895b077e4c1c4cf54b58f864662a59c40d27f1) (ReplayFast.packedGroup 6 0x567443391e10996586a005c0e12be6135c085803127aa19f4005856f2aa6123cb0b53d5a7aa3cd40808dfd010601cc07095f30062419426b810b27c6147425985c52c4a56729f1c0bd27c621342ca8865224617144b753d580e6135c01885e527a90c6eade8fc522f23b4c01c81512b9e418426e831b1e6a04740c18f8506ca037407d94091ce62134af995d3a70649962939064863700a476995bd1f8a573c83084dd22f205440858027004200bc6bc8d7d2c5e499406e80e72ba6038403f8dfd029a39cc0c7886910c6413444b885702560d9c1b7900d229e090c16695772a6a0bc4afe831b2bed57f626e95fca4cb56f47e2962f1da61314026917900720544085882910c249940a655f7a0561aec12d5265809a054426291791da600e48f0885b021604ac1b383b724ca4132ae7c04d02a213148bc8ed3007256f47e280ef23c2216ca04884310f6042c018960d00f601cc0c1818f1e6a4134afb905d287a573c2ca9626ab9f56f47e280ef22f23b4c085802f02560d9c1b7900d04860acc0538dfd2b9e58b63478206abef3b4c01c804d098a05448bc80ef1066223c01495f6ac1b3b4c01c804d098a05448bc95bd1f8a03bc419888f005258341b284db20ba57de23795f7090a01340a884c522f23b4c01c80ef23c2216c085802f0d6a40341238367025558360a891791da600e4ade8fc501de502443d80772c5a583479a867d1f8a081cb17c1bd20c9583633e95bd1f8a45e408e8f852c1a081ab16c04d02a213148bc8ed32b7a3f14077810b287a58ae2ca8626ab7b4194b15905f2b7a3cd4024960b20c2133c0c691791da600e40a88d791afa174c290962d09b64174237849f11e623f4414944310d603946fe896f1ce606bca2c562d8a42174c0248151004e0084999807f1bfa037407b9443226239cc42481d32b1d58aeade8f350092582c83084cf031a45e40a880270042135c999807f1bfa037407b94431ce62124041906503a6149405e55bd831a009c010811d1f0a58ac82f84d70bca01fc07b86251ce6082cade9064ac5704747c2960b20c2133c0c691791da600e40a8810b004e0084018804d2b0e417426d933300fe37f406e8085281250f442185950142589e27a848eab0f013408e8f85099e00e40a895871bfa02140758ced2bd5561e08e8f850052580ca2651799da6059c031817102d205d47e28f3520c604747c291791bfa0214b13905d2c52417c237958720c2582e26e960aac53135cb105627823e00c46bc8d7d09b6589c9f78492ac4f179cb04558789fa57ac42188eb2b0d45e6769817520c605c47e2806302ce00a4013802f2666135c26d84dd20be4174830846f2c4e580c8bc88f5111e561e2d48482a2f311bcac384a122f240aab13c52120c95896431886110ae21dc09682070b2a19f4313562382fe062c93a5609ac12188ab10c5e52c125392b0fd461096558763419064ac37124c82e5619831a189a177c3cb20990b96172870b05dd585e2d4905cac2b0134a1e561381de05c408585a70d225846aa9960d836e4192b05c18d020a0d92afed3f70ae9574e0a18027004200bc06e807f031e063482692751f8a0e8c13080e12ba556be1e89274aacb171431154ed8ba641921e7d437094505460a8827d2099093e0c6933282a309dc806802f04d2091c134802f04e240ac1318277201a009c0108029079e47042ca806500c2042c6bc8d7d06ce0d7c09a837d29623b4c361812f20be215442d885f11da249c0a89063031e002c312807709b6137482e906108de120c27a84ff049d054643095fd1e6a0194030810b0b9e0544ab386070cb641928bcc6b904c50f3e1e583cf20be57f479a8269005e00c48bc827704e24034815838b04c63b4c35c87cf048a582c83195650e7253b4ad75565abfa3cd41e7905f079600bc13b900d04d209c4815826107163b4c122960b20c60a7c17592ef1f8a573cafe8f350b9e0194030805d2ac956be24a905caae3077ca2c54ed80c2173ca7685a70dd233a2a70d4e10c0d535e2519571090d45e613482712056098c8bc86c4879f57f479a806100ba09a4085802f1af235f4b0590632c1a0f3c76992ef07963f141b3835f04e240ac13186c30f2a0494b078f850362535c10354dd8b9a41921e7c269005e35e46be818722d20f3cad794dd2055583e3439064ac1b0f2c3bf87791af235f41be82772019582e1349414ac13002c3125607ac0637f2afec27d2bf95816013802109b2487ab01c4f52c0303f405755ff8b964192afed04d030209a41e855d3aba639caafdc0fd226d57e606a8e72abef13d427e824f815e37f20a8c26910c223cc085802f0b9e054425286b9049e57d6131902aabe706e40d98f35023a3e12af8c5950b4e123c82e55ef806211b40af85c5093d57b623884d3091d4f0607285250d0218ac05e93c10cf157ae07584fd014157a627f80a0abcf021405055e582e206f4ae655e38f9a55baad8c90f121a239491295b12bc3130424f522982d606c4914814eabbf0634aacc0f7042955260b495592a91577683085371ce5576e3848548abb3077499855d789b601faaeac08301be02f2ae9c31920b5574626b84b28017002c83255cf9af235f40d781b928b239caae6c10d2aa5572e08e8160ab93022407a80aeab8b174c24f400bab723f1400580ef20c25706349906690a3)))) (q (q (ReplayFast.packedGroup 6 0x1566018800b099e05547e280ef022a3cd40b581171f0a06c40248151021600bc414884910c205340a785c50ab2417c2df8e732706383428e82f10966098403d95ae8b7f002c08a8f3502aa3f140b58049099e03bc0a888290ab2417c08581171f0a12a46fe8027004203d42df9063031223b626b807e8b7f054400581171f0a045479a81551f8a133c0b5804901de06c48f0887d0d22081a2acc00b022a3cd408581551f8a05ac08b8f8503622184a76814e8a8f021cac744a9810a00dc077816b0362012441491e1106621b443e92250336081c0abc635014105560058027030a0554830815706ca4ccc6fe80f71ce6037408a8f35022e3e148328525063713fca31415782ae01dcaa0800a82af055cadc906282af12f40aa90610016045479a81171f0a055c82f84d320ba0804a6e81151e6a05bc085814f10d6249c83286850b46181a100c1c920c9055e00581151e6a05bc25e807702aa418408b8f85021600a401785cf02ae23cc4309567035e071473995bd01aa14742524157822a3cd42e7849902de17dc25e80770092045c7c281510052242c48e94431bfa02bc83285ef09ea1484342862b0ab2182c36e8d0c82ab002c0c281151e6a009c010960b020a5814831807f20ba12f426a905f0b9e11bc0ab88e70b4605520abc02f11e656220aac00b005e121c35a900d048e04d41c5904d0fa62b72005c1510216009c0108ed322f2002c83184d104020c6c0aa817f02ae4184082960500fe417426a85a72c2a417a0abced30016418c2d281568793072cac74157840205540bf831b0016418c26891791da605440858029004e0084a1e812d009a011c004800f10b6417c739884511da03dc03f84d320ba57acb03848282ab0c6c100800b20c645e47698fc502aa4184348811d1f0a042c2d2961082ab3b4c100811d1f0a0c6c005906309a245e401c8151021600c40aa8dfd010a0f2426c8157106650f4912924f2be1055e013802100620134023905f1ce614dc07d84b302ae01fa1e4c31b04020484005906309a245e476981510216009c010803120ba169ca1e804d008e26f482f8e730b7e135429b80fb0ef2587c03f41559da6080418d800b20c613448bc8151021600a4013802102020f2482e85a7287a0134023905f1ce6135429b807f02aa03521e4c10124e90c6e00590631da6169418d905f01ba0804005906309a245e4769810b004e00841e4807f030241343e995ff1a490f2610083c90636417c100811d1f0a002c83184d122f23b4c014802f09b2417423784a91bfa151c47993f32b1356f425153f38016418c18d93e3abfe417a254c0dd01ce037c9e18fc51ce621540f180d511e61474aff849e879335e46be906101de03ac0728fc51bfa5624739431b81ba080400590631da600a42d283c902ae056c1b284d50952418406a831a879345e4769810b025a0374100800b20c613448bc80270042217c49383c920ba134c03f818102fe41347e287d32c1e18321e4c201023a3e1400590631da600c41e48fc52c2603848308e7319f3135429b84b28793217c493885b11da2444100906501ba002c83184d122f200a40bf836509aa418407580e50d0a37f47398cf92c06078c9d084890a3a1b742ac42018016418c26891791da605440858f3500920f2482e85a7287a5374096885f124e215443084d11a4a25bc30387d3040241349778fc487933cd4005906322f23b4c08594dd07923f142d2812d10aa2184b17896ea7ab13d42ad43c98016418c26891791da6042c01383c920be134c9ea8dfd2666062c2d2904d0fa634929eac3c920be134c79a80490016418c26891791da600e40a8810b00624f8c826818b06ca037407b8833287a39cc91293d4a7c7134408587d30b4a34960968d250c110f2679a800b20c645e4769810b07924fcc5efc86310ae4df21e4ced322f2002c8318f3500924f8c268803902a200bcade8bdf1bfa0f24739927520c2148c07284a52b7f23f40335275805226a21e4c02f2b7a3cd4005906309a245e4769810b2b7e40ac93a96230756416c1e481e706ce4e84095851d10aa23cc25255bf9e6a00bc130831920b60e8c977904c97bf00bc79a800b20c645e47698bdf04c256fc07580df20c239ccb0283190316416c1d1904cab7f0124268815102161694a1e4bdf9e6a0124005906309a245e4769803902a2042c93a96232c0a0f24830836701d62f7aadec6b90d7657d29f1c4d100720544085803100ee037407e80f7281250f46fe8e7310864f56af88083249f13d405049a98a1a02ba18dc0e51ce5002e0059061099e56f47e280ef0636417c26b91791da600e40a8803127aa12cc28e924f1e6a04740c18f8506ca26a473980472be64c149c1524f8072054483280ef249d4f5607785e51e6a4194927c689249d26a67e280ef1da600e40a880cb20ca1a249278f350bca56fc4d486c2a49f01240de86c3a3c215be43e820680170c6c82f84d72b7a3f140148027004200c400580fb0a6e01fc25984b501ae063c2f18757209a1b1c18c845720b5002e76995bd1f8a0c6c82f84d722f2009c0108e73001601fcae081831f8a39cc07095f3008e4194769856f03e2493a2b7c18f03063cd426b8151021600c46bc8d7d024615bc2ca8613287a552425b84cb24ea417436193ee8adf00c483284d700720544085861d0b8a) (q (ReplayFast.packedGroup 6 0x18bc82692651ce6002c03a8029009a53b406a80d305e2147412594dd000e3cd408a8ed300720544085802f05161aec44c84a50026087447a88fb11e6489442b889711d220a412d83a7043604ac1b3837107761bb407982b3049103ce7e294dd000e3cd408a8ed3001601f408580311af635dc0968595092641742d0848112e60294ac380f28c5f49947398029001601d4a7680d305e2035428e8151050e403410c88988437001c79a92651ce653b4014800b00ea034c08e8f85036e53dc08a8ed305e2035428e94dd02a2042c6bd8d7726521aec44c8b3d094a2de4009821b043a0e841d388f50c5e215c437812b025a06643d59128a9ef001c79a958b001553b60038f3502b6001c79a811d1f0a4194a32c62b15c549960038f35023a3e140439265035e51940708fc503ca419482d852705f653b4061801b28a951960d780071e6a04747c2804d29ba0454769803902a220dc42695d2a4cb49940038f35009a537408a8ed30072002c03c807502a2042ca76801b093e23d44798857105203840728fc520c204b42d2946520c553b6a7686bb094953b60038f35023a3e14043804d29ba04547698039001601d40a8810b005223d44798827105211bc07280df20ba41844d48dfca9bb001c79a81151da604747c2800b00f201d403e81510052018c02d817502e6418c82682832c520a1c815905f201a1aec10c96090b8a056c8328d251ce607340438527017a514c2524d2581aa034c28e82f11131001e003800b00fa171403c8d2528c7582483153f3aa1e1bb29edc4b32b3212da6b4c12527b53496a6e8006934f1de4a99420189fe00860418200800f001c0108fc5134e1a6483349a7801612a603c94f68403037c050400780423f14830800702d205b40b78ed3209a418c005807d00f20f2c09a95b90c4d001e024800b00ea054408580291a4a3b4c08b8f85099e12a40038201029e219c435886102664784493944320ba00ec6fe9137201a35a42ca85b320c61a2c3034201801601d401481af038a57e2003c4a91a4a3b4c26781171f0a0124005807502a2042c0148d791afa1474100905d134e053c4338861109e478400394432b1a00ec82f8dfd226e02bc739900d0a7a14ec2889179859a1c7a100c4a91a4a3b4c08b8f8500920544085813310ce08040a744a99a4a3b4c08b8f85001601d408580291af235f407580e51bfa39cca2c91372b9206bc8328739029e21ac46c84a92056457414f917901ad12a60858d7d01ca39cc0758dfd1af2349476980211f8a51640d7814f10d62364434889703ce416c83281171f0a0eac25491798a3a49d270ac46f2bc112a6005807500fa0544018953505e2096c35c84b5095134960108fc5001601d403e8151021600c470a8d2501d603946fe8e73274254d40d781df03ce0bc40a78f8520ca416c434886310ce225c42b88f922f240ac1d5825b04aa1ae400d84b520be4e4e29095e09a4b01246928867007205449dd4e15807201240a88e1527264eee26791e0a72700847e28d791afa03ac0728dfd1ce64e4cab88f84a72714740858201029e21ac46c906524eb1a04927c62b0ce945e6005828304fe4134904900c9c2b219c692c96f134f06bc0108fc50016055e03c8075041900860248151021605ac0108f85022e3b4c01c815720c203bc26791e110ce5674832415780423e1408b8ed302d6042cb17951310c6218442b8877025a16542d4905d20ca002c03e8031091e14346fe80e702ab1a0c103402182d6042c0c881b12a26219c47c80211ce60554830815700be269c28e853720ca417c24f80152775269e0738dfd03f6050c00580751af235f401480d701aa07cc18e83170b7f4fdc05744a98d76417a0abc10b2c3a48a20aac10b01de1a3c9144133807a131c8f0402182163434832400b8216002c08b81151f0a3cd40aa8fc5036205ac25490610b7e39cc0708087134e04cc8318021020237f46929513275248a4431922502ad34960c485c52c11343604380e102d606c49c993a90c9a48a2099c9a702aa3f142df8e730016045479a81171f0a04cc82f80e102d606c408580310d1a081c91488770b8a2124259851d270504ce0aa8fc50b7e39cc07084a920c2002c08a8f3502d6045c7c281b10092054408595670986219c8f08e15006e41746fe81010265269e0aa8fc50b7e39cc07084a920c2002c08a8f3502d6045c7c281b10092054408584d509ba136482f906320ba559c70a88668b7f12a4830800b1af235f407d813320ba008483185bf1bfa269c431888f1a1a417c23795c9099213d42d184829a1b03ec014803109aa14dcae484b52a6a141c3ab941f226d269e00584a920c203ec0109063022a3cd40aa8fc502d6045c7c281b1021653740a745bf801612a4830802120c6045479a81551f8a05ac08b8f850362039c2df960f040d008601380210312137403f45bf8266417401e800b022a3cd40aa8fc502d601240a8887b10fa20dc70a84bd20c606241b241338952418400581151e6a05547e2816b022e3e140d88029006213644d3836520c604cc346848f135213d46fe855981ce0214a8f80a0895305547e2800b022a3cd408b8f8502a2042c07784cf095237f42ac803d20ba16fc07a89a720c61a44a6e9228934f009c01081892bad16fe2ac81551f8a002c08a8f35022e3e140d881f1134d) (ReplayFast.packedGroup 6 0x56263ab86c8ab0f0a14169834eaacf179c0b0554992e622ec1d6438f830e05041c7838caa831cd488653a787f64e9a2d7c5af0b6e1e52a99c08927421d74069552983d2547c3ae929caa3f07a493f54eba9d6181aa87c5cb0a42127aa7bc7cf0d9553b60178160a9c301240b78836a9bb01f403b834ea95709c435a8219046951fe00a80bea7e31c242a253cf85124cf41e8537d821e05d49be53c782f654a2007c03d11d620dc0078482a77f03fc317534381f24a727abd1070ab53d46389871d0a91005e00b84cb1ea13d4e1b781309e07041410b4ea58b52554a6acc5012769005e00b84c51ea50116315804491231a54313484783663832320c7030e260b9a114c2290561096e12d8af115a6190457d454d820a499a022c68315e1005e25e80170b2a538a00bd3f100c6017c25e80171e0613447ab8f590a9a3764042804509ea18ac0508843108e216449c93c30c8e3a9433e85b30da706243134045802e3c0c25e93f109a23d5c2a68dd9010a018c02f95ed28fe16cc0228ea5109a21649e1454d9eb23c0c080850d0af64f8434a85370c563c540f88e470366285a0aac0fb01ad011628e85371eb24f3c7234017802e011475240658132025c38f4045897a01142688f56808b16cca714017a68637642688f5702aa4fc46ac8f2700aa0114031805f00ca12f42a68f15031a1a54a5588910af613d4a6e884310b204b4098801706de3d0c4b6914d1e6a3cb415b93c70da64efc12b8e4705e202440ef80d2a9bb00840508e47010214dc0ef80d4a957018c02f84bd244a215c096813100220dbc04f8f43056e25b479a454da68637642688f5702aa4fc47ac806300be1a0ca559553040e004443c9225014213d42a6947f0a6e391aa55c1af0382391c29b927e82ab4fc47ac8d591e4e018c02f8107020a03ec79a8f151c8e0adc0e08083013e489443c8154a8eb11c42485441820a15ea9f1c09909e54d0e9f8808b135304044d44f5586ba00d26acd3f1097a3564a714d5b90f2081a6acc4bd08e251047aa8dd900aa01146ad8d590b2a4f8ca5585350a6e14c438f8f591c8e020c2688f570b663a949a19474a95712f495991710f9e4f8c2388055008a356c6ac84d11eae183c9f78223006a0d7ca0893d2a7c712f423894411eaa00ac9f192b322e252ac2c487cf054a0bac0838285003e184c2f854ab897a4acc8b885890f9e17c4307941104894f8e7aa8dd900be356c6ac851d0a6a14dc298871f1eb2391c04b8f03039a4f8c9da53cf839a02f29a1c06300be0acc1509343279d51feaf68dd91eb212f495993e10c1e041407d8f151c8e0704341854d155d51d602a806300be356c6ac851d0a6a14dc298871f1c8e088404193cf10aa212405f80bd05e2075c0e682b11e9e0fb47814f5588e212f42678f5528c7143424853f1899e3d529f1c4f508e212f424853cfa78604b4781810b012e00d22a6c08300c6017c27a820710ee21e44249225017a027c28e854d1eaa4f8c05d93cf1e694f8e25e93d9820e15d29e7c2f105ee3cb415b8f272757087c9e753a786aa55aca8e8376a43f05fc90f52d9a9c2120a932c7e325b1468e1fe947ea29f0d741af91ba99b3468c3b14ccf999e2dcc5b2865f1701333e66c8ccf0cce345266cc66d0cc63362894c18504194176070884d08560302815c84910c202f4008814c864f01dc9d5431f864e1c4c18f4d7d8e8a0c026bdd1670f5e35e6385910c96f3267446592fe8c13182428949a78cde269a28ad4e30a292cf6358849295ab03dc93f49a7a64e51d443a89a2913303f4317c08b226d096e12d86330c6e2b7a306c7992955182639c91370a351686118900c874f066c436885486e30434aa4425b960e18ec56a421d898e11bc29095c4843705a49ec4151ab5a1484ad840f3a3c2030e491860a80371d542a2400b891e57b4239853e800f002c03e807900361714a3180071e6a045476980f30b4a030a079c4c30436417a061c01b27c653740038f35022a3b4c0a8810b018603cc7398047287903ce0618031001601f400d85c5096653740038f35022a3b4c0a8810b0a6e41848328685025a50f442f804b124e40ac30682830fa64132061c00b003617140038f3500f2030c83080ef01ca3f1473981e302c5030e018800b00fa006c2e284b301e637f40038f35096e1d5408a811f005200bc6bc8d7d0a6214dc73980c3050e09fc8a793db0e3e1de416683970491030e00d8031000e3cd483280e11f8a04747c281cd010e002c03e85c509661474a6e81151da601e4085900d043a0a0c826816306de0794097905b10aa217442488c7018610949f8421d801601f4018801b0b8a001c79a8115023e0a2c4d393da81e703ac06f95dc803703cc83180071e6a045476985a501e6418c00d905f043653740038f35022a3b4c085812d10be249c303867f20c903ce00d80f320bd086e0038f35001601e403e84d12c42418a079c0071e6a002c03c807d2c41006e0038f35001601e403e80311af235f400d84c3097e418c82e93a72c12179ca2d401b800e3cd408a8ed3001603cc8158283209a09fc806836f29ba04747c2811f00f201f40a880311af235f4904885510b6217c4798889124e419410d84a5093e006c237823720ba1b44249859529da18240b190630bce4fba10dc00b00ea00a428e85271ce653b406a40f3a0ca))) (q (ReplayFast.packedGroup 6 0x1ba42a5867d03f603bc34e855b0bee243c48587d510a6260c4bd86790ce6229c48a81bd038207f42ec933513e65022b68c63b2cf54d5e9ab814ca2d745ac10353358ea61f2ca1a86c708364cd2658c3bf0dba4fcc36a8cb1194e4ca465d547b880e51eab67c41b28695b3644b801ca49300c40199248a24f1f741ab92470f92449ab65c41f052e0f6ab64c41d25fd5a7e3ce969ea7e71e749f956c7811606b2b62c02902755b0e0f0820ca8fb35a40d6547987fa51f4a3c56c1a1e254dab5fc44528695af645396a912c947e612591f908c55aee45396a905fd5ae614b833528fa0f5ab01c35d2c055ade3a987cb0d8d5ad63ac96868b371e742cd521b8f7a486c92250a389b6123a772d0a31dc95acea3e91f6ac070a84b0156b18e121c74176568789d25a1aa79c33b29e55abe19d91a2ad5b0cec23356ab83262beab54c24b0d8d5a9e2a284df0e0113e627c8762ad4b0ff45204cbf8e4e1c8c65f56a38ace5a862748516ad3f22cc4a183770b4a1f52992c7bd26495a760e08fd6a28b4ddc8a2569b8172199c7425699884a119a058c0ff01615a5e7e88f6f03923c42b4ac7330e0159eeb3d96489ccb39940e98f189cc3398478a81d31fcd5a4e23984f2a14716942d490a29eb31174723d6931eb207047235693837a06e47444ee9ab725a4a772cee50b463ba2b49cfdd1e26074c72f55b9ab723d2c0e08e44ad233dc47ee81c91e253b0e74e8ec303a638b2b47cdf11b72074c6e8568d830e4f22b45c2a306b6102c1fa52d388164b4a83ad0870b4641d28ecc74323b15a267e88f1103a63972b43c5670a895a1653883c316455a0e3c48816ad032c8c36a8b18acff2c6436a8b1eacf72064b3d8b1eacfb1424288871eacf72064b2c5679a67a42aab3bc40f05461cdc1fa96758f024432b39c335291559c627491d2acdf03fc05a566d8e061c442895399a7320fd2b35c4db092559a639a91e4accf2c4c36e8b249af335e41fa56658c722bf28d7c02d235d598e239848eacc310fcb0b491380ce244c2ad565f80ee01ec10653f38f7617ec3ea4c4d899e4fca60fcc1f189a0edc63f565d80aa12bc01a45a188061682b2dc07d0c45596659196578dba2c42b2ac1010c5d351ea1a8b19163e1b3c6a3565380860c841949635850a58d26a3c6d51a8d5946190831f0eba49fab27c18302bd593687890ab82060832609ca4306760cb46094f49a16e3d242e990aaac972064b24d6451649591e04c808b0a2d591659096438dba2c4a60fc3c3077e307a69ac051009e07da68ec107069d339669a8d1d0cbe3392b20d06308a63f3ab1fc729058558f627f8150ac7700c424956398fb616044b95637884a522ab1ac0f9069d58ce4a786bc931f10b4337898ea3a71d748e95631885252d2b17c2a9087e0fdab14c42d0cd2200ab13c42d0cd220129ccd5e52731589604580b2ac47257c4b3562187fa28ca9ccc35b2c42045c88b9399072d58861ad9471048a01e4143813b072d587e14b835704a60eb417f961d914e22faa39c77928e54b2e15092caac371d5c36356178552459ab0ace87293e3942b09d28d01b6024c1fa5611822a057ab07c7c321ee447c8cc86fb23ed58364d288e3133e22f41de846502d60eba9c6c7b70f32237446d882b21ee4e343f5560b8e721462b04d3810729581e02a92aaac0b11e49555603847e08aaaffc5f703f61a72afec2a305cd5476af2944ea4970fec11894792a3a492aafac3fb0e4657d44189478abf31d04201833b196557de201832d051e49aa8fdc3ff052e496c8fd91f6abeb08c4149948eabe70ffc3f5898d223e108c3e191f70df64aeaaf8c6690326201440186fb0df21dbc2e148a98fd622a499355e5805600bc0d351158e9e0cd488a8804a3df1cdc15191eea5774aec8cc547986aa1004a3c53138fc64c4aad8c7252b613a960b88ea4a5b3132496c505d837e4172ae6c16b2b9905460758150ab4312fcad0413d830e04f2a7cc70529f152de3db94b6aaa705c4aa953dd89aa4f7293dc7e324f549f602a927ca92f1f0ca4b55af87f656ba6acc0df1ab120061fe88009a1b04446865229822248a21e4c0e507914f0604393c08c1b1edc306431b81ca0c6aad9c0e72b65518634195e480e301c4a30543f82d650fa987c115261d4f8626c93e08edb1bdc3b648d38cd2234aae0c3572b8152d63a094b4aa1f130ca8753c789a24f1a7a9c1731ea5487e028921ea41305cc904454781ca151aac9c0e52b25566e269959aab070394ac155a78d2e569aa90c16b2a4157760b8812ca76b037c9da544984e25122119c27504654e5631b9394ab0f03fcac355678306559a6bdc40d1af556d60c695b490a303d4428559f850e567a9e6c1892799575e3e6931aa8d3047ca345337881e4cda9d7c0df275d4e1e07293869d9703c476547318e4a1cc24b7c16912dd25763ee895c92b301044ac553381ea54caabdc0892af5574e0c293c8aaab03e4aaa54e389a6538aa9ac0f52a6950d63e59434a5671cd487a517789a64aca8b8c21f22ed458626991708087010c8b055cf8eba034419454978862525c8c255c1852610c41eb55bd87f60cd4ad755b9837206f47425251880a0cd492894009eab0d7c7aa55b1a57652d2925c79f249555760ba955cab5f107ca3e956aa6471044991558f853e0c82ac5c6ef0dea4e720d5c2890355) (q (ReplayFast.packedGroup 6 0x4ac29cec4350e9e0a5c9ce573f81a21d74b9ed1d30e3a0c928d0c4e523415cee06881f6ae731c4c1755491a1ee447ca4846bd8e8e1af2b9bc66116dd34fe36e8d3eae6b5b8c52757338f9a1e52b8cc8011135326e1e187b712ed2d26b8c8b4919355cc61c08794ae5f208c409530d851e0cb4986547985621c7a979c3c328f147268e492f2ac2305f4b08572d875e050c2f8572b88565c8ab94d68307ed2586354874b04a62582b93c8210fed342e3d787f6981f19bc6854bfbadc62fea5ebcb9d17ae0cb4607572581fa50aa66ec7d919b957ceac595f2ae2b15fcb8a554daa9a25eab8ad7152e131f744659708ae471d3c8cc52bb8e821c9495d4b49ae3210b45a44977880625dab87c7352e1d5c8621187b70fb20f0c1aa83fb0eda166c668c8cd19a133763b6877712ea47fc668c99f29211db637e876c926324c43184b5b96b63374338866919a13376693866719b95c7e3a0860cae3b07dc0f9809101ad5c6e74581c11fd15c66211842117052d6e5c18b750cca2d6a051c08301be028a2c7c5f10bde163c25a434785020d1ab8bc7e10eb6475ab8ac97d27e5501603b9404ae27169c8534aff95fe2c0ab88c3c324a15c3e3d787f2ae1b432c74581d31eb557feaff83f6ae170fa438f57098ee625cab83c42107ad5c163e685f2a5e7101c97957038826424ab80c68f21015bfe36e8af2973b0cec19a8b9c95ff1b7457f56fd877e107498b898711c611929abc10d02d24d5ab7dc4452add5b7620696dcaddb5bb4b6456f990162034a3ec06528f95bde9b7942aaddf1764b7796f58c6618fc55656f3a4ce063403b8626addf5bbc55756f1881e4b6ab77c63915e15bb696e9316a73332bc3d7840d1af60d6c88684430e164e625eccbd90da22f6aad7c32d2b5d5216a42931697530ff45d4548592f61ef4a4256eb8fba0d5c3de938b262d5ba62aa906aa63f1cdca85931eadcf136c24b521d904e05a490e56e58f9a5b52b70c3352dc15b8e1e195bcadc31d143b156df8406109c23456dd8882585ab6dc1830be95b663e685ecadaf080c2138464adab1d6c2228816a62f1ef498b5295aa5e4a52b69c32b05d54bce21292f2ada31014539569f90b2243a896c08d01651bce1ff87d7083a0d5c3e486f3225a1faab3dd11f0ee503ce26880f2ace3159c34e55ff854610623b9c6fd0ee60f5aaebc19315f953ee9cb8463045a0cac17454e184be586a1f9c3f707e60d6c20c547b899e1b0aa3bc4cf106d4cd63ae8544a60f133c2ad52278ace59c290dc2a9087e0fca687c35b2c5d1766b3d87e50bb2206a638c63b15f91766b3d85d91a1e486c20e8c70a4372c7431d8a870c0b0ffc3d1921b0c0a1bd465c521b87fe1e8c1df87bd06ae47dc30288cd1972250c37985970fa946863a887009a1f59ec6878644a2e745cc1e3515d8eb6205a44ac89510f9343eb3d85d90cfa1e8c1ff87250fd6264c45e8943131a447c4cb88e31a1e18ec53f50a58e3a0ba283ac255112a219a694c3350e8a5b2c9b681b308cd343e1df87bd06ae1074b6493f308ca118c1d7833f245132d6116822a8c0b265c471898d223e264c4a188bd077e1ef41ab96c923ee4fcc23287d5075e0a7430281b1275132c631d8c96980f0efc9f94bcd97ca0cb45d54ab397a20cb46054a278f7a289a2ecc5d913e659ea513c3530b3527ce31d8af68bb359ec2ec864492cb094c4b249dfa44e156a322c63b15f11766b6885d9077e29fa2ecd6d12cf6176454b864514fd25ae96291c928f5191639287a30c8a25ac20d8425286a1b544ef899312864fcc60495d71a1d25ae3d1896a93bf32e496283f913bd25ae36e896b132e238ca3d8bcc92d74b145e646458c8a106c36a86dd286a34a2322c2b30f7a1e8c322896b1326265c45988bd1286238c9f986dd0faa18144f98463067e289c60391cd2636102c3e68c3492d71c944f98cb88c8b1ef439282f1066a1d1436a8645132a264c4cb89451286238c3b187d508d2152caff464585461ce465c83f915ea1abc3a987cb0d8e46749d5915d2d6251dc17345d9acf617643228a768bb317644b5967a944f0d4c90d837492d7191454745d9ada259ec2ec896a86b30ebc1d88359009653ec12b49dfa39a289a4b5c7a30c8a25ac4cb88e30daa2acca3d8a2e8bb35b442ec967b0e4a277a559c41b286a32d24f9c3f9239a522a4efc7bd0f4619144ef83f908161fac52f899306a65a7a4efd1cd149125ae9628a2e8bb31764b3d48a5817a19ce91782068bb31e8c36a8745066a19142ec867305e21ef42ca8ab30ea61f2c36295ed114a1f542fb85a320ea4f3c85248a58f961d4c2f98983114e4cd405c8a0e8ce7191437384250daa1d1419a87bd0e4a19f4658898312f6261c45389451172238c3b1846915661d4c3e586c7266a092c1d891a1037222022ecc6450f461b543a283350e4a176433988e1114e25143b18525266a2aca339c4250daa0cd42348ab30ea61f2c2f986728bb3191437384250e8a0cd43de87250cfa32c42ec898312f6261c3ba89451172238c1d7876308d205ac0de88808ce71f2c3a981fb0e8a1ef433e86e70dd21b1c12586730ec625ac4b388bd128622841d893f30faa4cd40de867701c2277ca70893e8ce7152c292869d266a17dc98388a48bb3191421287a30daa1d1419a87bd0e4a32c44c18987128a238c3b184690dce) (ReplayFast.packedGroup 6 0x1ef466888bd0b8e4e7400287fd07aa298c5cc859908962bec3b88b29165e0efcb07875d053e0eb446d91f88ee31dc488895f08b332e642cc8a6307f2171c00281af177e22ac21894f1240a46e43308d210b12183ca4d8d48977f0fe421883570f7a334445e85c7273a00146068bd3077e583c3ae80d1053e0eb446d824b26be118a5ccc00507aa0acc20b4a6387f210c41ab87bd19a222f42e38599000a298c5cc899d11964bfcb5588ab87f226744659185053610c44d288e306ae1ef466888bd273a0efcb0683ad08c6119407688aa973310c43de8357233248148dc874d199a0efc67185890c1e5cb2531c3f908620d5c3de8cd1117a171c2cc800505265704a4b91ff0e8e1d344d28ce3240a33342c4860f0f9e17c40a189ff877e0eba4fec6f90c61180e2f887cf22c11666002859907f22b7c2e3c7bd0f3257ca002c7fd0c06001433e882113fa10444ff94cd0b8d281631a8a3693fb1ff4002867d10420fe421883570f7a334445e83d5079627f4a6683bf2c1e0eb484f88db049611242318465065628143ae898506460a7c2094a058cfa15c434790b4800b180c1fc80050822281421883bf2c1e236c231832b08ca0d5c3de8cd1117a0eb412583af0ffa0f5453181af036206f422581a91f45298e3de8357273a281c51e948b01a21d043ae8323051a525a502c431077e0fe4b0788db08c6119407683570f7a334445e83af02d60eb400284110c064e744d6899d11964bfc8c281b1053622aa4d6d4f123321d345df40058c0600143cf83f908620d5c3de8cd1117a4e742cc8a63077e583c1d783ad11b6118c232816b01da26b437d829b233226744658a0525fd26b68c2949723fe1d043a389a5135a4812531c603000a1e7c1fc843106ae1ef466888bd273a309c4ce89a51196238c97f918505360efcb06846308ca0ebc1d680ed140b06c4455c20704da21dc43e883d1156095c36a834093ff180c2cc89fd082228ca4fec0050f3e16645314603800a1e7c1fc87bd06ae4e743ef859905265704a4b91ff0e821d1c3a689a5240a180c58a86550cba193c6698cf1187a344460589ff13fa28145bd460387f257048ff89a5240a0a4ca4b87470e8200143cd85990c062b6c695866116062c544a48ae8944f08649f28236935b30c46258c43187a198461b89498b122522301c3f92b8247fc4d292050526525c3a687470e8210c41ab87bd19a222f42cc8cc719b633841df83af0286334c3308ccb0b12183cbad45c7946e18d4517411381a20c8a002c3f908620d5c3de8cd1128622cc66e857d0c061eb400283bb06ee1f5409485f70b7900161fc87bd08620d5c66e8cd1128622f49ce85990b8e0efcb079317075e0eb446d84d104e2012408985c902de118c23280ed1732104400296d7029e26b494140058c0e20e44928005144e279a5ccc43106ae0efc1fc960f11b6118c23280ed0f7a334445e83ad12864c5c1d7816f19ba1724024827109a24e742cc868d0c0e20e4492800513d6289e44b86d504ad2526307949a8b8f0fe4ae091ff223e269446d920507f210c41ab87bd19a2250c4a4920507f21ef4218835719ba33444a188bd0b320efc98b8465075e13442e3816b037a044c91a4a05a96212c4068914f224125261df93170d0e1192301c3f908620d5c3de8cd1128622f4459939d0ffa0f544a4836707760ddc1ba860307961f541d783ad04e2086433e85fd140a208484f844b035e25bc43488971116095c368823492930fe43de843106ae33746688943117a4e742cc8949082228145e28b99077e4c5c1d783ad0daa17241258bc32c362f02502c3f90f7a10c41ab8cdd0afa33444a1859905265704a4b91ff0e821d1c3a689a51a02331c90293170b8e17dca4d8ce892931ef45f08c31077e4c5c1d783ad0daa17241258c2f2c3630aa301c3f90f7a10c41ab8cdd19a2250c45e88b30b320eec1bb87d5075e043426885c92ab916661fc84310f7a0d5c1ea879d144e0efcb078cdd19a2252446d897b117a11942319317075e05ac07686030b32105c1ab87bd0862334445e83af00920eb4136958b273a5d7c1598a05105250cc41e87410daa525c14d8256940b00ec35b8a04944f1e741fc84310f7a0d5c61a83bf19ba4e746688a270b0215fc45e83ad04962f8c2088af72d5e1b545e49329179d30d63ce83f908621ef41ab83bf19ba4e746688a270b0215fc45e83ad04965da45f1841117a22e6c5e486d52c362f3a5f1cbe3187a30d436a961b18755da61df843106ae1ef466888bd075a092c9ce96af0526525c3a3874d19c2332cb0d8bfeaecf180457f576587aa104abb1c4b10be9309ea7891990e9a309abb0c74d0cca201abafc7bd2be70d5c21895f2aebb0a7c191561b8f9e586aba6c24b2e995cb63e7972caeb71f3c2f857598eba4c7a160c28f065e0b02a46c75729195d5e08f8164ab631d04ad856a98ea61f2cb54575582b2189aba9c7032842146426c8578a2c70a248b1547186b60e6c08b947099b71d043a68cdaaea310ecb914a27877610c41ab87b70fba33443b68a26ae9f0a4ca4b574d917a0eb295ec4e1257a14a2b19d63312315d2e89a8320ae931604b1c8975133a233490283dd8c560f72a56c40d22ce1c2ca5656958fba0a4c2709694ae8f1edc4b145778aee494aba2c74124a55d0e03281acae83022cb0052b18cde))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac90c51ef90ca224ca1651d9810602ea6c9c2d7277d34f62078c2a989f06148a54c0b86c60fda45bc459213d20ee07f834e8b2f29cc2cc8c4f07f21e741e58d37154a103c2cb9397148608c4589459786a61e741df87bd115e22dc4c3931718162bfc2ec8d931b22165c41d45998b3231c469e4c4fa3b247bc1e583bf212e313c2028b26989f4764b688c4ea3df176440e51d9acca47bc57f91d9157547e620194a8a3df18cc57e51d98bb2469a8c2c0b32c4a0abc1fa4db185524b7a6d7c635157535264a288ce9a6f0014b224d33891a000c41c4d2d8b76162c2484d25821a50f237ac3ff0de9348627187009a37160c37947718f324c5c4be86f5919620ac8fb86f50fd510de21b8770944f09ac5134d1387fe5a921e4c087079133de0e693c080e301ac03846bd8f7e1af267ac7cd102533c63ef931e997f1c9465f4ce3881e47ba670c6972975088e111959e99b709c46924cd780ea15ea620c171287930e6b8e80f903ed30be13482568ae713742b94c278a96145a5d4c07b17512f8e112826697ab1d4c3e593ab0d8d01de03b92e2979303448904ba980e615d25d3c725255d26b60438be29293060c302d45b02b91746474801c87bb04349d8429d87ba174457f8633053a0ffc57d4601852e0f5a2e8c9490c02107400285d90ba20f7430289ad1a6d25261ff80050bb217441ee89490daa4b1c58c49ada58e1b54699494987fe0f7458f47f58e4e47622e8c3dd000a17444d68d3c8ba30f7400285998c762c9a1eec3bf0ba20f7457f829d07f22e9c00285d107ba2bfc14e83f907f65bbc39a910d0f5e30f436e8c3887bb0d5c3de83bf083a174400285d90fea16645d483dd0f3a2b8c8c6894911960f5c14b948a92934b1c1df87bd117623744be83af08ca4c5c0a181fb0bee1a8c3e685ef09aa163a2ccc3fd184e166451b47f5800a2bf42e8c3bf000a18cc57f85d90c020fe42e84601800a18cc57f85d90b0210741df879d0f7a0d5c4a443dd8f3a16543de83570fba1fd41ee8aff104618046058633053a25f41ff8bc922ea18746d789730afe344a5e4c3dd15fe0a743fa800507fe2c9a1eec3dd0fea107430280050bb21e742ca8d3d22ea4b1c6898d3319ea17ec35496ea935b107430243dd8c7600142ec87f5083a1e743de8357135a45d49638bc912fa232cb1c86fd07ba36c25e4c3bf27e6348436a8d1a935b18ec0028b270feb0efc3ce80050f7a0d5c3ee89ad15fe1804605897d12f6232c9238633053a0fe41fd8c2f0b2a2f548ba861d217236bc1e5883b0f5e15fc3fa873717912f565ea8599188130be4d683570f7a00141df841d15fe302c4be89831196491c319897b11720ebc0a1898711c6229c3ef96ef146e2bdca859457149a1d144ae833526da0644b6f8469016e285c0fd81f0853b18cc1ab87bd083a0efc605897b11720ebc4c388e312fa232c300879d17525b5cb7e96ed07ae05ac14e93a897531e74b8a49ad935a00142ec841d077e1e743de8357174e0fe45d48c2f22ea5c545714c2f8dba34b25d4cd391a564b1c3688d2e974f1fe43fb87370f5e0f2c84b83fb175126b62c080050bb210741df879d0f7a0d5c2e883f912935c2446e897d08ca4c5c0fd86298bee1a7a2e8d1a70ff21fdc39b87af0796425c31c83fb07fa2e9a002c0050f3a10c43de8c2f23321bdc37d83570fba5d242188c2f29e22bda2e3c7cf2ec500162188c2f23724814a7889ad000a33c46808661265233a2002ccd7135a171c617920508621ef48cc873d2ea253c4002835721ea1c2c39b83bf0ba219843348629129230145e58b71248e468c06888cd06565d341914629985e48144d685c7000a10c4a7891b921ea1cdc2e887bd06ae2f6c6a183fd0f3618a22e8c3bf086230bc8dc920529e21ef41ab8d2f1a562f443cd924707fa233466e88bd26520ebc2e88d1099af10c4617920529e2335c678864f19ed335e00285c70ffa335a4d6c431185e53c43de91990e9a331c2e3800508621ef461791990e9a4814a7890f519a61cdc33089ad07fa5da266bc7ad2e4d33362688838994f22f466846298c523372617c99d1196491c6178a390dba28f2617c5c7195e30bcb908b28985f30bc621cad718771b7456d4c3587f60dd2617c5c70e6e001487a4c2b8e6e43d2613c3fb14cd171e61383ff0b8d309e58886dd163d30361fd8a7098171e74300931697c707149d44be18aaa1d8a5e9c5570e4e1d8a5dec727177912360b792348767012c02483b2826f1ec42dc85bd091a04da5e7c5bd0b8218642484bc38e2214625e0c7dd05261ca43804bbf928633425ccc5550aae329a597c7df2eb12ca65368a598dba29aa4ccc44903e922b626d85c0826f04dc03f48698c1e1a6a2ccc73726450d0651e840114d9044e3ae8112800b00142cc867d0ffa20741fc85c708620f544cc8b9907f210c41ab87bd0b32334445e85c7273a00140d78341177e193c902899d134a232c4719185051a0efc52c83ad08c61d74068824b26bd0d060028b9907f210c41ab87bd0b32334448b88bd0b8e4e7466b9205133a269446588e325fe0efcb0683af075a118c2328049022209b41028afb13b22964594951310d2219c45691e10dce0d02594c24b271e126435d958916312666225899894c70efc84f499993324afa455c75d2641166600283f90b8e2c1c1fc843106ae) (q (ReplayFast.packedGroup 6 0x4822706c1cb1c1960469b38645071958ee03c807d2c7604eac07c7df0fc61052c06c5ad0b6a1e52c05ca930c662a5ac04d3111541601e9948a9ca6231b7454d46b395422a6c36e8a9e807f00fc35986b12621601638a87050a31600e0c2820e879f0f3c4b7405f8432017c02e8897111623a412c955b07761bb2bffc05b00be5ffc0a7580188de127a83ad07502995ffe43388f9093d5e8691288572f4202829a0c0e72b2e4d04af357fd821e06ccaa957fb83725732bfcc4c523c1561607c9584afef20cc91295e694a7043ca1e4a5194a2294c3678a54908f06c4bf94673836619cc42357f587460dc2b9ed73d15d95fce088848cafe314dc8b057ef8d16557a1eec16907b95fb628e865916b55fae5738ae90dba2baabf4c70d0e2a1512bf3c1e5252d5f96082820c9a4b05a469257e38c56174c9d457e18dba2b22befc0fd22515f7607e818d0419153634a854cabb305fcaec57db83ba083abecd3b3013d5f5ea57819a93d30eac4f45311809e4c42beac18909ba1892b62c68f155d4e56b629136960f4e5458386351571190e57d864315595f4e341816b040d5f460c28f028083013c020555983c65562305c6072ece182abe7c2e9082556161879584af9b137431356c381fa062cb6157bf821e5efabe5c18b21555f262148beeaf8f0604a9b57c588622a72be1c04b04e220cabe0c2d7069155161879544af7f05c4095425584de0e9412a4be788522f9abdec6d10d9e2c72bd9c41d1519484ebd980530e1a1c5c21f92132f671e44bd957bb81ee44a2020c0410d661ac404881170069587e1f18414abaf575c51247c78f8e1d2c217961eaf732a3469b8aa4af6f01d4a1557b5831e0f4403e8626af675eacb1757b185123472bd7c38907955eb61c49506af5706840d191a8af5323cc24f57a785d2105a6bac1031ae95e960bf820c9aeb079410a4d6b85020d3a59ec4db167935966ba8d649ac735ac6b157a381fa1a5c93357a180225772bcfc0772f3b13742bc51ab8b1246aa908c4dd24215e6e57f8b04abff57fc1f853f18e064fc2875c68f0d1a43aabccd7670fa95e5e2c48620abb71c0caed57958ace1502bc9ce970a4e4392bc8d0ed21ce148c74c578f8eb213a42a4578d89ae137429f577fa3a65dfc5e453ff866a4ffcb70578b89ae4f2c2f28031096547f614791fcaf131f0c2149244a50b014402a85f4996b092c65a51e5a61e17c28c8d2850179463e39c91e4914b020c452518b89fe14949da495182de4ea2476c45f08b242fa460c05511d920be3a88357083a1f24129918b129a2544465882f118249548c8918eac3b1cdc886547f8cfa1474329854f0ae243a2182d1eb2c3a0c1237dc1eb281d0c0e033883711fa2134a3f84a085fb0c0c37d82fcaf0f08fcbb15549876e552217fc74b05fd23263a788c8af0b0f2c84f5783881a585a99ac4e926691d963b29198af0322cc668577f89aa12dab3dc80b1ad1201e3e0866f100d462e3e2918aa73713c406685489a771f743f58995131a59ec69d492f8d4e1cac497925a91932324bbf876b27355dfe8cc8765119152d621894b4aefb1c943f542ff885e4954129924305fd5dee32293ab04c20a0c1ca577993425c8abbbc361055a0fdabbac08d01594e061419380aee70a3c1968960aee32084a6649fda1ee24a42c1866113fa494a8c5c74923155dbe2c18974a6c304fca919360aedb20843fc576b884a4942bb4c1f3012207daa88c5692a210e3e3228395071e0e6abb1c0430d8d4ffe9ff8466a2730a8c2059138aebf3a1c7a681b91fbd31ee63d829d193d09ae025826a9ccb39947fb477187fe1dc2b64d6c92eb710843de8357077e27fcbacc1b108c95d462c181930c615d3664796d78daa2a72b0ac3fd248e48fcb6b53058172052cb0a434b8e8a4c14023834a8d6b41dc35a9010868f03e4186834695ab077c56a5749922a25ec98b47558eaa12c42e381e90a915cf631d8ae2ae5b489c56652178856522a3d8c0f101d60b0a3d7c7af0d261a5480347afa1da1a5c7ff4645a42e191436e87b10f5e2c7a3d8c6450f62485c31d86dd15ed5c56216842914155bf6255853e9877001454547b18c8a485c3d88c3aaddb10a44ad4bf795ba18cc57c4bf197e210c45fb56df8e3a14ec1944d3b852e4682322cd3b0f62191456e56338efe1de42fa51cb8cca472a2eed6330bb92e363678b8c9a775b7c3d78d3aadd74ad42ee56df8f622b743d796d18c762c8ab65c74110090d2e14b83ff066a496c1a58300a60b0cd43a287d70e461a9c1ff841f052e496c4ca898d132e229c4a28701223e238c8c7936d2dc25b2c231846704e2039428f86df270605dc98256458bb2208a8e4d1c92589485e90b87b115ad1af6026804b0d79495e92b8854a71b0efc9c68464a42f485cb2256a58932092c35e4a638852298ab32c74d0cca1ffab22c7af162158362218812abe71ff42ec55f1952e0a7453f55c18eb214faacfc53f2b17135c25b549b866a1fd292cc42d24b24ceaa4ac103069d50b69a0821aa7e73a640dc8f6ca7cb12dc2a449638caa1f044b15115885644529e0c0d123a644842b584b6a7630cd4233535f831a01fc26b932389ba150298fc0d10eba0414081973ca5c70cd4147963ea5bf43dc95fc7c329294a0e40c9140a46b0fe49595219876e4942297c9070a5d48162168aa484d7) (ReplayFast.packedGroup 6 0x1eb42dc58ad86ba0912c55c2111ee962a606d80d9005601d413058a789c618c2c52c645081a5c9a1ebc35507f60f5a9ffc7270aae4ffac51c27b107152d6a85879496f32de4a5a533f871e191403c8287071a0e5a4b9c42706a61f6c2c1814b12e622ec99752dda1fe4b7499f58a186c606841f857998f3a5e6227cc74105260cec21183fd100258fc9cf896709f14bae03d92ea915b22b42de4c4988464664888933e986730cc62487ab19fd11d623a8492b13f0a2414382e4a927040c1689492b13b0e541ae8260b137143424745bf811a16fac4cc0df1b19625e01b80e923c147be3db864f0ffd2f0608881c503350f6e1498bc1119e0f6a5fec33b065a2ff283ac1290b79004e01c817101da20a2008c26d23de213405d8011002641d2c4ac1110b9a619a060c52501814d2e21a934ab1270a141ca57198c9e268c4ad933b15110f663ba83d8ac7f0a4c3a0833b2e3258fac48c703101d34ee20f8d3ab11f0a5c1ff8745066a5aec46789950c0262363b5977c9a770ffc69d4d218fb63482c45c4eb08f94cae05980b500524caa160c7290581622601b803b06760af2b5cc1010ae94d5e26c8574a423107cb5c51bd8412082c03f512f8cde052c8de866f225d0b0601b803b058124161d293568e931f1424e87490cbe13942c189050a51226e44d9210a427226c90957ab91365eaa460c89b11814d7e44d935e826f226c09b565d9136597290fc89b243d453e44d914e9eab226c7aa41ab913606aaa35c89b28d54b4644d92d0a59f226c967511d91364472989c89b26254dce44d9372a4f3226c93c527b913649ea93bc89b24ed11ee44d847aa447226c911496d913625b2903c89b240d46ee44d91baa363226c8d851c1913647028d4c89b2351453644d914c806b226c01a407f913601fac43c7e30351314e62998318a0260c2629ce0509f638025f8d48b065a28ba21dcbf1087610d462957338fc25ccac42c3272ae9480644d84dd240144ae89581d1037e3c82c34c16d0299441e292868103a6156c88395d4a8ff13d4a3f434b883e0d2ab77c7fd2ddd08560c58214af43039cbd0581183126042be9c0e72fa55b1627f96c4925f1f5c497426b807609aa4ffc7bd13fd612e02698688f171e2cc254db18fc636c2bedc17f2fb55fb63fe97ecb1071c44363551189d25442b6fc75d2dbd4c063319300825705a4095585581f66152c00c4bf3001033e27880ceb06f135cc1b51d981be4762974c64525d149963229264872b19141ca439b8c8a0e6a1cbc645072d1ece32287b2a97f077ca5f4d298ef61df43bf87790b6a04f2219c4331a5152163cf948499b7131466d57538e225d4a958c7c1256130d61aa8c34a8e31914a3851a18fb64682a47c729291d4c963cf9324ac1f10a4b0755a1807a56829eec47127b9564eac98689245e615ac40c1dd261d04ae086812aadd313f400788430142002400a96e8a77f0b4c9df553183a605a408685d3093e54c2c3fd87f1fe2401c0eb8e6ab0ff61fc86c81bf1d3161fe0e181c11d1d61f67f48457212d61ee0bc81770fa961e63458ffeb0ef159c8e385412a665082a4ec11d293a4a72c09c219302561d616f82cb2ad161ce20b841907ce0e663228398842b4ddc10a522da45a182ac38c5190a2e1364c37c0fb0af158060449600b0db1474bf68b5b0c9a2e02556c62b09fe2ab2c35c5d3245161a62629346b01b0624c069810ad9b012cb668256afef00dcbfb58678362053ac32c0e12ff919ce0708672b0c72c8cc30cab70c7a2be2c2fc405080e28a224fc84f11f202f400a849eb0bb11bc25f8486a547061c951585b806e03ac41a5859898e00f407781771065615e0e08206b0ab14dc06a585382de19fc41c54b18fc60d6ca585851893a4e3a94fc0d10eba10fc94f539b91361d743e784b10d9a2f249cd825f237649e40ad85f4b09f19ac3388b6cb09b00e401b8dc2b09706242d69810a57b1d0c483855125795aa645e87bd07765aa41d65849820a44a2c23c58d034d0cbe394828f065e0afa8ebc89b0f1a481c8eb570785260ff4b83584586a60eec4e15843805a00c40d65841916e3fc422a8fde916f118445b53ed81f64fb2c1fc091035960f60f59298a68f00ec9a3583b82de053a067c2ab019e026a91cc89b00a248e2c1cc0e50a460302c1bc5e5279600c425b58358746552ac19c1830bca4f2cbc5853702c604740fa56e9807a13f426392a085db1c0c38982eca63b1094b744faf86de3eba4e9c7f30e6e104a4e5c4b325550bfe14b82fe93871ea498e489b9386274c36e89ca8e5b1cb444d574f87fa5d3ac18c4ff20e5445e3229116a73b0d549ce48c9886a2322c17c82b2ef9232614b88c8b05b0d4c80746bd8d7a1bb2c15c4290676483cb184805a41e2012692c0491a495f6621483bf08c548c6bec8518a01f1a9c91842b98572403ac14c1cd038a3c7ac13ce69039238f2badc8bb11ba5d6a7eac2031fbd3ec67d883731fa960963c985c0981b0ffc60658238f5a208ac10c7790f0e1702c0fc4272805398e7ba8e631e2d607613b981b899650fabecc4e90af153ce1fe94f2a4d73bb42d490a692bf020c06f97d923b1226e353895f113649aa194c053009e1c74388832893bf008429189deb02b03ecc0a58198b764972a3ac4d328e9605e0d083632c5d605626a85370ae9604e1199209a76e))) (q (ReplayFast.packedGroup 6 0x1a0c84155e9809e03d403f555b9c9e62fa717ceb11db638bc67b8edca70f1a3c8694d3fa70e3b2c73b4ca98daa34fa5cccca90dba2e62753c68d2e0138ce6db95e91c9938a67538e331c514046aad9010b25f07c46e781f49b77039c0708dba9f173dbc7588f8b1dfe3b2cae6542d9dbe3d04704942d010639eaaadd55b206164b66ff906f1daa3f1c79b906b01d65182c32cfd3210a1a3c73d8fd31dbe61947c74b9b86760cd45cd592b9be63b14a168f20a46348c42bd59298e0e1c6428b5927866a2e8a5cbc33b066a2e5a71bcec11d5606e471b590d9dce383c740990d1e8d64967768f4d1c26643474359218656648448459239e9a3e640e28e869f533ea480081b11ed5648622f845b1fbd647e3c396072f0e4702757d0b508c2400274dcb950c7a2e6a715ce2b1d5e06e474d591d9d823ad40da8ef285570aac6088322b237038c733591980aa134c03f552582220724a925917805205826e7c7e102c2202ca2d42b784f61d840768dcf1d563bd47668037009205ac0de82b72fa621e443d8885047620dac25c18f2b953ab636e86cf17b90c5618a84469c97011c7254ea981c603a46dc4e9f9d3e3ab47548e29309621f4c2b516b82e245ac0985915898a3492c89d177096611e42e05911adaa035ac87c1812b956436041942cb21707040dc8eac9bbb020c0e081b91bb93a9e0dc81bf1d4d64261228398aff30134bfc59079ba237acc82c4cb1a4908ee36f823ab20701b41224e33837638cac80c6831de963fe080857ab1fb060c0b058fb83d6470a9d2c11103924e92c7cc6550c962bf2c7bd477108563d631286270b8a16549aac96f26aa086ac79c4d70bca060c31258f1831a03dc10b481d8fc21f7c40e4beb886210d45f5544d89f65132c77c5230a8e514cc0058ed83d64c3ac75c1e5261d63a62d99542870b19141c2879481630b4c0584fbd809a012c7de502984f609f41389028b1cf40dc1369058b1cb5074c2e582983062302a3bc27d28ed4da6186828104c14c269848034a25f415c3b090b29eeb1f0489743bb877629b2654cb1d0aae155465443c187820ebc0b787d4906328bc547883114ed3c169b48a5d07fa28a272bcf051eea06e472b4e499c92072c0da81c71c79392673181b303623922008c2f70021393ec139829036206dc7275827b1ca60a4c1358e59ca63bf40e98f7eb1c705ac0b48eb8b1c3079c9ac553189821484a98542da85a027ac6fc5a90a022aa2c64c52731913886c6f84ff09f63882c6fd0df0a023892c6ece7b0a4641fa749d7910a4a14847495851898e5ba23bbccaf0eed5bf63ac96fca3ff00145904777950e1ddc56d92f5053a2c72581d851150d1dde58192f5150e28f492391ff0eee2064c28cd3716391dde54392f50fba0d44ac08383161a46ac3538ae9163a2bdc3e485830f361ddab0ac3bf2c292c0e97a8789150e28f45818b1d000a2c841df924723465854466832d143e245c52a96e52df62ba457b8ac9271e614424c92ab16291e9e3d39638aceb193c57143818702588e5438a830dba2a221c0c38125ea08b458e8831195e28fa418c29307fa491c418948e87030e043c087f725ea588c40c8d36ac4759d439a9622aceb0e04b3a562395fe588cc6dcab50dba2ac2b11d8db0dba18d457b4d739ae6588ac6dc63515e5636654698d79a6e2c92c6ac3bf3055634e31e8a96b1a3122c01a5637953a1b3c54d430584a619b424e8304a5eb0d6c3594a4786b6291c53a9637148e0d6c97a878914ea10a4b6a8aa4b19b10745444a478f124bd4c66841d148d633e95582b1005a12ca523c41f2daa291a3a4ca7915022a1c53e8a7f150a15543a44a49949a293c31a8a48b19b10742118a8ca5eb4bd4210841d14154bd61ad8a0d084e29d28a3c37f228d43f60c98929223e4bd487e5213a42636c2c65d1b123395cc620791a6a3af1e448eb51eb8c7a2ac23a8c6452e6114be08b9350860b02e43a891eb060a22fc37f852e9137013c44d58c981be54c2c63c28505a20d3a8a8c4fb098e03ac2ad890f121a23ac91291512b5524ce3238935126623ac4368483002a066aae2c4c12b8956ce3c087930b7150fe16382d92ad10f2629183c928a61282834c0e70b2a50fc26590690b663b54a30906ea87f05ac02480e7006e1654a1f88331daa16ccad99068b18b14344d4802d2a1948ae0bc922aab3b03bc0de84ff2fa621dc43c8861244a568cace58c3821a5672c60d20d08ca05ac0bc85d687772a1c1dd8b1cb05306ccc1458bf9caa3dbc0dc8efeafdb00bc01482b0ae6f1f2454654bd94ee2aec2188a8e9c2f3fd42808dee9a4f399c7df82f71f99345e38287f2970701ec09c88ac95cb2b943308af096db03e403f42b996da0ae45c18d170cc6349a6fbd4bd03f207cc07b807e981f19f4bf64b7587de0d8c0d342bb8ada15ac03f42b98572303c5ba42b98cd25cda15ace1705720ad415d8e0685730ae46fb58bdaafa19a43388ac0b17719843328abe8a9f155c2a78ac8b1732c0c5578551158562de57e8a97221710c453f494b9386252c8854d158aaa29825c0cf8f0ec23ea25b9c0d129dd2db65b6865d0cae194468a4b6d96da2e043258b7296db19543278b6c875b1f0c1d657edafda193c32e8b589cb33c2c0dc8e58b16b01f403c861ea4e70c5c939871eb16719141ad840d1af162c632e96cab15f) (q (ReplayFast.packedGroup 6 0x20cc6928e4c9e633cc484c8f5d074a4102798d0351e8e0e84798503587460eac81a4fb987460eac7dc41d1837e07425c6c6dd1719563e3c098249bbb38dca048d3f1bba06e40e08f68a813638c7334f8989ba04047c48578a4933f743408ca8a11f05ac0bb8f469d93215c0984b7d824e46a2598c6b12491005e0998f43002e05dc440413382663b2484749e1b04e1ebc7ec8f7b0c562cc41e18b7c8adf581c4f0413381de01240b581330add42a607a808932224e825aecb5d036206dc7b4504981ea02249d080d7088a563a811c7611e213a6e07a80892742035cc9a96d48263086c0984b2d866a0cec74d4b2b866a2cb42a88b2a9cc7398cc0e4e418092390277ecee91c771184aad49e5838238ea444c8892122117c82949e393c615444f24ecf9ede397467b8fd09cc74594b168fb09caf3f347ec845b1fc5394e3ac8b638a8a150427784b68abf157c5a98b5f040e21e443d9409110a436c82494ab20452d7e077947a96bb3e9c0de8f0696a7012472b4b4f8a4e42a24f2cb53169e1b445a649e396be2d8c3688b5c93c3278c4f286d113c1095612a8ece9a7f03b469f4e49a86a1d6c94941d19cc6392472981d11df96076c0e8ec0b22b0c4c1a458139f363eda787c3a11e1d3e6e7cd8d3e9f6f51147db4f3f9dfe06dc79f4fa3836206ec0de8fa29e573d2c0db8f009e4706c40de8f8d08c23e5a750ceff1e663a8479198131e55641e10d810d10aa554c43080ef12de41e42e990829dc7118422c8ee2a0d33b4422e8ed2826338b40984ea382e23a8a7b1cf6320d2070479f4f8bb1ea3cf276aced508ae3b42717d7011c5e3e2cc82c10f2aa556de78d8ec10f5e3fe4adb8f7aafa7542c17182cf2b4a1c7aad5c7e110160f7c3ca54458ec23fe478d99151d813f2640493ee9f3703c4c8d4f89abc6189279cc1bd2fa5003e00794451ba938068b28e0102da41847ec95750ae203ec28e8e5f1dd23562700c5950092375601e883710861404ad58015254112266e580490012375479e84891e71372e2678dca9bc305dc6298e01007a003c950887b108600546f080a11c0937860bb96e91bc265047cd4e019c025fdc7c44ed79bca3f24788915b1dae3f32a22c8432889371e2a584cf1b8e34946ea8d252dd23ce2a23c54b288e4fd2c7bc54b01d663da810cf29320a4082c0ec7611d7158b62a5876131ed511e0778f3328c244ba9fac7611da141863b08fc291131174230906084773f348b28f1b1d823ed41b78f5310b60cfc19d888904764fd2707cf471dce428480b981d1c1d40ee9558fb388ee12ca6fac1771e523b346fa90210092043407384cb04fa50f26edc36f1bb50ca61a18445065201fa482c36f12093ec68ad8d251e353cbea3a847126a5395e026804b1e5d390602580471c8138fe2a5915b1cae606cc838d251c7d3e6e0bb8f2781de58b2764c0ef20763e6c34783a52ac138feb748f189c7b014c140807e9c5b3c9c79283731e85379e7d8836d06de3eca6ebc27d04ee3b226e1cdd7309a38b474e8dc3288e3aea6ebc0e501de38b2676c0391a4a374c1b78e451bae08040238cec9ba7349401c8dd31c7e13fc02397a1106537462a58db91ba2086c42d8845327a379c1008e5e9ba3152c6dc8dd11c793c9e1b6836f1e4d56e67ac95b89d633ae475881b11d4165066f281b11ba9072e0e58f8703a23bfa0e5c1cb038a3cdaa9ecfd31cf606e47a0512b9fa606c47a04f63a0d2390a747d12b1d1e3fc40dc8f62891313f4af596e910861b844758488a01309dc13890089c9b011c7264fa1807254f2784cf0903763e827dbceb91f6e09c4c7b592b973232a66548b04b03705cc0b881691e255fe62638486a0e73b6c83990532ff23cf276bc16d2dd13a460c7828307a11ba637486e10db2351270ece6b1be6020cc954ddb82ee04c442d88451bb6027c0418e911c9a09f4c0d4ddb9c3a5fe46ed4b6d809e2db275fc0dd1b72013c03f4dc79db6371c7688ebf1dad6146029807e9b97132c8394dc99b9211746e557f984fa641212ac21904a93afe0bb827d30a1395e760915b1d763a746e18ebf02da5fe20dfce491cae06fc0dd8e3a9a371e8468d593f874a0f1a872c4cf098a4392bf1c1c92fc560d64309834b27b133c13e8d24aff309f4b744f3b850a0a241c94e0790aa216c42488452baa15440104e03807205c4098885510b6218470180e71c0e5184bfc8f3a9c0f5fe483e4e039baa381c70185d3318564ee0e181bb1e7d64e6c9c80e701de3812c9ccde501d63f326ded1bb224136ee6dd8e5d01be37926dccdbd327203ac0728db8b27337bc06f8e669b7b039c07780e11b7964de829845720d5191e3158646b26b206c40581f2b26747042e0812731a164c67c08e6b038a3c82715ce4f1c5563de7e68f11099e3492c71cf1b03a63ffa6e8c04700723744789820102e663daa23c201099e01240b6827d19d941a60dc81bd1cf13b763418f3e9bff09f422b90691bfd3b6679984571e6d3a5e76d8dc71d723b7475084cf2b3a13fcc7181bd0ba6220476c851d322536fe13e84c5287936de74b81b91ed502fe01c817122d604c4774885510b6212405f8ddd1b6e06f4a238dbe9b6f36dca23c4ff04fa133ca234ddd9c9a518474a40bf808e37740e081b904fa02fc7b4855323c138e60de8e389d4705dc0b58ea2b17f11140fb57018d1e) (ReplayFast.packedGroup 6 0x34a8586970c321a4c30d867d0fc20b4416c82c70e3e01b481d823280db542c2ca83670c8a0e646e7835f06ba563cad291b100da013c0348ebf03e20d342b782f11c5602fcc1342338c3212e4168812f10160034a8586970d26186c33e859505661f8420a844307be3a7c0b193ef0a3608cc4f1412f8c3250d425c800d0d2e1a4c30d867d1db216c47fa82d119da0d9c11f824104c636d42ca8f5d25fa05840d7810b025e554c76a412fa05236d4c26981d29423ef48308173025e4eec42d4ced8c3250d425c86970d26186c33e84152bfe0d8c6764fa39f463d4a7fac00d1fea3fdc20a83990f12205c38192409fef0a8cb94870305d13fd6a1a800d0d2e1864349861b1fee0e641af8ff49fef50d400686970c321a4c30d84152bfe0d8c7fac16103e63fce74f8de09db31864a1a84b9001a542c34b86930c3619f43f0958f3042205c38983f7082a19141cc875105a21634676c1611eb9003634b86190d26186c006870305be0b6439c8ced2c3e0f8c1cc98430922563a676c67d286a205c25c87792b963d72006d50b001a563cc108ced1c7f1f84b0f880d07c60e643a880652b2933b600698210d261a5c30c861b0cfa16541599435102e1d6c76c82d11fe655fc74f8db91c7e2e147748ced0dd220da7f9cee3187130a66228c289db31654ae58ef31c6e06bc9468ee908ae38a271bcdb51db238a66da8e629b87572c0fb400d8b6216aca8587e1001a203440595ab28f900368bb92ab0b62542c34b86190d26186c2ca82b30fc23fcc15183e727de202438f95cb1fea0b441948e9f1b7237146e18ea3170a3ba471484571a8a40540068e369b872e146e19408865307dc61c80f906513fd68bb867d1eb93fce33e8595082a0d9cae59843035207dcbb481af1a6a60fc7aa810b07320b446da8ef31fe63b6622c8ed89fe73a74c0e94a1025e408c830983510a93efe0688fbe9f873f0c22a84611fdd3f0e83784571fa13efe3ae85410a8a015427791bb2dbe097c25b4ed99db2573476a4f83a7c65a4c7c14fb58676649a7d7c75b06453b4e806904d06de3b4a7c3c02b012653f25c8c33b066a2e427a1cf43211a0eac81942e185c245e27c2c709214939ce8328f8519ee39ca7c1c58b0b813cde212904e9ddf16ac5988490988b545c36e8c449ce3415c7c18cf71ce13af601a91c108f93aee26584c521b5399e0b88e6699bf32a436e86d50aaa337a75bcf372132114c8484e6782ee4fd2693c1830c4a01f4a76824686072cecc0e8d271fb23fe47338ff31f363efc01c8173098a1aec1814de79bce3adc75d836b1d792d067da8b411dde0dbc80d4ee38306572a760cf871d813b567718ed49d733ae47d78fc29fe73ffc73385271ff13ed65a0836d06d63b327d0cd1519512ef6392872917793e1e7ec836f1f693dde38f967d09e5294e0b88a529cdb1e94bbe4b41a02e3b9c1b990909677013402580471cd92cd634990290a3620642ca81f31eee12243b08b5d1e622cec5a0863d16693dde0f98ed70ec21ebc7988f1b27d63dea0a8c4ff02a1383eaad8e0e93c71a4c4f14dcd807200f401b8dcc9e4b3c947794dff9b6a16547798f5d206a37fa7b3c69331093d4e6da8fb69ba732a41018b849b6b374c6da4f3788ae117485e4e4b809a392a74ed81b1d3a05b475d4def9e663fcc7fc8ff51bde3f6478d846f0a0209e40b692a09dff3bfc0da81b11e6d3bfe7c381bb1dfd3cce02680491ecd37ee0f88de183a22e12244ce391ba612246e58de11bf6414a794d4111a39393687899069c6f1ba46a28d251c9a3d1c42b8df49bf738e46e98e371bf53c963b090409e33542cad292b693c7278c4f04e9f81f22db41a180d301b200b404a8dd1896e57021a3c34723da08ac8dd853e9b8737446e141518ba6054271cce39211d37ee82896e91bf538e60b581770ec23cca71bcdd30912378271acf771bd63fdc9d28f189c6756e41034e0f83e22e12007c501001d278e0f88e53304e278a6fac21b1ea63ca26edd0731baf11847074dd381da64e26dad93901e203a46f7423b9bca1d8411d8fd899db36e471b8ddb1be920de75184cf001a642c71a96e91b69157e75184cf28ee20dc9a38dd72b9a3c92004c049008e002471942339d4636e43748d450abe3ba46e9800d1bb64082006cced046600347d04dd39d3e642c71c42339ba63d4c9db82328abf1ba4899855e9f631ba46a288369dbb36e476e8dd11fb209f47d84e3f9b721ba476e8e3f1f613b766e18ec0971311645c44dff9dba37fc3419056a2b713742e095a92461371601c803b006e3712788cfc71fa207547884e018b2a456c76b87611fea37bc78d80e91c013e8e5ae8fa3321b1d8479f5907864e47cc3124c8388c242ca610c461067664325fdc51b18a65c046108c8317f62c1276bd16532723b5c7e158f783923c6aaadd55b288f1d845ae4dc79d4641cc6e3827d288d638e26e9230b04b150426b8e52ad1302442a25041b27637927aec5951de63d7419f90349ebb16547798de51eba06ec76c5035867a1164a224f5d8b2a379474b99071db13bcec96903501da1d848688ef328c23d7281ac7611fd537968b2981d1f9a63dc6f24b9f9ec65a225c9cb9d171b2e6c19a833b0c6a2e525c4c33b066a2e445cf8ba317261ee496e4b85971a2e2436a8b849a8b1b7c37386d71a893b2676488789c9b)))) (q (q (ReplayFast.packedGroup 6 0xcc015802f2bca12440d698210be533b6381973899bf1864374943525565adc2598281197700cc62ed3fb235d311622181f698531b7436a8cba984332bc4114c1da55a08ca608cea31d392e660c1945c96172e64c5c46e996165422165c4d7097106fec2189ca807f36d46f78fcc80474fbc28d400d8fc200343d6950b195e2064193926700460b5c01f8189027253a4312914b005e45a403e92ad1012202c13181f320920b2a01fc023059e003440c832724ce1cdca858d3d0f5a1f8401f880d1016023438f90a9015e14242e081bf012e0b1c16592ad00d90b2e40c83270dd1025e0c18dce807f20641939267286a00fc04b81f3274237ea011c00d195e542c3d687e10596202c011820583124a2a011c2cb101a008c0068819064e499c39b8caf2a161eb41028751058e304414f8cf105d249bc1ce8fae98230034a85873710320c9c933802305961eb43a882c71a7a111a595cb2b18411ba6933835e858f20343f081f1088a035c1528c10840b0b2c405880d0046003440c832724ce1cdca8587e1058e0814168871f088a0c2c187988306bf374c1af42cb8046003440c832724ce32bca1a82cb031204e4a74802903e603546fd42cb801a2064a1a8023064e499c3d686e90ea207cc60e82cb065203646f04c1d83e650d439b82e9053e4b546f0475183061894a7388ac8dd3003440c943500460c9c933820503e60b443ad8cf124de37ea168d33d280a1892102c1830c4a136ca02816330425b52011c00d195e081480e8022840b1cdca858d3d0f5a1f84b7c4023801a206477183272f3a499c69e820505a20b2c0118329a86a1d6cba542d18e6e0ba414f8022840b1cdc657950b1a7a1eb416882c7035250d42ca87e11a6a5da4b8e81f72b2a5b541a1830d062622b42e0878916da08acad290f302ce46c45a9810b065232a46a286e9040a50f4347990086530f2c1948ec11e62311460e4329995249247d08cdf0aaa0edc62e400d801a208a04bc327030618947c484db304242a440b81f50e22546c0af403f8fc2022c9de81a9035a045c08e950b2e3a1d6cb6a967d3041008eb8e81a8801b186c3498697001a16d42d6802305ae025c09a8383081644fc1948751007e358c0b08e0e8ea344fc3f087951016559c74d8dfa865304d4b6340978272452c20a94e902323a6caff913f2b56383c6b14023801a16cc2d685b50d2e186434982b300460e2409a8383072244fc25c809706521d44382871705d11d4689f85950fc21e544059567326a1d445c2834b1dfd278e14f92d48ea336d428d86e9294238d4830902309f605b4ad08ffb1ef22ab46f64329801a008c04b85b50b5a0e0c3498619026a1a5c30d950b227e1f843ca880b2ace64d47f940978b6a16b41c18391081604d434b87e1065206a40d680970122534417481f70e0a202c3ca43298b6a16b41c1840b026a1a5c30c861b05b20b1ca8587e10f2a202440595670e3e019419481a4804716b42da861b0272452c20a81192bfe542cad5400d801a008c1e5837b08160b3c17182d72a1618643f082330ea23f242b747518c8a542c34b86930c3660842e090a90b1a06fcc97815f070f0e1c1afd827170906fe04595948047003416e82cf05c6542c34b86190c361f84119802307321e24ac7835f27d242a42b78161101a37ea011c619001a0b8c167823305ae542c34b86930c3616543f08415004616ac2d895ab0ade20249f790a907ce0d8c0fa81610ea206fc5c247518dd26074a508f9b2c5915be167967d2fa508ce3f096b725563ecc3604023801a6084854841505ba563c17182d70d2e1864349861b0b2a12e411995ff0886058c0118387aab62e12011c0230ec256da119d8212b1e542c3498e3f102e1c44289823286971d8416fc46108b24262119cb0b30c504bea50876100473f2c7e88e5d1d72149c614400d801a542c34b86190d26186c33e85950fc21ff416f8db507960d9c322840b070e0decc898f85255604bc9f7880b26de008c1e88269069a124401680313086559c1a58fa3326a2d4c11980d51c5d0d3639c8516825f1864322991325560d9c34b86930c3619f42ca85c10b1a0d34097875126de008c0b08b530ade08ce1198171056d1d4628d8c532a762ada097c64532264aacc108dc5035206bcb6a812e869b19142e0858d0c32644c955861b0b2a0d2e9b7802302c23eb47a942df801a186ca9b412fad022c2c5878aa10696295a05fc64500db644c955400d825e003434b86190d26186c2ca806d1b6a02fcb5b92ab322645dc25986450a3600c420a839d02c2110c22098a905be556c1a68b2b1bad0d366da8dc685bf1a5c3498e62817f01b4097880b101a542c34b86190d26186c3f080bf05960b7c38f834d0ea209042c585ab0a3613cc04a8109003d0d36097880d017e0b2c3f0950b05be1c7c30c84b90d261a5c036800d0c36165420a84430882058c89a90291ea62e14aad809501b502fe30c84b90d261a5c036812f001a542c30d8595017e0d9c3228dcf069a08ec5c2856f8dd22d743b08e031d610d361cc835d0c36542c3228dcf0c3212e434986970cfa16540d7844504ce40a45a98f531d4608ce6e28db51f6221ec10340bf80da186425c812f001a186c2ca82b3082a110c22081630d2e1a4c5c280bf2ab62d74c548f230ec23a8205fd5b70ec25a5a036c12f101a) (q (ReplayFast.packedGroup 6 0x3a8e40c925c9d4338d474fd4471cad3a76004861c9cef1f8450e881680834ab402092aa9cbb556cc134e579e7e06f40d88f8c9c770c2c18796b73049376ec71851a96ef0b648be4b75a2ae51f25a6d5b9304d0b462028aa2818f05dcad040098fc200243ac82d10d26186406385b50b5a16cc5a6918f2a72572472985450d5e1f2c89f914f04092d3606385ad0b6a0b4430c861b0fc2376c37486af0f9644fc5bb8b75040a0dfc5a696b69bb7031c2d685b51ba320dc37442cd859a6032358c6b10e2a37425a0c7611e2120de3f086af0f9644fc166c3830409031e00482d110321a4c33e8dcb0eb216543f0950b018e20dc05496b509d21ce48e380ab236a515c304804f28b21c7c2d585b1196e11c40d782cf059a0b24150913f006a3d5408583cb148a2d046f380ef16bb554c54cd06908c2117c7704837818e002416886190d261d64a9c95c91ca615042a287cb095a13c405780ff106e4ff4acc821f2382531c3228bce906f031c00482d10d261d64ae4854509e202bc07f8dcb05ba1a4c30c8e53286a1f2c3ac854510325694ac7936f073210545ae80dd0836206434985952c3e10549bb81f12636395ca4540c785a2002406387392d45031e16886190d26186c00488371532376cae080c70f96383e65b9820818f186c30c8ddb2b82013c3ac87e128ea563c7078645073609042e0927d00fe031cc8f4e0f9c1e2db41408dee9c1f0b941ce8dee9bb714ec71d8dc6953320dc168861b00122a640b080310b1a376c3bc8bce9bb755bc0f792fc9533002416886190d26376c3e58a993041376e16880092ade20dca8588190c32186c6e587e10dd24aac2569599287e61d418c8ddb082a19145e7879307324dbc8a64ddb8d2636d4ab7841b2a1620642ca87e10816529c1f183df07964fbc11d948b1bb638d4791990c906f002416886190d26186c3ac8e530a8a1f2cb0388371b8e5ac4142807f2b320d149d5483785a21a4c30c80091ca650d43e5950b1032372c41b80970c8a10545aed4a725f920de3ac854509e21c24a1a96070f96542c15987e12b3220dc322840b229e44fc50e91c103e2097c22348378f965664a1a841b1b72542c2ca87e12c3e10540f8931b07be4eac1e593ef29163b7471a8ee916ba09f441b42d18fc200243ac832705a2542c7074e579cc6556c71a42d185a206243128e3fa55a1ba2168c0090eb21f84a8582d109d21ce4a2b978d0a321c7c312848b054a0a8403c806b006a528c6f7d6b70dd10b46c42800905a21de43c387cb304222b454cccb72b4a5702174ca692e6a2a62168c0092ade208c3d687371842621417482d106160c3cacc982485d31d6471f8f8505d25e3471982a5054237ba71fc39d2b321ba2522ca5b14d6291452e91fb14e138eeae085412d620a145b64e338eb238ca71aca23141248645054e33a8ce5702715cee91c76609a707c8230f5a1cdc886808d059e454c0574e05831e54bc3124e03941e285c31a8a189bdf0154a3a91c10b8137b6274960a9baf283c2ab8a189ba71d846f24dcb8d2e509a6e4c6970421371658588899112395a227ceb71fb23fac2278fe2971702a40558608966b0e6459a4b7785ca37245ba4b2b8fc2110c77744f38116611a01fcdcd1b6a146c2798b0b012a00fc6ee8b2b1b96420c76d8e771c0a41e4c648f3c969b0a0471e8345313911ce9f795a508e64f4c2768f54966b57fc20a4a1d9ad20f8cba14365827253a401480d703e10106b5b84b300660982006cb0b1e621d22004c00d001216d4b0e8823143a003400485b52c3a16b40c495c30b661f843fe86930c321a5c02086af0f964aac89f8b7522d212cc17293fd027200b4854837f10f60d94c9780ab166a556c51086dd16ee2d3431e8b8a966b395c4f1c7611d9d010634b8a1d001a00242da961d0b5a0624ae185b30fc237140208e9b05ca37245ba880b326a44d44f1832901b24dbc59a4dc98e0a1c5c1754b75831245a49e8980c8083452c048804116ea0a8c8b3880b24c9371634b86190d26287400481892b8600341b28d3583e20e1a1b2d14b022e0d940458c5d0546459c66fc443034d31760458b75822e06b21b2c2e519da0424120807f003e0d9492f880b1a69287600485ad0b6a1ba4a1a913f2d6e089c8b6455faa164992119c1f106bd002600486e9255a4aacc119912837f4acc4114009837e206434b86190d26186c2ca80090466157c37492ab22ee12cc016803108ee05840f8887b01ba02ac9b78e631dfa285c511863d141d21ee30480ae8abf542c3f095c9215254d440498210a12507a119c233001104c650e8a1b0da22882004c1bf0d2e1864349861b0cfa00342ca82b30dd21f2c3a992ab322645dc25986451b9a00c4a63816105ca479cb5b8c1105022db475f8edd1c6621e443d887d244a215c00481311b9238ac6c6855f1d6906fe30d800d0d2e06fc5ba95cb19be022c30c950b18ba02ac6e293fd0a1260841b2827f31061ba26e2c6970d261f848ce941f0c1206a40d685b12cf65c7262ec00d0c361a5c0df8b750c324ef46e280750dd250d495596b718ba12ca6e7cfc50ec23f8a5bac08b0e26202440690a92b9607dc5ba81a899bf06fc119c61905920b6c11986e8837f18640068cdf05ca1ba43e59435037e473422193ab255646bc9ed4dc78e124c0a1b2c07f06ca497c2f981ac9b8b) (ReplayFast.packedGroup 6 0xa1c141911703522cd45c4400d801a025c1b2c5b31aca146a04bc00d0dd232a404b86930a35025e006803f00120c9cbce942f0fc2372c41187350a365d4ca1d851709b6122c2768625282a01ac0c18f5500460e6440596532e39003601f800d012e206400486e90c3216b432286af0f965adc89f92652daa089c39d98cf18390b1e3228dd0812f025c15bd42f1ece00246e58e4d282a371204bc03f0c8a00341c185ad0fc2025c40594b4812f0024726803f001a06241c4832724ce50bc46092ab1ece64ac1a594a0801b06bc01f8645001a542c163812f0886111404b86971ece00241a48db5007e191430c9913103219f41b3859506ca50547488269050e3d4c8b582b71d2d0d961a4867d07260e5c444822d25ea20c46898551172e0542163c00d10321a5c30c80090fc2105c1638365101260849b78f1907d2379a1b2c009001a206420b869708860b1c2f9871307e6612c9b78ed4858f00340048819082e110c01f835b0c8a186434b8f670fc20b1c3c3880930422f3c78c803107d2559c0f942c7882e110ca85867d035e16543f096d5058e4fbc1a48ee31c6e3bca006d42f282a50bc006844500821ba2006c03f284e3d9c19386450bee50d41b287890f0e0e6445691350c4a060c0064365aa1619143f0881717323b521afd4150f6500fe3f0803f031204e408c950b301a202c1e5835f0012206420c803f031204e408c914b07e216cc6b2851b06ca372401494e91e0a113c5078aad169a47b474f435f807e53a42d685b5031204e408c913f06ca00a419380d51b92452c1af4d658d265f521b2c03f0b6a0624a74914b00121f841b28697103207cc20c9935088a08141a48d5b879635921b2c03f29d206248a58327284e07cc22283649a4f03647c380d4995345dc955403f807e349c40c8735064e32a46ed4d27807e208c68ac6930a3632a68bb86cda5561ba201fc3cb025e00fc34b8009103210642fb86cd06920c3c8e684451e0a4bf45c48e611eb23ba25c4ca231442282c3b88a0c8d9b1b3497e803f0d2e002440c8419025e106c3668ca91e0a3d9c4448a0f0ec22e22654c419239a522c97e8e35066a2e2e5be8b89a0ca3f140de8f3482a305448328dfd20be3cd42e9959c8d9b04bc405880d007e1a5c0048819083219f47b385950fc21ff40d78443088a3c144448b8b0d9a07ac0f787611ce51b3620c88891e0a36d43668b889717542cae8802d006611dc39d94788d9b30443668151299e081c7648a989713304420c8f051b6a17dc165888917120544a678a9920522d4c01c947a941f28442a88a0e82a33f9c6f48fe102a23c52556cf731fce2ab46f441d1889e3c940e84b8997162a648b595531da6043c5c441d19b6a113c6e78a991c16399c27f97a11ab504bea1a86e8807f3814a13803f1ece00247268dc4807f542c19392671ece165400487e11046393470284130f5a1fc409792fd03a2203440583e107be56ac220871f27de162cae8803e83a34bf40048e4d064e499ca178f670b2a50d40e8927f161637745c241d1a3aa5ddc58580d903a23452097c32724ce3d9c0048e4d10461fc43d684131c0a542c22194350596379c0d18f832e2e035cb8e8d27025e0d2e654834b2e01379e22191d503ea07cc06b8183322d34561308f311415337e38287150a251ece3d9839697170e4c6f38b911f892df6c2f8a41080629c25bac33b140d2cd66da8e9f1f6d2c1e8d898d11d79008ea85802294d35314c50930893c7345453447b3b15a0e4a38bc3e3082d190e583864315e10b1e20b82c70e2e0fca163c41708320d6cbbb83f324ca2cd4c8192d08013002430e8eb1058e1d648e394e3231d0b863f08d6919be51f2163c0091d6a39dc4f180091d623ae430e82c71cca20345ba880b10323b643d982e096eb461c8e6844503510b8639c87e129f235a417093fd16e90b1e0048eb50012187440c86971d72278c73b87fd0bee399440590a9058e461c8e68445168e4bf45a642c7801218744f18e65101642a440c86970d263ac405587390f662df45c58b3d29c6025c95582c696fb002430e8eb10e72278c38e87151d811e3e3c8878f16f90b8639c82e11d7e4b2c8d84ebf848e4f4c019802f27212cee59d902911123b2c60898131dba00e454c4eb79d46187274eced306e60db48054011874a004273bd50b1d3a206475f89e305c63994406880b2c3e191473b4e659d3a0024a1a87fd1d6d2d060c493c889d713ac2494303a0522d041814b6b8bb23d4a5b4d68f1d8650248a88e64968f17645b48b6b16721dc45a34e4b8092392a76ec6c31dd211847b14ebb96be3aec3614edb89b6598a75cc07d1d713b66037806b0c453b563ad880d0eb25c72767c35d07313afe74e80090fc21ff475f98110f963ada75fce9d13c63ac417182cf05ba0b5c0048ebf1d821e2475a83989d83206400487b32aae1a5c34987e11d82203404b967d231e42a460e82c7858e0e1a760c6970d260024ab78817286a42a438881f51716136c09886230306397275fce9d1032278c75882e3059e0b5c20a8ebf0f12202caff4ebf8d2e1a4c3f08ebf03063b044068443236a516460e83869d8355bca1a81f321520e1a75fc0090ffa188c9568eb69d7301e43114eb78bb254024f1ce9d0d260024758834d0a3613acb3549e193c6278275ac18f2cb65052758c0091d3a))) (q (ReplayFast.packedGroup 6 0x15040f688170ef21e1c5e74017802e003400481d1aaf608842a6810103a10886abd87590a8a498c27880b282a31374349861e82431f841cc8bd524f9005e00b813302421a4c30e413390321872090c00d0eb2005c06cd25d01ab146c27484db092611c429f40179b9600340d7851d00121f8406c867d0c32186c349881901aa16cc2da85ad06ca570c0f881f3326a013c06580cd01a2110c03f8349082e09a40908135235260341bf8f55229e0d7497a847d095a099c4448d13155a04cc00b84ff1bb104866ad820481ab0364349861b001a1d6406a81610242047c0a8851b238e16c489f983682a3372c004800d01b21a4c40c861b01aa05840188121023e0544085867d0b2a06bc3ac82210ef21914ab796d50be60f2c78281ef0692283c6dc8b5c8443036430d80d502c200c40908bce82a31d6420c84170c8a110cb94913f0e3a567a06ac0d92a1620643498dcb001a1d6400487e103e207ccc9a804f019a03442218349082e035428d91c709164fbc65b8f552ec60f2c7828a451da61d8444440d59b96002406c8819001a07cc221841703e2013c30d8619019601fc13480d106920334a8586930cfa06bc3f080d50c8a16c41e58f05148a1cec3668a0f111255a454c82b1044208940998e2c81ab002406c88190e76002406c88191b9600340f9844303e2013c06699352a161a4c33e87590fc203542e0858b23821b34ab4958b044a1b1a06ac41703e203441a4950b0b56035402083cb1e0a14ec444876102a103666e5800d0eb21f8441187ad01b20624ae1862503e65e3440587090e2a0b3488640d990461eb46e5800d0eb200243f080d9310a4acc27487352a161d448ad871f03e207cc2d583e1062e202c02040d990461eb4006875101b208a6274913a81b300346e581f3088607c406888230f5a50bc0048e4d0eb20364886835f0e123c1429f8b931b9e51d45fd40d9801a372c0f98443101607c406888230f5a542ca179415001239342ca87590fc21fc420980d52b1e38a41cc93ab20522e4c24440d583e2034402785ab27de453c020c1f1009e03343c7879504521c7a006c009001a1ecc34986971db23ae4aab8041031201fc95680d927920d3cb08813b005203541c340d98082062400687b32aae206434b93c90276550cc9a8029058d01060048041055655ec06c4041a5fa0102155c00d0f66555c34b800901b20746317913700520aaa06cc7b30d26003475c8ed92aae01040c1807f09b6146c751404181b2002400687b32aae3ae41a788190d2e1a4c33e87fd0c5e0104048927f01ae07b4b6a87891d6a0c0c8e683971e0a17640e84303882e61cc15483288083036402091af2ba24aac0208009001a1eccaab8eb9069e1a5c34983031012202c75a929304ca2e145cf8fb50ec21b547988a848607010406c8009001a1eccaab862f1d720d3c76c88190d2e1a4c18194210a36205c26d871700fe063c5c28ee9173e56e422d8dce86070b2c02080d9001200343d995570c5e3ae41a786970d263ad43fe8b85103219f4181871716750c0e5cf8ee904f230446da8e4904ca3ed472083030dce1b544e38edc967717644448abd0aa22aa2020c0d9001200343d995570d2e20640fb87171d6a62fc75c834f0d2619f43fe8041059609942ec8889157a154c59d40d9801200343d995571d720d3c34b8b3d01b220243e5880b1a4e378206ccb3d001200343d995571d720d3c40c86970d261ff42fb8b4d1d36036406a91d50eb600b475a8b47102e574418c8e9f20522daa5bac419082e0d6c22093ab07312d3659e8009001a1eccaab8eb9069e1a5c3498e5d169a2dd489b802d2ba24aac5c24b75a842146c8bb86c517092d360068ea30f652cf600687b32aae206434b8693326a07c41638e9b1d46146c26d8232802305b400849e183d655fa41bcb0b017d1ece006861c85bf2cf466f42c7b22207c2119c51b005a124a0dfc68f28f502fea5082df326d026e276809a801b0024006957b017e0624ae181bf1132022c08b81a7188a06b20dfc0bf031216d42d686e9227e570c004800d2af65e8c0f887e10d5e1f2c102835b255a189440c837f037e17dc5a68b88837f02fc0c485ad2b8616cc2da8009001a55ec0df87e1106e08cc66f82cd101607e46e48dfa846702fc2d685b5106e0624ae18009001a55ec0df935d2cde34d205fc00d001202fc31780750dd250d495596b71976574205fc6e9046602fc163869700120034abd81bf0b2a1ff495595d1005a00c489b94cb2c9e4dbc06e8e5d13c22dd471742c784661a5c004800d2af60aac01895d10d990ade1ad9184846700340048327226e00b4ae88009064e44dc014862f2af6499c155832724ce4aac97e8232855763f40f841bf8d264eb2006c00d007f1f2c374400d856e003401f8009055634540df42ab8fc20aac349881900460d6c20b42abaa161f84193942f2ea65e7440b851b2876008c245835d06b6208c7268ca904c6111c39a926d05563d5215bc7b3007e16b432282b706fe44fc37442b78f660b1c15b8819001a584401f81890b5a3d9c6e485f70dd21abc3e5943524ca06a42238b89169a0c3ca1a8a0b088d283e5568fe294174aacb5b825d0632042446042c78f6616b4163803e9063542c16647b38dd200fc05fd2ad017d113e5108a0d140e5abc5054097903216542fb941504d2) (q (ReplayFast.packedGroup 6 0x2e5e29095c497131c9466c977c96eb07b494647b38f6636ea5b5c69528412da60b881771dd92d7678681bd1f552d4e921936c969b1c4438987030a325d4cc38848b00d2026c7aa4b479cae5a5a59ec4ff09f637aa1b5c36b1da52cee2d58017062a283cae68714966b136c2a1d4752b4a150a596c21b1bea3d1a556d92b20012a667a081bb20e1283ea9e8761141d291622b90708b2758142c9443983460d8401a430588720c12507cdb72001282e3b090de89d7146c39a84eb0a2d24266898a2d080e2a8a3c7c0a90f1e22b2112c22504c122b639c82cf0e3d22260b481731e9920267e9845720b10dae74e8ed106d63b1a3d9c0ed1d511d4639c82ea8e2b3d043b08f6a8d6340c435d907e8b5b1c0c5e145ab9a7e3e6a256c10501fa5082244c30f220911f6c9089091fa6117482c411b9f521d8408d444f8b6a0b321c3ce210d1e15621b2ce090ec238921a5c68f0d8506d60da8fa503763c320dac1b5254d0c5618a8ede868f4bac31243158ec23bda181cedf0b5241da155c2d72cdd04cec9881331cb606e4786420589ba15ea0e8c75b19e105468f1819a826706cc0d88e5082473abc84241219d8a1184776411ba2563e3a067d42d324a118470e406b87e6105a00bd1431fa5003636e8a20801301ac0c480cf02a2033c0358189279200343ac80cf00d606240999557002e584400487e10bee37240a0813b0c8a00c4014811b023244fcc12958b01a614fc8ea87153022202c75c834f0241033e0358d65002e01ac0c4800d0b5a16d40678619025e202c18a87e10f2208141ad8447001208846e48e3b14161ba2067c06b031216d4006875900121f84411942f1c9a1894956978d0e121c5487a82cd270a202c1a5800d0eb201ac0c486252f1a208c38490f5002e50bc9c285b300123934110851b1b925844700406b802e01ac0d480cf0d261874067869300d600343ac87e12a16048cc4284e925661cd4b8541238556033e0358017035200240679557002e01ac75c834f02663ad4091929d08820c0c8e64123801a033c099926324b9033e00b806b0352579409180cf08824a7403a82611bdd033e035800d002e033c0918091308e1d648d79435102e562c3bc91c7179d048e006875900d6005c00480cf0352497caf2950b103219f41108dc92afe14743f08545304a46ec23d94350f96048c20d8717088249949f783cb291638d4adc8b68819f208c19387ad03a2202c06743158fc21e5489f86b083a31d643f0950b1ad2049eaf2925f012f069c8dd968880d701ac04b869303a1025e004806b001a1d6404b806b1d6d025e11080d480d7005c006875900121f8404b88190f5a0c9c09384dd310a189427492b30e6a01ac0c1950b0e3e4b3428c848b0476104c1a3978f2b1650d418a96b6868f542c4c48093054e3d54c99423b87ca0abc1569932824f005c97e823b024e002404b88191c9a005c6e486e92d6e111c18c8e5d089d08ee004800d0442025c11480972a162064a17800d282a475400482211c9a005c6e48db5064e16543fe823b25565adca3a82610056034c72e8b931c5e3b5a11dc7590fc260944c480d30e1200b4bc6958b1c65049e00680971032005c19380cf8eb2205c3c394350f5a60844568cb70a7e55b4ad24097802e0034004809705560d2411080cf1c7643c41a481630eb250d440b98250ef21e243c3804f2c6a0c2409385c1196e0d1a04bc01725fa025a06cca210dba286a04bc0171b92002400688230d26088406c84170c3617dc090823b088e50541e58a0b050e0e6c04b8cb72b1d08ee2fb800d002e3724411869301b2002411084170b2a22245c48e9f1ba504865c48e9f04c903668ea800d0012208c3498221002e37246da950b0b2a522c09080d90ef219142d8956f1cc6106c75041218eb21f849b78e912d6e60944c480d30e1200b4acf40d9a3aa002400688230d26088400b8dc92916186433e859506ca106c4058387009e048497492cf1c6a170474f916501b208ec9d5959a8243202c00b8dc9182200248ea800d10461a4c1108db52a16186433e859516ea56ac09090290b56036459a8b531b9a3aea1c3c80b08364754a458e5d0a8238d409092e886cb1d64a1a8817304232dc7ae435f88320fd2090c41907be0482132c2651fd63c6c0e38f7a84cb408c3b08fc7038e3dba0e8c133104503666da94451bc9005e004800d03a2005c099875910461a4c06c401784ca3594132869309ba002400681d1002e1d643f0950b06be6214312942f09d24acc39a806b031e146438f806509160fa420981ad1eaa00bcc84435f84ca0aae349882284cb003400b8dcb1dc609940c4811722960d7cbb482ab1af606b21afc75903da110c2a284f103590aae004800d002e074413285b30a36208c30c81171f7e0d241558c5306532ac436e8ab685572cb45d24265802e003413284e9065109960068759002e372c77187e12a160ca438484ef055643d43d682650a76562c0fb87cb14390996006801706520aac40c942f282a002472687ad0eb2372c0e885951dc615040f680d1286a205c1328787205222b46ff8f5286531d6429f854503da50d470788168557003400b950b104600245de87591b963b8c0c887e10bee1c2427782ab0a76562c0fb8c45317e1f2c20d947d0f2e19143598f05148a618c1aa92af18da4b72155c4ef0eb2) (ReplayFast.packedGroup 6 0x7a467a806f2af64fa404c8189022e452c969983e81335724abd82cf05c60b741cc980f0132165409285c7a2aa1ba2092ce1d024902666d5825b0fe6542c3bc877f2ad217d2037c01f012201bc0c4811722962d040d694b10dd101be0378595003e07a40ef8df503da06bcc208de080df007c0ef8df503d20264065825b01aa0814b73806e81ab035439a85372c661fca04cc01f03be37d470e825b09d601be28d8e21002e0c54a0b8a0b0d0616a4656401f80de37d400f80990f5a53343f982e32c49026600f940d0132007c03786111bea171cc7f8bc28b8f01bc2c484e90eaa1ba204cc01f011601bc30886132862026408b93cd229616d40d683e3081650340598e050725026600f940d013104966f78aa713c63bec38390ba813301bc308801f286237d404c81eb0bce204c6f7941681334fa40fb83e31a25007e0378df501321f7c3d694cd0fe61c0c3828709024a152403780990fbe1eb46fa94cd0fe61c1409287370e0616540d78571003e07740f0957923b653bc3e783650e224f345c99831185104962c485e328ea0b342e0401f8f6637d404c806f0f5a1fcc38294cd0fbe184430985950ae204240928117279a452c166840d0f9a1f3c2f185e7035a392c00f801706ca35141348e392d8a37546f790dc824b01bc3088df5013253343d685890b8212442b887f30e6e1c0c70f984307c6464c5c9409980de04942e380990c8612b493340998b6a1624526811703ee0f8c0d684f10c8616d49e680990b5a178c2a445c780de04942c488a503ba171c37448a580de37d4092851d035e22940f598411bcd229628e8595035e304406788a4824b01bc3088df5024a1f3467a92c707c607acabc98430969049652593cd024a153459dc51b0c85293602885e7182602643214a4b80de16546fa81af024a07740f08a4b020a1c42525c1af1bea01bc2ca812503ba078430885790e2337bc5538e271d32381c6f241259bea37bc944406f9bea01bc3e68cf523b644241f18711024a022cc21966b00ee5e7c43d41259bea01bc8ed8cf503d607843e69109168201dcbcf9753195613ac525406f968237d403b806f277a18bc17182cf04b61f7c526950b0fe600c40ad812524ce1de4b358a4b2f3e4fdc29a85f494970c5459d85a9141501be03b8e2514960634313806f00fa4d7a525ce25149636160ac85e52646189a525ce251bea096c0d781f707c6147403b8de71b0a13742bd84e92e1e292c59784129b0b13ac00b8e211b0938966fa825b16825e7c275851b13ba37bc58590dc9c4736146514e1f96164212404d841101241c270ec0fb2f39385e2a097e92499383e35786e89c171f344104e058bce07da700c7ef104537d6a858dfb1be937feaf188209bf7208441187e10f9a20343f787f1143937d609788209be31f8c98a4c138fc60f9cbd58794973b2e74609864f173536ae6d58def9bde37c4567864f158137c6326865915f937be5848ac30cca2bc2525c335149537aea05908531ba2b0a6f4d0ed1dee51847b54b3b802e2cec34194169417282c83b4bc1810e2f0206ad42101a9379e82c8fd302ee22926f2cefb04363db2452c7b31c1239ec8458fd30d0622926f0d0591dbe41c4bfa8f409b0b536423093b51c25328e73593b51be531fe8428f8f1fa63b7ca05810f01de554a527c4e92cda14fa526c08b0c5e103c0d64a4b949e292c52640c7a00e42ec84590e121ce03b40634c179b0a36241668783011a1e12067c7b30676033a38dc017170216acc3283151d5e536434797fc8e0f0dbc813439187220b3493287070e365e9a3c2c7850f061e4645691368f1b1e343c882cc954f3bdc86990b52fea3daa275c4db09d65b9a4eec31531be0d924d9d0d92176115484549af8a822a9a256c4ad2a2110ee4ee89af000a26ca04cc1170b6660140d682cd01321c1c28c442f8876305c651842f18fd305e21d8c169bbb5694a3a91209bb32a3cb718a5e9ba74ae4ac4804328e537467ee845b1fcd36ae7e19057213a11647ee4d819b561d846c04cc1998262ec560866b15c533065778afd0cbe2b3a482d0b320963bd481289051ed12cf628d8b3d185330a46604dcfab92463cabd4dcb9b96387c27d8e229b9713fc28090dc86431c0c38583209b933f443b08ffe967b2cf470b4dc59ede1d847bd4dbf9ffe13fc6f84343868a0d0c03f49ab80a207c44d54cdf9dea42cc7d38e9521c605cc08780471b7d2b965728b0931f22bba572cae531f259d2289ca23144a2884392971e8727337c16687070e32144a1c0c39307020e5a158d50b1b2635a4b2393e70045014e0298227160d00ce24893ef00660f941584dbb820a55d26dbd19f0ec52d765ae8f811e4207248034d6581f64a725aecb5d036206dc7b64d1d850a3472660ccc11979356ea8c944a9a7f1fdc3fc877931212a9e7108d15154d15d626e85749a6b041434a979c9a4f07040de8e5082634b1c0984d159d265e4cbc84d13882e105416e8398957b2af4566863b158133c607280f11cf533669de81f099773c8480381d31cd532a6c3f8b8498db3ab451c4989a4e62622622c3e308f90d1e26e8346983b03a4075908497f72fec0c7839685d30ba45824bfb872e4a6c1cd400980122f5696386e88aeb03ec2ba49d393a61eb420a4bc38d42190a5dec03109212e965658b998dba2b124e9c9d30829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422a2b4cd6d1ac206dc6d945499cea390c0e38e5486f721844b742dd942e28943278a188247046c09141219be206a2063c5411c2e151402a914e811b02343c8404188424812012ca13142e18cc50c401f803e5ebc00f80c7004a03dca154025803e031c01282dd008218442c4804f031e06bc1e581210c8a03746da85c1229a0224abd95c92c06122c18a8017006a03b4077815b1f150b761638e1c8083542c2c48040818f007cb7b80c70b56007c01285892a160104090c595003e06bc1e58367002e0c54a0b868322d5031e00f8025058e1844037d36f0af1010670088212e660dec1e54025af6a007e012940d00de04840128041003e031c16e806f024216d42d980410726190c174c7df05d20b3216fc5e703e1031e2da86110b120404c7f85072862143c06380890a7214dc3c28c170bea07bcc2040c78b6a07c42f385e529d21e3406385490e1a4cb2090c025281a007c02082df00de18443098595035e15a463f81af308204840f798f51e4211847a6456985be01bc2ca8041003e1c6a16fc025281a01bc012861131fe007ca18858929fe17043bd850f2a160b7cabd82cf2aed0b7e0f885e51ea2171a037c25b004a01bc03b80ca80df01dc9338041004a01bcae487350fe61de43bf82df095b005cbcd868f1d5e502a16fc4dd286214dcb6d862680df010400f87052f3e005c18a871b0b52282ca71979b282637aa020c823004a503400f87df0fde01bc02088210f9a0b7c1668d631b021a0c6a042df90421f3430885890fde1fc43ef85c12a160b7c854957b0eb215ba16fd50b10421f342c485c127de4a14a0681f500662034221808d05be30841678b311eed0b7e0468413225a122c7aa4041804a503400f80410196550c07a81f0808301bc3f787f10fbe0094a06801f10421f34b6a84ad2b9242a416f84e92b82529c3ac88ad0bca177c02044ad9042007c012940d01a90e1e208957a85171a0c641970080df0094a06801f09ba50c4c7f86cd09ba5d5401281010196007c03781f0819706249b38411272901be26e94310a72013cc7f85070fbe1e3cabd40258196190c012806f051616d43ef82e9059a0b763e786e88247005c5c083651c720e1c091428b90461f7c2da8e0b106101be0658cab051663c403782dd0516009400f82e90fbe550c9b3981126921f34a0b81f3130a37ba16ec0250196382c16e86af2a0a5bd458042e98efa345a16ec7df30210a2eb7980252a86007c0f840cb80de00940c4851b09b616cc313406f804a007c26e806f288208142b8806901f607c42f381150bca49dcaa185b5059a031e38787190a9101be01280cb0b6616b4037882323b6165427a81890b8a15341458e1d0a6e226c28e80d11bda09a40638b9d20ee55cc83f428b8196007c012806f0b661534c0285b50b1207c42f3839129d101be26e87df0da616d42d994cd300a382c166402585160094037801f05ba1844a208613042e037407b86430b1216543d687f30b821c0ca3a8b3523b62c2c6f78cde85bb0a2c012806f0b2a007c27a82dd24ce06bc06e8b8106ca0c5404280a1021e210c41f885910da4f0c0cd81730c5644ba16ec54d05170a2c00f802500de18442c482dd0c861eb43f9870323b60ba4239c7ad0fe61704ad2870328ea14fa174c01f00de009414582dd1bde2c2c934908285bb165427a80530ec23aba145c01f004a01bca85828b0fc21f3467a910923b6110c2b885ad13a62d349f7428b803e009403786110b120a2c2b8857b01f607d40f885e70c86542c3ef87ad0b821e546ee83df13310a2e2ca81af09ea014c097851d1c460344b39412f80a637bc93440539fa6382476f93411f1d0096037950b0b12007c1fc82dd004a014c0fd92671c02208403480f7095a5ccc3e6956f2daa1d64a5385450836453c52482e927fe376455b4109947e28b40028a2a80a7009400f806f05ba00cc2c48e011042208c2e087f12d4251d438340338a8217940f84025904204bc037803310421f342c48e010b8200940f2805280670094037801f16160b7405f806f0b12380441087cd0b8200cc01281ef00a751d4abc4033804a007c037950b0c2216240fa8e011042207441185c10f9a5b5440687f109225694595802d0e3e30840194025803e01bc16e950b0c22162428d943b284264a42d8848b004a499c410882300a601d403487cd2e0a5ccc3f8809b0a2e3d5423997ce804b01bc00f82dd0a36122c2d885892876542c0128053809e508441088230f9a5b5440b84432e661fc428b84ed01ae3d5403a841327a63e12012c6110c2616240fa809b021220843e681f108865ccc94285e502b63d540298025051601fa16ec6110b120b742b48dbb0af603ec0f885e51c0220842e095a51c6515a62b492670d9b1b3429b88210e0f1f34ab781ef2af11b360f885e52f1e208216ec2dd1c3a208406ac1f10bca1b32037c25b019601bc275851b13ba282a065c01f0196153426e975503e5032e037979f0e0e032c0f7820501aa096a383c01f2f3e1534382cd8503e10b8e2a085e503f101beb79806e85bb1374049c1050af101be00f809303e6179c0378dff1c3a20dc6d59421102d024e411806f003e1fc404982c7a6521ba2049c7df03de20843e6880d00ee0b1c0498125812a0266a85871e80df007c0f88159104238fc313401f835e37d400f81df03da) (q (ReplayFast.packedGroup 6 0xf8c16c80c722ea033c30983430891033e01182c72d4232aa063c645103e20343f080c680d70b5cbe0843f082d008e12d86130c22005c011806b009e1224aaa92810f6501ae01180172976208c1fc806b019e0f8c8a491db0895033e67a987f0f2a144a035c6430046005ca5d825b1046184c30882c700d603fc16b97c11c7a10648c6961b0c8a0d9432d406ba842476c3658b5b1432401c74c81b31f55008e00b94bb04b6184c30882c70046013c07c8b6d03560a140358d932b0a547c61c808d868661cc2d98b3a80d7005c12d86130c22008c16386432aaa03e4027802700d60b5c1a6834309da035a013c0f9061e0d24be0871901ad008e00b94bb04b6208c2c482c705be364c01180270c8a023467a92371c0a34546f885b0811b0b1c12d8823002e52ec16f8d930046009c3228db90b2a17140f5808d019e1b2c2d982cd1c42178c68a8ca4804f603c20a961f07ce48dc70293ef135d008e6c994bb0b12008c32280271c0a07dc6f8815b082e06b438cc4ed0699009e6c994210c26184438b83e305b20d3438c9743004e2072011d80f082a587c1f38e0500450b7e00b94bb03e20b7c0fa80510c86096c41186130c220b1c00b881d0fc60f7c21f97c10045207620b82d7068650848ed84488f6744143c7c34300d51e1624492e70c091e0e3ad97c128411dee0c692028c0b09941c845c1a1e201dc8f9862686cb179c30283650b811c5699e94050c4d1b2e36590010d0643b2365c6810d1e401a183c30706221c7a32ed0f1165e4cf232dc01f17090b1e00b84dd058e53d232cc1ab1ada36a46ca4549a08a0bd417c8e6e879f13041e743c989820f220e5c1cb0a9117063ca8db28b632b3c5658a91000a29e22b4c0870f1d14e623784bf09450e4e45b8392895b1a241034393948a41621c8c785304e39640de89e486cb179c2b48604862b21dc43c8861244a568c0a742dd82221dea102d2370a8104be365875e82372cdc32c8b4281b30cd417f4017aa16005a067cdb31aa235b46ae959d1b59007e00f8cba811b2c2c6f4900080df197416e40538d8a1ba200fcd2727e5005e029801700de033c00f86430306179c3ef87ad0c09005e029806f019e007c06c97dd011a007ca0b80170d06046c091c11d26a1046e32d8a1881b3060c2f3851b325216c430240cf811a007c97b8017282e1a0cbcd406f80a663cc037808d09ba060c31380d90c8501be26e80cf09ea023402998f30306137431380d90bce178400f811b281e01ba08dd4e90b6a0e42037c6e926524b1c03740d9a99a1eb42b888310409032ea6684eb0a35014e08d864302360364029801f042202343ef80cb0f5a113c3f987cd0bc61f3c38187090a7e505c5568715037a1e52065c18900ee4f24bd680cb2dce048a08dc0d900a6007c108808d023616cc2da851b07261e0c2f194591a2a293c29781331421046e12d94cd2e1e4d9a06cc0d90c860364029801f0422023400f811b0b2a18442c487ad0fe6170439b849128ea00b40598db5002e0c5438a90e506ca5b14024810d188209ec842411b80ee5b9c505831513ba16a49de811b1425036609786130c221654046801f00a613d406c988703520f8c1088017062a1c5410d98f510b6283c0dd8a9906762114a2c954f1c350366046801f0422046c06c412f811a007c108805304b65334b8792950959014e02984dd0312189c00f808d042204bcaf291af03524074973925f022e00d4a588091195104be00f808d04222d7406c4053903a023400f82110f66190c097861300a606a429c8e8f01b114e61f484dd1c3a03ec29c929d236a5944b29914d30e504be40e801f011a4b9c029c4dd00a6033e163943080a7084427a859509ba014c37493290af238749b780ce80df08442ca84dd00de04ba40ec01f011a096c3d9c81d0f6520c63f980fb2bb51ece10887b3299a15c410280fb1d1e4ca45c247b389ba084403b857b0e6a1ecc8d781a90926338cb2a8dda903b2074a6682c70ae1207610892e70f672d74012425590f2215c43b883d0f6620747668ee704aa3aaa40ec5a916591ece8509047074a3d9232dc017170206dca0b408daa160232132c7cd0fc22522090c65b1586199c578408d9042007c40e82110f66023441894352bc6184c2c485950f9a1f8470082cd024217048b0860504ca3bfc076827b0ec23514c8e8f331a4a294c78348318c261f343f08dfb1c02181474f8b471b8a37243b098f6811b5e6c03b88210f66007c108881d011a578c418865b8ca2196c560408d90461fc4bcd87e1101a20c4328865b15822b4cb7784e9011a5a82418c2031b91197632e8b090cd22bc232ec6510cba2bf240ec81d0b121ecc00f8211104238043e68121058e2084309979d1c3a4dbc3e687e10c0a38aa40ec7b3003e5e7c26e86270306063c03b82111042380441187e10f9a578c3ac87f1143a262471547b3803e03623cad86d16b6303c5b2479181c2615a3c7c0ef2b2516b626085ac8f1b391c7304439834210e23c5c28123591e160c88e4e81830394060477d82f2625227cc72709f1046608c92a28ef705acc3347558cca613a38dc0fd1ab513be27796fc8e231364c4d470d83d25272383c7870f151c160bf8d748da71d14b5d46cd835e4c12357c04930a5177e0b78d328b8f039cbfb45ad81d6277a2d5c4252ee515be8388f8f039e) (ReplayFast.packedGroup 6 0xd25e6c7b729121f525e5d5c919b12f0e39a96a296ef1ef45bb4bbf8a1a57b25c2cb8503c2068ca6283ef0f122d325c2c5ef00aa2e125c9cb931e863d3c1d29038976b2efc8424bb18ace572229ac5350ebd0bfe5d88bb517460bfc5ee45498a9241c481882fb1cf52efe83f8e7b20ee63bc7c74b9d8a4e4e0a5c2d46f17092e56345868f1fb52e4e7a183a307423cb25c8c68d199916fe08085be970b17c45a1879326252e0631589e492e350ec28b920707ed10be4b8842f18aa2fcc69b8bf896ef1ee463c4b5b8fc65c2a056cfb51639023604680ad0a812d362f7805526e52d0e3bc877f0be12cfe072852527052cf660483351a5d177e02485de80233c7c7e88fdd1f82004473440f38fa603ca59dc7610ac52cde9909171063d01c68e880708f174eac8b891928457561c3c5822a966b10a43e19233257d2cc67878f128e3f542c38f4971884625c2597d68724b92cb663d8d0696572fd4600829d17dd01c60a0813f26ce01c2578cb9117992b46a6294388e3f0a8c39b8ced1b8e1c7a561c18525152abe19a9698882318742084aad8f6e0f0c1aa84232922506250ec40f14392a9e39a88309533110ca5387892de111ce2c184728cd719ac3328661199519ae669866b1a21293e7389052949b10acbe44a4b97fa2ee2522c32d1795287659794c52375283e1df8a0e942710acb91917b247927964f28c19077e30fa507c42508c5282e1478d2085970b2c90584ba93fb10943a5930c93cb0f0c63943258eae0c924f1d36b21fd277eb5788ed1729277620991a6935f331c14e8c5a9333335414e8c5893230a4c14b8ba09313520c3b1809d09be309a4c2cd492dc125dea10851b196e471a2e4c41d0b9125c62158be692bb1e8c3cc8c908b931e642e446f3919e00922e4c3570ee21bcc37a85c9117627fa4a4c41f311d24c689a9550920b160c272893112b923b61ab83bf242122de1a996a8915b15f483a8376914b0edcbb548598b164bb241fc3b712ed20de0728f57270520c62749212886b43247ad85cd21950eb61ab8ca70759008e21a802312e1207612e94508daf103cb0e42df8dae0b7a40bcdc303e91c663c987188f67174c8614795ac1e0edca0c478f9d1a42748378f612086004607180108f0b0be417d902e8daf1b5c84a846120c914f633f853c8f0709bc13c90308ef70f0c1db8b3e8e334b441fb47179a5a1882309c6131efa3fb40e38f1c87a7627c172838b07a51c56c2a802d19f11b5e22f845d20ad196e8328e8905ee40f2229c8ed20ce114c8384659978252bcac646139ebe3c22308d0d903763db2302d1c125da00d2300c9fd12f517e62c198a6892f48bc9c14495892e125403e95628b8317e4575457795ba17f45684573947e17f451a453da10e1a347e844898f0e16e21b2c48906c90d061a08a9e89db3a9c2768fcc8a271f04277c7c314f913b63458fce89d704049de44898cfe1a0c7f640cf9546033c591441188225e6a239c7410aee18c2227c35507f65c22145c4e305151046410826486cb3fbc34690d485d31174229954d0fa90b7e6e88fd0858f0ba416f42b1858e0ac2150c2a100690c2687590050d16400216fc2df30f2400a174c67f0d061a047fe42df8d1a1a3c87442d989ca24acbb0426584ca43bc80342cd905a18c2163c67f0d063f92158cfe70d1a431a145c6a70e462642132c67f0d06401212ac0fb0ae503360668b24840b2c7454f91ff150d03e60548b0681af2adc06ac63515f1033e61d8b26819b2b84552829d1519032e3db842306aa2efc87f40c78d1e0a2a046c04f00aa150203bd1bb0a8901ae2218cf4804f55ec0fb83e303e1009620f8600804744449a540179c1e0b1c0118025004e01ac01280170046009c3d685890c221f7c16387f110421f3427787592e660b34bba958f2d421242035d4cd0f5a162430887f308e61c0c38482e90bc614fa013c02500461f7c163801700d61f348ba87592bc6604470087f119c201dc2e087152eea2ddc220830f0616009cc63841105e25b9476d947d236e0f2c1328605167a375c046406b804a008c3ef82c7002e52ec41085c10e2a0b5ca2b806a804f13a41899334804b032c01380230fbe009406387cd089e1eb42c497332b1e1844208840f1ddd032e06387cd002e0d248ae8027002e008c01280c729761eb41a496e50f0a380a013c0230fbe009406387cd089e1eb42c497332b1e4a1400b94bb0c261844163848b0e6a1e0c1589775102e145c1ef802709da3d54209834301aa111a063c023004a0b1c41094cd161637bc876402580460b1c00b94bb0b821c5416b80c70f9a46343ad88172dca38043c28024818f2084065806b89d601aa046cdb9182239046e689050d06402410386c304aa1b5c63a403380424ecc8ec4023802e096c3098611019a2db4142804f01f206ac01982c70046364c04693428047008c00b825b0c26184406680f9009e033c41180330ef60b1c06b853b0a7a031c184878e81af55b432140cf8046208c8ba801700664dfc066c023104645d400b80330ef60b1c1fc85410bca007c0378512818f03e40279405069219645bb40ad895600d2019c023058e005ca5d8033040a03440668349015a190c274834c8067005c011803301f21e2c8db86e880d71b2c7108aae8067005c03594bb00460b1c2a0803300aa135c2f1961f0e2e))) (q (ReplayFast.packedGroup 6 0x1ffc4cf89430936138c2398aeb21fe299228bcca9159228445658a3114c219c421688048937297c87f8ab6870f2b2c54890ff25c229846578a308047382c1c388190c1e17dcb25802315d22c743308b03153e62cc53681958f3e52dc54340238046183cb258513070e1a5c2fb8741032a338c57587ff1342267c4ce88a7122e232c8ef814303e607c420d80b723fa522c21f8aa1032f491c54441958046183cb258513070e06bc2fb867d004e03240ca840314b10656c6a8d08819362cc988402786761ca43a0842310020ff414984f911b6259c9cf86e708c6119c3b184e5078a2202011c60f2c96144c1c385f7004628f451f8a352e8a267c4a190ff145262cc0844023ac9617dc6578d3d004629b458e80cb153d008e61583f90bee183c30c86930d2e592c65780271a7a144c0d783871356186c3a0851714de338c4e88aeb1542008c3ff8583084606540cb948b133e267445e89171196477c2ea83d702860a6c0f880d101922a24565807f248a127424d82692d99145e69e8caf0c1e144c40c85f70a2e29940658a948a2f5d144cf894321fe37ac52e439b8e061fc4bb1839a870f2064349860f0cfa382c70b9649032217dc1c38ae90b06198428b863109c62ad439a94b30409145e330882d1346344a1c3c513070e139c57543db995e28d43a08735256652cc1fc8a9508461db41ed44e78dba2b9a1c3c1910fca16542c1866108e65d1426f84e309ce13944cf8649122e24d42ea88e509320e1c36786df09410e1e55887352566145c56283870a81385e2fb860f0d26064470586972c96009e2898e1714de2c746718aeb0e821ffc2398c49133e138c2728aa1122e2adc5658d3d23be4acc1148143004d385e7078a6d15d2180630090fe9c1f383c36e94f1133e250c87f8a6a9c1f10a4684cd092e8e267c4a190ff14b5382e57b8e07adfe2be2387c7df0c1e159c1148d630e1d38162b392c712ed1c3e2b384e930ee15149f891590e1e1c4c6dd966c896f50d4af184b685430a941504e038c42538a700c50b0a0a02626ffc0e50a46127a5efc16f021a2f7c4b74dfb8b9e17348564df5abae2a926e4d31715d5348e6e48b5c97372e6c6914cc9973633245b84ccf8cc619b46694cc98cde19845bd4b9b8cd219bc6884b57af662a923aacccf1992333c3aa86610cd22d5a5b3c6452c112d565cd8b550cbe2d9a3e2c6a70f521f12464c3ff1191330ec3d86c29737198c3338cc295672e6c5594df18fb62c7455b8a89162e0cd4271872712c137b6b1b8a9e9bd734dc52d4de98daa601a699cd33151d379e58e8a3f1bcb2a24afc8a6e9bc31c9c3998a3c9bbb4b0c51f4ddb945e297cafc8a76900b0f0c19d88048b2f2b842cb8b249baf347c5464dd5a7924ba2417cb1715122a84565882f15d5374636a8ac69b9b1624b6c4dc9a53a007a664c7551991371607d927e8897112c7d245bfaa1616fa1c6d50b07192d6ea858b5a9587542c5614dc3aa164a2a1c2d50b07090c1ea8583069b77542c79742e1aa160b826dcd50b322936d6a8598ca9b67542c99f4db1aa1655c26d6d50b1b6136aea8597328e0f542c3834da9aa1660326cad50b30210e3ea85838e9b27542c8da4065aa1601926c2d50b28ad3606a8595768627542c1894d69aa1635a21bed50b06f904f6a85813c9aeb542ca6d4d6daa164cb26b5d50b28b5358ea8594589ac3542ca2f4d5daa164d4a6add50b27dd3546a8593f69a93542c8b44981aa1626026a2c43f253e46549698d6a97bb19141ad8bdc9a8311bc2514d3993fe2a1a397c7250e5e2ad2699ca77000a2ada696c429151534963db87c3151128566828a15144901de3ac80768e3b1d64a1a9729196e1c74ae040c3928e030a691cd390cc6348a2eec7750bb902d6b1280b499c7349457c4a1599c628543308a1694d353145344d27b1461f520afc9ff2fe64c5a05ad5c9016602d41c8802900e6057a664ccc90cde2d6204bd5e5012d34963308aea9a2f1eec1df814b2dd60ec268ac42713fd344eb768a869a1329fc683c66114f934166718aef0cc62bf2671c6690cde2b8a670c8112915337e213911299b359146834c63ac8a318a66bc5d915bd33562ec8adc999b2b842cbc5971519331e1df8b1c99771f3ca70965d291932b62118a7489df466c40384ee995759146844a0d8082108c50647a38f464aea55fd19923721f0c54246718ce219bc55f4ca98e821d345644ca78bb22b823c6c78d173e116c7744b3b899e2cea556c3fb155911ce330847294271d3c509453d8bee14f2652c4ff1949032e1fd80ca84df05b41374c838e8a320a5bbc3fd2c7d25ce3db8b7687d31a54a36423b87d208ea366c5c50d990f063de83c08f9305e491646af8b9a1aba3e2c7c912e517763e285dc994b03ac88349ab809e26aa137c26f327d320e20f917e98ff2adc2408b0e98f7183c92e4c79821a557263ad5f3103531ce03e8cd698b3041c26e81aa98ab288c1ff8a0c98832b6c5868481156930fe085816098772c441ff8a9a98734eac7678260982f1a3485845afa85e505460b438d8b5e0e32613d1c10b7930860c7942f07a11e0e3c198e69833091c1724c17a85e0c9c1a7880898273f5c1d28fba97fb53345fe4c0fa1921a2c8624c09963a341457f4bfd8f5a4a925fcc01700112fce081980297cf456425a4bdda4f60fda534ca690346) (q (ReplayFast.packedGroup 6 0x35442ba46b5983a021430cc4ff274602821eec5950b8a42242d1907707ba550c7a0908b0d3e1a6c2f795d3177e3e3c70484538c5602144a843dd835e0f749878f4087bb06947e995d31f1e07248454267811e3e3a0a9c5cd17bd023e047813f8d06422a047c13f0f92099c0d28453141219140a98edf011e25648a393cd07ba06942298267141204fc0a98edf011e342c511906712b228447938207210a101c0738c55140e382489c84ea88a704fc13387c92f36422c0a98edf022e34a4047968d12b2451c9e6860f321e3d040b5845303da39ec4d583dd90f222149c086b52021054e0fd979b0d42422c0a9817102521f2426e813f031e099c0d2864513a6643c7a083dd0256174c42b907f10f2081c4d586191cf614dcc898eb893a719146c485c507ba3d04c1e85e10bce41c452394b48f93422434681fb07251dee844868d034a07ec0f4869f1cf603843e4461981de0384842889b1cf50e4e34f979a84cf0d9c0a9c3cb027f06940fd905902ee0e4c0a9836704ce07b40f58e7b1e82422c4d5887710c211f41db83e32a9661a44e98edf021604fa133c15320b206943bd4153872607ec23e92e7072607ec23e83e320b205dc0d281ed03d639ec7a0908b01c226ac341887710f2218442b812b1dbe28849638267150240ac0a9869f0a3a149c2e28b410c3212e483f4267a58e508c0f58f4107c60e94818943904cd2886424844905e2476462e8e08834b06947a081bd211506960d7908b038206dc0e18e7b1f1e41c408e9297012207ec62281a4942305ac0b88f41261e3b7a506d08b0cfe5e6a4f1c1171387022c44c92d3035926ae34187908abb42d470990a70aba3a1a4bac9751d0a42cc29190ac92eb25d473f85211d0125d62928b4e926f37ec7a445ada166384474285ad21590db685b836d1df115ae011881922121a7c34d8787285206142b5813900622ff249ac40330be29c2469c5a50c0d0c6e292831a916b0cec63648ad96562c72402cd6b10811f5e16281628f4b1354955443387fe5df44ca898d132e229c88f88e308651db62e481248e1f61ec1e284648de7137434986268de304342d4812c8ddf35ac0b246718b121eb46d54649883e2d4c012461b880657dc45a89c2887b13e421e43d9a23e064c21083d921f918061ff82971a761d9c3b591a10de517565478ab72d5e29da2e3c8192845145e19d8a2e89370d541fd84230e820edcb078b79166a236cbac443d8e821ca41fe829316ee0cec970948f08c61d8c2338275099e05dc2e34437819617dc1aa83fb19a222cc3cf83c3115a33721edc7990f6e4aea0a3c43d0f861f5c3d28353080a0edc1ed8437258a496c3f586ef0de2466459a899f134a051c45988bd12ea238c9cb83772f1244641398219046a167c9db95dc886f10f43e18993131a265c45e90f711c64cbc99381bd22310f6e1db84050f4a32cc23186ef293223720e3c3fd038d0e1ec5890f9038d0ca60f0968a8517232c415988d004904961ff829723ee447c46d88cd128622f41ab841f141e1e643b883bf053a0f0419983311722119206dd2d5024a036a0e3c2032d59065658b8a85053a2b62064c421040662aa05acb090c6a2bf2013ccc917362e3a011c7ad00461fcc39b87f70c1e009c0048af715d22c7451e8b0d0f761e6c053c6a70b061f6c1fc80a7153e103453694a9150d029e2c19127150d009e3d680230fe61cdc3fb94cd0c1e5924013840d040a029c36e8a39156213e454d40a7963a2bac51f8ab7161e2be455082930515009e2fb80230f5a1fcc39b860f0baa59246f38e0f15ee2ba453686610329008e30786930d2e206401185d5004e2854b2483f918564acc2fb80a7163a2be45758a21156e160cba280b509c6267c6df8473122e4ac2053c3f918564acc2fb8387133e250c87f80a7143e2ad458680b50f360ba46df40a787f230ac95986dd15ce2bcc51c8a6b15620ff406484e3032211ca013c60f1032008c0538191142a17542fb867d004e34f4c59832915de2c945908afd144a290c539833b21fe0f0c4bd8987122a238c8ef81c708c50ca619483db15ee285c3008af887b7379c1c3899f134a245c4a188e321fe29b45328a090676160c21692b108cd0e1eba392c3143d0ca65038a3f1452278c6ee4027832217542fb8e0b07b637d4506919b133e250c0138aa121fe032452e40278326288401390ff140e32bc50440a78046206434b86930c1e19f450a832903523dfc7ce8e0b014e32bc1c383db086e2bbc5528abb144a290c2c18421244110de65785d5141a466c4ce88cb086e03245504437886e4b8450343db9642287c21b8a9e870f19f430786931032008c50a85f7065206a434b8f7f1f3a382c05385d50e1e0e1c5908a1f153e32a44694387acce175450687412332267c4ce894311960e1c272847307b5029e7d387e50bee104c24d82b301de165427a8649126e244442280a71bc60b5c59d8f8c865317dc30786931032008c30c8d3d06521cd438794b30a2e2c8450f8b1d14da32a4216879f07862f3228bca150baa599c3a085170ffe267c4a1867121fe2be430d8aea8ce3299c532861b89ca11ca194cd3d142a186cc5991af2c4a12446e583291569186e50a849b15ee285c57e8af9146e1806533842d0e82201224dc5d509362c845748b1d0c0229b22eac5132e6e2bba24dd6670e82) (ReplayFast.packedGroup 6 0x179c2f094b50c8a449476f8173290d023e028816700323d0404783031fa5023e04785c500323d0408e805100c636240bb817114221dec82c8edf027b183c04bc5e70bc204f2047c0191e8257640478fd280a301447e9826700a23f4c0d280191e8219f404b908b0c5608041d48e7b08ee07bc838815501a2123c28a887710da214c0ce8beb0cf1055623b867d00a23f4c0d283dd2112422c10083a91cf618ac0aa85c50c1e19d4662893d133221bc0ce448f9fa6039c5d88e0888ef01447e981a5211618ac50b43a981c2125c3c84201a11618ac0288fd3034a285c28e83dd2112025c845862b09ba014400c8f41030636246c38d83040207bc07d907108ee055430785e70bc2056c67a8809076a453409e86b129ee40c476f8c6f1a6225cc67783a90f3a1f542cf938a82ab00647a083dd2112014404b908b0c5611dc0f7907101f613740c1816100520554a11981710124534358958918de5f14672447783de60ca100c51d07ba422484580191e8239ec293978b20fd025e350805187ba422400c8f410d2a421484584770bca41fc290805103ba078c0f282e327be3e3a028c3dd21121a54842908b00323d0423b85e520fe1484260804d0c2a014433e848f0c563e3cc4080971dbe2b5401c8e7b19e215d42ad8913121a09a4912824f04023822247c3dd211200647a0848f281e3e3a04bc11d00a2150407b9529012d123e1ee90890d2a421484580191e8211dc2f2907f0a42130430a860f0b8a060c2b4927516b224fcc3b88e51c2a123a2b4c19100323d041ee908908ee179483f85e10c2a179c30785c521161a54842867d1b1215bc0e694691cf652d407b8645224a3b7ca2690772c7a38249d095332ada002a23bc3dd2112422c34a908500323d04aec8f8f0c5615a476f810f08ee06bc0f18e7b19e2021c2928609afae02f22b4c01929a63d021eec0191e8215a476f94d30ad23b7c31485f707ba171433e86090cb31344303460980323d04c408f8f21162474987885310da171431580191e8219f40d781e5033a19dc21190708ad317dc34f856900323d0433e908b09a218242e2955f1f1e04740ee92968c1300647a095d91f1e4df4087862b10aa21b4a4f81af03c6066c0438e7a8ad315a49be8f8f0c5200640a88f408aeb13d427f88d88ad341642d2867d10be249c9e34515834a081a247d5ef091e41da241c1710ad111de00c935b1e810c0e0ee910e82a304740ee92e48033054400c83030d350c76016847710f50c0e1818edf030a0c747c781110032421433e908b039218ac35a8e0901fa120c83f84d7118215d428a85c50cb21824ae446599f1e18ac73d8cf10cb1182626b915f011221ec2d994de8aeb03f48428d890a3a149473d80892b92358cabd953503ce0a7c40e916124e2182228ac1c9022249d449f894110ca2444427814f00c6016cac6855b1cf613d4ae444838392044426085210ba649d449f894110ca24446ff814f1cf6016c9ea95c886070c747c78019210a422c0e4830320fe14842e9927526ea25ba181c48302520c0c2ca94e2890705a418e8f8f022204b442f89390032421433e908b27ae191c2e984f509f641fca3a9076863b0064842831d20ee145473d8cf109061c4c76f908b0d3654c483f857522ed1c4e18e907700321c4a241c019063a41dc2418edf0e274f3434d44838032421428a8e7b09060c7483b8d8902d204343578e092e82142428885452f2a1a6c38984d308e235742bac60f29c514562418019210a19f46c480f703be36c456a8e090a3a44a460e8edf02d2043428a907f098214ee27f855b2d3e04b228ac1df003236246d88ad5063a41dc29d908b0a2a51d44348e051429145618e907709a6006428a95ec89070c7483b80191b121654ae98edf0b4a422426d848303be36c4a5f8ad50eba002c274851530ed120e2ca95d31dbe422c00c90851cf633c4a98907f0b2a0c74a719076863b11fc2ba83030aea3b7c00c90850cfa36244a8831d1b624544704431d803242144a8831d098e19f473d8cf10ab6243c48588eb1092120c00a80bd03a6422a4a8c51d15aa39ec292908a8d5f4f141004575a116574c2ca8019210a0c74263867d0f9239ec67881d30a4a571a18ec4f509fa236200cc67d020a1a54845908902de173435790770b46132418e95251dbe3e3c2ba848d00324b6427a850111b35d0470446afa1161a54844867d0d5e3b7c268831c8d5f236423881430d5e5fc467c87cf23a2538a357d08b0d2a42242e6816f1cf61abc7c7862b13591abe46c8105030a646413486952112422cae9859512a2382401b80df09a21aba4a8c50d2e8123668458695211217340b781050cfa41fc261831d1dbe15d446c95d30f92165473d848d0c0e149c00c97a91239236684586952112050c2f785cd28ca3e3a3e4c11703be4d3a2bac1af22510c762e685a518f105467e981a50d3e1a840478150862f11c467c41519f1e04447e9908b0c560c5c7048f39010a054218bcf8f211618ac7e981431b1215d43e48567062e2dec0048754862f07cc0f89535062e0c746a847c99fa63e3c84584dd0cfa18acb5c851d0f9261ac32c907f0a6e39ea3e4c11102d6038473d981520fe174cbf180152ffd15d6845816b0cfa36242e282dd1a1a4ea4431886b1cf6020443788d9033a19d433b851d084605548388317063a)))) (q (q (ReplayFast.packedGroup 6 0x55bc20d86492df61d642f982ff0fc2588ca45873509d2026428c83f9256628b414e96208a331b5419a8745077e0a344768463153a5aec47042ff947e1464b7d956f08361d6417f9623162e1ed492388cf2d7a295a28cc2ff0f962c5a17fc2ff147e0ff43da42ff8c921d64a8887350fc213a404c92cd0d72588c39f82ff17465b94068851922410bfe35c82f1066a1094129834917c60bfc221902c8e7f1cfc3dac6490eb2544439a87e109d202649668bc3160a588c550833b2e0a36b42218aeb0692295c57c84250c9641ba39fc7290eb2192439a87e109d2026439f828d2c460cec8fb80d9119e295c4a280d123124cd228cccb70a31145e31a85168ef722d482a476d98c230048fd8cfc8e1f33a42e48c608c931924059870f2dca2c745438b1f153e1724574470f8c922c7c0598649153e19243878a8723f62c323b3c76d16391c3e52a86498ef600942ca96590e1e06bca11844501a2208cb5a867d0ece10740af9862804b1d643879659004a06bc3fe877b28461114b7288230c92591433e841d02be33fc6758d1b19e51dee3ac870f2cb2522c012c33500491c76274871c82bf0d5c1ff87250f32172437a92af117625f4373815e8ecf50d443d8a888c931ff4add964518c61b545f496bf18bd00961ff87250fba1d1414b841f0ef61fac3b3876b0c92009405b88cf128a1c04b7084df23491dee14b87450fba26544c688a7128a447c6be96e10ee602dc2a596a68e770ffc90884630ed660bc46e47318daa340a397c6451eaa52d238ec73901311c4e3ac844522351ac61478335114e1b4c358470f81666022199cc910dba3232198d401116e264a0f9c64b192d02ce22195bb294e1ed43c387890ef21d64a1a9705035e07cc38988230cfa02cc6c992db24ba1cbcc3183f90f3232e44c989971286238c0fb93170bee0cc4a14871d291653a4b9d4331a62e0efc5078425066a0cc419984650e1e13444e689c90d8507de53f863d14ed02ce22195bb10461c4ca53878903e657fc0d1875930be10648e683ef29160d243858731016607dc4348dfd20b613fc2128a768e63544431796a28b835d9c2e041f3a94e1e1c3bc8759088656eca1a97050ffa208c39881f30e3a1764a81471dab761a642dc85bd0e3a32dc3e485408e631d64b82877b0e26002457b85338c7a2ad20fbd48b0e62618c4348cb9132a265c4a288e32dc2283c54341f3888656ec411869d0ef615b49698d4506921d64b828713291607dc29994a70f0e1de4a1a925d30c616f4a6981f310d21cec5ad881d084a226e543887b8daa2a12434cbf10c7a2aca40ed05b0dd2101c5ec4805950e200636e8a8283ef529c22187592e0a07dca69942924b91dee22192d32b7650d43ac97051046159c11089768e27110c6a346b5930a55aa358c9fd153919ee3a184e10aa214b233bc7250c010b3627282cc87b31d04394833b052620041fe8b7712ce2622166c3ff03260f64210898d12f25df446887690599180e2f78b430b12180c95446299fbe3e640db90ba8b3f0f2c7ee45759bce2c92062c57109b215e4a7a80c50c0915be213841d169515a631a8ab48ab7481c2a3c9c513ae1b744e745158692014224bc0d1087e605ca628a69095636f2247c3cb1e6d122620692d688ef4b949ad87cd1ad510f640285e725f910de3db843687bb108c21e43a589c611ca04bc115012e05821a5c77909110c6ec72812c860713041a542dd88b60142133d8bd2afa2bf43338ace827f0e2ca67413d80964a42028c13f1fa60064028408fa8aa4e0a034c877040d013ea1b82dc8033013c7e9801904cd011682e867a8033422c0278fd30032011202ac3a502d64e22027d08b011e3d0409e848f2112063424b8f8f00aa39ec02780f71136230403f908520fe136c2e99077043a239449f83dc80ab123c844818d011e3d0409e801900aa174c83f88c1020a145202ac0b7092e123c84481af00aa137426d84d7176901560478f41092e3e3c2479089027a0154127854d1c120c6c8424055892e023c7a08f8f022206bc00c805500d241fc293830310ce11dca1590588607213c47c95d50a8e60047049085060641da24bc019092e145684286812f35125e0f0907103be39ec2479089031a023c7a0813d020a1374c28807f20620c7c17d89e8891f0064506413d827a04fe09f80192f3504f609e8fd288ef023c7a0816d035e053c2e9908a87bb06bc93a907f0a42422a181c01929fd08060bc84d10d0e1b0a09ec0190951023e00c808f1cf605fc0288217211606bc07e81051c12462c842408f82fe5562028c211003300647a0805102ce04f484481751dbe04540b080191e82014409e908902f23f4c0bd905902ea3b7c08a97e7027a00647a08051211205ec82c808f1f1e422c31581751dbe41c467a94e90712055698598b6827b014400c8f411b1205547e9817702e2416476f8115027a01440aa8fd300323d040b88edf022a059c0b04155811e3e3c028805b00323d0434a9085211618ac0aa81af03c6079473d907119ee14949c181a5909621bc885819c82ab023c7c7908b0c561a54842805100c6059c00c8f410cfa05542b781a50b8a183c2f2907f0a4219d45ac893f30ee239470a95ef214641da0d2c05102ce00640b18f4082ab014400c8f4128d20554b08949f1dbe05cc82c415580a200647a08d890c1e) (q (ReplayFast.packedGroup 6 0x4acc029979b18560cd46ed8bd30c6a259c96f8a7e80a71dec95987ad004616e487a8d7928ea1c0c3c4805293cb13a46d6479d8f3a1e7c3cd8c2c93af51d495c4775884e052c68a87751a2d274e36886d51939273ec698aa2939b584497e816502c616ec018807b09212716b7285890c1e1f348f28340935b078c34e4515867614524d5ca6f18922a82167c2cf28751ed6011936680e353a403845c181521ed22bbd79b0b8215da4ccd4f123722c5a4c8c0230c4126165cf833514a11b8e642972118451b364fc89fb186233f40658c8e8b27164c868436d86da431a117c3bf0d99032e3cd87b708460fec1aa83c3155a032c925939d292226140bc88db045e118c07686e328650a2e1ff828a838f10840e34989a5a65e124c2c35508460fecbc08c3492f3047401a49778c1e25ce6218adc92e3183c56e86dd15ad25b60c1883092c31034aa0495185465a2c88b852f29810b8603282e0927b0cd4028472fa3ba522a2a3c5470e5d03162a380c4892f151c24b42a18a8e0a8203bc54700ed24c62a38c58921f151c5ee490d8a8e309a485c54712e123b62a38a1c91c3151c8de47198a8e1c6246cc54722c518162a3860481f3151c07c43438a8e0d0a11dc547047510e62a3843891a3151c58348b58a8e36d215dc547057521a62a391d69063151c900481d8a8e4e6a127c547049d04de2a38136902f151c7aa41ab8a8e06aa3e3c54726651ed62a3946a8f4b151c968477b8a8e4b3a39fc54722391cce2a3927888f7151c23d46c18a8e488a358c54712d919762a391c0806b151c01a407f8a8e01fa2d5c5ab1f72304a2d5cb311e2d164e3478fee89e30a7cae78d8509e224c22bdc5fd210d15969c38ff08a7b36a41cb45318e8236da1ecc73507b114661ff8799066a2e221bec2f700a107e60fc907c869f1d0c5f04341a85216eca3a85ec801b286c0068a1e854f20649634225ad223cac0de81b11f2d07e673c8523210507d61df83b714dd07ceb1181f90c922c7411281f503e6104c3de8a3d15ee2a7c3bb8b0d0fb60d5c92386710d4e1e6c466976f15d107ce11281f30c921cd40fc9623106210346638a6d14aa28f41a9861b161907d611281f30c921cd427481f92c461d6415381f52e0a10345ad8c090c3a0f2c6638f9515ee18ac85b42a78eb2471ca71966883eb07e458e9623077e08941fc87bd03ea578cb72841b165614f423188df11ba250c465979924aa323a0fac64903e61d64a8881f92c460a9cb7d80d1266a1f2c0fa42a78c3a302458e8aff077e0d2429e90552856089a112c1f30c924acc3ac81f9163a588c11296e52e0a14f42d58a3c844b07cc324822525661d6427487e10e6a02640fc8b1d2c46302430e82a7286a1f2c222844306925fb429e83bf0b2641541e5837d0eee0e3a153c64903e64acc112861d03f2302458e8aff0682431c15380d103ea4cd2153c34920c62acc32582a6868307cc32487590e6a07e488687790c8a17cc1a042259032469a0f9c6490a3208941fc81f3103234fa0f9d62303f214641128b1d077e0d242b2834f0a6250d422181f307fa28f20f9cb1d192a32642fe81f320ae30848434531ac4607e428c8b1d077e0d3c29884430af616ae8d18a9e8af72e845d987c717b514c6b1181f90a320d242b2834f163a0efc2988a5518423cda298cae914aa5e6c2fe842520d914662b286492df6171c3e5853123ea1462112c1f90af60894a1a8443153d08960fc962315ee089455a457bac4610741a781f9163a26441df96b28acb0d3c0fc96232dca2c742b281f92bc6106c3ac97052dca0d3cb118bf5192e2ecc643828f0fb6138c3998961300d15961df91a317421f1c9948bda869f07e4b11834f258e508c5258ab3044b138c3ed8224869f192419581f9103214c41a7453d963a2cac1968bb3053a2f12298c44501a23924639973e869f292c5eb863515650ac61968a3c854f29146024225962a522c51e8de10b5507e611296e52bc6106c3ac9705054e588c99481f92915089611282b10a8212643ac93f10c921ba4a1a844506924b1c40c841b0f96002415396232f360b1c0fd834f0c8a44341fc8b8d0a622aac2ab82ff85fe420a298ca490e8a2abc47088df128a5af448b8bd317764e3c5db434f86922e341a7868b0cfe420a158c2250c921ba4a1a92c7103200240f382c72f35089e29e90870d063f3a112c649054e1ba496388190aca041403a9435088a110c3e580090eb21f8436392ab2756089413085310d82089c3f88b672f363c1415845658f4a15ea28cc0d1088a5cfca6e8e52869f0f2c843905513ca18d43258aaa85ff19fc84041f99bda07e46f696af0daa28ea0fcc2971be22be20fac56509d211140688aa72efe610c0fa81f90952487a153c6490a321de494187cd0e6a1d64a8884e90fc21fcc40582a70cba36e41a784a9102d0a9e32487590e6a1f84274809905fe588c28c87cd0f961de494186b100121cfc3da87f3101620741df948b01a20a9c18f94d50ef52076bb385fd0daa339a3dac77909d22164bbf8a508e7f1de4941979a8d63588c32487592a220bfc28c82f106921f34004877925060efc19a842500a2202c827906f20da5e6ca1586871f8d1466b1182ff0f7a1d6432487350fc213a404c85f3221255bcb7d881908361cfc1df96af2916146435883f913064accbcc8a928e7f) (ReplayFast.packedGroup 6 0x101c1da838706b116860ed830b1645161e0ed830b151610b43a08807133a20ac4d0894f113e1ca419d87c10cde14c426784072802496c2338463311207f40ff827d078e23144a386bd23c10ed620387a286b310b43a088071342227c394833b0f8219bc29884cf0616101c95d846708c662243b4876b03fa07fc13e8359136245ca1acc807133e22f43e08f75076648520edc1db0c8a161a0edc30b085a1d0412f8513233226844a289d5113e267446583dd15421ca419d8aeb0cde14c426789a310ea267c45e81af0ffa1ba458786e103b6100c537835b06b20bc42268d7a86b30fe435c89d129160aa41fa8a890322337c0a5845d03fa0cbe0ff835883b70c2c58786e1085a1d0412f8513233226844a289d5113e267446583dd15421ca419d8aeb0cde14c426789a310ea2744233846303fa07fc1da8829106a2124463858706ce0d6c206839531660f1caa0822d0322052c55b832f057a076c2a893ae8b0f0c2c6f2451f8e82237446d882b21ee1d949624387885a0e1a12fc25f0616147c5659329162d147e35c86e8860310a4544425f86160acc3a087d904be522c1a4842b06022684b188a8886030a3c394833b114e251418091970a3e14946bf90fa84bf0c2c394833b05661d043fe825f001a4b244d08945232e1fd41a7854b0b0a15d455b8b050c8a2be44b0830b06760acc3fe881b2da201444b8964d0d49097e12f858586161d04550974f1511097e18582b304be16143678b0e8b0b0c2c58b425f887e605c3e792b92c3612bc12f80350346243c6f3456b94fa5d1453f43d9ac620c2c54443a592ce43dca45972b0f820c82185c30b0dba0e92185c6d506760acc3fe881b0a2a0144878856b07b210a41df982b2d82427c1fc8407126a10fc185830f16324ba400690ab2c36534cbaf456b85662424c6a8cad07b62a2a1ecc33b0ffa206c02882b30ad60f6449a841923d202dc84b456b88362a2c20383da87b30acc3fe881b0a2a0aa436a87290e820fccb0b83f915162a141ed860d2e2a605c0d18a7f1976341a1d2c3a5153613e41ec8ab0874b0cec1d28a6b2bf22a0a1d2c7b70e8252ccc598d7b0e6a064420d8ab123321ba44d089450fea2b149948ae7074a2bca2b4d37b046d06fe07781be89db072431584ec8ab7169410d44ed821e0214075861889c7377c6e081b91be5123e6e185ba87cb33049138a1487bf1d646c940c983260322190d63114f90c7e206966085e7162430194e906810bbea8e824685334d9ca9386a484a32294546423b883a0edca7d42138cc65d420e5cae10c722aea05ac2510ddd02b601198b30b2a00643d687df228a072cb2f821325661cd442c928307f24d6c14c91cf047602b46ae9877001a072c3aa935b03f6008c05a8f4b24b224dc57742998b2a0064c5991450396084c3d687352a5a4a0c27a965f004619f43ef8ac3030a5f7c3c4834b041a2f0ca1d80ad01ee36ec3aa80b50b59084e2ca80192cbe62cc3d680230fbe084c561818502722ef41a542138b2a0064011965f0e2d072e3d6802323564aa4a7497df0c0617bc5e19474815b1eb46bc8d3d316602b415481cb088215d20e5c7ad0fbe1c641fb8213132102b669e98b30aea34f405683490f5a0034c598a6f0fbe15ac23b935903960f7c3388b0f15f22a243e28aea84a34bf49879428849302dc11240c5a9d2179ca1440bf8b1a0d8ca5a40b783ea2a2405ac1f50786296a053c0b5157500664b980530032486c053844318562c84a458335069262cc5218a8d14e60edc20182ee814f1fec00cc01915ee2c842218719081a2a1c2078a3d14da2c743cf87bd016e1c0cb828b0d014e2ba205bcb1d0f5a1f7c8c0979b2a2a1d4c89f83e50132156c2b44019881a103c00c8443087e29cc5218a8d29160d4c1db861b1625006600c80b72c5e1e24c0b97770e32103420787ad0fbe07cc3ad85c7268a0f2c5fc87f10b7a16e443481391586031458590f1017d02de206840f2c8615d200cc0b7081a522c147840f2ce60d2439482490032152c1e5874504a229fc52d8a8914f21f6c1e184e51ae61d8a128c42503ea413a124c1f30491006638c840d0f5a0064128979b05322fe42de84ed29d2509425481851bed0a66546931d159d094640c82498796307c79b8a8c84271e2456140b7881a103c5148a4314560edc05b948b069259cc24740b7881a103c51487ad0e3228ac1db81f314625ddc3ad85c72dca605c1e5979b17f215cc2aa85b9018a42c2029d8b300a60fe42078249053210fc1798a37145228ac12884290f8658c419589a1133e465448388bd1462491433284e504960c8418f80b72af619ec1098ddb0a96242a179c2493166103c1fc87fd0aea1b74c6a8a828533092420798b329160fe4b3982510532296cc6a8a6e85331ff464d857484a31d045148cb314550926c598af7081e28f453687d9150e10a41db877b14aa10fc1e58d8f1f2618b4315895b133e4c9458e4053b16606bc90d8053149a25cc52a944f25661eb487a8c2b1af21c841a4824906a2094460d8baf18ee0cb42d042518e9e1f643e191bf1342267c4d288bd11c60ecc41f8bd11756279c5dc8a39076e491499784e30d4e60b412887010b0a160c2c382f3053211a441388632a2520fe8df89a10e9e0a3c3bd8c3d188e30943538d208ef71f0c41f4053a436522cc59874112e6))) (q (ReplayFast.packedGroup 6 0x190a109c305029619b424e85dc81ab097c5d2809d01aa084c27a86d530c5084e10982fd163218f457a42fd8f961d4ca1a931b0be6106ca45800d017213843a183352936259c450890105fa4ad429542138cfa1654270872709ea273c18f948b0eb60c843e596d5138a0034bf5866d257a22fc48c892d132a084c1cf83ff070d0e7e591877515150e1e8818af886432c5c58c8a850f320ffc20e83570dea4abcbad815e863f1d0c18f8b170a322c6218fc7cb0ea650d420d8335052e1f7427087430e4e1fd43698969119e0f343538c3b0ee50a4634d869f17525f920cbc7fd19a9035604e84f524b902760cb809d01aa1b7414842f3adca522a148c29115e60a6e31a979a85232064ac0829a81ab02740cb80d510322be4ac0863915b902760cb8ba504be0bcc592809d15ba30ac17f409d961e1a9c59287d909c21d0c39384810522140c04e80a1045228fc4d08737128a1c043b1828d2da50bfe0508a3e85230a4447f42f3832e590c179961d01420d620cbc1970f5a0bfc56e863915f10bfe0cb82f38f5a0a6e36e8ad70c722bca147cae1014228ca0cbcba504be13d401f85712f36065c1478bf905360bfc657863f0c6a0bccbf585fd28fd0bce27a82f315a50bfe502979a85370a3c5fc979b05660cec16384a9292a0bfa147d6430ffa028441086dd070d065e01f80d581aa5e6a01fc3f9174a13843a1831f05362c94b2587f315f21cdc58787db147e1a9c19d819715421034537872d051e00fc6704197ad2a233c0cb429b8cfa138439380a1045228fc4d08caf0dae25145378aa129361fd4a41833d067e0a6c37484230452267c45e86b91a4a2a24bc4932f09361e5412b816b112a081a18fc3f9174a1d0c18f83d5064208a400289a1133e251445987f5067a0cfc37389b1073e32bc52d87b70f3e0f0c1aa8aad2e4231245298376873f028408443878fe61cdc51c4321ac961fcc39b832106b31b7451c4321ad5e200218fc31f0d66592c3f987370586145436e91dd16250c7e05082c38dba2a6c36b8a38858310348a58018857f064400c42bd946e028457e42958c962b02148d0f7045109be0cf940084bf154456585511731067e4c6882b21ee067a114c19f119658c40508a2b045229d412f948b051655ac5458caf14b5097e3a09631045229d421191990a262afc1378a79103a097a137d631045229d4211829084530284b188a2b033e20ac8d98229291609bc53c92c9001a10fc53f92d32cca13943328a5b0ede18c4a0081912cee2a2a137c229291658c40508a2b033e20ac3a0826f157e106cb8a92d3302e296c47694011a5909be114948b2c6215ac3a0881d0579067e0cf948b04533494b95419fac62067c2b580a1145608a44b489030e8209bc3df8a85052a0af6006962714fd0a563a0881d14fe29e427286650a521264a46426f8fc61d048cc87ff08365c54c0b8a7f0cca29e46c2919511da0cac65f8762833f067c1374291a39629fa0cfc359114658c43a08cad033e589c006899914ea46dc40e824b1906522a114c2292c6232b4a788a8884df58c40cf826f2c62199453c426f995a5b2a114c2290e82097e0069627033d08a6b188741033e494c53e854b2c62067c4a68d252e565994a458a79103a034494f8a852d4a15020cfd63114fd0286050899d07b102860ed822904de1f04160825f0ad608a441592c50ed2101c44e988924b650040ed826f0f820b04185872906761d044d0899f134a251448b88e3232e26c4050819f08d648343308a7e833f08a43a089a1128a465c2a587e50ffa07ec347979b10361a82050c29100ba09dc13e82bf057a11ac14a84ff0142067c7934291899e06fc23583c711862314463888523c2616c3d882bd052208da160c40706761d0421492bf2b6260ac28f89a1133e1dac13e83bd08ce227c4a288bd076662240df919684df08a420381db04be0cec3a089c1137e09bc8cb8a7d085260ac28f827d077a06fc233426f84be259c87b83208453097c114830b15d508a61c3826f2f36258c4d0899d113e251446582c10452276c1ee8aa284535e6c394833b0f821954298855712c6268444f8945133a232c18f8555073e152c1d287350fbe13a439483f90452027416192e3051a522c3ae8098874b5e6c394833b0f821954298855712c6268444f8945133a232c18f87350ffa5db218fca8f136e0f72160c26f05661ff416081db04de5e6c394833b0f82195429885570aaa003415987fd074a034494f9195050243c441d916f063e207c3478ca2863f2a9c18f8dda874b09bcbcd872906761f0432a85310aaa2c2c566873529662984afc8a78873f26e41ee8a908583208428a426f870e076c12f830b0e8219f41da948b074a465c57c874108561f04b9589a1114e47f4072889f0582267c48b84cf133a284c138804b067619842c183f3080611cc234920d23c2231449183c704de25941cf85d7189a4f1c35387a688e71b0c0bc816b23bd0fce2c186610f825cac4cf891708564454c6086c2876b16143e0872906760fcc57d83b50cc214c21f9c1db001a0c2c15987fd063e15d21dac5850552076c006843f05662bec1f9819108e613dc272972d15710e1e12f88db21ee0d66b18856a83b7097c3a0842d03b6236c87b84ee83b710b412f81db06b22bb4203851325761e845734359885a1f042c395f90b42) (q (ReplayFast.packedGroup 6 0x21342e289210c1501a60258d7680c300046ce80131b3e1a1426681af02ea35dc078801d0d56543c29085cb11e6023c48e8d53135a182a009c0611abe004c0ac4061835e00046ce81751aee1aac08e86fb1dc607a46d093cb1b2e17146a98d9b05f24e4ca2998388027004c6b381751aee0184043839e80c3043c0098d67007206bc0ba8d7700023674078801d0d5a1aac6d0868902f6554c43b8595104a0134a728d9a802706bc0008d9d02ea35dc35686ab0d5205440f281e31abe365c6d08d5307920be402380871b3603049e5884b0216045441380391aa900060ba8d7709b200046cf80691ace487c0a882691abe06040d781e503c6365c6a982f901c6021c05d884d11ca221c44980131ae20a0c13f8d8b1ade0c8403094d31aa9060634a84d925f2487a034c0011b3e01a40bed40f1abe08046d0406980d21a0c6d040698002367c0348159b1d23552034c1af02b2366c02681751aee03b40008d9f0306007401c820710ee23cc0be859500c20584ae580690062357c38880851a9d05f600e81af040e21e442b887711e6060c35586a92aa6565c0858d5f02c207a42e28da11aa6149c253415982ea35dc07680011b3e060c26c93cb0bca4f74085811502c618942ca8d55035e19f4aa9400189b205d46bb82fb1ace00040be8159036606041de4201836e00320d9cd6700fe443c07d8d5f0366354a0bec039006e35546a7817d020201fa0acc4d102ea35dc13d81af00020bec6b380ed09b2095c6cd84711b421a1c17a815900fe03ec6a9804704010bd600e8cf91aa6011c3614257809a03b400e86ab0d5220a447984a30b963682009c6ad0d52095a000c1751aee0bec6b380010025095e12b82f505ee365c0f78d52800309a426880011ae20a0c1dec4611b1500060d780ed003a00041cfcd5303de012e22c8d968003012c35686a905ee095c41e88931052213400080ba802709a403c807505f6359c26c81751aee1ab4355910f02ba058c9878d5f0052042c2e28d55073e00e46c5914d1ae2134402583bd0026354c043882485f713640ba8d77003a1ab4355817f243e054408282691abe0bec9ad92e5261e1714014810b1aaa00e41cf8d8b229a35c4268804b077a354c071808713350ef6356985519b6366a1cfcd551abe0c7c4aa885726f90bee0a88d5f04d205d46bb86ad0d5207940f18d971aa6038c17c8e0d109a224c47b82571ae20a0c12cc31f1b1505d635686a902ea1364083839f1b160bec6b3817f243e38f413482851ae235bc1de8d9f063e254c4aa883d110a096419083a11aaa63ac6cb43bd877a56d217dc175073e362c1f994d31aaa0f346cf896d1dc609a41428d5f05f635ba1e6c175073e362c1f9868d1b420f34a698d55003a21fc42e879126fa354c6af81e923850fce0ba839f1b1613641de8d9f0d1a0fca1dec107030625b471e8269050a35c41de8d6e873f0a241cf43f382ea13641e38d550b8a0f6426883dd803a234a1ecc925079b23a418f43c78b8a041c00e817d11b201fc71e8d8b04d20a146b88d6f077a367c061c7d309a2030c18f436f9aaa367caaf8d5e82eb05d46b38d9d06de367c1dac6910d3a5e6a0d9c1b3001901a635686ab02c2058c08581af104a01a21b7c1751ace5f1c6c58d9d09b6060c077801d0d5a1aac13e84cf06de35bc142807f16da03fc6a98d4f008e00dca21808302ce30fc412436f84fa00ec0b38ee329a6357c6aa82fba4120c820bad7c71b161aa435383b51b3e136c360817504fa0a146b88d6f077a4bf4a6981e503c635546cb8d5306de0bec51343bd80761aa4353806102ce017c47d43b5820605fcbe38d8b1b3a007435686a9099a0ed471e807f1ae209a4142804b1ade0c7c01d8953127623a4033883d30b6039412b8d4f1aa60bc404481e301a50ed635584d31b360c7c4a988f32a1e36821d2c1af224a1654915439f89b2041c91c438789920a02190c6ad0d4e0dbc11b431f8d521a9c3e9827d09a21bb2140c6ab0d4e169c243417b81de12b20bcc6971b4505d614086c082cf17946cd804d003a018426295be80c703bc0768d9d1aee0a0441840618d561aa42e285e51b36131425140598d561a9c24397f930ba12f46ce8d9b0d2a1794a0d401d803a359c0b58d5702e2355408a81771b1605e46cf806302ce353435586a90d4e534c04b93cb0b8a16542d98d9b29ae366200ec06300c21aac353801d02a2355c0b4816d1aaa362cae9831f0b2a22344788386803b016c03186ab1abe00746c5817b02e605b46cf8d551aae4c3ca698da1035e078c2e285e51aa6366c02bc527011d00766af83211aaa0f2c0b48d5702ea367c087805b00b2015c0308d4d0d5a1aac35383670c8a10f40d781e503c6365c6a98087104e0074425888b1c1a564411b82f11ae24eac6b7432180c6353435586a9073e23d41908d5729a653a42e2864506fe128c6ba8d9a8643016402b806300c2059c35686ab0d4e05bc0888d9f074a0c84441888d104a23c404380851aa6353c07b95c909ea12146cc85b309b658ec03f43a5ab4e368a1cfc06300c21aac3538885111e0c84a7495071aae16541c3c16f090e367c2d98d9886431ab4353836707160c1218fc6ad0d4e313c4ac8367060b08dc6b742fda13a074c73e42e1a3462c7212fc7e10c8a4b4c170968a813b0274b2c863d1c0d035627a80d5013a) (ReplayFast.packedGroup 6 0x1a9c35580130996121c2ca848509ea1c6c2808d4e808f1bcc6d14045837a3682009c4cb0026359c473886111de222c478803d0002355c0228d9f00ba01846aa818900ae037407680ef00c6011c6bb8d9d1ae2357c49880551b15015e01e88f10002355c024801d00ce015c13d8d7680af00046ab8049003a23c401e806704d201146cf80611aaa062444788311b3a015c6a997c304ee35c46b7830d2755015e0228d9f00c235540c488eb1086239c479803d00d2366c02b80ff1a9e020caf540698d561aa429184a080c323c442f80011aae0074378405d8002355c024801d036206e40dd8d5f1aa6365cac28d7701da09ec03340458026359c478885f0002355c0228d55021a169caee404591de23a4022818704b1011e35686a700ba03b40738d771a9e18bc9df82b3046a35ba022c8e70026359c022888f123e011c2ca80011aae0074346805f8c0e01662e68da0808f4f246af404590c200046ab877d1b41004e01e84cb002616540228d9f0b4e35540c293c92a4e011c6af4045899623ac42188f111ce00f40008d570092007435686ab008a367402c80dd020603dc07e80671aee354c6a7827104f209ccac180831ae2362c6b782b3104a04fc0868d5480b301146ce818d0996239c479803d0002355c02b8d9b043a368202bc8f111de00046ab8049003a1aa435384d7118209a403380f11aee38f40d582851ae2362c02f8d6e808b063426580130b2a1374448401391e2217c0008d570026086c6aa401391ce218401e80011aae012400e8d4d0d5a1aac0c280130216045c4128d5f010e02146a98d4f01ee358c0d781e7029e05346d08d970ba60e8c1d585cd1b36362c6b88d9f05062302009c03d030a23bc44588f1289604e40098d9f008e357c02b8d4f00b205e4022405991ce212447880011aae012400e81af03be07846d08d531b2e037c8ec8ca500ce0be46ce8269106235da02bc3670d5a1a9c07e88992e820acc11c8d6f048208fc46080f8808f0d9c473886111de222c0008d57009200746a686ad0d561a9c0888825010e02146a98d4f2af6358c15981af03ce08e40a68d971ade0e8c1c58d8a80273684447891f0002355c00e85cd0026181a022c0011aae012400e980317e603746bb806704f209cc6c5838b1add004e33e86852fa23672000c01d1a9a1ab435586a7000236640098da1008a355408a94d30b8a015c6cd93cb0bd617a46cf84c9008e121c477888f1116247c30386851b3a1354a61921f06ce0e141348304808f01146aa8115008e004a02bc013008a3554a6985c5022a00046cc86a90d4e14e447a888f30ba011e2ca944a808b004c0a88d5f0002366401e86ad0d56043c02281e31aa6011c043882511ce0e1c6cf85a900b101160098da102fe00046cc801d0d524d6c2e2804511ea247c29c8d9b0bca367c26485a70c0e19f4342913d1b39011600981511abe043c0008d99007a1ab435586a7111e0e1c6cf85e51b36013425f8827090a021c04284f51aa658046a740139b42004c3418d668027004c02b8d5f03d6365c6d080611aaa534c03485c5008a366a030c01300ae357c6d081e91aa600046cc80611b3e13246b3801d0502223c43c879080af00046cc80611b3e13246b380571aaa169c140941d2b2d015e0008d9900c2367c26480130d561aa435394d30b8a015c6a981ef1b2e01a46cd8d4111ea223c05dc5a3090d01a6a698d6700d203b40778d771b3a13541e34069a9a617140008d9900c2367c26480131ace35341d286451aea0dfc22b8d8a80af534c2e28da1000236640308d9f0992004c0d78d67007a00746a686ad0d561a9c02380e1074a0d9c32280571b3617ac2f48d75070a0dfc6b78d8b04ea15a2030cda103060184ae58d5f1ace534c6aa8161021600c400981af0002366400e80691b365e2c26b851d0752354c0f780d11b2e628425b842e80d3007435385a90635018600981af1ace00046cc86ab0d521a9c2e285e51b42366c25f8d4111ea2394447884d127e121427a80451abe012c6a9924f1b3614742908d9d04aa1a4c6d1404b81c22e72022c0011b3212fc3548d4111ca24fc00981af1ace07a40f58d531b2e149c02240139ace004c0be8d9e8027004c9878d550002366400e84c90b4e0a0444788f1123e217c30395970b8a470c6af40138026367c3438da080274c3c6aa80611b3a19f40008d99003a1a9c0c184dd10824bf42f2810b1b3658ac18d40018002367402580131ace01863448da08027004c9ad804b261e355401c81751aee00046ce80f104f6059c6cf86851b41012e0008d9d02ea35dc35486a70096251c13d84cf0ec21baa025c85b002601849ad804b1abe4c3c6aa803902ea35dc0008d9d01e209ec0b3937d1b3d01860258d5f00264c3c6aa81751aee359c030885b2f7e11841b383cb1b15018600980011b3a1aac47c806125fa17142f28da12726366a030c0011b3a367c26689470096004c987836f0b8a527c12c404b80264c3c6aa80011b3a054494c940f2386359c6c58d9f0b8a1a4426683d907b9004e0ba8d77002605440f5804a8027004c6d0404b8096359a009cd5f000236740098d9f099a06bc34280611b3601a40f18d530a4a20dc047c4f528e901a66af80011b3a004c6cf8685099a06bc0ba8d7701e200746b3869d00d207bc6a984830a4a021c6aa80bd29a6))))) (q (q (q (ReplayFast.packedGroup 6 0x368402b95d10b8a00046ab80fb27c213d402e81af039237146af405f809e353c0018da100ae039c69a8d6680bb011c6aa80011aae00744b7831510c63ce49128d672bce2b546af40558092015202bc0011aae011c6aa810d0016000c024851d0a6e354c06f80558106074c030404f8026366400184d90a1a63fc02a80131b32013c2ca8003020214340238d550002355c34a8d671b42174ca308d9b01c24f8429b8d5280ab013c2ca80471aaa000c0008d5700aa1a546b3804526a90156001801329fe3662027c0131b32000c388802d0006004c4d48d98808f004c6cc804f0b6606240238002809f367c027805d1a9d013e02b80590006004c6cc80011aae14345df871b09d6366c6b38d5f0986013c02a405d80ae01746b7805f1b16018c02b8059003a030c346944b1acd018e00580011aae012435686ab0216045c6af80850ba20c7a02fc38b2a0d01760098d990006136402e827304ea35dc6c5810711b1017602e867f1b41017602c80030002355c00e84d10186362c02e887d1246182c6d186991ace3ce46d0405d8016004c6cc800309b200046ab8049003a4784c4b80dd11b235da02bc0590b2a015c6a7805d1ace011434680e709a248aa02ec5950026366402b8d4f00ba357c02c800309b2007435686a7020a0614627807f06ce3684134867f00be35bc11b888d124e196202fc26900b2002c0008d570092007414382851b1635dc07480f280bb016400580011aae012435686ab02220214413886300be60ea02bc0131b3263140014037898653ac02a400b8006004c6cc8037318a353a001c0131b32353435480031b3e136c0058039138e35540c485b31b2a006e3e78622801736740058d6701de004c6cc80011aae007435580631b421a2400d8d55021a554c103859510ee21f4479886112222e5ca898d9b0b8a017200dc0570035018e00580451acd01768bb95ed0a3a13d498340578006367c00993cd1b31006e0058d671b3a00046ab8d5f022206c400d8d53010e018a00dc00b1ace00046ab8d5f0362367407780131b32007437b86fd00ae02146a7801b10de1a3c9148f272ac2171443b885300ba366c8bb8da10a3a18ac33c9497033901766ce800b1ace0074793887711e603bc0098d990006367c26d80011aae012435586a909820c0c250826904f61474af48d772a6a063c187830d1725015e0008d570222012435686ab104e006e43c800b1ace00046ab81b11b3a0074793400b802636640018d9f09b636740c6800b1abe006c6a78037010a01746a980f700ae01fa02ec0011aae04440e2806280af1aac35680011aae002c6af81110036353c01b8049010a209c6ce80eb003a09a426788328037000c6cf80131b32136c127801b1aaa16ccb1d401b802636640008d570016357c0888d9d003a006c2ca812d10be24e402b8da10d02174c323808f1b35015e0008d5727ae368200dc0031b3e002c6af801b002636646ce80011aae36840e48056803706340098d9909b65592005c0031b3e002c02e8d4f0036183ca06405d8006367c0098d99001616540008d5700763554086818d09b63674024801d01d61abc6a980f700fe09a4267943c8037000c6cf80131b3200ec6aa803909b636740008d57009200746a6824f1b625d0428482691aa6039400d8d9b098256fc034401ba2ee006c65b400b802636640008d57001636842e980ba801700046ab80131b32000c6cf803b1aaa3674005805781761aac35483ce801706bc0098d990006367c26d80011aae36840e98d5301ee2b54a5f875d0926002c238956c807716ccae940039b3a00046ab85f700ae359c001803b0146043408881491aaa01746af40a3800600046ab80a31aa6074c6d040a39b3a015c6b3800300b2038c6af801d014635546a68db11a9e2b5428e80eb099a1a2c2d2853a81c7028c6aa84cd2fdd028e2fb803b0002355c02e8d5f00bf07246d0405d8d160614266801d2ba6313c2ca83670146181a01dc1af002636640008d571a9a00e401d80371aaa35bc6a780fd1ac6354c0e28d5f2ba6313c08b97410116255c2db8137047a1812001c0571ace367402e8d55030a13340008d57003a1a2c07180030222357cae98c4f0b2a0d9c02f80a38d1613340098d990002355c024801d123a247c49188f3244a244402a8d9b09a603e43e399191a9e037408180f709fe47846bb8d530ac60cdc05140f9924a222c49380011aae012400e86ad0d4e09a4033823701e235bc1428d7681c7367434584cd002636640008d5700b260ec24688670b2a23e402a80bba9c6366a02cc00100b2355a031c0e5002636640008d570092007435686ab104e0184431851d0a46053c6cd85c522ed017602e8da080c31ab4355919080bb00046ab810d099a173434285a50919015e6ce81fb0bee0ed202ac6ab0d52173c25140138d561a9c00980551b3e132405d4045800201146ab405580aa355400986ab0d4e16a4265848680ab004c00e8d4d0d561a9c0c484cb090a121c27a859500aa359c02b8d8b008e367427e80ef1a9e04ec9b38d95265600bc014836707160acc05795571ade09ac03a87cf04c635c202bc27d00aa359c35386ab0026132c2438595090a13d40c4803d0002355c02486ad168204ec9b38d5f0216015c6ce84fd30b2353c41395c9010e354a02bc4dd0c4e1a4c685925c80ab) (q (ReplayFast.packedGroup 6 0x17486480630b2a017c0304063806e00a47f490cb035e06dcabf8f9e80c30174864803700523fa4103887710da534c7718068808b03bc02290c480bb00a42fb8392806f432c0148fe9006e43243438062806f00a47f490cb006e43143448062806f00a47f48da700c2017407680e701c2419c01b8e1880c302142f085e700523fa46d3817702e2425c77885b5023252d202ec0291fd2432c34185e5218601842e2805d00cd02160c1806100523fa486580630d125f34862406780523fa48658a19036e503c7cf4063af3601862e2805500523fa433e8061218a1a8c07785e50c1e430c02684c100c63bc401c8171011e244c03384f511fa0212047c0291fd2018c778817100c21a8c2f290c30c2a183c0c190c50cfa17148658269011e5c6c0e181b716da42fc7cf8051307a09e484b408f898201540148fe9219605ec440887709ea23cc042ce152bc2430423690a280c7018401486a30c1e179c6d38d9480c300a434f80291fd2011433e860f00c2503c0148fe90146432a030c5e52186171402e805f830600a47f48da702ee05c484b80971de1011607680e701c201848338e191d16159c022405d835e01540148fe92196081c43b887d10a619d43158f9f03d23a2c262849e80ab00a47f490cb0a3a018c778817100aa19f4047805d00c201642f280b1218606bc02f8527040e3a2c43b81e9010902c602e808f0a3a432c2f290c30a4e3a2c8c1918d04cd023e02a80290d3e00a40478fe9219655fc051c2011f3d023e28e90cb011e07a474585250a4e431486184d50972024e9638cc0811f06bc02a867d00523fa40318ef102e214747cf810f00ba0184103955310ee021643680699de23e7c08790cb0b5218ac860819b010202144d48e1880bb00a402a851d21964314351852100b9017e0d780631de214740148fe92196179402f90c31d1614840f490c51f3e0184c824063809e5e6caa180590c1e534a030cda701da039c07090671c323a2cae495350a0e143c189405980521a7c02ad79b009f00a47f480478d06432a014c029008e1a6c01490c9008e431486586852f35011e023804f2fa1011e023805900523bc47cf90c9219619fc02a4059809e0414bed404f809e011c0c890cb0c5619f401490c900aa3bc498794e903ca42fc67a815480af191495440558c5604a42d2937d15a6217c001893909ea191a023d35b2bb23e7c01490c9219606bc0f18e8b010e534c7cf8ef1021e4df431583a68053432c0238695218a00a4aec8f9f0c5601540d781e303ca3a2c85f808701ca149467b81a50179015697e8029808e1a54862867d02fe432c2e286150bca430c260852100521ac402880f100b203f48a6903f0ec21aec2b092c1094900a686580470d2a43142f290c30a42015c01481dd03c60b8c9ef8f9e8053425c2f085e71b4e4b9401880290a8e015202bd0970bca430c02386150c1e171434a90c50cfa05fc86581e528d24c3c1cb8ef102e6015402c93510f8e015c7cf4059ac7a386202bc26900ea4c3c778803921961484a26963d2182386402b80f101ca419caa28e8a80af13040268829122623cc27a95ef21450156865811d17023e7a023c17f00ae0154023815b2279011e02a84dd243e04140a88f9f00ae179c2f2817f219605740f2862b2f6e42fc8619097008e38f4a64903f07421aec637405582a23e7c02b85e52186171486590c50982148402a81af03c63a2c6ff894124e9015686580570bca430c86285210982054402685e70b8a05fc6d38841087a4c3c08f86451de200e402c870500a203c403090c1300223f410a909700aa05cc033406189b6356c3134059a196430c86285211f3e42fc67a83f1039e2d2402c95df0a81016608d8b6508622d1202bc17f02c24bf4aec8f9f00ae3864042810b219606bc0f18e8b01be016202fd0cb0a3a149c02ed78b21850166bcd97eb0ca6192c304405781fa05fc10b405584fa425a027c1511f3d011e22a8050808b4d34159808901ea369c05882c905b6407c6c0953505e20c349ab9815207e4304861821929564ee4a2440379d165724abd87390a0e0b246c083132a69007634c809280271f348e8400baa8653a42db83831aea534a001c58906810006000804f008a359c02a82108003002c6cf80590002355c0238d55021a004c33e80550016367c02c80471aaa000c0008d57003a36840e981c90b4a354c6af8037012261546cd40558016367c02c80011aae011c6aa810d035e60ec43188570ab5013e0008d57008e3554086800b1b3e0164009d83b10c600046ab80471aaa215c005855b1b3d002e0098d990006136402a8d53001661bc0238d5500be359c0278d4f01ce017402b8d9b0002355c00e867d040e368443b85d306f5017e00580551aa6004c6cc800309b21a54c37405d801601546a980131b32000c26c804530de1a546b3400b800601546a980fb00ae366c0278d4f0002355c0238d55021a002c0098d9909b2012435686ab0d5214746d085d3094e23d447d88fd104e225c435808512de630c6af81af03aa359c6b28d97031a0bc418c807f185e35c202ac0011aae002c0238d55021a013c6a780571b36368406f852700a9015e0278d4f0002355c0238d55021a002c0098d9900921ab435584711b42015cae885c500ba354c04181d32439017602f80131b3211c40278d4f0006) (ReplayFast.packedGroup 6 0x29b452c8a6e806f0274699402988e20c72012c0f703c65e9200dc0890465005600d8015219219fc865401b802a432400d8ef1004a169400a90c900523d6c00d8ef1021a1344aae4025802a00a421a401580523d6c00d8ef1021a05a46d28001007619f400a8fe9008a009401b9553040e21dc43c886110ae25bcaa5812b0afe1eac1a983b9294a22bc13b8374806f00dc7458025007600547f480450cfa00a47ad801b1de204340b4803900925fec10386c30b2a21dc2678861218a25bc2e290cb0ba63a9486190c12bda159c8bb4037804a00ec00a8fe9008a19f40148f5b00363bc40868169006e133c86290cb040e3a9443b90c110c225bc2e285d3062e430a01bc025007600547f480450cfa00a47ad801b1de205a401c80490d85009601b8015807619f40148f5b00363bc40b480390092369c34a90c521960054b8681c903aa3e7c85f94bf1b622b54ac283191c321474028903f01d613fc13684cf1225005601d90cb0d2a43140148f5b00363bc400a885510c225bc2e990c309ae003486580291eb6006c778885510c2552c43688e104d200947cf862b17820674745841d03ce42fa012c85b00523d6c00d8ef102d200e402481df1d1603949dd401580523d6c00d8ef1021a05a4096803b001a006c77885a9218216548658695218a00a47ad812b002a077c74580e52a62538c8614015831a00ec105801b1de216a486084db00fe09a42ca90cb0d2a43140148f5b021a05a47cf862b09da386400a90c32bda11c48d385110a122bec0128be7258e16641378af6804b2bec2ca8af7004a09bc2cc401589825f8c29085d3002a5ffc898403b80523d6c00d8ef1021a05a401d812d008e431486580291eb600f47cf81c900aa28643448fe9031a006c778885510c2013c4b7405580523d6c865803d1f3e072401d8047218a006c77880551fd206349aa804f8b8a174c86184d70c4900f600d8ef100523d6c02390c5009e00ec86580551fd2077c74580e52a62430c26b818d007901560d7810d01de1a24aa9404fa196011c86280291eb6013c7f481bd0d122862027d5df2196011c86280292e1a1a0450c404d84065e6a01dc01b1de2013426d803a809b1654b0c8047218a3fa4347979a808f01347f480472f3501361f4818d09ba00a47ad801b1de200f60d798f4807716a486040379fd200a47ad81bd2195006e010801b218a061478180210036431401b80290d2a10d4bf5401b807a432c340803b1f3e18ac0148f5b0392044400d85950b66430426384fb1265006e01b8021030a00a47ad8da72896549c6ca8ad30062342c00d87b32e7900f62a58c0f0d365e6a01dc0210a9600dc0c2802921961a0401d803d086a1a6c5b7820f01ee5c3201ec021007614bc70c90cb2ba600a47ad85b32182131c65287c91d1500ee8658681022e0084ae98c4f0a9600a47ad979b03c2077c34d8e8b0b6643042638ca51386386201bc021006e00ec01e8c4f00ae574a01ec037218200ec86484c900523d6c7cf90cb007a168ca92403d8076432486580210cfa1a14026403b807616d43fb860f006e008401e804dafa2431201ec60f0c86152ca06851a807700dc86085c5004206140148f5b2ba63e7c088803b00fa135c26e90c3218a432c0e4821d11fa21ac0a7816d07a2425a01dcda71b2a0084ae98f9f006e43042e2818500523d6c2f186272196430c34a81c908de43145cb852111ca24fc93a40378b8a00840148f5b006e16cc01d8f9f022200f433e8695218a432c0e4804d0bc6430c2909275127e2504472886512224e4c0a7846d00b6428c27a95ac809b00dc6d385b31b2900f601080370b66136c0c28626806f00dc01485ef219643242e280211eb619fca9f8e19007a3e7cae9860309622c0201bc0290bde134c23880371c32518c34d40378052432c86485c51eb600dc7cf803d8392114a01bc021005217bc34d95d30c06159ca3a40219fd2432c341979b072600a47ad8fe9008a00842e2860f168248a47cf40219fd201141c980291eb6432c0de816b006e1a8401e80210062045c67c95d11f3e3a2c28e83a88043432c1c98fe9008a00dc01e86a10b6643042da818900523d6c0de8139004233e4ae88e8b0a3a4a1c2b6804d17960032026cd591c31008635080291eb63fa486581bd02d600b40268e191e72140400688790ab248947cf8021035a3a2cb3093ec809b00b43508101015e4a1c04982ca807b0e4c35085b321821c1c7f48045219600a47ad90c30ba648a47cf8117203a0134275988b0116205c01e404d80523d6c7f481bd02d6386479c8501062900f6350808b0202595427580350e720a84568822b259500de0c480291eb63fa46d3813b168236540188f9f003661ac861401b89ae006cac5402980b2013c01e803700aa00a47f490cb0306018c97e94d31dc605847788f9f021605c41d495531d1603bc07681ef218a419c85f893130f900f60148fe921961a0c2ca803700aa00a47f490cb00ba43240c1806300c2448cc5a861f3052136c26e90c321824314026803d1dc6058402f8f9f005e2d7c1d4827b04e23a2c8339369207d018602e90c90b2a53940148fe9008a017486480630306165401b80552186013403090c50982534c0b0805f1de200c41038881007221dc43e84f50d8623cc48890a30ac2430423786d9094101860148fe9008a))) (q (ReplayFast.packedGroup 6 0x60f45cf80fbb02a0c6436480f081f332bc6bd98b3081a005c34c844d0c8a55041ad8381072a63b468e800d173e60546e980f081eb106cb30948b01ea3494bbc40f5928a522c030874f0ec62c3451e8af70d4e282a079c017079500de01b820481df10a454340e9882e0052071c09d157502be5ab8429195902b6a459217084a2a32054c5891b5501d698792f080ab02b4108402da8760d341af4029801e0154a2782a307ea1e241b180b300ea110c21f81e701c600a4b4587810fc626043c9940d0d2e4cdc07e80af005a50345e7925c805303f41518739015222d42a682e7006a45c40148541025d038e02a82a307ea1e04b0e82a3016601d40f28b8503ce10fc02a968b08860fd43c0800f0fc61e244c08363289e03f40748739015222d401c948b05ce00d48b880e301de3304572856700525e52077c7810f2616f432d836d080a2b7c54585a5076e3baa074c2a300aa5a2c1fa8781001e1f8c3c48981239e4972071c18b131502ce151805507ea1e2400780fd041a06340ab87e30f025a2c4c0944f2cee473c12395fd0e72497202ac00f01fa01d40f096c30a5e4ba4151805512fd022e5aa8ad280eb003c07e82a30fc64d946d8897f166e1e2ca45854925b61e4c3c0800f26ca038c03a97a30b7901d600793650fc636c407e82a312fe2cdc969808b2e824b6c1b181a72916531401a88b50f161e040a880750ea602ccaa08c752a0502ce25493d280eb06bc3c4878101fa01d4a06942b169a2b943c7865b0f0a39e422d8e8480eb03f465386972a821a645a680290a822af4660842b24c101560ab82ee804316ec2c5950c801f01d4007805510360b7400a400f8166003c97482a301de1e241fa83ef00ea015407481e1103600847ef845f00a103a6059800f25d201d402a8dc719da4c3c40d80511e9a11f485d9129309203dc2a290b51d0e14940e9876116c1003e07980750546015440d8051002a03bc3c483f507de02cc3a88dc719da0b9422d8e1310360144074801508b63bb423e81e1073a1e0c0a8844d11125d7456a8eed001e429ca3a84950a7e0fa4a14400f8b52132c00740f380ea0a8c02a881b016603bc3c483f5189e11f2077c0f3016601d402a8ced05ca1f8c07886c70d8a0e7410f864525a65a2c1ad855f1ad211e401a81a30a7a63b440d80f5042203ba07ac69f30921a6a079c2e519da02cc974839d0d8e03c63749515163902cec4f92ef05461d4403a989f00aa206c05940ef8fc619146b4800d269e007a059d41507a21a7c97583092f3501d615187511b8e33b415980ef088600ec3bc87890f0e1f3440587cb07ea01d4059989f25dd02ce8e694bf0422597c05991af27ca0a42059d65f0422063434a8009304a188c58e8a87097246bc5e785b3077e25d42ae4075854600ec67680ef0f120fd43e698fb1016110c8e6875108fa627c9b7941507a21a7c97583091a46286201dcced01de0a8c17280f107ea110c01d98ed2532443c97480792a3a306201dcced101e015407782a31046110c1728dc70ea203c41fa91af239a4eac01d8699297e597c2a296b7096a02cc04e8c28807733b4407805501de0a8c41182e501e20fd422191cd0fc600ec03a8da90d3a35943c6800c80eb4734974800d2a3a091ca638075253a3ba44c283ba807733b402a80ef0546110c172875101e20fd48d7989f282a4de401d8491303103c622183eb06c60d6c9e9822300f205740ab8249001903beb4192da81d7164c34086831fd5039e2d5868f1e6103960728cd30c96332a072c6530c9a3442071c9e3189d037e3718cbc81bb0bf47a240cd8d4e1ea41a995488187117400a40bf83263dfa05ec81100d100fe01f8a3c8177028458640b3961a4aacbde8b1481630f9457240ab95ee028451b40a383e6003204bc64510b21ce432292cb012e0a9415081351219025e39c92cb05ce0bac12080a90156197409b4093ac4607d41e590b6811f18dcbcd40899572027458f4085860e0d22018c7ad002e1f7c6e1803109b20d2a03ec0170f6a1a92018c01702720504018858d17f9005e685840d2e1e32bc03e80170baa28ba00bc085002e01f46858caf081a0334020c0a1007f0d6451f40179a165c3c32287f30e12005c657806900fa00fc0118089081a021402040898c8a2f248e9869f09aa51d490588e125520d2c9e0825d2b31010600681a90082112c00682bd1bea064c0ed8a2c810b2f5403eccaf0c8a01a400b8d0b081a1f7c54f8af700fa08142e3918d150e04c40d480b529025faa03ecaf72e1e2ad431c8ada802f342c206970f195e005c03182052f3618d415e4017802e5c3c657979b00d21114108807d0f9a021203ec64531221fca034c34900c20142031cab7156a28bc1858aba80c3522cb3982b0802f342c657970f081a19143f980632f3601a41028061002e019e132979a80c30814bcd806700c201f42d7830923ea01445b99672810b09941a386ca80fb5e6c2b8809d297a1592034ccaf09525254b8780631a16103410280510a2e0af2033c4a9292a509c977820500a2435c19d857280c719143f9870310290186006820300823fc202fc1330019017633382cc80b70cd439d403d8f8600f2025c1b700950166159893480af1f8423b40558fc61c7a027c7e3017d012638981f2808f2a6405940458f3a30ca01ec431075900ee0c383d28073) (q (ReplayFast.packedGroup 6 0xe2001c7fd1032000c2ec805b00ba00ac58f8b1d002606bc33e8a8707fe1e641ab841d077e1ef42e487710dea22ec46e83af08ca118c076827b09a2177a009ca870ade0d5c1df87bd163e1e642e486f511760ebc5748143002500ae02e805b0ffa176400188190fc219f401d802b00ea01dc03880850c8a013c05a800d2d565fac02b8afa810b19f43fe85d900ba00ac03b8071077e206400180750796303420a909503523e44b558b7e80ef20040154075835e19f403a8a7f010a2bea03ac64900ea2a2c53c87250c02522c222943510f501d60d780852cad00ae02d805d10322c8c03a864915962a2420e8af90056522c22296e52daa50d4bf5877905962c5c32f90ce80eb206402e8b2307fe01d43cb977d131a447c57c83ff1512107497f8193001901d6001805b00ba00ec3f0804f016a2be45448aeb001a064c02b407187fe1e64bbe899711c6263488f8993117a5b2404240578296015a02ec0030d65016e3fe85d900062a4c0cb805b0ffa176440c87e100e22a1c59c8c650e4a1e641ff87eb086626345f4911f0eb62b4c1ff842100ba064c8f88c5725c218f41468bad0e3a2aa2038c1970ffa176440c867d19ae10741ab87bd077e1e641ff85c90ee21bd445d88dd12fa27fc1e083b308c6119413d80ed09a220e44238ba713f1016e0cb805b0ffa1764001974d0cfa01c4b72805b103206bc3fe85d900ee335c03a8085883a057a03bc70f19b101c602d81af0ffa176400188190cfa5d34038876d19b101c603880758daa317a038c41d02be1cc202dc8190ffa176400194350ea61f2c222807700e2324c64786dd00b501c603a85c50ffa206400185d90ea61f2ca1a844500ee106c0d7867d19ae01c40af8b2b13f627e409240758ffa206400185d90ea61f2ca1a844500ee106c0d7867d19ae01d45494077963a32446558949180501d603885c902be33a2038cc6112922fa202cc35d2c0608fc1ca828316cd015e33181a91e15013e03a80128077183c004402d8e562c32015cb1d0cee2b2a00dcaf70daa2be2003c6d11a55000e001943501e1000e221880b101a206400d8003001a0fac1f1844308821f84003954726864a743868d65001e4dbc34e80610a7a2e2a003c3e307da110c22087e100ae00ac94c940f221e4ba434e933d016e001c007802c80570f8c22184410fc200ac02c83cb007619146b4804e80b33ba497480b680af0fac1f183ed088611043f08da9261e045c34e80070056013c01d800f1dd2501499e93d9016e03d415d404fabca22d2015c34900c22e7a003cd5109d5000e220841b10321ff4a45800319ae33542ec879914f62b6c1df91c924a228ccb4580388007110c006801b1016203440c8595000e00ac34e96710006004c07f871530c61b1402b8225009e59fa02bc443001a11049e7803b00c22d1a001d30f000500ae00688190bee25dc0048ae9163a2a1c58f8af70f324c5c48d9300800f1654221800d00361104405880d10321f8400385f712ee00245748b1d199e2a1c58f8af70f76052c3cc974923bd001e34e918301fe4c3c00185bb0a16122c700850507c20a8c15682af0f4a0214030803f006a157c02c80068037110c220880b101a106c40c87fd0d32055c977801b31c200acb3c8057016e293c006948b0072018404480712d362bdc53f8af90daa0cc459e4071a4a22b2202bc441088659e40ab92ef07c6313c05995e5048600e4030836a805b01845be904c8057110400d98e10886055c977965f0d2e1a64405880d0fc219141ad855f00ae00b46b092e90732102c1f183e1292600ac0308070805757ec015824480e3206403b8071157901de23c925d096a12cc04d9787169901c62f781f90ffa1764045402d8036110cb2f880b0abe0d6c2c587e11ada12cc016404f877e07da016d2ab01e1006e221815725de597c34c84411016203440c87e1003619141ad855f005a35b4027858b024e5a2c1a4822100e25a1c5b180772f0e0e640c2838d30c6018462998da80e31f846b692ef01ee034c894809518724f6cae0402d888619142af815725de597c3f08d6125d2102c11084750a36497200dc443101a2064016801b041a03dc597401b805a203440c8b2f088201cc01684432cbe1a6440c80d300364972016c441088601c4b2f86970d32203440c91cf0b76040c03981012a8e034c94e80952b8200b4a3a4101820216ea081c441088601c434b85bb2cbe1a64406820d01ee0406b43854280e3055cb2f86991016203403881850272083401780f704c25adc5b140038006273201dc44107964dbc9e7840b2d164ef401d4089a91606bc3f08089159a1ce406d825f15f60f2cb4d40ff872203fa018c7b50d361a7c0c280312a4d03fe0f8800c81fb2d045fd407b80f64de46ea40e39af60784c594037806e038c10240fb8ca60a5202dc4450886106c0d7879901f62fb462889f113de1d14145833507fe016c46e8b8904fa0f140df93b081f71114221841b035e03eca4583bf00b65b5a07dc7e50ffa50d420d8443258e208cb22867d02be2a6a07cc4511fc903d6144989280871ff42a5835b0c8a32bc6bd98b3081a52cc1f695410e061c8403180f5089a03e419580fd072a010c07d832281fb03ec1918043270103e63fe8017195e35ecc59840d0d32152ca5987210c8a550403180f5089a003438180f92f62) (ReplayFast.packedGroup 6 0xd8439f40898086018c00c81a1034625cc2e2836700fa0084bcd80990bee02dc0d7879f0f1202242558035055a226c1a992bf166a267c9aa88b3117a0de465a978881371b4454140998f6e1e7c87f803b12f629fc87b91ee811303142f7404392e616243d68063003206841b38021016e0f2cbcd807d0f6e37bc3ff899f128643fc2fb9727170618841608c4f172a01cc2bc8042806f0d9c0318021016e01f43db87df26521f3c6f787ff133e250c87f97990bee00dc00c89730f5a1624a5a85ed095e10e201bd32900422a4c41094cd006d01f61b38ccd0042029c010977080c70084bcd800d04060f0c031407180c23f42031c367001a0084108859f0ca2382a022cb950087305c7ec403d80420132018c0212f35009e85c85a51dd9008e03c809d1bb1008601082a701e100860118031011200e40108043163900860448e0b0062008404c8039004e469c39a97210d66103c03489e500c5008604c8089007a008401180311c16009c05980b7002a00e4022807d06e6406424a90a700e21edc04d40b381120f2a03ec0f31dd9008601180210112009ca93807c813736441b483732c7240644be84952e261f5204cc02312e500f60118031011200f404c803915262b5c56e89bb137a022a04cce0b0c7200f4018808901be00e454789b5156e26dc045403d87f2022401180450062382c3ed840f12e6160401e8039145e2ac455b82310d4e1edc97d8a76807b382c011863912e500c604485970047008401380230d35008604480210f5a165c70580210f5a00c44b98639013200f455b40999c1600843d689730c72636c705803100421eb44b980890072009c2b3973100c70264bf087b70b021f6cb3286dd133e60b4543403d804e5cc401e40318d66022401087ad0b2e018c0188add137626f401c808b8dba032a018c0271c16022401080310e6e1fe41fc87ad0b2e1e5c01c83550b02108c6928cdc80c71eb456b86b314d65c8458740318112009c70580210f5a277401886390062072c0318b1d190e5c8461240638396037c04d808a8043008401387f30e6e450470589730c72018a04dc42301be1b7453795f51775022e36e8c8880632aa4570808b066613e451c86dd178d00860139141004600c401085bc8063009c0448030813302ec51c409581562bf2045c6cd163902260138016810b0d2449e4027804e592a01ec2ff1639009e0138b1d007a0bfa03cc09d156d00f60138caf14de2c7401e8c2b00871f6454482291a4a2be45878add06a6267c2c0900e807b009c6578a6f163a1d04001867d07f2103c5448229016e27444ea8d25015e26ac5508af906a632cc4d0803d09361e549ce9497166a0cac19f833d120e092c006816b291619cc14686ff2452044c36186611596154c2964027804e32bc1e580850786010cb0e877f185601e43db87d900062c3456d8af7150e0814353858108520a8c9b09485019a17dc2fd824b01e23b945748e0329ed02160138caf00f229b2013c079004e28f203cc079000634dc4004079808601e43598caf079658743cb87810efe1de461587412cee5bc4a91841b0dba53c4541899f077e00ec4a185f71886301c7728ae71c0617b203cc02706b1010e02187f1296632bc013810880871fbc00180431a6e108c03c80132e4210dc53d4079aeca010e3f7802700862a7c36b8a3c80871fbc1618027814201e401383f9081a010c54387b7165200345869845115e43dcb148af6808700e45438c9b2916010c45998451619010e21487b711be267cbec919906564654654402780f202841598003010a1914a5998b31af65504381870901e22c34045802701c659840f68349011219ac021854481130acc15b879b1af6106ca59872106b64cec16f82b513424de4116838b24762fec35b87171881009e6bd98b3161a1e6c20d8191150e1134013933b296e267426891b30dca02245a88b710bf22dea044cd7b08364cec4cf88bd05e22a1c1df86b9316606443db8ae913920222045d4b10f9e5d8ca3840898296269c2ff832e810b01e405087b70fb219f41e5808901de022c04280950786100c64d908d14a210fc54383530132280c5008b871a861d1c8dc86db196600ec59a899f067205bc0a589430b36349a04cc35308060f0c05087b70fb21b448fc894b0afa11fc2ce8d01004662ba04acc470da2312a045c79b0f3e311a042c0a10796000c33e80850116326ca45408b85660d243db8c1b17ca27b457889eb077e5cac3a78a13209e26844cf89a50076093422688a71286238c0d791fd08d203842688cc2810b028404483cb00f20acc3db87df05521d5c54380850ef21e043d687ed2ec60fbc1fa8099087e064426f897301162ccc61e96290cd21604495408b877e1edc3ec840306a6404c2cd8231133e2e1c69586692dd9022635380010806311a042c0a12a8202144b98ab50c722bda042c0a100f22a1caa080030046443438587030fb202144eb95b30b724aa41f7857d087e009c99d899f264a29b2042c3bf0f6e1e243e7834b07de51d421f80272676267c45e86c904965e241d88c3702962cca03cc0a10006081203bd39931490136026800c80eb483c401407198fe2b7202ec81b0006208a017c16302ca01e401782610d8d016e3ad931905d9015e48480e8809f1844803403b88520efc5e6402b82a2503c34f4013995e)))) (q (q (ReplayFast.packedGroup 6 0xcec01f406380425e6c00990f122de3fb402681f31e520b1a01bc03700a50156010829a80a70044010979b0c964362008c013007e0154010979b0c66008400887fd2f36015431a80a1156a1cd4bb683f90f8219544018063133a232c038806d07c6014a036c6ff014201b454f407180221ff4010979b00aa5c64416863501422ad439a976d07f2018c3e086551006267446594b90322006454f829300db47dc543406380221ff4010979b0caa01341088037200d01560088013015500460088afd15f2004c51b80212f360154a45832d00c6110c036406380425e6c108800d009a195c031405588820152036ca97234629fa02ac445152e29fcb0a800c802300440c8805500da2c94000803931661122036c01100aa2c940c88001007201b42448df480db10fcbdc405580425e6c325806d00aa111400681930d650156010979b0b8a004c1a4806100aa01d4004908700e215cc2fe81fb29e62a2203aca3d05c22a1a038c021044e5e6a02ac5c5153e0154550406d80425e6c325807080c7004c0314055801215ea008c05500425e6c325807500da1114010979b0c9601d42e280132916111c0d781f300fa17f41a48061210e3e34a17832718422784a1381ed28720984bce80c7002101f65448aa1120a2b2a03ac02100e3004c221844104220134031c34900e10156010979b0c6618d43258abb15c24acc03a8aa507c6006402a806280eb0084bcd8635157618cc57092b307f2004c52185830c964b8414988cf223e170c4a288db0df22c84b56868f232d01b601082110352018e0268f7e807b4364803845900a1004e65780212f36004c01e404780425e6c01ec0390002035a009c03d0002004a01eccaf00425e6c5fb87ad0dae2a84c6680630f5a011c592803d163a00245758acb0dae2a84036948b03a201d4010979b0aaa0b1c1089425088a457c86692ab093a2c5a03ac7ad00421f7c28282c50696123a036c039016e56f2031c047164a1f7c3ac83df1b0a1c74550948b195e00e403192b3059e2c3c58e854b0e461ad2031c02100c5011e010979b0ffa011a01eccaf00720004010979b01ae32bc01c803d00020084bcd804795f218ccbb88adc807b00f40368caf0072000402383512dca522c01c8aa1163a0fec05b9210807b32bc03681a9004200e4000800d2f3600f41088af91542194405f406d808e1e0436b4047804232bc01c8001008e19c4031cbf72f35012622192da808f0084657803900022be4bcd80470c662b72023c0212f3600e40008af9104218d4a668ab6808718ccbcd403780422082018c2410c81008eb83923f038d00060318037000200c42218023159250d46e84031808e07ca011c0370042018cbcd800108860f0c1b383cb008600c4880865312fa46cc0118e0a80870084bcd96e5286a010c3268af50daa2bda021d48b0a3a008484e8425150e155419a90b3280e415a018c4e715d1008e2728633057e52e2000c03106ce008cbf585fd00022a7c01b80090126192c54b402380020d9c0318a9f006200dc0118de91521008eb72948b0a3a008c005980a8003010c149803700c60f0cad7800100925b94a1a841b07ae4bcc466833b116e2fba024c031009217f4bf5404986ce0f2c02487ad00c600dc02182b3000207cc0108075064e50bc956807f031201b203ac36707aa010c15983c308025c0a024c36700c600dc1ea804305660f0cad784010042104ca4596e50c3a0f2c2bb9092800301240218031006e018c15981f300020cec39496af0daa31a48808983128a0d3c5634001809200043dc87bb1a310006024803100024404bf540018002165402483c3008600c401b8063056607cc2008355035e1e7c4be897b119622c448a924706ee0dc40728c6b0bfa477c2ed8d2f093a334a000c0490062010c20082b306aa1f741ea83670f3e01d4bf584130f764404000897d26c62b6a03ac0310dba1b54705863319f501261e180432b5e018c179803680870084021979a8017162433887cd00421f7c9598bf91b9a17c4bcb800b2b65010e021829d2c45010e1fd83c306aa00dc1b380630f3e00843ef803f0e6e010c02487bb0bfa44044be897b130e232c45888b911c655aca4584450eb60a7c1e58a87083a01d4922823b2136050c125940d0b7e039a024c3c306aa00dc03181af0f3e5facb72948b083e4e9cab59355119a22f469c40438e6e0fec01b80630f3e1f7cb71948b2dca11140e8829f2fd644044be89871162238c0219623009250d427484f1055608ea021c3fb0f3e0d541e18063006e5b8ca4596e52fd644044be88b106ee25ec48a85fd0f7606bc07d80430b06382a03ac41d13fd010e22785d7083a0dc201bc07d006e0f5469b843b1362022c541403786ce018c01080b72f3601f43db80370e8e1d3c3a6948b00860224654881d092e46545428af507f20cac214864f00e9022654e93290b61010e010979b00fa1e7c57280432fd629d42fe94b680870d9c010806300fa1d3ca45874d07965e6c0218a7f14f218d45538a7680871d3ca45843f00422084531403786ce018c01080b72f3601f43db81af0f3e0264bb380370bfa15dc5728ae314fa1ffc1a9899f166a22cc31a9355155648d41bb4037804201f4bcd80992ece00dc02189d31539010e031807d00425e6c04c85f70fbe00644b981a30f5a16240218089296a) (q (ReplayFast.packedGroup 6 0x1d3c04985f700de00cc57c406f87f200ec02684050072101c01f807f012617dc692966129165cac4d089450fce1fa431d8977002e1a84bf5854b0cc21ebcb7082e91639019e36e8b20809b01e401d83f9017602fc062806100ea019c108804d00de401a033d2d32d1659840f081a3034207b402c88b500ce234435f85350fa202343af406780c20d6c07e806680eb031403092d32d16157c03a81e10346016432e8733082101d62af8211009a022c2c48074818b0d6c02483df002e0034108804d0242401a05fc4072f3618dc51b40bb880a00e204bc73912a2025c1208307068a11ec09b40af83ee361453c409b83fa05140ec40358e724b2c2e0803480fb036c728403b800a017400586dd008500b6002807c80371c9401640058076006c3598005002e5ee48c697eb0b922012002c03b0d660ffc21183db0d660014543403b8d660ffc01d8b25163a08a44ce882b24b62c3a01dc0af2f362c7401d86e88037006cbf580bf0b2a02bcbcd80bb000602aca4586b3258e111c0ca8011105e172404d401b817e02bcbcd80bb000616548ed87530d66065431d801a817f02bcbcd80bb000602ac05f97eb000e25dc34f40bf815e5e6c05d80030156522c35985c5088e0044963882f0b92226a05dc6b331b2522c05d86b2815f1acc31b8af914fe0efc05740bb87fe0a5c464874f0e56525c54140a98f32067cbbe40a381561f8432280a90f9a028c6d994150a7902d622180aa8167110405540af8ee21e641ff841d0dea23743468464812b00345648b1515d20254a4540ab800600dc409405b80b633b2053caf70a66010a051c0030133001c34f40378f9603c2000c0370002005204ac2530e96084a049c0170d3d022e15c90068113005c7a6407f86524b4a02ac0a100a900060008b7c80fb000406740798002190a03bc0012c3d01d6000825a80e70004b97407180022762036c00110450186000881e80bb0004591405780022bea02ac0011481014e0008a8a808f0004576404580022b32021c001163d00c60008b26803b0004640400b80022c42003c00b000e000c96391750f9a597c00e858f00e61644972401dacbe54ac2c7400b800e000c96391750f9a07942f7858f09aa1a6a003c0010006476c00397dd16d631ea003c60f0c2a1a5400191db0f9a1f844708443003a002c00980071e7600c2003c0030c1e46340218045000e22b2022c001191e32c464f40078006010c58e92c7008a001c6974045800645d43078043163a26bc0008297163a000c30785f723b61cf41fc84e5165a24bc3b88a8280870004001860f258e46341fc81fb0836010c022967e80870fe40fd841b00860116a4593b111ba20ac145895d2ef9010e0008c151942352c06c8c7c807b1a7c41886a08077000c963403780021062011d18326b21a92010c0012d09007614c944b0c8a352200bc00100b9004e000805680230004324400b800200e420a8015181a0b42000c001002600fa000c01d12e6005c0108047007200040088b1d00162baa00bc0210072000400b8b248043005c0118a8d00421cd4a5998d715490086011801715fa00846d7979a80470044bf580212f36004c33883510eee4bd41fe8023001600340f996e501aa01e44ef8a76802f005c01c800101422c7200bc7fd0042208400b401d8042010c00e4033807629fa00ecaf9000257c42ca802100ee00e200cc10f24ae04b2008c0610022106c0228019003a00f4009802100d20bc40d7979b13665c94a158e27020a4c7c07b90ed1d32153c019401d8836003421084270039006600c806100aa014c008401980c20154022801100425e6c0098b1d15f228fc2c18729067601b40f98acb069e13944b491b30c6618c40c88019006d01b60108211009a3f42030c0212f3617140098ae501f6195c05140558042000401c979b0bfa011400885c500aa03c401088210fe21c0c523864500261f7c3e5913f07365d8c6d4838f00da01f42c5942503e6272a02ac05500c25b3c008406180aa008400080392f3617f400885c5002601c4206807500fa07cc03080212f361d2420e980a80c3004c0f985c5002200840008039081a01d4322979b0bfa018416586210e92534c1c483bf1e9101f60108211009a400a030c58b0f0e1714008807500425e6c2fe801303e612ecb6a80450022004ca458061083e41ec54e849d152101d60048a9f083a2a1a038c00127f200e2036d64108b203e202ac05500210116008804500ab106c05680af00a60004bc1803880a70c0459240458b8a004c01090f100a618948b783490022106cbcd96c100aa5b7401b85fd008a07cc00681a902c6184a022c021002643c48b7979b1e52011422b83bf1ffa2a1c2aa8a7880ab008400996c10b8a43c4029862522de0d24008979b007202dc0008af9006e015455b873513ca3ca4022406381de2c82029c01329b900dec668aa0803b29d454494ad000200e2008c01d0022004c04a4011803a004c51b801100425e6c2e28af700120cec57c85fd00c641b200ec01100425e6c2e2801300a600dc00e8b1d000200e40369427064e35ec54f80eb09ba15e40f9800d03520322036c02100a600dc2e28011003a2c74bcd864b0bfa435200ec0212f36004c004806d0ae60cec038868d0d163f1c8358211284a07cc00e407180260084878916f06c901b6009806320da) (ReplayFast.packedGroup 6 0x340ea808880230a8c017801f016e0f2c0078011001a009400c81cf038600b47b84019803e003c0094011801a004400c801b2d3a39f200dc1d70386397a00cc15118164b92008c0dd03ae0754722400f803e0f2c05b800f29d2004400680192f76008411240198022003400f800f29d20f2c05b8ee9189e005cc914011803e003ca7483cb016e00bc1ea81af002200640f081850272042c00b8f991d0e3d34043819910e221cc432884f003642d42a690b90b9a60ea00cc011005e010c00f800f29d20f2c05b81f1006a40740494011803e00bc021800f079602dc15981ed03ce00d400b867d29d23e647a68fdf0d3e54849b385b31c26373c428400f8836007c1e580b7005e00e40158043087e522c00781e7000a005c01187451fbe00a43cf8bcd0bee0232007c02b005e003c00f83cb016e0f541598019006e07c401e8011002e3e62008c67d005e007c1e580b7002e1a7c7ef809116d2004201ec01f079602dc00b8e86806f06bc0f2803d006e38c47438e450d2e054c741403d9e023acc7cc869702a63e5201bc0370d2e1a6401e801b109621bc315819c807b42c477381531e8d00de0438eed1e9a043c0cc887110e62194427896f003617142e690b52b6a42e200cc043035e0f54bcd80611f323bb4743810f010e0664439884f108a6264709803703ca5094254824f1112009c00c40379d0e3e640f88fdf0d0e012c85c98f3215d00ae006800f003e00e420d83cb016e00bc001802b002e2a3401880050c5207eca01402b8cd2015c0a38a7e801f003c0f68020801f007c03b83cb016e00bc007804303c207ac608802b006b5e6c03086831fbd00ae21f948b005e007c01c83cb016e0acc33e80171fbe3bb4743801506e603843c8901910f24eac912903705ee014416980831c25003e00780170055003e006801f00ee0f2c05b82111dd2048c007806d011500ae006801f079602dc017802100563a1c0e98f4c805f005c00f83cb016e42ea014c26f00b9008e5929711006100861f187e31ac601e200fc0170816007c03f80212f9642ac0c292e88043102c014801f88160d6c01080f50546459cb45805916ce0b5400f933d00de00f4bcd401fab0a1f8c21f8311001a46bc0328979003d008620580050546459cb4587e300a2003cb39843f001a358c091801e8027005c05b89888013002400b8085291500260068017087e004a003c33b2c9a0142001c01723ba522c00b8043004200d4001800705e200340028009006e204c011821116ba1f5c1844023a3862dd404f4021af36000e002800700120bc401b87e307aa02ec0018023005e00841b386450abe0d6c3778069013a0acc205968b00b200546b4977b2672069c2798081008a235c42280a509c637e46e0967906f901160198408804300bc01b8003000a001c00482f10176008c1e5804900423a1c05c8044809302ac20d8005016e494401c402f81760032003c2f1006e45d403580490156001c017800d009a2d745ba801e809b1784015855f079602dc314404985e25e6c035821122ea00dc3f183d500d20a8c02492f51ada102cb45807b01fa02641844049801a084405b83cb1fa9010e05a8072805f001c34f401b839a2cfa001c003221100460e083a8800b010c002801b16422bdc021808f002206bc5438067006e1f8c03a80b3000601340538ae9017a2b2404a948b0e72052c3a9802f017201f200dc01115ee19a40218a87161a006c3d080331151004654380111642012456480af001a018c91380a680c7010c01987c32916018cb954011801a0124057804300060044a1180bb18b627d44fb8bff0ece322a024c00d002e02bc02480bb0075019e0518ada8093028c56d851d15ee010c0248b2119522ba4929803300c72674415925b16190126021806703f62c745908a8700c6012205dc0372c1902be57b808f0085028e4f98042813f084400f4099a80e15c4a188750812f011c0a5805281231474293978b215d023634f86872f35022e7ef90bb0c52070404540839b1a027c7cc8083011756147434079ab0a003a03ac003006901ce01b844300e501be13288310d95001e00380aa80cf183c34f405f8066005202dc03b1a1e058c02f402d8122471200ec02d00b60072016c00d164a00b401884270f320efc205803f12d62c8202dcc7118cd013605580030c1e0262024c033271900d601b91088067013401d8405080e0ffc1fc803925ea00fc019801700de00d457e803701660124884872f014629fc0069613158208bc5714035809a00cc202803b0072101c01f83ff25ea0fe402d8b1323d61ce401a405b80de101c01f805b0e72022a02dc06f01160fe4203803f080a00ec01c804d07fe4bd401a803300ce01ba01ac0592d1619143f180370092028c2af8d6904be46bc99c865d09e600d402d81072c8d01be0198405007600e4203803f30c22c945878739006e2c7412f86cf0ea62c5a019ce0b00de1ff401d84050072101c01f92d3006611341fc951d0c7a18ec03a8c4300f2636a045c6dd014d01e6969968b0fc6025a03ad51d25a65a2c3f19861012e2b72037cd250ffa00ec2028039080e00fc9698033089a003420d968b03221f9c02687e30bee382c31d86692c5225dc4cf8917128601bc9808dc880df02bc53e858305b100ce3f38407007e101401d8039009a0fe4b30807f2916))) (q (ReplayFast.packedGroup 4 0x5c00d4009807209bc1284001800200ec00780408003005c008803b00062c940008021002e017c36a8b1b29620072000ce070076003c001802100122c9400086d5163618eca58828e801300ec0d7800f0042005c000800900d2585c1fc80a905fd008601d80030062003c02a401b8036017a00fc0391a3e014a008c0110075000601d800f002e0002009c013001a2a344c78a7c803700ec050826f0072102c01f4007800e00fa00cc053002600340198a8d085a0f6c5444013800600ea008c001001f0044021800f003e02dc1e58029002600bc0088043003e003c0d783cb016e1f8c15982f1302e005c743895f1c260064010801b1bdd00864558d85068a4ef200dc2f1035e33042e2801b041204e477681511e9a25bc9aa8867109e030485a8695004d006600f80b7001e004c0028017079600440d782f105663a1c4af8e1305464d9416b83250dd1004e01780110086003c00f83cb0026009400c80ad01a20082009c0110086007c00783cb016e004c0118029815a005c84f4023805e0044021800f003e0f2cb9d80219bde330400b801b8d3e185430b83431011004e01780110086007c00783cb016e0a8c3f181df07ee1e043c487931586006405680d11bde33049b891d10bea1a5c4bb94e324d50046007801f005e004400980b70796) (q (ReplayFast.packedGroup 3 0x22f40068047003e000401d83d50006001c01880a106ce005c02a840b002a102446a800d008e19bc11489a310ea10b4b4581910136002c4cf88bd0f8201c400c809719be07fc06183b10dbe04f2003c0010076005c02f801307c6006c2058069007e001c19d805121e20c3c02d401b8076000c00d801d001a00e4a008993117a375a009c017000200ec001801b00be0034009835b2eae0f9c01c8a8d036a607a009c001003a003401280392802264c4c688bd21ee347c0094025800200ec001800d1a0a005c9698069007e001c154833b07ee01448789331009d008e01d801725b64a3c034401d800200ec0018aef0037) (ReplayFast.packedGroup 2 0x1401d8017000e000421f800f00d1000601d8003002e0084000948b00d24b4c00440018016008c1fc8021000e000401d80030fc658bc0c8800d25a600e4736826f131a2bbc57e89290c7a2aec0588d8529721394567400d8076000c0209666801700ec00b835b0021001e000803b0006001c0188229133e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40438 : (runProg 6 (evenMask 217) (s40438,get4 s40438 0) p40438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h52 h64 h78 h91 h96 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40438 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3233 u64 64),(R Z7478 u64 64),(R u1 Z4 1)⟩,⟨Z767,(R (R Z4677 u114 114) u120 120),Z767,Z767⟩,⟨Z1505,(R Z5273 u120 120),Z1505,Z1505⟩,⟨Z2254,Z6821,Z2254,Z2254⟩⟩,⟨⟨Z175,Z3475,Z7673,Z175⟩,⟨(R u68 Z1002 68),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1729,(R Z5508 u91 91),Z1729,Z1729⟩,⟨(R u46 Z2456 46),Z6986,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u68 Z373 68),Z3680,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1153,(R (R Z4884 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u46 Z1942 46),(R Z5779 u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2736 53),Z7177,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3861,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1319,(R Z5035 u109 109),Z1319,Z1319⟩,⟨(R u57 Z2089 57),(R Z6482 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z7306 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z3315 u96 96) u120 120) u124 124),Z7540,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1556 32),Z5356,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2291 u124 124),(R Z6862 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3536,Z7706,(R Z250 u14 14)⟩,⟨(R u117 Z1056 117),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R Z5584 u124 124),Z1788,Z1788⟩,⟨(R (R Z2504 u110 110) u111 111),Z7041,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z428 65),Z3727,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1177,Z1177⟩,⟨Z1982,(R Z5812 u120 120),Z1982,Z1982⟩,⟨Z2753,(R Z7201 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z637,Z3884,Z637,Z637⟩,⟨Z1346,(R Z5069 u120 120),Z1346,Z1346⟩,⟨Z2145,(R Z6557 u111 111),Z2145,Z2145⟩,⟨(R u57 Z2951 57),Z7365,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3373,Z7599,(R u68 (R u65 Z63 65) 68)⟩,⟨Z901,(R (R Z4766 u14 14) u78 78),Z901,Z901⟩,⟨Z1594,(R Z5396 u109 109),Z1594,Z1594⟩,⟨(R u46 Z2360 46),Z6904,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨Z306,Z3579,(R Z7747 u64 64),Z306⟩,⟨Z1099,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1099,Z1099⟩,⟨(R u4 Z1825 4),(R Z5699 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,Z7076,Z2658,Z2658⟩⟩,⟨⟨(R Z492 u78 78),Z3754,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1205,(R Z4964 u91 91),Z1205,Z1205⟩,⟨(R Z2025 u111 111),(R Z5843 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2808 53),(R Z7237 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z714,(R (R Z4015 u14 14) u78 78),Z714,Z714⟩,⟨Z1404,Z5148,Z1404,Z1404⟩,⟨(R Z2187 u110 110),(R Z6730 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3011 57),(R Z7420 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3422,Z7646,(R u4 Z155 4)⟩,⟨(R Z964 u91 91),(R (R Z4788 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1623 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2413,Z6936,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z339 4),Z3617,(R (R Z7816 u64 64) u111 111),(R u4 Z339 4)⟩,⟨Z1121,(R (R Z4867 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u53 Z1874 53),(R Z5743 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u52 Z2679 52),Z7118,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R Z543 u91 91),Z3803,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1279 121),(R Z5008 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,(R Z6292 u64 64),Z2055,Z2055⟩,⟨(R u52 Z2878 52),(R Z7262 u111 111),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z734,(R Z4100 u114 114),Z734,Z734⟩,⟨Z1475,Z5198,Z1475,Z1475⟩,⟨Z2219,Z6767,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7446,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3242,Z7495,(R u1 Z8 1)⟩,⟨Z791,(R (R Z4735 u14 14) u78 78),Z791,Z791⟩,⟨(R Z1525 u14 14),(R Z5287 u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2266,(R Z6828 u64 64),Z2266,Z2266⟩⟩,⟨⟨(R u65 Z202 65),Z3493,(R Z7681 u64 64),(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1738,(R Z5529 u124 124),Z1738,Z1738⟩,⟨Z2463,(R Z6998 u111 111),Z2463,Z2463⟩⟩,⟨⟨Z384,Z3686,Z384,Z384⟩,⟨Z1158,(R (R Z4888 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1957,(R Z5786 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2740 117),Z7183,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3866,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1326,(R (R Z5044 u114 114) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2112 121),(R Z6492 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),Z7335,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,Z7567,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4752 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1560 32),(R Z5370 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2296 46),Z6884,(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨Z264,Z3543,Z7712,Z264⟩,⟨(R u117 Z1064 117),(R (R Z4839 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1796,(R Z5660 u124 124),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7046,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,⟨Z1181,Z4919,Z1181,Z1181⟩,⟨Z1998,(R (R Z5823 u109 109) u114 114),Z1998,Z1998⟩,⟨(R u53 Z2757 53),Z7209,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z3975 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1352,(R Z5080 u109 109),Z1352,Z1352⟩,⟨(R u46 Z2154 46),(R Z6600 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2955 57),(R Z7387 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3382,Z7612,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z915 u114 114),(R (R Z4772 u14 14) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5405 u114 114) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6908,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩⟩,⟨⟨Z315,Z3589,(R Z7762 u64 64),Z315⟩,⟨Z1105,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1105,Z1105⟩,⟨(R u4 Z1833 4),(R Z5717 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2662 u116 116),Z7084,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z506,Z3775,Z506,Z506⟩,⟨(R (R Z1230 u96 96) u120 120),Z4972,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2029 u111 111),(R Z5864 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),Z7243,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z718,(R (R (R Z4033 u14 14) u78 78) u120 120),Z718,Z718⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5157 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2193,Z6737,Z2193,Z2193⟩,⟨(R u57 Z3015 57),Z7426,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3428,Z7652,(R u68 Z160 68)⟩,⟨Z970,(R (R Z4792 u14 14) u78 78),Z970,Z970⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5476 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2417,(R Z6943 u111 111),Z2417,Z2417⟩⟩,⟨⟨(R u4 Z346 4),Z3633,(R Z7834 u111 111),(R u4 Z346 4)⟩,⟨Z1125,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R Z5757 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u52 Z2684 52),Z7123,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u4 Z548 4),Z3827,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1294,(R Z5018 u124 124),Z1294,Z1294⟩,⟨Z2060,Z6310,Z2060,Z2060⟩,⟨(R u57 Z2917 57),(R Z7280 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z742,(R Z4196 u91 91),Z742,Z742⟩,⟨Z1481,(R Z5212 u91 91),Z1481,Z1481⟩,⟨Z2230,Z6783,Z2230,Z2230⟩,⟨(R u46 Z3178 46),(R Z7452 u64 64),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,(R Z7511 u64 64),(R u1 Z12 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4740 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1544,(R Z5308 u120 120),Z1544,Z1544⟩,⟨Z2270,(R Z6836 u111 111),Z2270,Z2270⟩⟩,⟨⟨(R u65 Z212 65),Z3500,Z7691,(R u65 Z212 65)⟩,⟨(R u53 Z1030 53),(R (R Z4815 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1761 u114 114),(R Z5548 u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2472,Z7010,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z398 1),Z3692,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1164,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1164,Z1164⟩,⟨Z1969,(R (R Z5792 u109 109) u120 120),Z1969,Z1969⟩,⟨(R u117 Z2744 117),Z7190,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨Z1331,Z5057,Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R Z6529 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7343,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R Z7577 u64 64),(R u65 Z32 65)⟩,⟨Z882,(R (R Z4757 u14 14) u78 78),Z882,Z882⟩,⟨Z1566,(R Z5378 u120 120),Z1566,Z1566⟩,⟨Z2321,Z6890,Z2321,Z2321⟩⟩,⟨⟨Z277,Z3564,Z7718,Z277⟩,⟨Z1070,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1070,Z1070⟩,⟨Z1808,(R Z5674 u114 114),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7056,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),Z3741,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1187 32),(R Z4944 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2004,(R (R Z5829 u109 109) u124 124),Z2004,Z2004⟩,⟨(R u53 Z2762 53),Z7221,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z706,(R (R (R Z3991 u14 14) u78 78) u91 91),Z706,Z706⟩,⟨Z1366,(R (R Z5099 u91 91) u124 124),Z1366,Z1366⟩,⟨Z2176,(R (R Z6705 u64 64) u111 111),Z2176,Z2176⟩,⟨(R u121 Z2982 121),Z7400,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3390,Z7635,(R u68 (R u65 Z116 65) 68)⟩,⟨Z928,(R (R (R Z4778 u14 14) u78 78) u114 114),Z928,Z928⟩,⟨(R u32 Z1608 32),(R (R Z5425 u91 91) u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2405,(R Z6916 u64 64),Z2405,Z2405⟩⟩,⟨⟨Z327,Z3595,(R Z7784 u111 111),Z327⟩,⟨Z1113,(R (R Z4859 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5725 u109 109),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2668 52),Z7107,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z517,Z3792,Z517,Z517⟩,⟨Z1235,(R Z4998 u120 120),Z1235,Z1235⟩,⟨Z2033,(R Z6028 u64 64),Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z7249,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z722,(R (R (R Z4037 u14 14) u78 78) u124 124),Z722,Z722⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5168 u109 109) u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2202,Z6749,Z2202,Z2202⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7431 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3445,(R Z7659 u64 64),(R u68 Z165 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z4797 u14 14) u78 78),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u65 Z1689 65),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2421,Z6971,Z2421,Z2421⟩⟩,⟨⟨(R u4 Z353 4),Z3641,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1129,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1129,Z1129⟩,⟨(R u117 Z1913 117),(R (R Z5764 u109 109) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),(R Z7136 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3833,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1304,(R Z5025 u120 120),Z1304,Z1304⟩,⟨(R Z2077 u120 120),Z6409,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2922 57),Z7296,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4347 u91 91) u114 114),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1496,(R (R Z5219 u91 91) u124 124),Z1496,Z1496⟩,⟨(R Z2238 u111 111),(R Z6790 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3199,(R Z7460 u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3293,(R Z7521 u64 64),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4744 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5319 u91 91) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2279,(R Z6847 u64 64),Z2279,Z2279⟩⟩,⟨⟨(R u65 Z219 65),Z3506,Z7699,(R u65 Z219 65)⟩,⟨(R u53 Z1039 53),(R (R Z4819 u14 14) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1765,(R Z5568 u120 120),Z1765,Z1765⟩,⟨Z2500,(R (R Z7035 u64 64) u111 111),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z421 65),Z3721,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1172,(R (R Z4896 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z1975 u110 110),(R Z5807 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2749 117),Z7194,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3880,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1338,Z5063,Z1338,Z1338⟩,⟨Z2138,Z6537,Z2138,Z2138⟩,⟨(R u57 Z2947 57),(R Z7352 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3355,Z7588,(R u4 (R u1 Z37 1) 4)⟩,⟨Z889,(R (R (R Z4762 u14 14) u78 78) u114 114),Z889,Z889⟩,⟨Z1570,(R (R Z5391 u109 109) u114 114),Z1570,Z1570⟩,⟨(R u46 Z2353 46),(R Z6898 u111 111),(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨Z301,Z3572,(R Z7726 u64 64),Z301⟩,⟨Z1090,(R (R Z4847 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1816,Z5691,Z1816,Z1816⟩,⟨Z2613,Z7070,Z2613,Z2613⟩⟩,⟨⟨(R Z487 u78 78),Z3749,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1196 32),(R Z4956 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2013,(R (R Z5834 u109 109) u120 120),Z2013,Z2013⟩,⟨(R u117 Z2789 117),Z7230,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z710,(R (R Z4007 u14 14) u78 78),Z710,Z710⟩,⟨Z1396,(R Z5134 u120 120),Z1396,Z1396⟩,⟨(R Z2183 u110 110),Z6716,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3001 57),Z7412,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3415,(R Z7642 u64 64),(R u4 Z149 4)⟩,⟨Z941,(R (R Z4782 u14 14) u78 78),Z941,Z941⟩,⟨(R u32 Z1614 32),(R (R Z5456 u91 91) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2409,(R Z6929 u111 111),Z2409,Z2409⟩⟩,⟨⟨Z332,Z3613,(R (R Z7795 u64 64) u111 111),Z332⟩,⟨Z1117,(R (R Z4863 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1857 68),(R Z5731 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2673 52),Z7111,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z526,Z3797,Z526,Z526⟩,⟨(R u57 Z1250 57),(R Z5004 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2051,Z6194,Z2051,Z2051⟩,⟨(R u117 Z2846 117),(R Z7254 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z728,(R (R Z4041 u14 14) u78 78),Z728,Z728⟩,⟨Z1470,(R (R Z5179 u114 114) u120 120),Z1470,Z1470⟩,⟨Z2213,Z6754,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7438,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3470,Z7667,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),(R Z5502 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2425,(R Z6979 u111 111),Z2425,Z2425⟩⟩,⟨⟨(R u68 Z366 68),Z3647,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1137,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1137,Z1137⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,⟨(R u53 Z2728 53),(R Z7164 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3854,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1312,(R Z5031 u109 109),Z1312,Z1312⟩,⟨(R Z2081 u120 120),Z6454,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2930 121),Z7300,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4573 u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1500,Z5234,Z1500,Z1500⟩,⟨Z2243,(R Z6817 u64 64),Z2243,Z2243⟩,⟨(R Z3208 u110 110),Z7468,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3234 u64 64),(R Z7480 u111 111),(R u1 Z5 1)⟩,⟨(R u32 Z768 32),(R (R Z4679 u114 114) u120 120),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1511 32),(R Z5274 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2256,Z6822,Z2256,Z2256⟩⟩,⟨⟨(R u1 Z176 1),Z3488,(R Z7675 u111 111),(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R u46 Z2458 46),Z6987,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u68 Z377 68),Z3682,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1154,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1154,Z1154⟩,⟨Z1947,Z5781,Z1947,Z1947⟩,⟨(R u117 Z2737 117),Z7178,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3862,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1320,Z5041,Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R Z6489 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z7332,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z3316 u96 96) u120 120) u124 124),Z7546,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4749 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1557 32),(R Z5357 u114 114),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2292 u124 124),(R Z6871 u111 111),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z251,Z3538,Z7707,Z251⟩,⟨(R u117 Z1058 117),(R (R Z4824 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R Z5585 u124 124),Z1789,Z1789⟩,⟨(R Z2505 u111 111),Z7042,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u65 Z430 65),Z3729,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1178,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1178,Z1178⟩,⟨Z1984,(R Z5813 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z7203,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z639,Z3885,Z639,Z639⟩,⟨Z1347,(R Z5070 u124 124),Z1347,Z1347⟩,⟨(R u46 Z2147 46),(R Z6565 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2952 57),(R Z7367 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3375,(R Z7602 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z911,(R (R Z4767 u14 14) u78 78),Z911,Z911⟩,⟨Z1595,(R Z5399 u120 120),Z1595,Z1595⟩,⟨(R u46 Z2362 46),Z6905,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z307,Z3582,(R Z7753 u64 64),Z307⟩,⟨Z1100,(R (R Z4852 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1827 4),Z5708,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,(R Z7079 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨Z1209,(R Z4965 u91 91),Z1209,Z1209⟩,⟨Z2026,(R (R Z5853 u114 114) u120 120),Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z7238,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z715,(R (R (R Z4026 u14 14) u78 78) u114 114),Z715,Z715⟩,⟨(R u32 Z1407 32),Z5152,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2188 u110 110),Z6733,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3012 57),Z7423,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3424,Z7647,(R u4 Z156 4)⟩,⟨(R Z967 u91 91),(R (R Z4789 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5470 u91 91) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2414,Z6937,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z340 4),Z3619,(R Z7820 u111 111),(R u4 Z340 4)⟩,⟨Z1122,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1122,Z1122⟩,⟨(R u53 Z1879 53),Z5745,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u52 Z2680 52),Z7119,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z544 u91 91),Z3806,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1280 121),(R Z5009 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,Z6302,Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R Z7264 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z736,Z4104,Z736,Z736⟩,⟨Z1476,(R Z5200 u109 109),Z1476,Z1476⟩,⟨Z2223,(R Z6776 u111 111),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7447,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3244,Z7501,(R u1 Z9 1)⟩,⟨Z793,(R (R (R Z4736 u14 14) u78 78) u91 91),Z793,Z793⟩,⟨Z1531,(R (R Z5288 u109 109) u120 120),Z1531,Z1531⟩,⟨Z2267,Z6829,Z2267,Z2267⟩⟩,⟨⟨(R u65 Z206 65),Z3495,(R (R Z7686 u64 64) u111 111),(R u65 Z206 65)⟩,⟨(R Z1018 u116 116),(R (R (R Z4811 u14 14) u78 78) u91 91),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1743,(R Z5538 u120 120),Z1743,Z1743⟩,⟨(R u46 Z2465 46),(R Z7000 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z387,Z3689,Z387,Z387⟩,⟨Z1160,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1160,Z1160⟩,⟨Z1962,(R Z5789 u109 109),Z1962,Z1962⟩,⟨(R u117 Z2741 117),(R Z7185 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3868,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1328,(R Z5045 u114 114),Z1328,Z1328⟩,⟨(R u121 Z2117 121),Z6493,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2940 121),Z7337,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z7568,(R u65 Z29 65)⟩,⟨Z859,(R (R (R Z4753 u14 14) u78 78) u91 91),Z859,Z859⟩,⟨(R u32 Z1562 32),Z5373,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2299 46),Z6885,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨Z270,Z3548,Z7713,Z270⟩,⟨(R u117 Z1065 117),(R (R Z4840 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1802,(R Z5664 u109 109),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7047,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z3735,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1182,Z4925,Z1182,Z1182⟩,⟨Z2000,(R (R (R Z5824 u109 109) u114 114) u120 120),Z2000,Z2000⟩,⟨(R u53 Z2758 53),Z7215,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z3976 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1358,(R Z5084 u120 120),Z1358,Z1358⟩,⟨Z2164,(R Z6662 u111 111),Z2164,Z2164⟩,⟨(R u57 Z2956 57),(R (R Z7396 u64 64) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3384,(R Z7620 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R Z4774 u14 14) u78 78),Z917,Z917⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5408 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2402,Z6910,Z2402,Z2402⟩⟩,⟨⟨Z316,Z3591,(R (R Z7767 u64 64) u111 111),Z316⟩,⟨Z1107,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1107,Z1107⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5721 u120 120),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R Z2663 u116 116),Z7087,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z512,Z3780,Z512,Z512⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4975 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2030,(R Z5866 u124 124),Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z7245 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z719,(R (R (R Z4034 u14 14) u78 78) u120 120),Z719,Z719⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5161 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2194,Z6738,Z2194,Z2194⟩,⟨(R u121 Z3036 121),Z7427,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3430,Z7654,(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5477 u91 91) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2418,(R Z6945 u64 64),Z2418,Z2418⟩⟩,⟨⟨(R u4 Z347 4),Z3635,(R Z7836 u64 64),(R u4 Z347 4)⟩,⟨Z1126,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1126,Z1126⟩,⟨(R u117 Z1903 117),(R Z5758 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2689 52),(R Z7125 u111 111),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u4 Z551 4),Z3828,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,Z5019,Z1299,Z1299⟩,⟨Z2061,Z6326,Z2061,Z2061⟩,⟨(R u57 Z2918 57),(R Z7282 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z743,(R Z4297 u120 120),Z743,Z743⟩,⟨Z1485,(R (R Z5214 u91 91) u109 109),Z1485,Z1485⟩,⟨Z2235,Z6785,Z2235,Z2235⟩,⟨(R Z3180 u64 64),Z7455,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3260 u111 111),Z7512,(R u1 Z13 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4741 u14 14) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5309 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2272,(R Z6838 u64 64),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z213 65),Z3501,Z7692,(R u65 Z213 65)⟩,⟨(R u53 Z1032 53),(R (R Z4816 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1762 u114 114),Z5549,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2497,(R Z7021 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u1 Z402 1),Z3696,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1165,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1165,Z1165⟩,⟨(R Z1971 u110 110),(R Z5794 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2745 117),Z7191,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z615,Z3876,Z615,Z615⟩,⟨Z1335,Z5059,Z1335,Z1335⟩,⟨(R Z2131 u109 109),(R Z6531 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2944 121),Z7344,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,Z7578,(R u65 Z33 65)⟩,⟨Z885,(R (R Z4758 u14 14) u78 78),Z885,Z885⟩,⟨Z1567,(R Z5379 u124 124),Z1567,Z1567⟩,⟨(R u46 Z2349 46),Z6892,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨(R Z279 u78 78),Z3566,(R Z7720 u111 111),(R Z279 u78 78)⟩,⟨Z1076,(R (R Z4844 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1813,(R Z5680 u109 109),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7057,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z470,Z3742,Z470,Z470⟩,⟨(R u32 Z1190 32),(R Z4948 u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2007,(R Z5830 u109 109),Z2007,Z2007⟩,⟨(R u53 Z2763 53),Z7227,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z707,(R (R Z3993 u14 14) u78 78),Z707,Z707⟩,⟨Z1367,(R Z5111 u120 120),Z1367,Z1367⟩,⟨Z2177,(R (R Z6708 u64 64) u111 111),Z2177,Z2177⟩,⟨(R (R Z2998 u114 114) u124 124),Z7401,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3393,Z7637,(R u68 (R u65 Z117 65) 68)⟩,⟨Z935,(R (R Z4779 u14 14) u78 78),Z935,Z935⟩,⟨(R u32 Z1609 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2406,Z6917,Z2406,Z2406⟩⟩,⟨⟨Z328,Z3596,(R Z7786 u64 64),Z328⟩,⟨Z1114,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1114,Z1114⟩,⟨(R u68 Z1848 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2669 52),Z7108,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z518,Z3793,Z518,Z518⟩,⟨(R u57 Z1239 57),(R Z4999 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2036,Z6061,Z2036,Z2036⟩,⟨(R u117 Z2843 117),Z7250,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z723,(R (R (R Z4038 u14 14) u78 78) u124 124),Z723,Z723⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5170 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2207,Z6750,Z2207,Z2207⟩,⟨(R u52 Z3072 52),(R Z7433 u64 64),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3446,Z7661,(R u68 Z168 68)⟩,⟨(R u4 Z982 4),(R (R Z4798 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2422,Z6972,Z2422,Z2422⟩⟩,⟨⟨Z358,Z3642,Z358,Z358⟩,⟨Z1130,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1130,Z1130⟩,⟨(R Z1919 u109 109),(R (R Z5765 u109 109) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2723 53),Z7139,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3835,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1305,Z5028,Z1305,Z1305⟩,⟨Z2078,Z6449,Z2078,Z2078⟩,⟨(R u57 Z2927 57),Z7297,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z754 u111 111),Z4493,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1497,(R Z5221 u91 91),Z1497,Z1497⟩,⟨(R Z2240 u111 111),(R Z6792 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3205 u110 110),Z7461,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3312 u96 96) u120 120) u124 124),Z7525,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R (R Z5323 u91 91) u120 120),Z1553,Z1553⟩,⟨Z2281,(R Z6855 u64 64),Z2281,Z2281⟩⟩,⟨⟨Z225,Z3527,Z7700,Z225⟩,⟨(R u53 Z1041 53),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1776,Z5571,Z1776,Z1776⟩,⟨(R (R Z2501 u110 110) u111 111),Z7037,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z422 65),Z3722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1174,(R (R Z4897 u14 14) u78 78),Z1174,Z1174⟩,⟨(R Z1976 u110 110),Z5809,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2750 117),Z7196,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3881,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1339,(R Z5065 u109 109),Z1339,Z1339⟩,⟨Z2140,Z6541,Z2140,Z2140⟩,⟨(R u57 Z2948 57),Z7354,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3357,Z7589,(R u4 (R u1 Z38 1) 4)⟩,⟨Z890,(R (R Z4763 u14 14) u78 78),Z890,Z890⟩,⟨Z1571,(R Z5392 u109 109),Z1571,Z1571⟩,⟨(R u46 Z2354 46),Z6901,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨Z302,Z3574,(R (R Z7731 u64 64) u111 111),Z302⟩,⟨Z1093,(R (R Z4848 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1817,(R Z5693 u114 114),Z1817,Z1817⟩,⟨(R u52 Z2623 52),Z7071,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z488 u78 78),Z3750,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1197 32),(R (R Z4958 u91 91) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2016,(R (R Z5835 u109 109) u124 124),Z2016,Z2016⟩,⟨(R (R Z2805 u114 114) u120 120),Z7231,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z711,(R (R Z4009 u14 14) u78 78),Z711,Z711⟩,⟨Z1398,(R Z5135 u124 124),Z1398,Z1398⟩,⟨(R Z2184 u110 110),Z6719,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3002 57),Z7414,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3417,Z7643,(R u4 Z152 4)⟩,⟨Z942,(R (R (R Z4784 u14 14) u78 78) u91 91),Z942,Z942⟩,⟨(R u32 Z1617 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2410,(R Z6931 u64 64),Z2410,Z2410⟩⟩,⟨⟨Z333,Z3614,Z7797,Z333⟩,⟨Z1118,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1118,Z1118⟩,⟨(R u68 Z1859 68),(R Z5734 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u52 Z2674 52),Z7112,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z532,Z3799,Z532,Z532⟩,⟨(R u121 Z1268 121),Z5005,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z6196,Z2052,Z2052⟩,⟨(R u117 Z2847 117),(R Z7256 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z731,(R (R Z4043 u14 14) u78 78),Z731,Z731⟩,⟨Z1471,(R Z5183 u120 120),Z1471,Z1471⟩,⟨Z2214,Z6758,Z2214,Z2214⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7439,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3471,Z7668,(R u68 Z172 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u65 Z1703 65),(R (R Z5504 u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2426,(R Z6981 u64 64),Z2426,Z2426⟩⟩,⟨⟨(R u68 Z367 68),Z3649,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1146,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1146,Z1146⟩,⟨(R u46 Z1935 46),(R Z5774 u114 114),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2729 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3858,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1315,(R (R Z5032 u109 109) u120 120),Z1315,Z1315⟩,⟨(R Z2082 u120 120),Z6455,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2931 121),Z7301,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z758,(R Z4575 u120 120),Z758,Z758⟩,⟨(R u32 Z1501 32),Z5251,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2245,Z6818,Z2245,Z2245⟩,⟨(R Z3209 u110 110),(R Z7471 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3235 u64 64),(R Z7482 u64 64),(R u1 Z6 1)⟩,⟨(R u32 Z778 32),(R Z4685 u114 114),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1513 32),(R Z5281 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2258,Z6823,Z2258,Z2258⟩⟩,⟨⟨(R u1 Z180 1),Z3489,(R Z7677 u64 64),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1735,(R Z5526 u114 114),Z1735,Z1735⟩,⟨Z2459,(R Z6989 u111 111),Z2459,Z2459⟩⟩,⟨⟨(R u68 Z378 68),Z3683,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1155,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1155,Z1155⟩,⟨Z1951,(R (R Z5783 u120 120) u124 124),Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z7179,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3863,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1322,(R Z5042 u114 114),Z1322,Z1322⟩,⟨(R u57 Z2100 57),(R Z6490 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),Z7333,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3317,(R Z7554 u111 111),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z4750 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1558 32),(R Z5359 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2293 u124 124),(R Z6873 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3539,(R Z7709 u111 111),(R Z253 u14 14)⟩,⟨(R u117 Z1059 117),(R (R Z4825 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,Z5656,Z1790,Z1790⟩,⟨(R Z2506 u110 110),Z7043,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u65 Z431 65),Z3730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1179,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1179,Z1179⟩,⟨Z1986,(R Z5821 u109 109),Z1986,Z1986⟩,⟨(R u53 Z2755 53),Z7204,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z646 u78 78),Z3886,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1349,Z5071,Z1349,Z1349⟩,⟨(R u46 Z2149 46),(R Z6567 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2953 57),(R Z7369 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3376,(R Z7604 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z913 u114 114),(R (R Z4768 u14 14) u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1599,(R Z5403 u114 114),Z1599,Z1599⟩,⟨(R u46 Z2365 46),Z6906,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨Z310,Z3585,(R Z7758 u64 64),Z310⟩,⟨Z1102,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1102,Z1102⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5709 u109 109),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R Z2660 u116 116),(R Z7081 u64 64),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,⟨Z1211,Z4968,Z1211,Z1211⟩,⟨(R Z2027 u111 111),(R (R Z5854 u114 114) u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2810 53),Z7239,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z716,(R (R (R Z4028 u14 14) u78 78) u114 114),Z716,Z716⟩,⟨(R u32 Z1413 32),(R Z5153 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7424,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3425,(R Z7649 u111 111),(R u4 Z157 4)⟩,⟨(R Z968 u91 91),(R (R Z4790 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5471 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2415,Z6938,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z341 4),Z3620,(R Z7822 u64 64),(R u4 Z341 4)⟩,⟨Z1123,(R (R Z4869 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u53 Z1885 53),Z5746,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u52 Z2681 52),Z7120,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z545 u91 91),Z3823,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1282 u91 91),Z5011,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2057,Z6306,Z2057,Z2057⟩,⟨(R u57 Z2914 57),Z7266,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z737,(R Z4112 u124 124),Z737,Z737⟩,⟨Z1478,(R Z5204 u120 120),Z1478,Z1478⟩,⟨Z2224,Z6781,Z2224,Z2224⟩,⟨Z3158,Z7448,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3246,Z7502,(R u1 Z10 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4737 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1533,(R Z5290 u109 109),Z1533,Z1533⟩,⟨Z2268,Z6830,Z2268,Z2268⟩⟩,⟨⟨(R u65 Z207 65),Z3496,Z7688,(R u65 Z207 65)⟩,⟨Z1023,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨Z1749,(R Z5545 u114 114),Z1749,Z1749⟩,⟨(R u46 Z2467 46),(R Z7006 u111 111),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u1 Z389 1),Z3690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1161,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1161,Z1161⟩,⟨Z1963,(R (R Z5790 u109 109) u114 114),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z7187 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3873,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1329,(R Z5048 u124 124),Z1329,Z1329⟩,⟨(R u121 Z2119 121),Z6494,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2941 121),(R Z7340 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7569,(R u65 Z30 65)⟩,⟨Z864,(R (R Z4754 u14 14) u78 78),Z864,Z864⟩,⟨(R u32 Z1563 32),(R Z5376 u114 114),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2302 46),Z6886,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3550,(R Z7715 u111 111),(R Z275 u78 78)⟩,⟨(R u117 Z1067 117),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1803,Z5665,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7050 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z3738,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1184 32),Z4926,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2001,(R (R Z5827 u109 109) u114 114),Z2001,Z2001⟩,⟨(R u53 Z2760 53),Z7217,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z3977 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1363,(R Z5092 u91 91),Z1363,Z1363⟩,⟨Z2166,(R Z6672 u64 64),Z2166,Z2166⟩,⟨(R u121 Z2978 121),Z7398,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3385,Z7633,(R u4 (R u1 Z92 1) 4)⟩,⟨Z922,(R (R (R Z4776 u14 14) u78 78) u109 109),Z922,Z922⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5416 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2403,Z6911,Z2403,Z2403⟩⟩,⟨⟨Z322,Z3593,Z7776,Z322⟩,⟨Z1108,(R (R Z4857 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z7089,Z2665,Z2665⟩⟩,⟨⟨Z514,Z3786,Z514,Z514⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4996 u114 114),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2031,Z5914,Z2031,Z2031⟩,⟨(R u53 Z2820 53),(R Z7247 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z720,(R (R (R Z4035 u14 14) u78 78) u120 120),Z720,Z720⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5166 u109 109) u114 114),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2196,Z6740,Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z7428,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3441,Z7655,(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1659,(R Z5479 u91 91),Z1659,Z1659⟩,⟨Z2419,Z6964,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z351 4),Z3637,(R (R Z7841 u64 64) u111 111),(R u4 Z351 4)⟩,⟨Z1127,(R (R Z4874 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u117 Z1907 117),(R Z5761 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2690 52),(R Z7127 u64 64),(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u4 Z554 4),Z3829,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,(R Z5021 u109 109),Z1300,Z1300⟩,⟨Z2065,(R Z6348 u64 64),Z2065,Z2065⟩,⟨(R u57 Z2920 57),(R (R Z7291 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z745,(R Z4299 u120 120),Z745,Z745⟩,⟨Z1487,(R (R Z5216 u91 91) u114 114),Z1487,Z1487⟩,⟨(R Z2236 u111 111),Z6786,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3195,Z7456,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3261 u111 111),Z7513,(R u1 Z14 1)⟩,⟨(R Z809 u96 96),(R (R Z4742 u14 14) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5310 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2273,Z6839,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z214 65),Z3503,(R Z7694 u111 111),(R u65 Z214 65)⟩,⟨(R u53 Z1033 53),(R (R Z4817 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1763 u114 114),(R Z5555 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2498,(R Z7024 u111 111),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z415 65),Z3716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1166,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1166,Z1166⟩,⟨(R Z1972 u110 110),(R Z5795 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2747 117),Z7192,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨Z1336,Z5061,Z1336,Z1336⟩,⟨Z2136,(R Z6532 u64 64),Z2136,Z2136⟩,⟨(R u121 Z2945 121),Z7348,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z7582,(R u65 Z34 65)⟩,⟨Z887,(R (R Z4759 u14 14) u78 78),Z887,Z887⟩,⟨Z1568,(R Z5382 u109 109),Z1568,Z1568⟩,⟨(R u46 Z2350 46),Z6893,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R Z280 u78 78),Z3568,(R Z7722 u64 64),(R Z280 u78 78)⟩,⟨Z1087,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1087,Z1087⟩,⟨Z1814,(R Z5682 u109 109),Z1814,Z1814⟩,⟨(R u52 Z2576 52),Z7062,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z476,Z3745,Z476,Z476⟩,⟨(R u32 Z1191 32),(R Z4954 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2009,(R Z5831 u109 109),Z2009,Z2009⟩,⟨(R u117 Z2787 117),Z7228,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z708,(R (R Z4001 u14 14) u78 78),Z708,Z708⟩,⟨Z1394,(R Z5112 u124 124),Z1394,Z1394⟩,⟨Z2178,Z6713,Z2178,Z2178⟩,⟨Z2999,Z7405,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3412,Z7638,(R u68 (R u65 Z118 65) 68)⟩,⟨Z938,(R (R (R Z4780 u14 14) u78 78) u120 120),Z938,Z938⟩,⟨(R u32 Z1611 32),(R Z5430 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2407,Z6920,Z2407,Z2407⟩⟩,⟨⟨Z329,Z3601,(R Z7788 u111 111),Z329⟩,⟨Z1115,(R (R Z4861 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u68 Z1851 68),(R (R Z5729 u109 109) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2671 52),Z7109,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z520,Z3794,Z520,Z520⟩,⟨(R u57 Z1242 57),Z5002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6129,Z2038,Z2038⟩,⟨(R u117 Z2844 117),Z7251,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z724,(R (R (R Z4039 u14 14) u78 78) u124 124),Z724,Z724⟩,⟨Z1447,(R Z5171 u109 109),Z1447,Z1447⟩,⟨Z2210,Z6752,Z2210,Z2210⟩,⟨(R Z3075 u64 64),Z7434,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,(R Z7664 u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1694 65),(R Z5489 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z6973,Z2423,Z2423⟩⟩,⟨⟨(R u68 Z361 68),Z3644,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1134,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1134,Z1134⟩,⟨Z1924,(R Z5766 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R Z7160 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3837,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1310,(R Z5029 u109 109),Z1310,Z1310⟩,⟨(R Z2079 u120 120),Z6450,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),Z7298,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4537 u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1498,(R Z5231 u120 120),Z1498,Z1498⟩,⟨(R Z2241 u111 111),Z6800,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3206,Z7462,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3313 u96 96) u124 124),(R Z7528 u111 111),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z4746 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1554 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2289 u124 124),Z6857,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z228,Z3528,(R Z7702 u111 111),Z228⟩,⟨(R u53 Z1043 53),(R (R Z4821 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1782,(R (R Z5573 u114 114) u120 120),Z1782,Z1782⟩,⟨(R (R Z2502 u110 110) u111 111),Z7038,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z424 65),Z3725,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1175,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1175,Z1175⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z7197,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3882,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1340,Z5066,Z1340,Z1340⟩,⟨(R u46 Z2141 46),Z6545,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2949 57),(R Z7359 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3359,(R Z7594 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z892,(R (R (R Z4764 u14 14) u78 78) u120 120),Z892,Z892⟩,⟨Z1572,(R (R Z5393 u109 109) u120 120),Z1572,Z1572⟩,⟨(R u46 Z2356 46),Z6902,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨Z303,Z3575,Z7735,Z303⟩,⟨Z1097,(R (R Z4849 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1818,(R (R Z5695 u114 114) u124 124),Z1818,Z1818⟩,⟨Z2639,Z7072,Z2639,Z2639⟩⟩,⟨⟨Z490,Z3752,Z490,Z490⟩,⟨(R u32 Z1200 32),(R Z4961 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2022,(R Z5837 u109 109),Z2022,Z2022⟩,⟨Z2806,Z7232,Z2806,Z2806⟩⟩,⟨⟨Z712,(R (R Z4011 u14 14) u78 78),Z712,Z712⟩,⟨(R u32 Z1400 32),Z5136,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2185 u110 110),Z6725,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3003 57),Z7416,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3418,Z7644,(R u4 Z153 4)⟩,⟨Z950,(R (R Z4785 u14 14) u78 78),Z950,Z950⟩,⟨(R u32 Z1618 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2411,Z6934,Z2411,Z2411⟩⟩,⟨⟨Z334,Z3615,(R Z7805 u111 111),Z334⟩,⟨Z1119,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1119,Z1119⟩,⟨(R u68 Z1862 68),Z5737,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u52 Z2677 52),(R Z7115 u111 111),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R Z540 u91 91),Z3800,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1270 121),(R Z5006 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,(R Z6232 u64 64),Z2053,Z2053⟩,⟨(R u117 Z2848 117),Z7259,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z732,(R (R Z4045 u14 14) u78 78),Z732,Z732⟩,⟨Z1473,(R Z5184 u124 124),Z1473,Z1473⟩,⟨Z2215,(R Z6761 u111 111),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7441 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3472,(R Z7670 u111 111),(R u68 Z173 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1706,(R (R Z5506 u91 91) u124 124),Z1706,Z1706⟩,⟨Z2454,Z6983,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z371 68),Z3651,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1150,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1150,Z1150⟩,⟨Z1937,(R (R Z5775 u114 114) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3859,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1316,(R (R Z5033 u109 109) u124 124),Z1316,Z1316⟩,⟨Z2083,Z6456,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7302,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4634 u109 109) u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1502 32),(R Z5254 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2248,Z6819,Z2248,Z2248⟩,⟨Z3211,Z7474,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3237,(R (R Z7487 u64 64) u111 111),(R u1 Z7 1)⟩,⟨(R Z780 u14 14),(R (R Z4733 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u32 Z1515 32),(R (R Z5286 u109 109) u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2264,(R Z6826 u111 111),Z2264,Z2264⟩⟩,⟨⟨(R u1 Z186 1),Z3491,(R Z7679 u111 111),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1736,(R Z5528 u120 120),Z1736,Z1736⟩,⟨Z2461,(R Z6991 u64 64),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z379 68),Z3684,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1157,(R (R Z4887 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1954,(R Z5784 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2739 117),Z7182,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3864,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1325,(R (R Z5043 u114 114) u120 120),Z1325,Z1325⟩,⟨(R u57 Z2102 57),(R Z6491 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7565 u64 64) u111 111),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z4751 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1559 32),(R Z5369 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2294 u124 124),(R (R Z6882 u64 64) u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3540,(R Z7711 u64 64),(R Z254 u14 14)⟩,⟨(R u117 Z1062 117),(R (R Z4838 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1791,(R Z5657 u114 114),Z1791,Z1791⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7044,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z436,Z3732,Z436,Z436⟩,⟨Z1180,(R (R Z4903 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1995,(R Z5822 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2756 53),Z7205,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z3973 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1350,Z5076,Z1350,Z1350⟩,⟨Z2151,(R Z6568 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2954 57),(R Z7385 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3380,Z7606,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u114 114),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5404 u114 114) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6907,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨Z311,Z3586,(R Z7760 u111 111),Z311⟩,⟨Z1104,(R (R Z4854 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1831 4),(R Z5713 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2661 u116 116),Z7083,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z505,Z3763,Z505,Z505⟩,⟨(R Z1229 u96 96),Z4969,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2028 u111 111),(R (R Z5860 u114 114) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2817 53),Z7242,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z717,(R (R Z4029 u14 14) u78 78),Z717,Z717⟩,⟨Z1418,(R Z5154 u124 124),Z1418,Z1418⟩,⟨Z2190,Z6736,Z2190,Z2190⟩,⟨(R u57 Z3014 57),Z7425,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3427,(R Z7651 u64 64),(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4791 u14 14) u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5472 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2416,Z6940,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z345 4),Z3632,(R (R Z7831 u64 64) u111 111),(R u4 Z345 4)⟩,⟨Z1124,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1124,Z1124⟩,⟨(R u53 Z1888 53),Z5756,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u52 Z2683 52),Z7122,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z546,Z3826,Z546,Z546⟩,⟨Z1288,Z5012,Z1288,Z1288⟩,⟨Z2058,Z6309,Z2058,Z2058⟩,⟨(R u57 Z2916 57),Z7272,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,(R Z4173 u120 120),Z739,Z739⟩,⟨Z1479,(R Z5208 u91 91),Z1479,Z1479⟩,⟨Z2225,Z6782,Z2225,Z2225⟩,⟨(R u46 Z3177 46),(R Z7450 u111 111),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u111 111),(R Z7509 u111 111),(R u1 Z11 1)⟩,⟨(R Z806 u78 78),(R (R Z4739 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1535,(R Z5294 u120 120),Z1535,Z1535⟩,⟨Z2269,Z6833,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z208 65),Z3498,Z7689,(R u65 Z208 65)⟩,⟨(R u53 Z1027 53),(R (R Z4814 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1760,(R Z5547 u120 120),Z1760,Z1760⟩,⟨(R u46 Z2469 46),(R Z7008 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u1 Z392 1),Z3691,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1163,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1163,Z1163⟩,⟨Z1966,(R Z5791 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2743 117),Z7189,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3874,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1330,(R Z5053 u120 120),Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z6497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z7342 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R Z7575 u111 111),(R u65 Z31 65)⟩,⟨Z879,(R (R Z4756 u14 14) u78 78),Z879,Z879⟩,⟨Z1564,Z5377,Z1564,Z1564⟩,⟨Z2308,Z6889,Z2308,Z2308⟩⟩,⟨⟨(R Z276 u78 78),Z3563,(R Z7717 u64 64),(R Z276 u78 78)⟩,⟨(R u117 Z1069 117),(R (R Z4842 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1805,Z5670,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7053,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z464,Z3739,Z464,Z464⟩,⟨Z1186,Z4935,Z1186,Z1186⟩,⟨Z2003,(R (R Z5828 u109 109) u120 120),Z2003,Z2003⟩,⟨(R u53 Z2761 53),Z7220,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z705,(R (R (R Z3989 u14 14) u78 78) u91 91),Z705,Z705⟩,⟨Z1364,(R (R Z5098 u91 91) u120 120),Z1364,Z1364⟩,⟨Z2171,(R Z6685 u64 64),Z2171,Z2171⟩,⟨(R u121 Z2979 121),Z7399,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3386,Z7634,(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,(R (R Z4777 u14 14) u78 78),Z926,Z926⟩,⟨(R u32 Z1607 32),Z5417,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2404,(R Z6914 u111 111),Z2404,Z2404⟩⟩,⟨⟨Z323,Z3594,(R Z7779 u111 111),Z323⟩,⟨Z1110,(R (R Z4858 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5724,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2667 52),Z7101,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z515,Z3789,Z515,Z515⟩,⟨(R (R Z1234 u96 96) u120 120),Z4997,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2032,Z5989,Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z7248,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z721,(R (R (R Z4036 u14 14) u78 78) u120 120),Z721,Z721⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5167 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2198,Z6742,Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z7429,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3443,(R Z7657 u111 111),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),(R (R Z5483 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,(R Z6970 u64 64),Z2420,Z2420⟩⟩,⟨⟨(R u4 Z352 4),Z3639,(R (R Z7847 u64 64) u111 111),(R u4 Z352 4)⟩,⟨Z1128,(R (R Z4875 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1909 117),(R Z5763 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z7131,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3830,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,Z5022,Z1302,Z1302⟩,⟨Z2071,Z6361,Z2071,Z2071⟩,⟨(R u57 Z2921 57),Z7295,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z748,(R (R Z4345 u91 91) u114 114),Z748,Z748⟩,⟨Z1495,(R (R Z5218 u91 91) u120 120),Z1495,Z1495⟩,⟨(R Z2237 u111 111),Z6787,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3197,(R Z7458 u111 111),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3263 u111 111),Z7516,(R u1 Z15 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4743 u14 14) u78 78) u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5311 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2275,(R Z6845 u111 111),Z2275,Z2275⟩⟩,⟨⟨(R u65 Z218 65),Z3505,(R Z7696 u64 64),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1764 u114 114),(R (R Z5562 u109 109) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2499,(R Z7026 u64 64),Z2499,Z2499⟩⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1169,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1169,Z1169⟩,⟨(R Z1974 u110 110),Z5801,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2748 117),Z7193,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,⟨Z1337,Z5062,Z1337,Z1337⟩,⟨(R u46 Z2137 46),Z6533,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2946,(R Z7350 u111 111),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3353,(R Z7587 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R (R (R Z4760 u14 14) u78 78) u109 109),Z888,Z888⟩,⟨Z1569,(R Z5386 u120 120),Z1569,Z1569⟩,⟨(R u46 Z2351 46),Z6895,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨Z281,Z3570,(R Z7724 u111 111),Z281⟩,⟨Z1088,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1088,Z1088⟩,⟨Z1815,(R Z5685 u109 109),Z1815,Z1815⟩,⟨Z2585,Z7068,Z2585,Z2585⟩⟩,⟨⟨Z482,Z3746,Z482,Z482⟩,⟨Z1195,(R Z4955 u91 91),Z1195,Z1195⟩,⟨Z2010,(R (R Z5833 u109 109) u120 120),Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z7229,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z709,(R (R Z4003 u14 14) u78 78),Z709,Z709⟩,⟨(R u32 Z1395 32),(R Z5130 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2182,Z6714,Z2182,Z2182⟩,⟨(R u57 Z3000 57),Z7411,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3413,(R Z7640 u111 111),(R u4 Z145 4)⟩,⟨Z940,(R (R (R Z4781 u14 14) u78 78) u124 124),Z940,Z940⟩,⟨(R u32 Z1612 32),(R Z5454 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2408,Z6923,Z2408,Z2408⟩⟩,⟨⟨Z330,Z3602,(R Z7790 u64 64),Z330⟩,⟨Z1116,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1116,Z1116⟩,⟨(R u68 Z1853 68),(R Z5730 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2672 52),Z7110,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z523,Z3795,Z523,Z523⟩,⟨(R u57 Z1248 57),Z5003,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z6193,Z2044,Z2044⟩,⟨(R u117 Z2845 117),Z7252,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z725,(R (R (R Z4040 u14 14) u78 78) u124 124),Z725,Z725⟩,⟨Z1469,(R Z5174 u120 120),Z1469,Z1469⟩,⟨Z2212,Z6753,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7435,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3469,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u65 Z1698 65),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2424,Z6976,Z2424,Z2424⟩⟩,⟨⟨(R u68 Z365 68),Z3645,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1135,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1135,Z1135⟩,⟨(R u46 Z1926 46),(R Z5770 u120 120),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2726 53),(R Z7162 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3841,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1311,(R (R Z5030 u109 109) u114 114),Z1311,Z1311⟩,⟨(R Z2080 u120 120),Z6453,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2929 57),Z7299,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4539 u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1499,(R Z5232 u124 124),Z1499,Z1499⟩,⟨Z2242,(R Z6803 u111 111),Z2242,Z2242⟩,⟨(R Z3207 u110 110),(R Z7465 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3314 u96 96) u120 120),(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1555 32),(R Z5326 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2290,(R Z6860 u111 111),Z2290,Z2290⟩⟩,⟨⟨(R Z249 u14 14),Z3531,(R Z7704 u64 64),(R Z249 u14 14)⟩,⟨(R u117 Z1053 117),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,(R Z5582 u120 120),Z1787,Z1787⟩,⟨(R (R Z2503 u110 110) u111 111),Z7039,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z427 65),Z3726,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1176,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1176,Z1176⟩,⟨Z1981,(R (R Z5811 u120 120) u124 124),Z1981,Z1981⟩,⟨(R u117 Z2752 117),(R Z7199 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3883,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1343,Z5068,Z1343,Z1343⟩,⟨(R u46 Z2143 46),Z6549,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2950 57),(R Z7361 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3372,(R Z7596 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z895,(R (R (R Z4765 u14 14) u78 78) u124 124),Z895,Z895⟩,⟨Z1593,(R (R Z5394 u109 109) u124 124),Z1593,Z1593⟩,⟨(R u46 Z2359 46),Z6903,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨Z304,Z3577,(R Z7740 u64 64),Z304⟩,⟨Z1098,(R (R Z4850 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u4 Z1822 4),(R Z5696 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2656,Z7074,Z2656,Z2656⟩⟩,⟨⟨(R Z491 u78 78),Z3753,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1202 32),(R (R Z4963 u91 91) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2024 u111 111),(R Z5838 u114 114),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2807 53),(R Z7235 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z713,(R (R Z4013 u14 14) u78 78),Z713,Z713⟩,⟨(R u32 Z1401 32),(R Z5144 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2186,(R Z6728 u111 111),Z2186,Z2186⟩,⟨(R u57 Z3010 57),Z7417,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3420,Z7645,(R u4 Z154 4)⟩,⟨Z956,(R (R Z4787 u14 14) u78 78),Z956,Z956⟩,⟨(R u32 Z1620 32),(R Z5468 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2412,Z6935,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z335 4),Z3616,(R Z7807 u64 64),(R u4 Z335 4)⟩,⟨Z1120,(R (R Z4866 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1871,(R Z5738 u114 114),Z1871,Z1871⟩,⟨(R u52 Z2678 52),(R Z7117 u64 64),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z541,Z3801,Z541,Z541⟩,⟨(R u121 Z1271 121),Z5007,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2054,Z6253,Z2054,Z2054⟩,⟨(R Z2857 u120 120),Z7260,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z733,Z4073,Z733,Z733⟩,⟨Z1474,(R Z5188 u120 120),Z1474,Z1474⟩,⟨Z2217,(R Z6763 u64 64),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3473,(R Z7672 u64 64),(R u68 Z174 68)⟩,⟨(R u68 Z999 68),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,(R (R Z5507 u91 91) u124 124),Z1712,Z1712⟩,⟨(R u46 Z2455 46),Z6985,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u68 Z372 68),Z3671,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1151,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1151,Z1151⟩,⟨(R u46 Z1939 46),(R (R Z5776 u114 114) u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2735 53),Z7176,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3860,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1317,(R Z5034 u109 109),Z1317,Z1317⟩,⟨(R u57 Z2086 57),(R Z6481 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7304 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u32 Z766 32),(R (R Z4636 u109 109) u120 120),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1504 32),(R Z5264 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2252,Z6820,Z2252,Z2252⟩,⟨(R Z3232 u64 64),(R Z7476 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40438 ok40438)
