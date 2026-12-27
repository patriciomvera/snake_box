import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 990893082486964236) (lf 90117)) (node (lf 7046766631) (lf 1117018060839911524) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 8855274920576303972398) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 1135033558256894036) (lf 2056431) (lf 2056431))) (node (node (lf 1646745) (lf 3506547) (lf 96766955749396) (lf 1646745)) (node (lf 8781505959783715618958) (lf 1008918473160097820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434513) (lf 1144013269855010868) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 9150666050922397696102) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 1089626) (lf 96768029491236) (lf 12013707411)) (node (lf 34638307581975) (lf 136351119769646) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 1035951066443415606) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466033208) (lf 1022420479841370138) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 918836587491065914) (lf 972885278631592004) (lf 102264984453258)) (node (lf 17114325179) (lf 737364) (lf 17114325179) (lf 17114325179)) (node (lf 123709555343520) (lf 8412724216084984234060) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293461) (lf 124806918635576) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3391829) (lf 81373390077966) (lf 1138823)) (node (lf 3959775243) (lf 1135043454465704056) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1144009971320127534) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 9298167937122211463254) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3539325) (lf 14765162516) (lf 11476885643)) (node (lf 1974449) (lf 138546787287068) (lf 1974449) (lf 1974449)) (node (lf 123709085556881) (lf 8855446060660679245876) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1022420478901846028) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 17046757502) (lf 104464745218086) (lf 810731505810817156)) (node (lf 12416622745) (lf 139650057355316) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 8265060181606887161914) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 1022425977802244128) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164750401552) (lf 112159112249420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222612640) (lf 15033172058) (lf 104466222612640) (lf 104466222612640)) (node (lf 130307497435301) (lf 9372081008709192351820) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244321) (lf 12751495230) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3162463) (lf 101164599672846) (lf 1220741)) (node (lf 12685025421) (lf 15301640220) (lf 12685025421) (lf 12685025421)) (node (lf 121510062301325) (lf 9150620984139798331438) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 1135030259721961562) (lf 7449927727) (lf 7449927727))) (node (node (lf 927820697673220230) (lf 8926167068) (lf 114359276273686) (lf 927820697673220230)) (node (lf 1482805) (lf 1026943867054456860) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 102260621656118) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 16845488142) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 103366441533496) (lf 1677910037)) (node (lf 103916399648923) (lf 12482936890) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218701) (lf 1116994970223018042) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902529086) (lf 1022435873675477028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 125351037140999) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 138553766936676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108012517094375590) (lf 9371954909019137376334) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211569) (lf 15235416144) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598033) (lf 3309929) (lf 9530310670) (lf 598033)) (node (lf 25841409253391) (lf 1035926877187244060) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181903) (lf 8486421107193269551156) (lf 5302181903) (lf 5302181903)) (node (lf 62129856913489) (lf 8855464099248444571744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715087) (lf 139647037456412) (lf 14765211674) (lf 10805715087)) (node (lf 101716973625493) (lf 1144046255204073500) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401671) (lf 131948912214070) (lf 5973401671) (lf 5973401671)) (node (lf 8523800631) (lf 1022405086409916438) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 7969930291925018607676) (lf 14563877013)) (node (lf 12685107381) (lf 126457528238156) (lf 12685107381) (lf 12685107381)) (node (lf 8523538511) (lf 9298167921729048674362) (lf 8523538511) (lf 8523538511)) (node (lf 3260681) (lf 1022420481317765168) (lf 3260681) (lf 3260681))) (node (node (lf 30239724199971) (lf 1080981567239487574) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486173379) (lf 9297969756748374245422) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 126450683035732) (lf 909421) (lf 909421)) (node (lf 3440955) (lf 5903624713299868942348) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 103363488743436) (lf 155655)) (node (lf 3825606697) (lf 1144039658134208519) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 9150503890549486485550) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 1144046255204073556) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 3408249) (lf 990895282047123476) (lf 1006739467)) (node (lf 1369121227842846736) (lf 963883575726948380) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 101553310987325458780586000) (lf 8486466143189543338036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 9372063008604333998182) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 15301910628) (lf 103365099356196) (lf 14161207443)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1035953265466703926) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 124809334964250) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 1008908577555300357) (lf 936857581124190278) (lf 15944730714125)) (node (lf 12819341497) (lf 16107044948) (lf 12819341497) (lf 12819341497)) (node (lf 811075) (lf 8486529206778466173004) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 1022425979681292348) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3424599) (lf 6493974567954688507918) (lf 1335435)) (node (lf 1400971) (lf 1144052852273938439) (lf 1400971) (lf 1400971)) (node (lf 927853687049044106) (lf 1116988373153300526) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 9371972927815693402198) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 87970996813846) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1026938369496236060) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 8855464075059188760628) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859763) (lf 1022435872064864268) (lf 1859763) (lf 1859763))) (node (node (lf 98966248267908) (lf 918829990421299246) (lf 11140923430) (lf 98966248267908)) (node (lf 1116994424494424216) (lf 688182) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 9371864826031473524794) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756268) (lf 124805308022816) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10625756950164750401552) (lf 1144026464464650316) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1597507) (lf 16643981402) (lf 1597507) (lf 1597507)) (node (lf 1062975421309026468) (lf 8265105228598277226574) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195173) (lf 124807723941956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3490145) (lf 855762001505796110) (lf 188423)) (node (lf 846773498378748044) (lf 16912449564) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854109071898132676) (lf 9372062977818008420398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 1117018059967332442) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 6040027143) (lf 87971265249306) (lf 1187857)) (node (lf 33538930286613) (lf 1144037459110920220) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 1116994970222805046) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114357) (lf 1022407285298987028) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214797333) (lf 918833288956182580) (lf 114361557975096) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 125356808634426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 9150548933142830039098) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707326) (lf 1022413883576811558) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10773132748219717271556) (lf 136348368306260) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 918844288368394372) (lf 139653412798566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 9372026966613175435342) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375413) (lf 124809066119256) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187975) (lf 3506539) (lf 5903651739295679725588) (lf 1187975)) (node (lf 105015240155307) (lf 6040240156) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858267791) (lf 927840484922605620) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 9298194964217533874272) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 12080701492) (lf 96767761055776) (lf 11879456909)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151127) (lf 1008923970718318646) (lf 5839151127) (lf 5839151127)) (node (lf 17114800375) (lf 1022420479572934678) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 102263507337270) (lf 120958896373820) (lf 1269787)) (node (lf 139100906021045) (lf 139651667968076) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288977) (lf 9371972912422530613306) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 1022435874480783408) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1117010364392734806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 95663551856686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 139646433181780) (lf 909411) (lf 909411)) (node (lf 3195197) (lf 81373255860236) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 108861046964236) (lf 548875)) (node (lf 11879653543) (lf 1117019160485757030) (lf 11879653543) (lf 11879653543)) (node (lf 972891882211819716) (lf 8486430111093989425198) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 1026938369496268886) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 3187075) (lf 7969876226739257507860) (lf 5033287691)) (node (lf 1450159) (lf 1080977167783411740) (lf 1450159) (lf 1450159)) (node (lf 123709085573325) (lf 1008905279020679220) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 1022395190134030348) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 16107233392) (lf 14765293604) (lf 1220629)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 1135033558256894006) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 15234973722) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537319477269) (lf 1080966174076698682) (lf 972891875701358672) (lf 33537319477269)) (node (lf 12819308705) (lf 14362034262) (lf 12819308705) (lf 12819308705)) (node (lf 1859779) (lf 8855473095452583051340) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 124807187071036) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3277145) (lf 7305658328797149446158) (lf 1597603)) (node (lf 12550758563) (lf 442396) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 9150593962542034059310) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941709) (lf 9372026971011221946454) (lf 1941709) (lf 1941709))) (node (node (lf 13758505101) (lf 8926167047) (lf 6936804516513626652694) (lf 13758505101)) (node (lf 3959840803) (lf 1135024762163740700) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906933904) (lf 9150620987438333214772) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389599349) (lf 1022405085873045518) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546404981246148614) (lf 963865986695086126) (lf 107763951239216) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 15301640246) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627905540248) (lf 8412643141396086767674) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 1022408385884373028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 1117005966212005966) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 9371909873022863589454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 1022435875957178438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3424613) (lf 882783599270068238) (lf 1237127)) (node (lf 1062952877562298508) (lf 1026916379263352860) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854107422429315212) (lf 1080962874132054068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1144040757645852762) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 131950321729564) (lf 101165404979226) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 1135032458745249820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544182333624451366932) (lf 1144026463994478646) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1135043461982748852) (lf 1022420479438716948) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5972959257) (lf 963869285229969460) (lf 12348883000) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 138550948364346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510305359) (lf 1026922976333479994) (lf 6510305359) (lf 6510305359)) (node (lf 3227907) (lf 1022425978204897318) (lf 3227907) (lf 3227907))) (node (node (lf 12148088997) (lf 138546787287047) (lf 12148088997) (lf 12148088997)) (node (lf 1026932878649892996) (lf 138555109113976) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642341) (lf 117653784674388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 1802339) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3408241) (lf 6789122476433113088020) (lf 1187973)) (node (lf 105015240155279) (lf 136347495350300) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 9371873829932193398836) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507124990128) (lf 9372081019704308629600) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14027202705) (lf 1105974) (lf 103364830920736) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 113261375242286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1135024762163740726) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 124809334931478) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707979) (lf 125353251864630) (lf 972881980096708670) (lf 50031738707979)) (node (lf 2072765) (lf 123159127523406) (lf 2072765) (lf 2072765)) (node (lf 1585320401054597152) (lf 9372080998813587701818) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 15235153968) (lf 3244303) (lf 3244303))) (node (node (lf 8486285992611741450374) (lf 139646903238746) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1116988373153005614) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1144037459110920276) (lf 614443) (lf 614443)) (node (lf 3547567) (lf 990876589812301836) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 120955675148300) (lf 1138821)) (node (lf 12416589993) (lf 1144040758250029158) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1026916379263664174) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 1135024762163773526) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 3416479) (lf 114359142055956) (lf 13624254603)) (node (lf 16174686383) (lf 123151745450012) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573265) (lf 1135006070466101300) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007219) (lf 1022405085738827788) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 16912539772) (lf 101166210285606) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 126455917625396) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526963769369) (lf 1144046255204073526) (lf 66526963769369) (lf 66526963769369)) (node (lf 1024123) (lf 1022418281220735008) (lf 1024123) (lf 1024123))) (node (node (lf 10478020867438799912972) (lf 1144016568860000314) (lf 120960775422040) (lf 10478020867438799912972)) (node (lf 12685025441) (lf 131955757547606) (lf 12685025441) (lf 12685025441)) (node (lf 57731139018789) (lf 9150666036628746534988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 16845865020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3440987) (lf 96766553096206) (lf 172037)) (node (lf 12684976269) (lf 688156) (lf 12684976269) (lf 12684976269)) (node (lf 114912724082829) (lf 8855464071760653877294) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1026943867054456922) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 95666437472284) (lf 7969840199041750106134) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 126450683035676) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9298239976024551850036) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 1022431474152505358) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 1080959577006932014) (lf 14765391920) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 16912449590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454455960) (lf 963872580610719802) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054572732) (lf 1022421580024102948) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2886000675) (lf 6040485893) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 139653010145376) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1135020364117262414) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408175) (lf 1022435876628267088) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204807) (lf 3408231) (lf 990906276760911886) (lf 204807)) (node (lf 34637904994347) (lf 918833285130780700) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523106831) (lf 8855274923874838855732) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 1135043453861691482) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 138547391594524) (lf 104463939911706) (lf 3288604689)) (node (lf 101716973740181) (lf 1135033558256893980) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1035941170838618166) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 124809334915092) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 1035926879268028468) (lf 107764756545596) (lf 12416393367)) (node (lf 68723570860061) (lf 117661435084876) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620431) (lf 1144016568389943354) (lf 8523620431) (lf 8523620431)) (node (lf 3383707) (lf 124805710676006) (lf 3383707) (lf 3383707))) (node (node (lf 8412526037914533249156) (lf 1008923973335646294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 810743596075876398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 1117010363385823316) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277113) (lf 5903597691702104670220) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3359091) (lf 7010501419716539875348) (lf 1253521)) (node (lf 7010555477762724118670) (lf 1144016568389681180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1026919677798547508) (lf 1712209) (lf 1712209)) (node (lf 132506990543024) (lf 9372026978707803340900) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812127763) (lf 13691314252) (lf 118757993938976) (lf 1812127763)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 126450683035702) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440164409) (lf 1022405086678351898) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10403070090) (lf 138547391594550) (lf 7674737355146901635140) (lf 10403070090)) (node (lf 69823216705583) (lf 136353267253326) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 8265105227498765598796) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 1022421581366280248) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 1144037459580928096) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 837765193840148526) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1135032458745249876) (lf 2056429) (lf 2056429)) (node (lf 3227973) (lf 990879888347234316) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 101164465455116) (lf 155653)) (node (lf 3288670245) (lf 1117018059967332359) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 9150422825756193669166) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1144040757645852756) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3539315) (lf 7010591491709087449108) (lf 1646761)) (node (lf 1450033) (lf 1026932871938015260) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 963869282344288308) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 9298240003512342544486) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1106010) (lf 7010591500505180471332) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 138550143057966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1080987063388209206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643491687329514818043960) (lf 1022425977399590938) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888236565) (lf 102263507550266) (lf 14765555780) (lf 18143888236565)) (node (lf 17114325167) (lf 15033172052) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 8486511192379956658252) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326229) (lf 12348842040) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3424597) (lf 6124994650483552600078) (lf 1204359)) (node (lf 1433771) (lf 1144050653720461432) (lf 1433771) (lf 1433771)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 9371954913417183887446) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 3359103) (lf 9932963860) (lf 1155085)) (node (lf 16174686377) (lf 139646433132572) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 9298167918430513791028) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 1022421578413490188) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 810743599364210734) (lf 882796793409601574) (lf 83572884127876)) (node (lf 16711622837) (lf 12482723894) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 8412634134196832010298) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 1022431475360464928) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455658008) (lf 1080976069681348684) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 104466222547104) (lf 15301640282) (lf 104466222547104) (lf 104466222547104)) (node (lf 134705543946405) (lf 963883575726997582) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277089) (lf 15235268670) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3318163) (lf 990895281644470286) (lf 1351813)) (node (lf 15906250893) (lf 15435874332) (lf 15906250893) (lf 15906250893)) (node (lf 130306155323533) (lf 9298194936729743179822) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1144037459110920282) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 117656670355484) (lf 14765178902) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 1080987063388209180) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1008908577555300406) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1022399588717477908) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797335) (lf 1144009971924451374) (lf 104465953177656) (lf 2214797335)) (node (lf 105015911276699) (lf 117660227125306) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295948) (lf 1144016568389894202) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511772910) (lf 124809335046180) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1351717) (lf 126452763508820) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 139653278580836) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 9371972923417646891086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 16846028880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3359083) (lf 5903633724897170210836) (lf 335897)) (node (lf 34637770711055) (lf 1080962874132037660) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 8855355988668131672116) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 9298185957018279116896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 11678031918) (lf 10335617050) (lf 11879456911)) (node (lf 134702591025317) (lf 1135043453861691420) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986683991) (lf 136347495596086) (lf 7986683991) (lf 7986683991)) (node (lf 7986798679) (lf 1022408384944848918) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 1144013269854748677) (lf 114361826410556) (lf 12416458905)) (node (lf 1548475) (lf 131955086458956) (lf 1548475) (lf 1548475)) (node (lf 1576329145255411790) (lf 9371954898024021098554) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3293449) (lf 1022424879364341808) (lf 3293449) (lf 3293449))) (node (node (lf 56628540137507) (lf 1117010363385823237) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023109831) (lf 9371756733043346669614) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 131948912263252) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 6936642381429482881036) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 104463000387596) (lf 548871)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 927837186387722286) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 1144050653250650196) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 3424633) (lf 846758100785922068) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 113255738097692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298454544) (lf 8855401024664405458996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 9372081023002843512934) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 15301927012) (lf 104464611000356) (lf 12013756563)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1080989262411497526) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641107641) (lf 138003474497562) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 1008908577555300359) (lf 114362497499206) (lf 33537051025429)) (node (lf 12819341489) (lf 16643981396) (lf 12819341489) (lf 12819341489)) (node (lf 811043) (lf 8855464088253328293964) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 1022431477239513148) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3178841) (lf 87970459942926) (lf 1597579)) (node (lf 11745452195) (lf 1144052852877934716) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1144009971320176686) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 9150621006130030886998) (lf 1941733) (lf 1941733))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 6936723451720333836310) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 9150611980239078457396) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 138003474382860) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 927837189676056622) (lf 101166881374256) (lf 1237015)) (node (lf 1531963) (lf 14362001462) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 927843783457488954) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675347516) (lf 10738229280) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813465) (lf 113258623828046) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 16912449626) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 8412679181188222074958) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260709) (lf 107760394764356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3514795) (lf 104463134605326) (lf 319495)) (node (lf 1062952877965000868) (lf 17046683676) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8117504253868195217548) (lf 9372080992216517935150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 1144039658134208602) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 125353251864604) (lf 90170288537626) (lf 1140973581)) (node (lf 31339638464533) (lf 1035953265466703900) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1144016568389681206) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 1022408384810631188) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 98964972666932) (lf 990910677626060856) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244364) (lf 9298122885732774887482) (lf 16913244364) (lf 16913244364)) (node (lf 1148555360443678910) (lf 1022418281623388198) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773348921001831055364) (lf 136347495596039) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 136355548954736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 9298276019115222040654) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 14496325720) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253511) (lf 3539307) (lf 6936669407425293664276) (lf 1253511)) (node (lf 97318524510351) (lf 123151745204252) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 927840485325258804) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 9371981940512506298464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 442373) (lf 101165807632416) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 11677384750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 1035945568885194806) (lf 5839052823) (lf 5839052823)) (node (lf 16712130791) (lf 1022425977131155478) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437539397643) (lf 112159112134710) (lf 14765490236) (lf 32437539397643)) (node (lf 16980091067) (lf 13825114190) (lf 16980091067) (lf 16980091067)) (node (lf 6510288929) (lf 9298239979323086733370) (lf 6510288929) (lf 6510288929)) (node (lf 3260685) (lf 124809335144496) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120682653817520134) (lf 126452763508826) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 1008901980485500974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1026943867054456916) (lf 909355) (lf 909355)) (node (lf 3277117) (lf 990874390789013516) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286739) (lf 3359055) (lf 114358605185036) (lf 286739)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1035945568885227606) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3219847) (lf 882786897804951572) (lf 9597722763)) (node (lf 16174686383) (lf 1144027563506122780) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 1026919677798596660) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056437) (lf 1022398488668962828) (lf 2056437) (lf 2056437))) (node (node (lf 46731190509587) (lf 16644087928) (lf 11006705700) (lf 46731190509587)) (node (lf 66524279119913) (lf 12080332852) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 1144040757645852726) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531563521802424) (lf 1022407286104293408) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537319477261) (lf 1116994971095728186) (lf 118761215164496) (lf 33537319477261)) (node (lf 12819243169) (lf 123159664394326) (lf 12819243169) (lf 12819243169)) (node (lf 1859747) (lf 9150621000632472748108) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 12617277500) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 747675610448707598) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 12482723868) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 9298167915131978907694) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 9298276023513268551766) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 138547391594503) (lf 101165136543766) (lf 918813498284261508)) (node (lf 3959840787) (lf 1144031961552699420) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609772716176) (lf 9298194940028278063156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131109) (lf 1022413881966198798) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256777044238889312262) (lf 95666437832750) (lf 108863462883376) (lf 10256777044238889312262)) (node (lf 34638576050203) (lf 15435874358) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570648) (lf 8855364999165921312826) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1711436585663037500) (lf 1022413883442593828) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2617548835) (lf 1144027563976278094) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 131956428636256) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1008919572671840334) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 124809335324742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3457381) (lf 107761669537806) (lf 1368199)) (node (lf 1062952877964951692) (lf 1135002771930857500) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854109071898083468) (lf 1144013269854765108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 1117024657037197402) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 136348368306204) (lf 7969840201240773361690) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 1144039658134208540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308436063486623764) (lf 113255738097718) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1022425976996937748) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 98964972716084) (lf 990896384243122236) (lf 5973155865)) (node (lf 1548349) (lf 139650460008506) (lf 1548349) (lf 1548349)) (node (lf 8523620443) (lf 1080966172667232314) (lf 8523620443) (lf 8523620443)) (node (lf 3260675) (lf 1022431475763118118) (lf 3260675) (lf 3260675))) (node (node (lf 15369314469) (lf 139646903238740) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 139654620758136) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1008923970718318676) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473719) (lf 1859804) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3441009) (lf 6936696429023057936404) (lf 1253509)) (node (lf 131403519221903) (lf 139646432886812) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 963869282075836468) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1085498367919390896) (lf 9298194966416557129828) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 12483338298) (lf 107762877497376) (lf 1204243)) (node (lf 9002857884217955877012) (lf 11677630510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1144031961552699446) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 124804636934166) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224881745549475850) (lf 126452763508790) (lf 118760007204926) (lf 10404224881745549475850)) (node (lf 1564735) (lf 125358150811726) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1080976068271833164) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260687) (lf 11812167728) (lf 3260687) (lf 3260687))) (node (node (lf 1035920284480454790) (lf 139647037456474) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 1135002771930923054) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1035953265466703956) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359043) (lf 84671790792716) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 14765096972) (lf 1204357)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 1080959575597416494) (lf 6107521091) (lf 6107521091)) (node (lf 7315693645) (lf 1144031961552732246) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 3441021) (lf 972858890352525332) (lf 10403045515)) (node (lf 1450153) (lf 125351037141020) (lf 1450153) (lf 1450153)) (node (lf 132505178595473) (lf 1144013269855060020) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 1022407284762116108) (lf 2023651) (lf 2023651))) (node (node (lf 83418980732527781374738436) (lf 17046683653) (lf 7010609516003201613862) (lf 83418980732527781374738436)) (node (lf 11511308765289750265880) (lf 131953475846196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 1135043453861691446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 1022420480244023328) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 1144016568389681159) (lf 14765719640) (lf 1318945)) (node (lf 12416589985) (lf 136353804124246) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 9372026965513663807564) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522845) (lf 1022431477373730878) (lf 3522845) (lf 3522845)))) (node (node (node (lf 303109) (lf 3473755) (lf 7305739393590442262542) (lf 303109)) (node (lf 12685025445) (lf 14362001436) (lf 12685025445) (lf 12685025445)) (node (lf 121509793849485) (lf 9150611976940543574062) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 1035951066443415642) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863934074886) (lf 95666571690012) (lf 990895282181341206) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 131948912263196) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 9372026952319524274228) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 1022435872199081998) (lf 8389566549) (lf 8389566549))) (node (node (lf 117657945956486) (lf 1116988374025961518) (lf 11812012080) (lf 117657945956486)) (node (lf 94905178115550791936065562) (lf 17046683702) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586587) (lf 102260621869114) (lf 6107586587) (lf 6107586587)) (node (lf 1139548160517701820) (lf 1022425978070679588) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11208532131) (lf 8926216276) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1144027563506221134) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 124809335406672) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598023) (lf 3424615) (lf 114358739402766) (lf 598023)) (node (lf 34637904994343) (lf 98961684070428) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449747535) (lf 9371783757939645825076) (lf 7449747535) (lf 7449747535)) (node (lf 16040714415) (lf 1144050653250650202) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 138546786828295) (lf 107762474844186) (lf 5436088337)) (node (lf 99517816152213) (lf 1144040757645852700) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401683) (lf 1117005965339246646) (lf 5973401683) (lf 5973401683)) (node (lf 8121147447) (lf 124804502716436) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877015) (lf 1080962875541815348) (lf 7969885255928744820796) (lf 14563877015)) (node (lf 68723570810909) (lf 13690945612) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107619407) (lf 8412724206189379584058) (lf 6107619407) (lf 6107619407)) (node (lf 3178761) (lf 11140882470) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1026938369496236039) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1144031961552699476) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 6493893502061884063756) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3391859) (lf 738671709728833556) (lf 1384593)) (node (lf 8781505959783715651750) (lf 112155823800348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 1080962874132299828) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 9298276031209849946212) (lf 974965) (lf 974965))) (node (node (lf 3422773267) (lf 13825531982) (lf 120957017325600) (lf 3422773267)) (node (lf 34638441930791) (lf 125356003328046) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 131948912263222) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 1022408385213284378) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12483518610) (lf 139646903238710) (lf 891820485338775620) (lf 12483518610)) (node (lf 69823216672815) (lf 138552290541646) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709823844560) (lf 8486466156383682871372) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195157) (lf 1022425979412856888) (lf 3195157) (lf 3195157))) (node (node (lf 2751782949) (lf 1144037459715145824) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 837765194242801710) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1144039658134208596) (lf 1941707) (lf 1941707)) (node (lf 3260741) (lf 87970325725196) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 7969840193544191967244) (lf 548869)) (node (lf 3825541157) (lf 1135032459349426276) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 9297996778346138517550) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 1117024657037197396) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 101165002326036) (lf 7379454317793767374980)) (node (lf 62125695688745) (lf 1144026463994478620) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 8265105214304626065460) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 9372026979807314968678) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 15033475168) (lf 101166076067876) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 139649654702126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270018969750) (lf 1135030259721961526) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543862660726840) (lf 1022431474957811738) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143888236557) (lf 963872580610506759) (lf 13154189380) (lf 18143888236557)) (node (lf 140200551866543) (lf 15301640276) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 8855446073854818779212) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 15235219512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3473749) (lf 82472901722126) (lf 1335431)) (node (lf 1400995) (lf 1144052852273938437) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 9371909855430677545006) (lf 13893198019) (lf 13893198019)) (node (lf 1974509) (lf 8486529212276024311894) (lf 1974509) (lf 1974509))) (node (node (lf 42333143965709) (lf 3383707) (lf 84672461881366) (lf 42333143965709)) (node (lf 16174686353) (lf 117653784674332) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 9371954894725486215220) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056371) (lf 1022425976460066828) (lf 2056371) (lf 2056371))) (node (node (lf 810731505810817156) (lf 95666437537838) (lf 114360350015526) (lf 810731505810817156)) (node (lf 16711622825) (lf 13690830902) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509721) (lf 9150503897146556252218) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 1022435873407041568) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455658000) (lf 1117004866700378188) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104465954111648) (lf 15435874394) (lf 104465954111648) (lf 104465954111648)) (node (lf 1099008066820260036) (lf 1135020364117213262) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326241) (lf 1022425980218163268) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3342687) (lf 846754802251038734) (lf 1613957)) (node (lf 12684927117) (lf 16107044892) (lf 12684927117) (lf 12684927117)) (node (lf 121509793800333) (lf 9371981913024715604014) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1035953265466703962) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190414786694) (lf 6040027141) (lf 10067181590) (lf 927837190414786694)) (node (lf 31339638579221) (lf 1117015860944044060) (lf 31339638579221) (lf 31339638579221)) (node (lf 117661905731730) (lf 1026922976333217846) (lf 117661905731730) (lf 117661905731730)) (node (lf 16980582645) (lf 1022401787740766228) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410071) (lf 98964972421172) (lf 107764488110136) (lf 3825410071)) (node (lf 105015911211163) (lf 12482986042) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034196172) (lf 963872580879171642) (lf 15034196172) (lf 15034196172)) (node (lf 1148555360443678910) (lf 124805576458276) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528894275619) (lf 126452897726548) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 136354877866086) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 9371981930616901648462) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 120960775381080) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598057) (lf 3391851) (lf 6789077440436839301140) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1135006070465789980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 9150503893848021368884) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992464) (lf 9371972933313251541088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 11678048302) (lf 90170691190816) (lf 14026940559)) (node (lf 134702591025301) (lf 1144050653250650140) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401623) (lf 139646433132598) (lf 5973401623) (lf 5973401623)) (node (lf 7986798647) (lf 1022413882503069718) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 1144013270325116980) (lf 990910677894496316) (lf 14563942553)) (node (lf 16980091067) (lf 136353133035596) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145255379022) (lf 8486529196882861523002) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3326217) (lf 1022425978875985968) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 1117010364258517078) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 927837185984872494) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 136347495645268) (lf 893003) (lf 893003)) (node (lf 3506491) (lf 7231790286609372577804) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 882782499758440460) (lf 155659)) (node (lf 7046897705) (lf 1080990363332509798) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 8265069182209072152622) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 1144052852273938516) (lf 1663147) (lf 1663147))) (node (node (lf 2885787659) (lf 3449251) (lf 103364025614356) (lf 2885787659)) (node (lf 1369155862660448272) (lf 1008919572671741980) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461164236816) (lf 9298122882434240004148) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 9298276037806919712880) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 15436144742) (lf 882795693897973796) (lf 14161240211)) (node (lf 66524279136309) (lf 113261777895476) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 1144039658134208566) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 124804905369626) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 33537051025421) (lf 1026922978548154426) (lf 14765572166) (lf 33537051025421)) (node (lf 12819341473) (lf 16912449620) (lf 12819341473) (lf 12819341473)) (node (lf 1876195) (lf 9150611993433217990732) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 124809335242812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3211609) (lf 738668411193950222) (lf 1335443)) (node (lf 12550791339) (lf 11677319196) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 8412724199592309817390) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 9298194958719975735382) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797112474236461060) (lf 3506559) (lf 91269531746326) (lf 9887797112474236461060)) (node (lf 3959873587) (lf 1080981565829988380) (lf 3959873587) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 9371972909123995729972) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056518695862450) (lf 124803965845516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632912558071889926) (lf 95666437783598) (lf 103365904662576) (lf 10256632912558071889926)) (node (lf 34638710399003) (lf 737334) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 7896134307331279798330) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436586065756220) (lf 15235022880) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15100813457) (lf 1035941172919189582) (lf 15100813457) (lf 15100813457)) (node (lf 97322144410151951708749891) (lf 17046683738) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 8486466157483194499150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 15235317828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3375461) (lf 7305793436785970806798) (lf 581639)) (node (lf 1062946280492531852) (lf 95661135872028) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707800064226900869260) (lf 98961684086836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194319) (lf 1080990361923141722) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 126452763508764) (lf 96767358402586) (lf 2214731791)) (node (lf 33538661720085) (lf 1080989262411497500) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 1117004865827602486) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 1022413882368851988) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 98961684070407) (lf 118759604551736) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 131953878499386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 9371909862027747311674) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 1022420480646676518) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 138546787287045) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 138554572243056) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243881) (lf 9372062995410194464846) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 15235481688) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3285391) (lf 990876590349172756) (lf 1384583)) (node (lf 105015240155303) (lf 125351036895260) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656582) (lf 8412643138097551884340) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507057660081) (lf 9298240000213807661152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 1089590) (lf 7969840204539308245024) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 102266258800686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 1080981565829988406) (lf 7986667543) (lf 7986667543)) (node (lf 16712130775) (lf 1022431474689376278) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 8926167094) (lf 12617318460) (lf 50031738724379)) (node (lf 1548469) (lf 117661569302606) (lf 1548469) (lf 1548469)) (node (lf 6510223393) (lf 9372026955618059157562) (lf 6510223393) (lf 6510223393)) (node (lf 3162383) (lf 124806381764656) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952419553286) (lf 131950321729626) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 1026916379263418414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 1117015860944044116) (lf 811083) (lf 811083)) (node (lf 3309887) (lf 5903651734897633214476) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 990910674673270796) (lf 548899)) (node (lf 11879653541) (lf 1144040757645852677) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 9371873826633658515502) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1080981565830021206) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3375485) (lf 107762072190996) (lf 10403029131)) (node (lf 11879702697) (lf 117653516222492) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573321) (lf 1035926877187555380) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 1022399588180606988) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 16644104312) (lf 96768163708966) (lf 46731190542357)) (node (lf 66524279119897) (lf 123157382692916) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865689) (lf 1117024657037197366) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905708208312) (lf 1022408385615937568) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 33537050976269) (lf 1135009369605242938) (lf 14765654096) (lf 33537050976269)) (node (lf 12685090993) (lf 125358687682646) (lf 12685090993) (lf 12685090993)) (node (lf 1876069) (lf 9298194953222417596492) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 15235252284) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3359067) (lf 91268994875406) (lf 1089541)) (node (lf 11879669901) (lf 13690830876) (lf 11879669901) (lf 11879669901)) (node (lf 12249124496039062568972) (lf 9371954891426951331886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 9372062999808240975958) (lf 7584211047) (lf 7584211047))) (node (node (lf 43433863553039) (lf 229383) (lf 7010609507207108591638) (lf 43433863553039)) (node (lf 12550840499) (lf 123151745499164) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 9371981916323250487348) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 1022420479036063758) (lf 8121131093) (lf 8121131093))) (node (node (lf 118207768879251) (lf 1026916381478387758) (lf 114361021104176) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 16107044918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 9150512904345811009594) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054703836) (lf 1022418281489170468) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2885984291) (lf 1144027564110495822) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1026933971449757774) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 124807858159686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3506533) (lf 990900779202691086) (lf 1630343)) (node (lf 1433647) (lf 1144009971319816220) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 837768492375031860) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1135039055815114842) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 136347495137287) (lf 846761399320805402) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 1080990361923141660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 1008919572671742006) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 1022431474555158548) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 1026919680013271092) (lf 104466221613116) (lf 10268893333)) (node (lf 33539064504349) (lf 113263388508236) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510272591) (lf 1116994970223067194) (lf 6510272591) (lf 6510272591)) (node (lf 3416479) (lf 1022435873809694758) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 139647037456468) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 139654889193596) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 1026938369496236116) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211577) (lf 2056412) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384581) (lf 3457393) (lf 990879888884105236) (lf 1384581)) (node (lf 105015105904783) (lf 1026922976333217820) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416623758) (lf 98962086985780) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919390896) (lf 9371981942711529554020) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 12483354682) (lf 108862389141536) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 117659421818926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 123151745499190) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 10067140630) (lf 2039929) (lf 2039929))) (node (node (lf 10404368996933625331722) (lf 131950321729590) (lf 14765506622) (lf 10404368996933625331722)) (node (lf 34638576148527) (lf 126457662455886) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961569) (lf 1135019264605585484) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293455) (lf 16845766704) (lf 3293455) (lf 3293455))) (node (node (lf 1035923583082487942) (lf 1026943867054456839) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 1144009971319881774) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1080989262411497556) (lf 1958125) (lf 1958125)) (node (lf 3178821) (lf 6493974566855176880140) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 9396092940) (lf 1335429)) (node (lf 3959808043) (lf 1144046255673950320) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 1116988373153251374) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 8412724221582542372950) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 3473789) (lf 118757188632596) (lf 11476787339)) (node (lf 16174686377) (lf 131948912214044) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 8412724202890844700724) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 1022408384273760268) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 17046741118) (lf 990895283255083046) (lf 83418980840614172431630340)) (node (lf 11511308765289616048152) (lf 136351522422836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 1144050653250650166) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007707) (lf 1022421579755667488) (lf 1007707) (lf 1007707))) (node (node (lf 53328528777233) (lf 112159112200268) (lf 14496366680) (lf 53328528777233)) (node (lf 855787295642878112) (lf 138552827412566) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076773038304280612) (lf 9298276018015710412876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 120959030550590) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3490139) (lf 7674674275065304383502) (lf 565253)) (node (lf 11879620749) (lf 737308) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 9371972905825460846638) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 1080987063388209242) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 8925921308) (lf 103364159832086) (lf 113811198713999)) (node (lf 12550824083) (lf 136347495645212) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 9372062981116543303732) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 124809334865934) (lf 8389566517) (lf 8389566517))) (node (node (lf 117657878806662) (lf 1116988374160179246) (lf 7010609525898806263864) (lf 117657878806662)) (node (lf 94905178124557991190806554) (lf 112162668904506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107521051) (lf 1026922976333430842) (lf 6107521051) (lf 6107521051)) (node (lf 9335178535360133824700) (lf 1022431475628900388) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476967587) (lf 6040485895) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846534) (lf 9150593980134220103758) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457327) (lf 124808529248336) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3457383) (lf 118756785979406) (lf 204817)) (node (lf 26941189316623) (lf 98962086723612) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 8265060178308352278580) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762097385646) (lf 1144052852273938522) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436219409) (lf 139646903238684) (lf 114359544709146) (lf 5436219409)) (node (lf 103916265447589) (lf 1117024657037197340) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 1144027563506122806) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 15234924564) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1116991672560844852) (lf 990900782289698876) (lf 10805780629)) (node (lf 1423171021246464028) (lf 123158993305676) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 8523571287) (lf 8855446063959214129210) (lf 8523571287) (lf 8523571287)) (node (lf 3211529) (lf 15235072038) (lf 3211529) (lf 3211529))) (node (node (lf 56628003282983) (lf 1026938371845161046) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768226848774) (lf 8412526041208705155118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 123151745499220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 78074720927756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3424627) (lf 90169885884436) (lf 1646737)) (node (lf 8781442908838841073806) (lf 963882476215304220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1116991671688134708) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 9372063007504822370404) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 14362386518) (lf 14765260832) (lf 10134659219)) (node (lf 34638441930775) (lf 126455514972206) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270019068102) (lf 136347495645238) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466164312) (lf 1022413882771505178) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12483518602) (lf 139646432886791) (lf 7969930296323065118788) (lf 12483518602)) (node (lf 1432179320012849198) (lf 139651802185806) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709823844512) (lf 1026932871938129996) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227925) (lf 1022431476971077688) (lf 3227925) (lf 3227925))) (node (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 8264979110216524578862) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 1080990361923141716) (lf 1941675) (lf 1941675)) (node (lf 3293509) (lf 6936714439023520940044) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 990895281510252556) (lf 90119)) (node (lf 7046766629) (lf 1144039658604183652) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 9371783754641110941742) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 1135039055815114836) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 3375481) (lf 7010609506107596963860) (lf 1138699)) (node (lf 62125695688721) (lf 113255335444508) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 8412679166894570913844) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 9298276032309361573990) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 15033491552) (lf 7010609514903689986084) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 12080037940) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108003719927611542) (lf 1144037459110920246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496542763149099064) (lf 1022435873004388378) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477275) (lf 102263507599418) (lf 990906280519008326) (lf 33537319477275)) (node (lf 139650796044462) (lf 15435874388) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 9298167931624653324364) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 1022421581634715708) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3490133) (lf 84671925010446) (lf 1204363)) (node (lf 1532075) (lf 1144052852743716988) (lf 1532075) (lf 1532075)) (node (lf 13893197963) (lf 1008901980485795886) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 9150611998930776129622) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3408255) (lf 6789122477532624715798) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 8486529193584326639668) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 1022431474018287628) (lf 1859795) (lf 1859795))) (node (node (lf 98966046916740) (lf 837765197128482862) (lf 14765309990) (lf 98966046916740)) (node (lf 16711622809) (lf 13825065014) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 9298077849736501100602) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 124809335013408) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455625232) (lf 1135019265209892940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103366442483872) (lf 16107044954) (lf 103366442483872) (lf 103366442483872)) (node (lf 1099008066820260004) (lf 1144027563506171982) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178789) (lf 1022431477776384068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 122887) (lf 3440993) (lf 103363622961166) (lf 122887)) (node (lf 15906349197) (lf 16643981340) (lf 15906349197) (lf 15906349197)) (node (lf 130306960629901) (lf 9372026949020989390894) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 1080989262411497562) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190347636870) (lf 8926216220) (lf 6936696432321592819738) (lf 927837190347636870)) (node (lf 33538930286629) (lf 1135030259721961500) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369477) (lf 1080966172666970166) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114405) (lf 1022405086275698708) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 7674737348549831868472) (lf 5972893719)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 16913268957) (lf 8855401027962940342330) (lf 16913268957) (lf 16913268957)) (node (lf 140204511772862) (lf 15235055652) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 55528894308389) (lf 131950321729620) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 138553901154406) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 9150666037728258162766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 124809335472216) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 82473304375316) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 1144013269854748700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 9371864822732938641460) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992432) (lf 8855473106447699329120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 12080685108) (lf 91270202834976) (lf 10805715085)) (node (lf 103915996881045) (lf 1144052852273938460) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 117653784674358) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1022418280549646358) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 1144013269854748679) (lf 118759872987196) (lf 14564139161)) (node (lf 12685107381) (lf 138552156323916) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 8855464078357723643962) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1022431476434206768) (lf 3195149) (lf 3195149))) (node (node (lf 88858040197222780681601030) (lf 1117010363385823239) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 95663149203502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 138546787336276) (lf 892971) (lf 892971)) (node (lf 3522875) (lf 990873291277369356) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 990900779068473356) (lf 286731)) (node (lf 11342766245) (lf 1117019160351539302) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 8412643134799017001006) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 1008923970718351446) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 3473785) (lf 104463537258516) (lf 1812062219)) (node (lf 11879702697) (lf 1026933971449659420) (lf 11879702697) (lf 11879702697)) (node (lf 114912858317001) (lf 9371909858729212428340) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 9372081028500401651824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 16107217008) (lf 118758262374436) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 12080283700) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 1117019159478976566) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437688) (lf 10335576090) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888187405) (lf 1035930177802911802) (lf 13288407110) (lf 18143888187405)) (node (lf 12819308721) (lf 17046683732) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 9371972922318135263308) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 138003474776124) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3227993) (lf 90169483231246) (lf 1597587)) (node (lf 11745452171) (lf 12080021532) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 8855446057362144362542) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072813) (lf 9298239994716249522262) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 3539327) (lf 96767089967126) (lf 13758472331)) (node (lf 3691405347) (lf 1117010363385823260) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906966672) (lf 8855473082258443518004) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 15234859020) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 95666572001326) (lf 104465416306736) (lf 10256777027746147745798)) (node (lf 33539064487963) (lf 15033172022) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117015867454570696) (lf 927843783860142138) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436586065690684) (lf 16845635616) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 123156108083344) (lf 1080977169192976462) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 125359358771296) (lf 13356277955) (lf 13356277955)) (node (lf 65428391796839) (lf 9298122896727891165262) (lf 65428391796839) (lf 65428391796839)) (node (lf 3326245) (lf 1022431477910601798) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171591) (lf 3391845) (lf 7674728318260832927758) (lf 1171591)) (node (lf 1062952877965000844) (lf 95663149137948) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898132620) (lf 1008905279020384308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 1117019159478976602) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 126452897726492) (lf 990893083426488346) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 1117018059967332380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623812) (lf 1135019264605519926) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 1022418280415428628) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825475609) (lf 98965106884660) (lf 14765457464) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 136351925076026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305367) (lf 1008908577555562554) (lf 6510305367) (lf 6510305367)) (node (lf 3195139) (lf 1022424878693253158) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927599102173188) (lf 138547391594580) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026932878448541828) (lf 139654083887216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 9372081009808703979598) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408183) (lf 15235514472) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3375473) (lf 84672327663636) (lf 1646727)) (node (lf 97318524477583) (lf 131948911968284) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 8855364995867386429492) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507124990160) (lf 9372026976508780085344) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14027071633) (lf 442375) (lf 990895282852429856) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 1117010363385823286) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 1022435872735952918) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707987) (lf 8926216246) (lf 114361960628286) (lf 50031738707987)) (node (lf 16980091061) (lf 13825163342) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 9372062984415078187066) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 11811971120) (lf 3211535) (lf 3211535))) (node (node (lf 783718705347707014) (lf 136348368306266) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 1080959575597170734) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1135030259721961556) (lf 811051) (lf 811051)) (node (lf 3350935) (lf 6936669403027247153164) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 118756651761676) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1144040757645852679) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1008901980485746734) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 1117010363385856086) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3391869) (lf 108861583835156) (lf 11476770955)) (node (lf 11879702673) (lf 6040485916) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353743) (lf 1080962874132348980) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 1022401787203895308) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 16912523388) (lf 6936804525309719674918) (lf 46732801187861)) (node (lf 11511025036863824265240) (lf 125356405981236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769417) (lf 1135039055815114806) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905573990584) (lf 1022413883174158368) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10478020867438799962132) (lf 1144016568389681157) (lf 13959495760) (lf 10478020867438799962132)) (node (lf 12685090977) (lf 126458199326806) (lf 12685090977) (lf 12685090977)) (node (lf 59930430971941) (lf 9371981929517390020684) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375389) (lf 12617474108) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106501) (lf 3391835) (lf 792711606722494478) (lf 106501)) (node (lf 11476967565) (lf 13825064988) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082885) (lf 8486529190285791756334) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751535) (lf 9372081014206750490710) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 1105948) (lf 7305757412386998288406) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 125351037190172) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 9150666023434607001652) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 1022425976594284558) (lf 8121131061) (lf 8121131061))) (node (node (lf 83573018345606) (lf 1035923580733145134) (lf 118759067680816) (lf 83573018345606)) (node (lf 94905178124558541550665754) (lf 16643981366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 9371873833230728282170) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703804) (lf 1022420480512458788) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3422855203) (lf 117656670355540) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 138553498501216) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 1117005965339344974) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 15235334214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139271) (lf 3359079) (lf 108861181181966) (lf 139271)) (node (lf 26941189349415) (lf 98959670804508) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465223) (lf 8264979113515059462196) (lf 5436465223) (lf 5436465223)) (node (lf 17114718415) (lf 1144046255204073562) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 138546786828293) (lf 103364428267546) (lf 5435957261)) (node (lf 101716973740197) (lf 1117019159478976540) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486509076) (lf 1026933971449659446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 1022435872601735188) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 1026919677798285319) (lf 882808888037507132) (lf 10805780631)) (node (lf 68723570860085) (lf 13690896460) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620439) (lf 1135009369000984634) (lf 8523620439) (lf 8523620439)) (node (lf 3514795) (lf 124809335062566) (lf 3514795) (lf 3514795))) (node (node (lf 15369412773) (lf 117656670388310) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 6862999539014284247086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1035945568885194836) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227961) (lf 1859688) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646725) (lf 3482023) (lf 87970862596116) (lf 1646725)) (node (lf 105015105872015) (lf 1080966172666970140) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071970524325265550) (lf 1008905279020630068) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124760752) (lf 9298240002412830916708) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 13691297868) (lf 114359947362336) (lf 1812111379)) (node (lf 34638441930803) (lf 11677679662) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441649815) (lf 125351037190198) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 15234940950) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 102264984453258) (lf 136348368306230) (lf 12751536190) (lf 102264984453258)) (node (lf 69823216705591) (lf 131955220676686) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890896033) (lf 1144026463994544204) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 1022420481854636088) (lf 3326223) (lf 3326223))) (node (node (lf 1035923583015338118) (lf 1117015860944044039) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 7600896323561772761134) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1117018059967332436) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 6936696424625011425292) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 666610817155891214) (lf 1597573)) (node (lf 3959775267) (lf 1144046255808168048) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 1135002771931168814) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 8855446079352376918102) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 3506557) (lf 120956212019220) (lf 13624270987)) (node (lf 1450129) (lf 136347495596060) (lf 1450129) (lf 1450129)) (node (lf 132506252353741) (lf 8486511179185817124916) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 1022418279878557708) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 17046683655) (lf 103365233573926) (lf 99516071190675)) (node (lf 12416622761) (lf 138550545711156) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584074776) (lf 1144052852273938486) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 1022424878290599968) (lf 1007675) (lf 1007675))) (node (node (lf 1297054836503805968) (lf 963882479369502796) (lf 1802344) (lf 1297054836503805968)) (node (lf 104466222612656) (lf 139652339056726) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076771388835266596) (lf 9372062994310682837068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 124809335259198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3539291) (lf 828740403741523982) (lf 1155205)) (node (lf 15906250917) (lf 15033171996) (lf 15906250917) (lf 15906250917)) (node (lf 114912724033677) (lf 8855473078959908634670) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1117015860944044122) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 112159112134684) (lf 104463671476246) (lf 783705509597364358)) (node (lf 837768498751226002) (lf 139646433181724) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586579) (lf 9372080995515052818484) (lf 6107586579) (lf 6107586579)) (node (lf 7852564565) (lf 15234875406) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1135002772535476270) (lf 990895284463042616) (lf 1253401)) (node (lf 105016045559963) (lf 113262180548666) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 1080966172667183162) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 972867686110003236) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 125353251864660) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 9298167932724164952142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178801) (lf 13959454800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 335889) (lf 3178857) (lf 14765113358) (lf 335889)) (node (lf 34637904994319) (lf 1026919677798285340) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302214727) (lf 8412634130898297126964) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 8486529217773582450784) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 139646432673799) (lf 118757591285786) (lf 9731956877)) (node (lf 103916265447573) (lf 1135039055815114780) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 6040485942) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 1022401787874983958) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 1116991671687872519) (lf 108864268189756) (lf 12416393365)) (node (lf 1423205656064065564) (lf 125358016593996) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8523571279) (lf 9150593969139103825978) (lf 8523571279) (lf 8523571279)) (node (lf 3227913) (lf 1022418282294476848) (lf 3227913) (lf 3227913))) (node (node (lf 56628540153895) (lf 1035945571099918422) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 8855247898978539700270) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 125351037190228) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 5682263784414951669772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3473779) (lf 91269397528596) (lf 1384601)) (node (lf 8781505959783715651726) (lf 112156226453532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 1135006070466052148) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 9372081021903331885156) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 14362402902) (lf 10738270240) (lf 10403094675)) (node (lf 31339772698647) (lf 131953073193006) (lf 31339772698647) (lf 31339772698647)) (node (lf 972895731106496662) (lf 139646433181750) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164280) (lf 1022418280818081818) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102264984453258) (lf 139647037456438) (lf 936856481612562500) (lf 102264984453258)) (node (lf 12819325103) (lf 14362001492) (lf 12819325103) (lf 12819325103)) (node (lf 123709823778976) (lf 1144026463994593356) (lf 123709823778976) (lf 123709823778976)) (node (lf 3277077) (lf 1022435875017654328) (lf 3277077) (lf 3277077))) (node (node (lf 3825541159) (lf 1080989263820882020) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 8412553062806469427246) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 1117019159478976596) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 96766418878476) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p33628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15427f4db9a096097489045a58d8e46cc2d247179b721c5a97fd0cd030a3ffa97ec6ed0a021a5c38852978056109c94b4db98ab2154c6dc47179b7e157c72047158e2a1a4438b52a38a564a8a7f8c183031e3fc297dc64d083e11ca97cc021004605e297bc64d092619d297ac64d093619d2979c32305d51f7638c87dca5e305b44f852ef86f20dd44bd52ed8b0e190437292eca5d30de497452ed83ca16d2975c2a104a54ba632290c78e32431a973d22304c94b9635c92e38c321cae38c872aa5af163c96b52e18542089c12652dfa21242341659140a5bb00fc022849f08a54b6e0c48ef8a5b3193424b84748e5b1c6439651af843a46ba96bc6eb25614b560ed92d385060992968d077259f3fec0c490c8a427193424b8674a3bb192433850c78e56228e90988a29fef3fbc7fb8189218d3fbe0c1818f1fdd1f768ee87dca59b13c435642bf857e1ab2965c71f043a0dd419a52c9807e010c149822304994b1e19192c586da0baa961c6050ce94b063de87e2a39f473c34752bf83f63d6294ec067253a02b295ec04523094aee32684970cdd4ae608b88d88e8b192c3a252b7807e010c338860504994ad6943803f00861814150824ca567192c94352b18c9216fa957c6ed0a461c32956c64f053219c2955c58d0d8e1692429c87710a54aa63d181a68ebf22143af80668f4b20740d087ef0f4949f6245927d00cd4a06033928103914a9e428888d11354a96415878591221e12951c52d010921ee44c887b0d1d4a860d0928fa51e1e2294fc82d0ef7224c3bd529da5161d7294dc7a103511dd63e388430ee94a6607a812e9c47388c2a785510aa636c2711d2991b82156c71152998aba157c6d44db39b66158470747d782b604da3e1c7d70f85481e0cf8767a40e1d9a94bc3e908ed4a5625380848fa322343e852938d8221f6446887d0d1d1f2e44c87ca905f221441752918f3a1db6448876ca51f22143d0528d90ba1f8a945c8930ecd4a263009287854219c2942c2a1074d4a0e40f84d2a5031ea43ae476180ce1d84418527da4fa1d7a93fc82f24fb221440c527b872a19c2505ca071416021293cc0e5010905f60b3808482f705f4013817aa4ef0a941518084a4eb0a4c327827e8fcf1f9c3f8883ea4e71c8c37786510e8920a64468828a4e3059c10c80f10109476638f816d23b149be3f887e6a4db0a4413d526b852209fa934c7d310bb21dc42e52198e3e0ddc90c48a391461f743a0c71b0e821a1c19a5267a3962252409c8a5102548762c3921ca4cb038c060526387aa16ca39bc6210e6d498620f84488f2322443c8525f8f4649763b080668faf22143eb47db90861f6a92dc6230cdd4966327867490cf219c2f952578c961d0a63ec6f10e85225e35d8c7c8eab1d5444b52558e4a08b41bf834c870b1c9411683850cb2494e1a4869f0e9520d64528834a4a301f404081ae9093192c3a447578eae2122299c30905060e72297c52f010214ca927c7250de20e043a3524d8e4a0e043a5450586f6491a27fc5050d3a13fa925c6450e361b841bd8740a493109c2128032a48f1c6c3949225248b1c6c36e863d0e8116de2c385b6a4871874399c6bb0e65218e10785a6907b163c2c981f08eb31d6443185f28e631cc42f98895114a218a41bc7571079108e44c88368843108c2108032a48300bc0bc523f86d618bc125523d8b8a16d291dc85b115148e62c88593006548de44e880f90ee203a91ac5410c5a1cea919c6672463225c44c8870a45f468443751fd8c6247f2916c63724571c6c3a05229845a09fa913c58d0c5647f2912d2131145488e3dd885b911a216a910c21d04c9219643285f2a43f0dc48ea521d87aa16da90dc5f3107621dc4335219855a0cd290bc21d055a0cf290ac8352427229444a47bd90ee1ef2908c1ef0caa07ca907c05303de19548f2520d8636019c3ec876190da1d82905c3af07cd0bd6021820f03760762175c2eb0d320bd2904c77b240f224c3cf410381a6067a080c10302021ab2902c2b50691480e34f86ab09f94806020815f010947fe108820f049547f639282270c1d47ee32991f9883e183a8fbc05304260212090c0ff024147d61048316a3cf479c14451f3a1fe198c87b51f1871e43a28f7c0ff05c204828f6c0b323d718c412551e987220e6c89751e78f821ea644987a8a3cb083c8f24001801e00040e451e580a606ec0f9426d84da478e029821103e9001e00880070002019c1eb875b0fff22443ff51e18e461ba48ed51df893a02128eec759112a1cc28edc65907061d128ecc33b0d1a14fa8ebc22704a2092c1a7809501d202ca8eac7210c4e1b2c39b51d3864a0c9c04251d1a3a21cc444a87590fba21e419a85ef0d1d47462f185e70d1e0cd48e7c87d111a1f828e6c0fd024d471603c853090d320442f9875710d139368e28e4ca39722943ee44af8e360ab4370833d23621d02254c4a900fa12ba8e4c725044e0d8c1a651c78c5e0dc412751c58aa63a128e1c4b92383045c26951bf8c5a15128dec2b505e546ee41a84b907761d6440f84cea37316342d251b78f1222143b851b586460bba8d9c40d0e191ce63908738a363229c3efc8990fbd46be1558334a35b1c8439b51ab84960e3c17651a98eda224440a4865913221928d3c6b10c3a1caa8d2c2ad0675468e1d784050d8e0f328d0c8a51145) (ReplayFast.packedGroup 6 0xa329d4c07909654e9e15a82eea74b0cfc0bd53a382ae04da9d0c77b0eb54e7e0eb85aaa73b01e429c539b87024e0a9ccc5e50e514e5e155833aa72b196c3075393896e133a9c8c22706914e3e15a86aca71b208c428887d09a60b14380538b914e4e263aa8728a70f18649c2c6b90e514e0e113937ca7031bac2e0537f87c611b29bec36124094dee1d983c8a6f31bbc3288742a6930dfc9a453718d8621f2431c3230e1d17062de85c10bea1954431937103dd4dde912872aa6eb045c1ad84d50e564dce413889ea6e306ec2d3536f875e0f929b6c3bb099e10c44078824a66f150499b536b86b61caa9b4c6bb264d4d9e31386cb0e69222e44593658dfa4d8e40d8886a6c318a41e391b8a6bf0c24176535d906e1fca99cc62726714d6e04d80bea6b31d544445357882a1cc29aac10526a7056409b5351835a474a9a7c6b30b8e1bfa9a6c27f050208ac0f947c78f8e1d729a5c15f02494d261168348a68f04040925345a1fe43e437d90eaa6871d743e3828aa683171c931c61b24c54cfe0eb82eca67b4854395533b8f0a1d4a99cc6cb23714cde3168734a66b026c06053338922107c23642978dd21d0a14ac297052a0212998c383265f19643a4532d8b364cae2679329904e2152993c61d0e514c9637891daa6430874990532386ca4752990c3590e564c7e9338338a63b0394062531b8cae31f298cc0ef035d1cc638c821d06b21cc298bc6c50e1d4c2614f829b01094bae4118838a5c300bc09b529d820a04da94cc6b50a221bf294bc75d0f8e0a3293ec4ff09fa130c09b52638776166a929c50f0df9485e10e833ca3e31ba48f7c6570e8547b607180c488df180c23751d9875e0fa28ebc86510b147460a7920ca35f143437e51a5809a49f27f7c0372539229639291d691331c648e8409f809e027a449c021252d224620b91d8911b00fc8f645a58b1a1692445c6e324c522163919252895f0ddc25748838b0e4c22440c1911fdd21fe38f91ae90f3012494c48778c4a4baa43ac62525c121b61ba921690d7057c8f74857872247c219cc71f0671166e2c2859a823300e408c45b38b0e16ca0e5c03b0395073601d81cc839300ec0e443bf807a0efa1dec03d07790f0601e83c0815700dc05540a7806e029a054c037015102b601b80ac82630124098412f809204ba099c049026504b6024812c823b00e408e40b7808e02da05cc047017102ee02380ba83d3012c0f441eb809607aa0f3c04b03cd0f0e01e83c2839f00ec0e741ed809607b208dc0390235213e38f91a487b301341ec43db809a0f6a1ebc04d07ad0f7602683dc8b6b161c2da482191322082425c899109d1d8e4528762875b22941d6481b914a215a00bc86d002d1fee43687fa8f6b21b43da47ab90da1eaa3b5c86d0ed51f1643687c48ee721b43b9480590da206a401c86d10091d4644287508ff322143fc47b3910a1eca3c4c8850f111df6442877c8fe32214401479b8fe21e6a413c84b104d204642588108f33212c3cc486790ee219a430c87710e92146446888a8f9b22343e64823911a208a422c88d10a11fbe3f7884490671fbc419481d8fde2072404c7ef1011210e42188608fdb210c3f647c790861f1a3dbc8430f6d1eb642187ac8e9f224c3a747f791261fda3f4c8930fd11e4e44987928e9b22443a64841912221023d8c8910f611a3e441868e8fe72204347476590fe1a3a3b1c8790d1d17ce43585f2875b1fcc1d640678eca019a3aec76300cd1d6e3ae80668ea71d6c03340178ea6005a3a8c751002d1d3e3a78016a62b0eec30d86bf086a028c12881c30b3d48f631a858724790cd638f8334867b1c7c19e43378e3e0cda19dc71f06751ca638c87288e5f1c6439751a78e32469a29fc71d0a7d16762c2859c8b3f16142cf47d780a21f5a3a2c7230e8949960279264a563163c95852fb89264bea97bc62325ed4b7631192dca4eb088c93a48498e46212239bc7210e6d495e391925698fb1c8c63e520f841e483a908c0532421218e2c68862a4170154905523f844e48fa91ac7212469481639292048243010409051db8e46476a0f7c05303dd07c602981f083e7014c0f941f780a607da1f4c05507d10fb602a83ec87cf01541f343e580aa0f921f5c05507d51d1e39187468e931c8c3a447438e461d0a3a5c7230e9507d602981f486a31c941a840b3807e02ca093c041024d048e02081228187013c06140c7809e031a2e1c58f0b85473602091cc8273014409c413d80a204f209dc0510275031602780c4817f013c05f40c1809e0302092c041024904de02881368253010409445a78b1a169a2d5c58d0b5517062c785c08b7f163c2df45bd8b1e16f20ecc04303b10f2e02283ca879301141e443cf808a0f3a1e6c04507990f4602283d086931c941a4434b8e4a0d2a1a6c72506990d3e392834e8b5316342d445ad8b1a16b239ec7210e791cee390873a8e6b1c8439a5305809e4c126abc7191aad4aae30f92aaa5931894964483d80a620f28d1c04523454c4e1c0817a8e9b1d3400b527d81ba0fcc93e409f817e027404f860ea623019c08c877b0eb94c3e89d91370df644aa986c609046608c4356930b8982130c01953098c7a16d2982c0e508ca4c12983c6950d361c32982c09f01814c0e027805304f9355e38e871f1aad4c06363870ca3672edc2a98baaa097)) (q (ReplayFast.packedGroup 6 0x1e840d3413d9d7e3b04a66813caaa741740259035009a415c8ec90532aa6479481785ab20c216644e089db0a1a280aaa9d55302b21c52aa9c139005a1c54aa8c21303e5553e07e8155027155362dd870caa970bd42df5549857608c41a455478c620942a72c6b329c94936374924caa8b03a4078844caa8703849ad55418cda19ac307553f87022122a9ec67707361c52a9dd1d30e2954e6370922aa6ff107c249937ea7df1bcc9f755378d8a506aa9ac6190b8e46aaa99c62128070da4a014679a4ee19de33c85f50ced54c6311952f893e19baa96c6c50e6d54ae90a853eaa531ca49ac86fcaa4f0aa43738762aa4b1bc43a35523870249caa90c3d308f211b2445c6390b0e172c445551f90362252a8ec89d10c21992a8dc38127bd4a6e3af929aaa3318ac12755178ba21bf28fdc58f23f522be93788af245554561b682eca9c7538c2ce551381aa0a24053928b0f815446a7186fcaa1f1bf49b185b2aa1b1f2c444550b86e218bc39d5509a45617ac19a44c98f9a214443e82d109921c02a83c6ff2a0b214443955038c9219baa80c64b18f953fe4338764a9fb511c91554fb90a620eaa7cc59b086253de4088854858b0b143b154f585521d8aa79c4850cc94e1631693fca6bf092c128829f01654986248926097f318549c28bf8a35722ac454885310a2167437f81c326bd2fe630a91ab0e5e1ca41ac86bb17f153c634f82eca9df185439754dda9ba22aa8d5c61523560d4c39754eb856a46f4176815f024546ae30a8729278a1abc35886bb15d246ac15a94eaa9db075c315824aa9d753ac0eb8c18a9d70c8c17651ab98760ad4113862b235553a64258870a2c3458445454e78ba21674a7186fea9cb17442cd54e390962222a07c853281d53868d0922aa9bf0d6439754dd90c2199aa6dc6150e51536635e83570e55535e30a86bd0e514f3e31593ce97cf0ddc5f353ef8e4a4fbaa6ac6bb0e5139367268e66a9a703bc2bc81aea89700b401381352895534616581c8a99f056438587090272533608481070d59532e04980df016651b405f94a3883e196ca5154c990121ddaa3fc15b28fd114e07a811c8897114c2fd844aa98f111c21d860e8f4b036c3d28488a98b0aec118834ea987057409154c18b6207a2a5fc62b0b4d52f60ac8213065147e61e683c90c5247e2a5dc7b103ce095405f54b9806e035c3a954b78bfa183422754b5805a00a40bf54b3a51602aaa58c0f70306046aa57c5730ce911d6404878e88df11bc23a54ad80f214daa55c441096552a607584b0a94f04b400981e6a94b17d4301844ea94718c49fa54a182ca14daa4fc5c5077d527608287d6a937510c09185390d920402919c615246552662b69134a92f0fdc3af54958bf6183412554938d9a1cf2a48c4390886183aa47c43f01d600ac059548d90ba1d92a45c10b0d59522607a811aa90f06fc0ec54858ae614c2a41c20f03dd520608c800d014d51fe27b8138a8fb1364298547b81fe048aa3cc095016551de0508178a8eb1ec43d35473811202e4054876fa5161dbaa38c119286604baa37c0f902ea04bc3c48794a8db024c06f80c08e8346848e58740a8d71a0c3459469a45646c68d88334a8cf025c07580b2a8cb08540ec5233a4661ca2a18d2492861518e0a1945501f21dc43c4812ea2c3214437f50eda2c215b487654618bc248aaa2fd1cf10fd51763b18886a8b70ab444c5459a54e166aa2bc0f90259515604780b8a8a70ffc7de54519f623d542d88fc8a89f1eb43ae544da6b21cb2a25d30b0a014dd635e9374a8931a7c3558500a3b310148ec544790a222a2990c16d264151161049296a88705840945441844e0d32a1fc1650a6201f40d7543d86ca504c1138699069d50ee15e834ea873055c09d543781c20312a1ac11928671dec3c354318ca6183aa17c09502f150b63e682d0a857045c168542985524f2aa13c20724b950961a5834d0d3e508e302874aa843186c9f94435882e10d2a0fc11709a9131608684c5005605e2a0ec6c50e194c369868348a83718bc1b591aca83318743975417820a04e2a0ac62f2359504e317941186e246b2a07c1c30b390f8e32986f307c616f2a06c11715c1502e154887ca8130d5c43f540786c64e42a02c6bb0e59500e36691ac910b0e041b293ad110a46b2a00c6d710f94ffe07681aea7fb1b341b791aca7f7179c19d53f98446093a9fbc22304fd4fd6111860ea7e70eec2cf53f183ae0bca9f7c2b5261a48129f6d2490c1d4cfe367933ea7d7094422285aca7d34c341a753e78a464f629d5c7470e921a7c9d553e58922107c9bfc65326fd4f8e31493e18d9e46e29c0c6c727014f7e3748746a7bb024c01953db8dd64f429e3c37f278d4f6637693d0a6d71af49b553d78e5a1ca49e283530c22186464b8e47056a089c36791ab83ae46ac1a453d58dd24f429e9c50d099d4f4636483230e214f3e0eb85a6a47748ec97653cd8de616fa934d26906054f2e2c386e510f94f2615a834a846708cc1a653c7845a4df29e2c35b27871af439653c18d621aec70253bf8ec6225292fd25f033d4ef63af8770a7771ac499351b58d9246d29dcc60d049d4ede1568336a76b056c09d53b3a76632e41aa8d6aa7670d6c1ac8c58a763084c0fa53af80f601fc0d748858bea17f444253ad8d221a643a593ab8c0a0d223e1c3170f86) (ReplayFast.packedGroup 6 0xf5a950c143254204bab02c145041a04b418d96038fb61e32b00c089019602e2affc61f0ce157f604980df016557ee27583d69243248448e8084abf3195c3a455f7881e15e429b55f5812a2232af9c0ff2b85525e0269496abe3006c0118084abdf040409155ed87e6115c2445481a5165202af5c04924bd57a620780ef0955579e1d883caabcb21ec42c85b6abc711141e455e18dda1bac1f442d785ae076216cc12505b20b9435654b1875e47641f286530b7d4d2e16f934a81330524a584097812e026430755df88ba02e2aeec263016d576e3d0819eabb3116405c4ad194ea297c1ab8ad0abaf0eac2d883d8abab056ca0b55d3946e28f42af8a4aaba300fc073808488cb1194235860e90030fc41d583d7077a1fdc40055cf8cae1d2aae6c6b10e55572e30f92ba84d709ac139860eab93139c0974d9983fe3662ae3c04b2b8b1d743ed831683d71edc0f5529f828603e4950812c8237046c94f851aab87058409151c580fa4712ae0c1fb03660732002c80324ba00141eb478381b21e0aadfc1a12412046aadec03d07f64972addc40b087a0f227efc08f016d22064408fdf030e3f8aadcc6cd0d960762a08c62f0d2a5042ad0d5a10326061c74b55b783b2092aadac4e71de5212e4258858ab6715ac7e455b1813648e2ad7c0cd28c556a630495a8ab5b3b4479a8f77059a3b3aad5c0cd1d7156a61289595049d569e763814d1e49562e2e58df2815b10bc06b80ac9f530b240a581189bff050407a812c9b330bec18b4d918b1e36446ff83bb1b32364e2e28d929b2317442e38d91077637f2655c58d0b1e329c65585cb19513e9e7d38fa907f23ef295fd58b257e3d12ad2c15102923b5aad1c0df012602faad0cf01030a3a82acfcf7703263a7aacec043007e094279bc6090d5216342c98695049e092c1ef8f36ab37497437d87d90639566606995978116029aacac58d0b265192ac9c1610a71564606e80cf1d713cde17781d8996f055407e8122996332dc6584ed19e6e3b441638ec89e6f0b241658f36ab1f0394049958d888202caac5c20704023cc2a27d44f039d3e9e20083fd1f4d5626ac48191030e3b12ac4ced103063c02ac3c0d301b63a9aa40c77b2901561622283ceab0737546ec5571aae23a840c78ed0aae30644ab85581804201a4059557f849655f6170955aaaf71a548d65579a97a048aabbcfbd0ade3f22abac093018555ce8ff81f2aae3064c7495505aa0a199a7b6d5711eda07f47ac5571841608047a4556f8ada15ac7dc556d8f1604ba791cf2303063c12761ced309ce3b0aab5c8670fc60cea4afcfd70b1a163c4af556982ba04a26ffc58d0b1e38146fbcdf70b8a37faab3c12f254a146a8fbc0ff024d257e4af91f72acb172c2e88aca996f171465b55639952171c657556181964972aafc76d016d55763ce87850259556e2c685930b455566aa98e5f0ba2399aaa9c5c70b963982aa5d1cb0f9152f601380b29e3f166478f54ab828604ba6ebc04d00923baa6eac58d0b1e375c2e38dd4a79f1a6c3538500a65b3f5c7e686fb1f0947de2c6858f205f2b542e38acc9d83163c2c981f29c4717c429f4db38c360eec9964add9f5a13347e64ad78b1a16441e64acf84ba4d0a501d28b014d22ee45c88bb010927de21e89f588160f2a4f3c29d0ce1272e17f8ee087bf01041ef49c19e8a3b6c1658f8092bf16342c78957959e2b742e28ad6929b057c09448b1881603ac21f84b28ff703aca5547838ebe55523b0c7c7051116ee17a827a8b7303ac25545a3842e0762285c73f1c4636ca1efc0ff012a48e21e0c0f109610ba631b86d524550b8e36793ce801301240049024827b1d8428d405b8c5646e202cc15b09ee002e2048534801304f4026905705c613dc82e83df05d24084004905323460ebc27d86cf0b464182004c2e920420f7c026905705c613dc82e84d9027a012c81a84cd116200244a6800b0782165417a902f0b324182005c0510ad615a4815905b02ae03bc04291f7041e4104165902e8013133426c800b0012016402d82c10d9a04743bf87830ff620cc1de851b0856159c2a6905e85d30f7c026905705c613dc82e813d239a0ba417286c90d9e40bc82084fb20a6418437d8599140513ee1d783cc87bf013482b82e309ee417426c813d009640d404183df080e10148f281f320c2416c829902f005a15a42cc83c1099a40848e694c30d9e16044fa43c18016016402d851b07821fec41842e385c6020409d42e389f64174026905720c20b8c09c815702aa056481090410e2a1bec4e589e7099a142c829905f13ee0ebc1e4843d0b010b8e09e804d20ae00bc07e83e9204216e42d186cf079a414c26689cb13821bec2cc904105c640ba2d1c13d009640d4a5e90410df6272c4af84cd0596414c81785a3079916e60269057009640d42dc86910d92468c363954b20a640bc2668599138113ee0269057009640d4830813d02b6102409c853501fa1b248d1870b0d8e4084829904105ea40bc165859912ad04f60259035009a415c7608ebf027a056c27b8409027200bca6685bb07d104f675f8ec1009a415caa9902b02ae04f427d94cd026d554e09e804d20ae3afc76084fb299a136482e856b20c2554c37d93532081555e3cf877b0231554e02b805900b6147c4179554827b012c81a804d20ae554c2dd813caaab))) (q (q (ReplayFast.packedGroup 6 0x14fc2f6887cae4b12e40b69724ae4f05b45d65725ae2a5be2b68c2232daa5b44907824aae47062426a57218dc621f2911c265244616d2b8fc12b0a0d541630985d12a0a5ac2b8ec7bd2e160992b8dc5870dae591ab8cc6510dde16fab8bc50d09a53a3632b8e8cae2b1c7c41c883f10fa49bc2f7833c89931ad42645713881a0f22b88c4b9083214fa746c41f1d195c3e021803f04915c3628a96e2ae17076c2df418180560602b78c41f089d06060178180a7e31b3c9f8540b87765bc2877c6db2815401e8449007031e43bab84c85d2d695c1e0ca90eea34b115c8d2570582be51eab81c227056a0d9c1a74ae395be2b8c2e58ad8ae030794b6656ff8b96199a746c49108e53a0e7468e779cee171c7414e878ba23a1ab7ecbc71672079458156fb8b0e1d8aa7dc6bf077653ecb7cc4b92de95bde08b9088a62b214c4079314a9cf184ca7356f5882e14fab79c09701654d7e9af809504a15bc630985d129ca5bbea748666addb1d8c42654fba9f6167a1d8c3b1079d5bae20683ccadd31afc30985d109720eec20b859b29f614fab73c6eb0b7d49060159240adcb0ec41e456e380ce207424453818d8e4e042d385ab080a0ebc31483c8adc32b9455996df8db2143438051998a1a466290dd21b0a7d5b762e28e8a9037206c43756db84f609e432d9334adb3056c09c56d78b9639d2b6ac24f2bfa09e2b69c4b90a7d5b4612795fd27ed5036a068cba9c6b396c6e6855b1c695b3e15d96af06a15b3636b86350b9616d49b186fead972224b23c71d097221ea448c6b52c8d17ce20b85f310ce49bc41d8890ad931b34a0956878a825a1aa07c5d10d66184ca6e82e9050622aca07824aad8f0a8431286748fa7087415681e5060609943de87d2a5ab192433992d5256153c634894f082b3056409c56c58c9e0a4cb61c6250ce15b062f5922aad7f186435c859ca3bf12848ef56bd8c4a5aee113824aad735abca6251618ba2458417452e783ca4b9cb51556b8e3e55aaa6ec6370c260ba42e894dcad6f1ba43a556b58b8e4bb2b59c2230c4a183ab58c6c10ba25a82a32c6312a8e519412756af805200b40bc56ad8e761ce4b55c5f50d221d2a6b9c61b0c2635cab54d4132d4f1a4492b5507aa0e199aa23c5d106f65a84a2382e8a6ef4ddc9155295894a4a52934c6e503ca49a4b5156a5a9b2499ca0456a38b8a4bb2ac5c5d12b155a8618686db0dfd57962c395e4a863163ca1853e98e4a4fa2986c72526194e2e30a938aad2f1854b4b53eb8c524faab4fc699280d56fe0a495be85b3057c16c4f378bee3cda002c04d0009222e371888aa99f163ca6748af8dc222bab4ec07928f55a061ff9680a7271aec9c9546381f2518a950c0f9254158a60a19628a89701cca25546b8bd251aaa9cc6372a71595610c9654abb30344aec55df81a2577aaebc3fd2bad52c620294b0ab93051cae449e78c4a279aa39c0cb28e5534e0ae94d2a9830804a6054d1840a53429a7c6d7269d0eb62c483acabef103429a55e982ca57da16bc21705ad578e20695e2ab5315e4af454e58c265392accc5f72b51557e0c295989107187ca8148798dba220a436c14110f121ae38f886c8f7f0104435428b819e0a2caaf87bead370574a3d4009808e002227dc40509f555d606f9574ad33103456b539f8d9e4e7a9b7c40526dd4a262fc9288a41f06ec907520b880a482a457c377115e48629c5d38b2a7159d615c9674ad2f4ddca9c411b829a046ab4ad26f11421cb2b49c6e924ad5a463f3833aad1f17842f39468ad1b110433a417d843205f23e7c87b0f9e0c0a172c15f02520b94af7568b87fe03743a95689881e14d2b43c62d0e795a1610085990366072ab41c5fb08e55a062b4845d091159fe065808908ba15b4aef91a9a3521222b3ec6050c1a11dab3dc0eb088251e2b3cc5f50c0a092a3e2c7c50f4559de07784b2ac5b03acb165675856e00caa41c1bb290559ce1d795baace3193420f966f8c46183aaa5d54b05a159b630e841708614e3e392938eacd70adc15c9248acd309acb33c0e3013d599620a8430acc748c433456618d8a4cdab2fd36b05524efab2ec5910b1e1a9c34d84fd2cb7101c1f35659973e2df42ad8bacacaf1c8c32c87430d36183aaaac0cd2aa9595610b8397049152b63b6878501720034096428180fa52b213cc2810c0a09e2b29c6570cb2194460856518b0e18d43ac564f856a0d848da564d8c621122b25c0e1266959261aa8336ac8f1b8c286888aac8b087425755fb87f20eac22b95faa9130504a445643a4ba20c428f56418792584c1d8846cac7f036c94d563dac0604b2a45c10d291558ee04480cb0151005600a81caac730eacb03563788ae581aa48d491016551be01e83f924b9518e04780cd0286518ca378551254158d62048084abb3023caec55eb830a00dc06d81432bd558ce384870b020158c6026929aac5f10ac244562d887e02ca9ded3bd28a958ae3d181a0ab1b03acac6562983060682129c57502ca14e2124c2490bfa094a098c1312c4f11d41ed562582ca5742b11c18f290306a4a40879eaaaf555c0d05621a51e069ab0fc1892c15587602d81d8ac37039cb0cc44501655576aae819eac2f039c0595615823248240cf5613875e10141e45611887e12aab07c40d0a61583606b842f0151582e04580a8ac131bc4ae7560787e6) (ReplayFast.packedGroup 6 0x383c93985850ba221ec2868859111245c471d97ab85f61c0ab76cac12a4a390ab68c62f2da151aebfa8e3c9ccf5bb4b9a4ac1965e1b545a381a50d6a0ddc560835306de1324bd54ac1834a47545604ca186aa1322560cb47055a399c1bb82e92fbe229c31b86d52fea1ad471c96470bde12bc0b68ac095872b0c8e78ca09ccf5fd45d944c9861a0ddc15686d50e3e5e84a3584c89b0b39846c293411ccd5b4614896d095832b0c5609809afbe0ba2bfac6f5034a5f2631093fd06e20a841d1839f02c60ca44f3c2172cf2279abccc1e50fc21f441814d05897212dc7074d03822e1d8cbfa4ce98cb61c849fa4cd58b961b6c42d88512e9a0bec37f43338ffe581a0d2c6b52f322d1c0d297c91a0a33d44248d030c2a1ca444d889510a249cc68085cb066646bc66a960919d15f265db9799168e5f240d282ad0e3e1ad45d08bb309721854394889b279649cc5d857c99092069659786b50db60ddc73897c91c85068e0d1805d03495f26c0484b9055a1c7c44d889510fa20d42f697c92da5600e2c39802ae9f5d3c427580b8c3e4ab2c04d7bf1591601644e889b10ba2144c02580785ee1bfac02d72105f65d32c01c5cb2efd60062e597ff90d64a3497657d186b25f44bdf57fd86b25d529c4d38911115fee31b938aaff30874bec57f7a3ca09eabc9c22329d95d460b68e239c460cf29bfcd4f055a33d2710ce712f2615749bf8e20aa231ad42e89750a8071744a8894e486d30da490285fd28055fd63e482d0a6831ad49a057f383ca5d32bf8c30d229d0cc61988866afdf1c6443d887d114e226ca3057ed8b9616cabe1c16d09721c7408b97c2afd70a8497b577f8d6a12dcbbf57e9a11a47dc86b5777896e5ddabf3c0952c2d5f963b1881f2ee9496614c9258a8d30de4322821d28d15f8e35a84b70a1a1d8c94142c38b3a0b0c37f57e1900a1f62befc5d10b0a1b5438d86b5115622a442988512ea221f29f9c61b27e6070cb3c8670afbb188439d57dbacce11c2becc647082a1d62babc4192ead473e25c81170d6a0aac0b683552f8614fc2f885ed239e0cea92fc20d24bd5f5e302824eafab045cbe9c89b1046134aa30d4610e510c5635a8515062a1c02be8c8952342472ca8457cf8c4a093abe6c63d0b6d5f2e2ae8b92af9305b4564539988461d549cc96d2af8f0de4bd256f786b65bda98fd31f0e595f16155821d06755f0e15586b5107220fc41b88230f9a49bc26982d106761be42f787f2af831ca4be086151ab95f06394872d0c2a0d6456157bf86b21cb2299c5cb2e4214cc333569586ae5a52bdec0e1018138ee71e974d1c755eee8b3916d0df64502bdcc6f10d595ede3108734af6b102c23657b38086010417957b18d3e1d2a159c4c911350ac615982b10e9a1e9c0e457af87765c8abd6d0a1233613348c157ab98ae324415697a989721a3abd3c1e50b6d1a3e38d868eaf4b191491557a3912a468417454e1a9c22252563cac7270e2b02bd0c7e12f411a3ea35868f10fa49bcbd0c8a92a115e7e922971b114d51ae2f7946aaf3b591c453579ba36639c2bccc54722e95a56b4a887eaf2f2ee45d0855f16e15e568b39159099a4232bc9c7171ce15ace32796b28987103429c44c18a0213fc26083e68457140427f86a30d4e130c260805504555e4608b914f129a4282bc7d0fd2142063c80d578d994643bc682578b962a43bc59752fb89264bea115c22b0c1d5e2631184932de15e1e37792b0af0b124c20f844c9b031ca49c3861d1b015e0e6b093871ab5361e25c84230eaa5be429f93991b0d50d607a814128694cee99d812e9fdb06547f6578182da5ba2a7ac6db29e95dfe36c945d235d4fd6317941127e9599620683d090d321a4b32573fae7e04babbdc5110d6a5cd42e8977b10a61a1444786fcaefb011402185acaef71ad41dd932b2e695c5e25b9716aaaf060caab57798b0e18fc20c8866a803161ca0057778a1a5dd6bb184ceaee7208c35d87190b0a498c1dd887d0dee133a97dc41f0c9a188c23692fb09f6113405780b1017d5c8e44a88352df212e444d8823113a203cb918434aeab0ab435d9754aee305b429f576f8d761c6425b82beaeab12dcbaa576d810212b2bb5c4e310f95da62cc83beaecf0b8c6b45765877659924b2c11712c95d8e1da91b8aec30fecb21575f82d25c42baec6eb0b795d6e0a584d2aeb3105443353578c3a191c9ab57578c8e219a199c8350c2a1c64b88841906665942baac6e711315d4e0b69710aea31bf426394e48673472c41a84b902da0ce2ba7c18309a5170e02980550b851ed60f387b50f155bfe31a96fea8b71b6ca2d44c98db61322219c4170865132615484c8ae9b18d42e586d70b695d2e4299734ae9318ac2d4574781ee0462a1ad4350259555e07b81492aad5d1601c803d09a95c862e586d70dfd20562b2884110290afe2c39720845f00bc01882be845708bc1158032ae8711f4b325329a652167aba0c3bb0d7e161420b861710a6203c43392630cc210c2b9fc0170f1553dea7b8434ad971614b65573d899e209c3f9573b8b0e18fc4335739906a5be28d7c6b5235d0ce629f85f106715b7e35a96dea7a712dc9e9571b8d6a5c6ab9bc5f106755cd61dd94e4ae6702540bf573182da5be28d7c6d9235d1fb63f6878cae5f5394a74d4e90cc95a46b4896f8ae5b5c54b95c7e12e53)) (q (ReplayFast.packedGroup 6 0x1a3472083830e0628fc6488bdb97b62d1a648c36f19212f6e156871f0db606941b986b515f22f6c186811706aa552c43f4c918d9a4ff48df87388e07069435a83730db61a3472083831aae28fc6a786db147e2e846ab8d6119221ad40d283730db61a347208a3f07061c0c6b0c6b5034a0dcc36d868d2a023902648d1cf19223582720cd631592390c38f82ad097205b46e0d7152e565d426c0c2a129d92b0635a8ac09abb08747384c91822e0aa418686b506b60b443e6889b2f81262e30c8e708e071c0c5db4989aa2221f2381c6b5192222240d283730e06227444a8853239626241568359066a087457c49898db61ad44c4898b1ab62ff46ae85d129ca18ec6e092330dfa5afc1dc82af050a0a1c28a92809a9f06941b98b4715f22ebc5c9858521dd32463aa8bb70e075efcbc1468d8e0618bc3818d4f06ca47546c08d4f1c8206941bf8373192222a43468e689c831c0c6a783652d725f749fe8545044e0a84a1e94651c1f59ec33b468d8e361ad4346868b2f1536069fe87029a9f1c0c31793fd1a9d324636d8e0e8b831bcc2e04bdb855a32445ed84b902da5cb44354d4f834a0dcc35a8b47055a28fc58a830d06aa045c16887c923964edc0b68ba09a430d4c8ea4c5d861a5b7a381c703176e06941b986b52ff62eca540ccb70a011c0e0d28d2106fe398435a870315022eda381c6db112a46843818af895033604993872d15020d4c1ad8227054253b462e4d21a4d6390473086db034a0dcc35a8d21112a46848e58ab51a9e4dfc7d04d21a64e1cb454083591a41398636d81a50d6a2e849df837f1cc205a439f979706c6089c7ce53bf974249ae39f86db034a1ad4bcd84b906e638841568b46a44b48949c35201861a45c608b835505a143be10e82ad0db61ad425b887d0fc221ac19a818b2fc53e861ac950890975ad442593409f3b1c941a786a92ce139c63ee83349cd71924aff4e69834a0dcc5d99809175d398e7e593be9cbf1614a7f4e3b8dfa19943338311061e5a2a710d7ef0bc617a4a7087289c3b1ad41dd94029b83185438c86b50e520d1c44e889b10a62144a884dbf8ba25cba6c3c6372d2d361632886ef2e1535e63678d04834b06945974ca3854e501a159c6b52e2d06960d2836305664eac0d24c338cb249aa616c30d2d9917962f688352da50da610c92008567069439286b50dea0acc1b295490bca27e44fd8369194a0c343178227280e4724be4969f057a05a47378ac9185a30d4b808e6b28623704721811705521b6c35a84b9158e5c4444488392d62208c732976309a930b611383652a92328c6164c2f856a0bcc07f94ea8bcb0da40d282b306ca552437a97c90c5e089ca0391c92d3e0a9c39e8c3319461514317873d02d2089c36d86b527d630bc0e185e50db61ad445488a70f9a2b1c6488ab5061a045c1694ca38c5e1cf4b68829127d6471c0e984452c3930ce0d286f52f92501c15391c9185a05a436d86b5185e179435a88a72fbe2b1c71c4c2f985e38f43818ac7114d30b6a0382bd2392089c1b295492da251940578178958f108c25c853f0bda591a2f2cd8505d10da60d283690567069415993831af10d1e2c293bf270d0ace71d81a51ce21794159834702d24722560c30d05520d6ca1543478d6a150c36d8d87114e1c0c5ed8e1d14590ace2f28e711c7612e438e86db0d6a0acc1a3854722ea3f441bd8bdb145a30bc30a965e868f1b6c619837b0e063e84bc688a885671b6c71d8e710bca0acc616858d034a1ad4a0391c90e4a05a41a396711cbd0ace2a384b90e3a1b6c35a8ac705660dec3818f9d1152229c8778755158130b62f28e711c76328c61982a906f65e7c7108e68958f328c6198e6305521c0c2c2979c8bcb38ec36d81a50d6a151c5638fd1185a163431585e4985b0d8c0d245e5845a12e438e872524aa4d240b482a710fa20e444d855f0a7e179420987290c1e196c6df4ac79c76151c0d28e7109721c7436d86b506c63f4492a934923ee0a9c850887d11362b1c6168117194539c69c181a49cbf157c9cc8e5f181939868d9939915f2397e45387029c7706942a38ab52706324470ec30d2f21383e38182e9185d36161bd8af89b07058c0d74d798d6a39c45648ca5061a0aa49e2811706b63406a16889a99eb14e42814c2da78a2b069c38c9c856728b46198c2d17b62b042c2830d06b60aca560cc33270e30b2381c37b2f4906960d28b470e3e2b043818d0724e6340436b8cf514d6473c627836f27fa46fcb564703834a487c3814d058a1a327e35a97e4990b0a44bc94ac3ae362224b904aa7861a5c022e0d1b92c261702381cb47055a1b6c56097f50d6a1bd46828e3b0a5e1c0c7328e611c3a49cc2868e5f2aa65c6c8b8885911125eacba647039c76341425c8b47055a1b6c56097f50e3e069435a85852c8e1d8c42c8889109a383c9398d790c5a4ff456185d122ee2a9c2868703061a0becba68c9e954f1c7c55391cf19092b0e38f8ac29af31bd429786db0d6a36142e897351af2360c286974d2f5645c2707c4b9055a1ad438f86db0b0a21f441c87e11c1d38ee5608e3b2a4a399271dcd0509722d1c15686db15821c7c0d286b50b0a21f43f088392a4a383e25c8721159205b4ba9886b0a7e370461a84130cb64fd2682cb47055a1b6c56097f50e3e1ad437a946b2dda14bc7218e391a0a) (q (ReplayFast.packedGroup 6 0x2a84642816d23d6307a00bc33703c20b041bb82e9114e1f7c45488511156218431b81e90db60ab438f801713a22734550816d23d60cf460f85e70bde088410f8c8510fa37e425f84bd22c217443a68e3a802f0ddc17488a70c6e0cdc36d82ad09722b54b23868f11b6235c1af85ef0b12162c3f584af02e205bc00b41e186ee1b6c15689bd0d6e0ab41bb82e9114e1f7c36d89bd14b62a8418681e1149d296e0b69648949f0ddc17488a90fa20ab436d830303b6214432f8ad52dbe2b8c5299431194126f663f8ad514c9078645488510fa2229c1bb86db055a47ac0b6964502e205bc55088db11ae0c34b2396df0b12078229dc37709be0cdc1958a7f0a761ac454d8d868a770cdc6f345198c3a5d6226fca5b09be146419b89bd066e0ddc36d82ad171a1ac429d8a4e94b7137c19b83770db60ab435a8ad50d1a2b7c35a86db06ee0ab426f868d15aa5e7c28c833715b20a8473544df8a320cdc1958a7f1bba137c527c33703d2293c53d8605150e48041ac83571b02296a543cd7513730a849fa44df88560cdc0f48a4f0c3e379c900835906ae296c0eb84de8a774c9c710853b112a46848e593768a3326e419b8a8f149e146460b83770db618cc324864f245622ac453885d0eaa4e1c54849b9950e0ddc36d82ad0d6a1a344dc4a87950e0cdc1958a7f151e293c54e8c1794f626f254ec3770db618cc324864f245622ac42e8a9124022a6e1ac8a9695233804b5a8c1e94f70cdc548920106b254c453d4a91aa6235d2543c337065629fc28cc337151e14644decdef137a2a62527ce07137a2a7228cc61b0b0a0cdc1bb86db152248041ac8a9d054218949098a870c86105491588ab0a325b145274a918c36161470382a10c4a484c6d28643082a48ac4558519255a307a547cdf9153626f61ac920093730cdc1bb86db055a2b5452447af8c06114228cc71f0c8a087443344c98d6e5a82182c8330f5d078636d8303060a1c040f081472e7d0cde2648a8f0a3226e44de837705d2229c3ef81e9055a05b42a991eb066e0cf460b835504360a443178c77281e5e4c6f549b986ee146417488a910a22a3c26481e923aa324462f4519951e13244dc8518937b154c54c49b98aa62e0a28cca8f099207a41bb86db055a2a5c4dc89bd1bba378c310873727fa1abc63a830d06aa2a448a094692f42455428b851907220e3c42890f1225a5a840ce820b26852a3e2648a8f1c82144435a86db06ee0ba445488510e020c3437e85cb10460ab4c0485530ab2318c1718e411c8a36d41f185571c21318e64a8c9318d618bc3658e4307c6320a547c4c91c82154c0f48a8f1c822aecbee82a10a8a4bdc2ac8a8a951f13246488e410a2207a41bb86db055a2a4456a8c97151e1514bee4ad582da3702547c2a125ee156463544c983d247542648a8f2d920ddc17488a910a218bc62f8ad514b65ac454d4ad582da2b5262fcddf2d6231d256ac37705d2229c3ef863703d212bc9db821b06aa503c63c4a8f83d248d4b648377055a602435a82e9115221443e681e923aa1b6c62f830d0e065c84b6f951115960f8c55444c9aa2e2e240f492352d921ad40f491d506ee1b6c1568c6309920d5455d855d2f3e157c5568ad507c62a3aa8bc73f0dea0cacbe496c5070d31b6359951695230ddc36d82ad061a1adc1aa870110a25e82547c377055a31b42648355152260245474c6d98de60246364dc18e3e1ad425c8dc0a8cf189426f4c6398c6298cb928c9698bf297c649972518bd137e15082492cf2137a64cc2230495137e12594672d8d07a61a984df24020dc40f48553193107a61a98377055a1b6c26f97a110a21f443e69469061a1adcb5082d1059e0c1418187010402143c0f4878d10d907a60d981e889bf0d4c90084df06e20db458f4c9986da326292cc49f24b1591664c816d14c9480636d9200a7434e8408e52018d6217aa26fc6b709bd07a63db87ad03d24d3c0e544df86a61b6c1bb82ad0d1e5e8442887d10f9a480418696a105a21c0418280f50282100c26f9566aaa705b4b7a554b8c424ab2900c36d06e20d4c35a83770db60ab4bd486b52402132464c551982da5ca2a88ca8f0abe2ada544d4e1151153fe2b08a8a95132a942af8a88a4031b6c2f547038d6a0ab490045eb855a0ddcb47872b0bd61c0aa70c561146d5236a1681670af92f861aa8be0a8d757f413e54318de619542df52598c464962a16c57d2d1215faa01c18d1ff54ddeb60833ca4d7199c332968b0df929fe5a286db1c821ad49bb8bab055a0ddcbe8926b054218949098a8b0c8648ac4538755264e29fc9fac49f0ced4fae2c3948d25d94efe32796c6a6ff127c2bf537786ee1ad4bfd8baa98bb386462e8c98a4d75f4455d4ca1991a328455852198b0a0eecb9e4ae38dea299457196a0a3d71914b2251bf95e20f8c57e42af8b160abc3b14fa18d6a1bd4533830d2dc13e7611391ea9cd3089ca8c4a8195020baa733c6f30a0114ce31a85329cc31b3c721c6b52eed39060d28b2e9ac348ac197c8a70eaa4e64197872c97b71ad42c28e669313214435a858513111c0eb4793768d1b12e471045eb912a17ac8e59218834b0694346870307022ee2381c68d0db606941b986b51c820e0c3818d610c4e4ff45ed8a3e9ac328fc5a38ba1034a0dcc35a84b9176e353e1ac945a8e07069435a83730db6) (ReplayFast.packedGroup 6 0x1c7c15683470b82005c43485e5158521a653381d715a517a646d8869002e17a40d2854f1cb917a600b85c10bd2397246dc869109e170431184df0d6a005c36d86f5055a1c7c9fe88db034a14bc7e5887b11123e842a78aa091b7170431193fd09be1ad400b86db055a1c7c92c92350a820d4c7e8887d10f61d8c3f088890f9229947d0870317c521a642785c10c46137c35a80170db61bd4156871f15662a4464788690a5e4ff471b8e632f7d21a6311801724b24ff46128e3706ea353a427c5c109be005c36d82ad0a2214347208ab324b230941ba8ad51c35170626f801718d61702423c62d10d1170635a80170db60ab438f884710fa170444d89cc908f213c0d285110dea137c2978fca8b83213c0d285110d6a005c36d82ad0e3e21ec4448701061a170474788d713a1189e3678c7e8b83213c0d285110d6a1b6c38f82ad10f62224380830d10fa211c2e097e32efe1bd426f852f002e320c4de88db0d96189c63f48db9b1e236c5698e79090a0dbc2b8819b0306063c0c890ed21a64014b3d916499070ab435a871f0db61d8c40f85c1109e06943168c830d96390a641c5110d6a1b6c00b82ad0e3e320c46b854f1c95320e00b854f1cad170642781a50a221bd426f852f0d6a005c36d82ad0e3e38c455985c11c6e398c4e645c18e3e1ad428888d71c52170470d4c7f8a22327a2e0c6270e3e05b42e04c778d96189c6824c1f86b25d3a4e8cc1f1cfd273639497bf0c2a2b82277c04d009213ba427c4df0d6a005c36d82ad0e3e31ac4e68727109e27442a5889b182f3f4443e484f8d6a1b6c00b84df18d61c7c1568347109e386c55f8e4b0a1a5efc54886291136326c36788231c85273600b84df0db60ab438f8c77182e397471b8ae70a1a473c4e68c1f85c632fa60bc4df002e1b6c60b8e1b1cae35fc55f850d1c3a2a447258c1f1935305e00b86b50db60ab460b4c77802e2f5400b84df18d61ad436d82ad0e3e1504316936710d23f4443d876311121f247d08703191e143446d4c6b897212dc70d4c6786ea2bfa631c6272ef9075e150836d273e075ca76967910ee08a4b1696c698bf01e42554aa780fa4e72434c36f29251a3e20a886889bf137ca80868e950f499c532468f950e1a3c26f86f10d6a476c63e93790bea317c5538baa98bf0d64bdf88952396299457b4aa78d6a4ff45d38af7174a2a9c5894a87947a1a3e26f95010972137c37886b50db60ab438f868f0bca476c9bc8a2d148a2a1c521468f89be1bc436d82ad26f21d0c3a385f506e62b5452482ad0db62b549fe8a2f148a290c186868e9587005c5d64aa1802e18849fe8c9b06aa1c0c3e491cb14ca552c61544df802e137c5d64a918d6a1b6c18687032a1a1c02547c63908fe199253dc3712469137e35a80170db60ab426f85e51495293e2a88a92909f0ab436d86b50bca005c52544df89be213c0d28a4f0c42005c36d82ad0e3e4ff453d8ad5239e0dd49568be294f7144435a86db14ce0c3438088892e36154456d83e31525213e36d86b509be005c1568c170bd3005c36d82ad24b2188c2f48ae7151e312a2f4c4b90d6a005c36d82ad0e3e150491a93fd1fa20d4c43e87e114ca29548e78be289bf12e435a80170db60ab438f84df034a213c2a285e926ce2b9c6d097311fa24d72427c4df034a144442785471fa229ea427c1a50db6005c156862d109d2a3e1ba8ad4909f144425c86b50e3e292c0b685c1179e235c5e145c189722a4441c853f0d9617b454744df89721ad400b86db055a1c7c26f83750b822b0c6258e8f15ce36840b691cf2e622f6c65f8839107e39fc43e926f0bde2a844274c1f8c4e4ff260bc4b90e3e0cac0bd8a4b16d205b4b988f0f26b92b0e00b86db2d922b0c90f8ae38e3e2b4c8e78cac958712e435a80170db60ab438f85852c8e1d8c44487c915861c0cb588ae0958732ec5ed8c668b83005c2e08bd495430d4c64245c18db61ad425c8017055a1c7c316854127fa3f449b396470ec622243e48b210e065a8457085d115a5137e25c80170db60ab438f8ad515ce2b8455084df0d96189c9fe8a67061a1a3c2e08ada954318b42a0923527fa45d41c497f114cd17960b684b90e3e5efc44d88950bca21f254ed3872a3e5ad254dc6db0b965fcc9b192989523189c36585110d6a208cbba4a8f8a2212e464f4a878b964faa541c6db061a0d5c53ed44d0e01293e00b8a4f0b0e29f47454a7f8aa2373a527c6db0d6a144400b82ad2c8e222453e92991d16171c73f861f149d29f62a883e31b9d29ee00b86db055a27343148a4e94cb0ab49654a4f89721ad400b86db055a1c7cb2387631112207c38084cf061a0ed49f08cbe93a31ca499386151b35273635a8e8f1cfe5b2c636488f995a486463345e98d6a273494c888f11122184b2385850bc617a473c94f31b1d273625c8511137a39e42e585511cea0f8c6e149bd8d6a174490c8d9a91b732ec65688d78b0a517463647eb81ea51c219ac21d06691a3e35a8ac28a7729f45ed8aa889bf2b4c5ed8a84866f0cdc73643cb875e0f2a19ec6370cc90cde2a98e54802f0cf400b8567066e46ca257c6490ce50d7e30e861915050cf69008359147a154c00b42219112221c3aa91a128c1087e32693ec83d30ddcbfd41e1828e559a00bc37709be14ec00b86b12ff5005e19b81e903c2005c35986b5151e))))) (q (q (q (ReplayFast.packedGroup 6 0x35a42a98d50865f1b5c346832f248931fe6b48d511696157c9238d310c2a18746b38d230c9a54c222fc6910e861b3c32586330d2247bc6448c610d5e4e6c63f8c870c2a1ca444e885d0e32161c36b85cb18ee48cc0f2825719ae219c22f85b299270e04a11937c99230d841a54c8f87020d849d64c8d914e1d5442f8ab699133224645d3c70d9e2d240898b3099131b3c57d4bed82262fb2643cd0902262d2a642c1131acd320e36b86150b9654a263fcd670226342a63bc6152e9a547c3944c618d9a1b3c5e04c5d9a1a044c6b44c1f8c7218ec60a4bdb9bea38142e38dfc95c7562c6fb4ad98b96171473d45a58d8e192c37485a495ab11b4561c40907d12ac615097ce8b4b187caff93010b4a19bc556d2710e1d2aa61dd909490f70aa4361887a954305940428409081e11ba548c6b50c2a4e248d747b38f121ecca534a83827604dc37694cc94c31b1439a4a59a26e42042669130941343cc87c84cd20ed279e0ae812093b70af41a849d1829a03dc9d049cd89ea11ba4dec5df077653da4b3d1d725d9236e1169394911f0be4a004883ad7e4a9c9c3486987f60ffcb36474fa8d6093a0cec623033912f625e874e853b0a744f3485f8d765efa421c3fd2ed120a60c79706846308c4b6747fd81a25a023fac06b289512be30f84ae8c4f0db464245ef8d7e50822f4c6dd2f99179631197848bbf1afc93142d78c424ff20dfc1bf05ad170635c95348b171acc8d545898d6e4e3229dc03b2b8d13be2e385bd1d15137e1488c98877f188c33843118b8e39e2187ca65251a5fca0ebc2ad2f3229920e6c40f095506963a387490d2217d48d6419d893e19d20b5c839107e21f493785ef0675044e08984b70972137c5c8411382d6137c35a86db0dea0ab429d8113033a0694297851115063f2c35a871f10fa226cbdf87290c2218549598a62833b044c29d816b0d6a1b6c156871f033a226c44a882310fa4f2c8e585ef1fa217042868a831f9615d49bc8f2b183e29820ced3272f7e1cb439483570c2a296446d8a6282271ad436d871f055a14ec1a3872702d6137c37a82c103ae069429785110bca17bc2c385e30b12162c7e287290a9a226c44a889f0856208c414885123961d5cba284d3099e4a6438083b507fa0c4418783bf0ffa1fd43fb87ad108607342ef8f3f27c6044c27788690eb62b2c0ce84870ae1044e55489db0225179635a871f068e21f444d97bf0e52184430a862725662b320ebc53b02d6137c35a86db055a159c0eb85ef0b0e178c394889b112a208c414885123965d147e885c10a1a13bcb6f91af1f96133c188830f0aea15cc1fe8f2b1f7e307cb1f45c18d6a14ec0b584df0db60ab42e085e506b2516c1b992731c2517069bc8aaa83af1ad438f834710fa1d8c44d881f2f7e1ca4308861503ae398430a835f11b62b320ebcaa903ae2ab229dc5c10a76161c0b584df0db617a442f850d26f232cc5488ad890bf1c7c6468ab1239e38622f4c53b02d617042c3858509be1b6c37a85e90a1a3f2c998937910be220c03f816702b607d47c18ef505fe3d6a441d5f72671217e38f8ca71596473c72245e98a7605ac2e0858709be1b6c9bc871f1c2632248e78aaa8b8314ec2c3816b26f25b245e3453b82d6137c35a86db0dea0ab438f887b0ec6222440f853b034a14bc28892990e02133c186885f0b8217a42a78c5c8bd31ad443d88892532144463b93792d52213c2f445c1876a1b6c156871f11064ce464385c10b8e16646448967221d217e26f853b034a144437a852f1922151c8cd453b855a1ad438f86db10f6222429d96df061a217c58f871f055a1b6c0b586b510f65dfc44496df061a223c63b8a5f137a552c5ee837521dd26f64279379194d223e28686b50b2a48642e393790bd2236c630485f855a1ad438f86db0a7621ec44496df06125f8c088977f02d626f44e6885f111e2f0242fc71f055a1b6c0b586b510f614ecbbf97e302222224b6f8309137a0b8c28686db055a1c7c9bc885e939b143435a85952432171c9bc8d9511b6217a4dec6cd06de4ff417785f50d3e1d0a381c215074d14ee26f8b9d09be1c7c15686b50db621f441c853b0ec61f2451d8703162114ee36d82ad0e3e1b341b7933723aa1cdc29d8b592e6238545ed8e108a7714ec556496785ea5e1a46dc64b2a61223e30f8d7891071b6c156871f191a0c3438088891f9621ea434c6510dde16fc8ed948290bf1ad473b980311ae39ca427c5cb0b8e32a22f4cca711ae32ba2e0cc8b11ae321a0b5c4df002e31ac2e0865f0d6a005c36d82ad0e3e17a44278869068e2a0c441889b112a208c428887d2796472c157974509a6133c38086fd0bde16241da83fd061e177c42f816b0c3e46e43678a6712ce044a0b5cad31412044e1ac8113067605ac3a64883a64e5efc5424869909e17a435a80170db60ab438f886915ce3684548921913a121a642785e90b82137c00b86db0dea18849fe88690b0a161c7e58fd10a5e15cc44791d511060d4c7288cb51b2e2b6cbe19730911f2b8c72548698b8218849fe884f0bd2137c35a80170db60ab438f887b0ec622243e48fa10e06487c447484f8b82137c35a80170db60ab438f850d1566213c71b834706b238a4a2d837530163092427c5c1002e137c2868ab30db61c7c31093fd191e473c70d45e98d6a213c2f48a830db6) (ReplayFast.packedGroup 6 0x2cd459997eb26822c92662c30504421b345bd8b39173a005c2f0924b07c622acb848bc699131b345d58b2d044233146448af6998b4f1c5a28305002e2cb2659c3bb26d24dcc9c94ca98b8e543a650c6d5300e491264acc1d062d0bde30c86d50c6e174464a94e50cce199463682e92d7e1bfc1dc820301ba145417b84892fc20c5a64ad735191b4a9c9b44c8ba342492a630cb8104420c146308c5d0abe2dac594924b11562174b5a83e3170d3226912924a98c32bcc1828c61190f005c5944c61a78e2d0262ecb810aba2dfa618c6950d26528a60ec5d9040a5afa607c5111c81300e00b8cce90bf1924a9847e996864f1c57a47c1967e4f1c57846c9802e2ce22f0cb51278e2c0a182c5e1060a154c3648ba8860b1b243e085e1060a1fa46cf97eb1b9a154472d47e98d921f0470582210bc21fa4357885f1cb5228ebec880a8bc31b243e08bd30bc2228c4dc8304959b0a8433b4ac596f215842af8e169147178418286c90d2a1a4c56688a30d921fa41138d5f06b22b12451c6c9060a1fa411086190bc20db415086230d5e228c127821b044e088c6af92e91861228e36483050fd217846f6836d11461a543498237159b59c46de855f1c7d228e150862304965af41118d5f158a228c61845e18bc21b245c545e184421fa456685e097ff05eca3c8227049d2fb62a5857a959b2b34429830504421abc5f64bf197e20ddc6014bed8c4a0a841b693f296bf0eec30c84352e461cac0c681952df24bac26a4acd8d922d9253ac55f16f129b60b484132da529461dd868e915b0874bab485fa70e226c411889d101e12e41dd966d0ad2133a3e0d6a70609135625c83bb09a91d9631296790ce914f61dd94f70bdd0cbe18383d32e3d0c16182832f0d921d94614853d06f633f229ec3050d9214f467e86c9060a394c19786af2ff51d9618286c91ca614f419786af0eca5fec67e47658eca4f1c6aa476586ee33f22e9c5c5178914f618286c90d9a3962198c6130776174c9b44305865e1b24182855317690c163e0832f04421b2436686af06621fa41828e0510be338c60e845f86f65fea182c2210fd2186435782c10d9a1b2419787c10662159c29e8cc91a2a4f1c31b8bf1270e227442e855d060a33bc66693e51a1e171436e924708be48f229ec6af0d9a1b24110832f0f820cc429e837b169e4f1c580453d865e1fa435786c92ff62f2a198c3310a7a15741f18e328a7b14f45e543318b0a2f4430c83310a7b07a459b43318e36381468a8e8109721b841bb82ad0c7a21f43b288990fc220e4711853d06611f0619787c1115a157c19786c90d5e371c0f48cda915b1f04110832f0d92157c69a93c7270e304c44a91a12496336a3e0c32f0d921b342af8dca865f22b43f487c10d922f2c5bc832f17521b245c584b91602088430c87190b0a1abca6a889d113621745288381169e2cdc15696a310fa2f1437383e31735294634895ce915b1b245d486c90fd21f0434888ad23b62c02456c6c91716088430c85eb270e087444a8b4f106a5d7cb81432f865e1f0242fd3c71a811fa636486cd17a11f0e34891ee8bab03c425645d3a46e5d0a182c89b1046227442984b90e320eecba085ef0bbe135426781b50baa174c0a681c9060a147a3e0c6c917a517ae38c85852eae178644e93868b7b03dc0a4961487c30f842de422184421b3c3648bbe86bb1b842f5422184421b3c5c2432f8d22476a110cc8918c232342f08e410c8a1b54528922b114e1d54a6a86150c22179ca0286af115a1d5c454882311561ef428882210e024a641068553065e1b3c160869106ba044c42f8acd25aa4ac423c81db0ae209940a780d90f850d763578c5d041a1b3c16086911c8e4b54958847903b615c41328267029e036414680470f824a5c3f483fd06ba064426b4a51991a0dec2f08e41191a154c64a45e18bc222548d08c8b191a1b3c53a8a51249629b253ac6cf191a322c2f0889523421b5453a8bed06e62d7c9c18bfe97db1b5491582e90c66190c61c96c7092e303a5afc6cf19162fb253acc610d9e1914451924b24560dcc9c18cc48bc3322c64686d518c20cbc36786af16be178453a885f0e52354430a855f1ace5fac6984a7594ea294455b864506f2358434645e198c21b3c35793832e060dcc0b486310e52178430a922b114e4e646438e4696bf4da45af4c9f82d231fa646c32f26f2323264cc61529a932363678bc2990f1924a974c7fadf248549b448a38c8a08741bc83591146217a199c04d009617a20eec6410dae161c25c87190c2a172c63b8c830e5248cc548804b03ba145444e889b04ae2174430975710ce208c42885b30cca106cba2833324d5317601c803d09ad117e12d9232865f322463086af065e31741b9845f0daa191491588a718fe4e640b4970298ff1b3c67b845f1912191436a8c5d06e648ac455885d0d9e39140f297f31c8e1b3c630845f1912191436a8c5d06e648ac453875526d21894197836104aa5ae46be81f7044e0a8412786770882449a22fc6cf08be2f0a62ed383065f117c6448c610d9e0cbc7258e451aa20de46469244865f321c720845f1912318436786af065e35a463f837b19890cbe35786cf18c2322422f8c9918ba0de41974c99897239d46b286d50c8a0de46b08e20990f117c3678c871932154c62e4c99822632563678cf6990f)) (q (ReplayFast.packedGroup 6 0x2fcc0898c8f180912060898d4a836b06d41a380b5060a1a448ed8be90226324c5fd41b58d5e088430983050ba24e1c44e88530b3a218438c85850582183431c84192466199443382030902479c0da460d816a1a44182834723de08849c3889b09721abc3a188510e321964b298be5280231dc17c934e8bb302d4348925715fd14ee325925a8a2b5a9c05a446386b239c21a3c691016a476c57983470d2202d48f78b6a868f08841a3861903f616143578b411702118c51c43478d9a2e3217bc6d907aa18fc65441fb991e02d20e4c4970af502d617b80b5171d06de36c9252816b0bdc3668bd504424e1c2ec8305036e1b6c3068305036e1b6c29d80b5113621448d782f703920d1c5e483e303f50d1e31c82f719b907ee17b8cf283930c1444e8861016a088430c81fb0cce199406e88532d7e080c0db86db0d0a1abc2cd83b90076226c428889510461c6417b85850582131c48f875d0f5a06d43ac8419068d06d610181b5039107ee18281b70db61a1405a889b10a2208c44e886110a60bdc11082c10d5e131c4be86190cce199406e96bf0406166c1dc803b01f61d7c40c84890a2207ec38344c78a2a5d6c383434785ee33fa0fdc6190cce199406e96bf0406217c2cd41b78442186405a86af113a214c2cd83b92d7e0c1444d885110c21c6417b82c10dfa1bfc2638c1d068e06dc34981fb0e6248ca42fd46f0fb23252398c6fd0a2a247c277c66501ba00ec94041fb8d2614ec44d885109de07ea349c5d914d913be1828113016a46bc17b863b0d261cc41f184ef278e3092398cb4b278e3112349c639183e4f1c69b41fb8bb202d4357853b060a226c42886fd181e07ec8d782f70c1a18e466e8cf327ca344a306c2f71a3114ee2ec82f70a7618d45e7453b8d5e1c6411083051136214405a889d10a6186436b859b0dfa131c1a385150a124d3c1dc91af10c221742ec82f70d2e1a442da85b305f20f4c29d866509fa38c229dc3050dae02d444e885d0b6a226c42886af0442214c9a78c1d2d7e0bdc160853b01ba48cc68c41fb8442186405a86af113a214c2cd83b92d7e226c428886110ba03ec38c85d905ee0c141608d9b1912365c36b8635247a4d3c37e89890cce199417c81fb0a2a037429d45d990be176405a82f704424e1c44e88530bbe2da22ecc2f7175a22943068623016a0bdc18282210d5e28542ec8693093e217c36783b508921cc422646cf8c3251649c346939c8215445be45d9942a229430686051862124c31186cf0d2a1a4c2ec867509f65f6a50ac6cf142e285461892fa942f1b3445282f7060a088410d85511c822f5430c85eb24b22c1250ac0b505ee0c1411086cd1b9e4e1c44e889b10a62144b5f91af038636c450a86db19b9285618286af0d2e1a4437e86ff0a120c2454048a585ee1a54349967116fa088442f82f70d2a1a4cb38836d0d322eb49c38419112a20d4b698169069e2d4cba995d290bf1b3417b8bd48e63181431182412d1917662f2824125ed118e20c86470e6103ee64685de816b0c1411085d105ee176435782c1016a118c6cd8e0901f6395a2ecc2f70d5e0b041108305016a217c23185d919122e3c07dc61909720eec9b48c7f113a226cbd78853101e208cbb9966d086a135426780fb01ae022c0a681190efe1dac05345d98bb2171c2eb82c11b2e285c50a8e03077612e430c936918fe227444d97af10a6203c41197732cda10d426a84cf01f6035c0a6931090bf088418285c705ee394418282f710be22946ac8a7f822633fa452c4630d224ac417b869906c24f1ca4189f10c4a2292514c11319b9217e17b8de888c7088418285c70ba20bdc42f84631c9a395c73785511b920f8c2a78e3088c70c14231885f0442171c17b86950d2228a46f48e51022619249588d5906c24f1ca4182a1292a47f2514c221060a171c17b8a291c0637c42a78ddb07c615446d34a29860a088405a86190b8e0bdc35786951c82303c25c811329aa226c44a8823106a133c2a883b514fe371469b8649145129fe31186950d26193424996710bca08d4339446384420c142e382f71a26217c17b8cff05ee0c146728e410aa2118c66e4a258f7a488242fca2510be0c1411085d114db0bdc5e74a2ba26216648804a29ae0629b48fe4a2584420c142e382f71791204e68c81131ad9203687c8193202d13be6a6811319e5118e31184932a0502d618282f70d9a383405a8e410442171c7458e5d14fe0f8c2a78e36816b1b3418282210ba20bdc74785c71d1602d432496c6816b0bdc366830504421744747849f1b42125c6e78e0d0c3611e434885c71d164ac43248a2714561894b62867104224a54bb2813f0d9a0bdc6258647082a1a4418282210ba23a3c2e38e8b256213bc1e98e0d144a28a42ec85d7058220344058845102617bc23180b50eba1eb40e481b103dd13be2e385d11d1e3a2c32484ee99434d64ae64c8985ee4de46bb8305191234a40898cd09913548c17b8b6898c30de458147e98a1a32ca17bcc61060a1b5438d822105821abc64485530972157c2ae8cc5270e0d1c44e889b112a214c430885123420bdc3f48b27002e492c3e047e998c20c1411086af199e09549e387e907c6333400b8ca116951fa659580170fd1333e66783e31656492c57a4ccf98c20c1411086af199a492c57e8ca18b8e3282666c3050442) (q (ReplayFast.packedGroup 6 0x30f46258c47188a18646da8d7e9287163c8f285ff0c12013c4a1829104f9272e4e58f149aff5bbcb5f4cb58b1e2f224bfc5f72af50cd62c7859304aa07dc7ae8d7f066a07941b1858f04aa25fc66b86090d5217dc34a91ad074e0d3c745954315b632d47b0825d1d6932d666b86a90b1e1a541ad8cb505da074479b4d7f866a095466b869b0c121aa42c786951afe25fc0f28ddd07160e4c1a78adb1c2638443878e189c273ddc78c81912b3e0f7c7674e118b1e2b6c3548609069e335c34a82ff061a32d49d38cb707be3ba477081931d2935fe2c785931b790cd619a858f0b2609540fb8d7f1eb937763549406866b1a5434d8cd70e1e163c12a8ddd1c3216340f28e750d66087415685f70d2a0cd48d68e8b0c32118c56d43358b1e377412a8e1903ca0ab41a9833524de22841a9858f0b1a39d4359941125c63a2a6eec58f0b2609546dec1f71eb935fe5a581e5180d335e7eb8ddd0bfe18242fb8d7f1b7a335c6ee83090c121aa42c78283071e0d241508e851a3235b46efc6e50c820dd43e94dbd99ae377470881670bfe1aa42fb86951b7a08646ef83232f660c4433792ad054a103c4a180849bbf086470881670652377c1488c469bbf17dc70885ff0cde4ab415292b5081e250c8e94dbd8bee37742ff86091aff16342c9867106220c9419195b699af35fc1918db10b26163419281d90d2a17dc6ee91ad1b7a1824354858f1bc60e3c1a48ddf06ae335c6b44ddf9f2a37767eb8df91c2a0e241ca8ddd188a3d746ef8fa2988b16342c78c45188e171461e4e118d361a543868e131c2138667448d1d03ca31223a7c5ff0c1217dc148874e9c2b17fc3048395071209ea709c5f70bfe4a1a708c3111fad38362c685910d2a4cdc1e74dfd9bfa3c82702c45524150c466bf858d0b1e2f2c1888e849c03380420184011f713806a298fc893ef16342c889f69bfb3c542d88f289bdb37b47eb4df98b1e164caa84df79f4a166479d4df19e8213347644ded9eba16c47db4a19abe2048a4bfc97f143207944a14dbd8b1a163c6de4deb85be25326f3cfd71f5a16647a34d959b2a3da26f1c6090bee092a6efc25b1ee1373e6e7818f030a3b126eec5ff0bee49ea56ecadd1db9376e16e824e9943328437f4dcfa5b63b1a6e4c58f0b2637226e5c7ff07ad3726151829903e10a3610480d90519371e2c7859109ee0fa26e2cf310b323d3a6e0cf1f1e2536f6b6e8e7e9b6316342c78db09b6b18ec31a8c449b6332b42e28cb49b2f053409e4d959d9a13347b14d819e8e3e141658edc9aff163c6bf85d10b8a3a226bfc58d0b1e5b5c73e4d7d8cc63dc26bcc5c71fad35d608295b09ad71b5c35985c726ca16d26b2caa71ac3103c2584d319a622ed24b2c96511b9357ea068e08997b2b9465e81171c153556291941c9a9f32fc57381171c1935362fe86050ce135162e58bc89a6b034c0a4818f033d34c67208df09a53103c94a85389a47103c93c4d179c822ed268ad0fd0ada4652687c5f52d05342e7578edd031e3cb2682cc0f0e013406680872a9a07187435885cb2a3a4c9a67ec6910d2e32ca67bc4ad0ae65eda676d05b08c2462a641c6b11905338e32b841f08ed336e035806f2d2614e266bc5c51695170e32886ef0b85333e204840f08d933361ad898487cb1024a3f84f7005e0f92662ccc50aae157471e4cc59c3e154c70a4cb380a201542834ca9973215845bb4c95852209322f4c63124c10cbe36e81e524960dec45588a910ba1f4419785e8992702cc312809699230154b1a4c8f966e0dec5804c8d9752154c5e94c89856a3242618c10b02f1217e320885e8d0319143404c25a7f64daa60fc71d09721b0c6814c1d86ee5d52119c0bf26b608ca5fdc40707d12fce14182788bd71b8c2f541d78dca075a54ec4b926e12a061aa816d272d1f0e3e1941294db225439748998d1219f4341868b113110ce30e8432942f322c44a4681a18e285c34091b0942f48ac33d90c6942b0ddca9c49858c2a1caa452c6e12a11217e1ba8a6503ca4b0413246cd8c2a5a921a3c223068d17ae31f921c8a2b1b0c08b82d489df049c8fb943a890318749b543478cb249b219cc3672e060ad49f89705267d0c1604a8032855f02d4021804105e1088605a82b52f664fba0fdcb4302262caa0dac359067102d63488221016a0c140da83470db2143428a81fb270e226c4288c6d0ab6495c8f78b7683f71b3459c8305068e1b3408981fb16a107761c09608836b0abc0da8255068e02d418282210d9a1a44a808c930e864de42fa860503ba183459c85d102262d2c0f2912906da47fc0fa41dd816a0abc9bc869123de324ca8081b5068e0c1411086af0c3212042778113043a14540ee85eb19b114561a38305016a1a44649869289df08841828347036a0abc05a95010d22324c9bc84810d5e2d2c0ee8a9d1981120659a8113153a2d2a157c515068e0c140fd82af10be33b2157c305068e088424081b505821abc1578d450226339a157c63b0ba212e49c386cf2466227444d889507720a14429886110462144b5f84c71656174491986190e321b6c08982af130a13ba240c6cd060a0d1c0fd84808bb32cb42a88b26836b06d42ec485f8226351a2ecc0b50d22476c2ec473182262fea349cb4502262cb2240c48119e1183668b81131ad506d60da8347016a0c14366869123b6) (ReplayFast.packedGroup 6 0x525c3d083cf088a06a475449e39cf63eb42c6859113c610ac1e749e39f5a3f4c4fb859b13c63f4c7d689f71c0213ec46a8e4f1bae166c0a883091cba388470a8eaf0eb64a2c7248e6d1da65c147814e6d93ee39b40af947b1e2139b622b8ed49c4338847d64e5d9fa63eb44fb8e0109f623546eb859b02a216342c880390ebe1e840d495851d5d06a62cd818f0351393e6eb859b02a20c247d689f7008a16342c88ad7079e01bc04084452b0e38543ad8067251620742448faf1d4e39247408f05031e02a4b1d80071d72139c6ba8eec9c930614b054e15807200ec01b8e6d1d25375e6fc8e6093c703246b695870126586246ace7f1f5913ee7d68fd30b1a16446eb88d509f6561475644fb9f5a3f4c6eb88d50d361a54389859b1cba27dc700858d0b220f3c27d842b088a3a947548ea71d3e013437d856f01b6278c65b8e93007239224f1cea5009a3aa434d86a70a063a5427389e32c85375e30485f70b1e164c6eb820b041a081c1008f5f1e6a3d2c11d95729baf07e42c785931f0207fc0f98f5891ab39ec2cd8e5d1f5a3f4c4fb8e0111aa375c2cd80d3006e3eb42c684fb2c623ed26ebc59b1f5a063c0c28edb1c2a3c3246ac59b1f5a23546eb818f030a3b3c70a8efe9baf3eb47e989f711aa39ec2cd80d3006e39747008e7f2c623dea46ace7b0b36034c01b869b0d2a1c4c72e8fad1fa627dc700858d0b2239dc46a8ed715ae0f3c27d808108563ec4a3d94971e0e1da40c28e6e91ab166c06980371f5a163437d88d5030a13ec4fb858d0b222b5c1e7808108563a04724804d1bae32dc7694e498b1a163c0339643103a12342448e490ab6393a724c5c50ab63922740ced528f63c1246ac6fb11aa166a73bce7b0b36034c01b869b0d2a1c4c72e8fad1fa627dc700818f1cfe39dc37d88d591aa4a6a73bce771f6139fe2c684fa9cf7166c7d68fd313ee55ba73bc20d0b36063c0698fad009a16342c883cf08563fba737c0a92c76022c75d848f1e0d39b674d957d1d3d376678481831db1375634d86951baa1c346ec4e6b9e12061c7c64d7f80a235fa731c3ff091249fc28d4e61809a012c7a84e5d82a238c60a78f7e9adb036cad54d499f9256d47da49639e96258c7bc4aaf955e385c6778d4902da35b2658c58d0b264ebc0ec4cab8b1e32ac658827d0ba232ba714c0f903c1166e7968fad1c5238c47e996990d3617fc30386a70b1a16441e784fb088a13f42368fb71f823f3422b859a9cb30d8c9a44d7d9afa3f5a714cfad2d3238a272ac0e71c3538a67188e289963163c6588caa9ca736c45da4e319c623eb2714c5ff0bee38a2728c66f12bd36fe3098dbe9c8b07f412e95129c7f0ddc08f47eb82821faa71dc4550ab25e5a71bcded13bd38ce2ff860708e538c62058ad69c5319bc983895e9c473f1c2738ef09c4316342c895849c1b4cb45e58daf9fae35f47e0459b89c215a42cd4da99f6613ac7784d2d8af23872367c6b90d9d166e7d689f72d3236a470686090d5217dc6d7859b06b20d4c69683490726093a6d6cdad09c213947754dad9f6213ac7774dab82ae505a2cdc5ff0b1a17dc2c78dab1b5a36bc30c86b90e562274429859b0b8a171c33793071795387e0288105060938760778e1b82ca06ba70cc0e7035d385607f8ad70102048a3b7c76f014d384634d86a71bbb014402a85029b93013c9ee4dc7881e564a6dec4410a9936d60b0840f0a6d36c62c6858f2ab135fe07e92389af31104a088548891f013c2474bfb8b1e16445fd4d6981c206ba66bd28b2b2d32d628d8c0f0a3d312e9d78ec0860b164c2c8803f060920f6108826f1079311e30d94f8988b09c49ad4a5b81ee296a61ec6a90d2a08ec177959494b7052408c49438bfe17dc6e4867084fb171c2e28bca823f335c7c28943023e0bec2c7859304fa36f24e5c6672462261213ec27d1fad258e1808ee6823f047c4a1ccd70fba163c689858d1a1a35e468e47dd8d361a54387474f8b1e164c10881f28b93272c78c426d84da3d22247c0410b26164404d80ff0065047e08f8fd6866b185430c8e7886235c9c525411f823e09f666b869b0bee1a54956870f0621047ea08811f06a60cd42c68c3d18961ae430c836d06c62f8c6038a550fba0aa419a8a5b185509b617f8ee4823f0cd465a811f1f0e335c354869504da3ba413e8cb705dd0a2e3ce819e84fb09f4590426d84fa335c7bb86a90b1a163c2c9869500920bfc0a28f4d03e607dc13b826d23ca07e475a8f6105da3e440678963195a36c42e4934284fb335c7bb858f0b260b04185827d1e9a07cc0fb827704da479403f8eb51ec256b47c8828b02423c02145c58d011e0a2c2e28bc284fb335c7bb830d058216342c982ff1dd209f409b807f02aa0764768427d8582335c7bb869b0b1a164c34a80fd1da207647c880830b623e246e3871317a5047e08f83350d5225fc13e9349055e32fc62d835914cd0abe157835b06aa35c2157cae706ae29e213ecc4b17c60d6c52a411f996a0cd466b86a90d2a0bb44a1858f0d2a335c35482ed23ca070c17782af0bfe18242fb85930b2250440e88c45049e3cdc1a78c4704fa1d3c04980df018200cc08f95f1091e292c6b48bd49adb3bec76f82ff1dfd35a62ff85f706b235a43398d6c9ad316346b485c51105311e6258c0706b22952622d4110b1a163c14182910542)))) (q (q (ReplayFast.packedGroup 6 0x4d6030874d0026018c1da869b0bfe1a9c3548695026a08f417881eb0aea14043a1811f07320f6ead68add18ea1574639422b80c60ed456e41eb826a1d342a385f70d2a0e648d6413580c21d34009803f01921a9c35480a5009e024c02e810f282251b405f85470d3617fc30385f70b1e16442ba817b045611b41f4808306c63cda030c74d0d521a5403095692a2a004c3a68061026a03fc06480272ad25c0ca0885f70c0e018c1da80b308921a6c2ff86a70d2a08f40e88ec10a8e15d40ce85010e224cb45e58aaf1afa13947dc413582ba1aa434a805d024a029411e839905d901863a6801300c20174098c39b014b564475980d11ecd0186abe874d002603243048027072e0e6c446405d807e164c2c88dc880273abc06a848f026a166c9e78bfb00263d9477280d51ed2139c0008f170192072c06a80cb1d66032403183b51d9a365454a8189014a3bf440084552669004e2cd8135279e2fec75780cb0002032403183b50b1a163c2e480130e9e0e6c7708eb11e4a3ca478a8dfd1e420c042738f1d1c4a09c46e0935b2afa373c55540138b923abc0658001002620f41cd8eb0802717242cd8135279e2fec000805d00c2017c03187b707363c9478a8dfd1e420eac27383db0262201c00981ea8f6f1724000839b1dc117262cd81350002172434d86950e264f3c5fd932d1b5a33ba2e4c74f0b921edc77b82ff1eb91ede3a7839312c51e9e031858d1be213346078edb1d861664713459b8b363aba09aceaf01ae3f043d38eaf01aa032c75981350e9a0594207848f0d361a9c28385308f4f1d342478eaf01961e9c09a8ebe8f4f0e6c207869b0d4e1a54387850729411d360008f2c891f3abc000848f0b3615e42b98f268b37035c7e0448f8d361a9c2808eaf0002123c2cd87a70f6e1d3477085771de11ede79285771f8d1e9e03183b50c0e17dc22885771e591d362b380d50196000402e806100c616342c785b11d623c5c790883d0756139c6fe83db1af638943ff83bb1056146a2d8c5771fa5166e24785671d5e032c06b8063076a17fc30385f7089a3bb475c8fb908da0184064859b266a3c12247c5671d5e032c06b806100c60ed430385f717f611347768eb91f723ef4272859b1e0a123c76a84cd1ba907b62bc81ec8b371394031858d01f207845ca83bb16b107b69e78bfa839705740d7400180c2018c06980cd0b360004ac38e91107a3ab474e81351d4a0eac2d881cb1d2a07b474b80f90e9a0f6c23a94aa8e9b04d42758ea483db018c09a8ea50756123c74984eb2c4e21b20e5c0d30002166cac38ead019a3a4441e8e9d026a3a942d881ed009e35d40e541ed80c616342c7804303da27f20e5c00101a6166c0668e91107a3a74ac38ead026a3a942d8804f00c61a6c353858d0b1e072c02081552a9e13f46918215177607b62cc8e9a8397034c000859b019a3a4441e8e9d2b0e3ab409a8ea50b620324031869b0bfe1824354858d0b1e072c11d8e9b0b3207b46eb8ea306a22d2c3a58e3f1a1107b600080d3004e018c7568e9b0b323a4c354858d0d2a4d4c74f82f105962c5a0e5ce971d26060c30486a90d2a3a841a781cb004e4d4c61e82ed2b5a28ba0e5cdd71d460cb451940018b36036c031823d00023cf40e585991f79072e06d859b047a000479e8d6d107a3d4c0d9804f007e024c91c80f304823e2c02e81ed1f36072c3d387ab0efe1d347768e1f1afe562476a82cd02311d3602f80c9060252ea0e5c1b300be072a0f6c59b071e000406d859b1ada20f47a982411f16163411e8f3d00ba017c354858f0d2a3df417682c7194e57043d487d5062e36640f28f9b04e22f72000c0cd00023afa09ac46900ad0006000967b009e387c01f8093247203cc09a88d51de104d62cd809301920a4406140578b1e1644b2d400181260004932859a8003278c027803f012648e4079859b107a08f402b805d00be018c01e8469026a3ed47798f591e1a3d141d58d7f03663b6c0c181ed02321de43bf874d0f5600020f6cedb047a3d1416689c1072a3e4209ac59b047a024c4f1845508d21aa434d883d00be032403183b50bfe18242c78da91bae1d2c1a8811f017e095409a8dc50b3237dcaeb8f390b62201c5a587b706ee07b209ac469009e00fc04992390d361a9c2c68ba30aba2e5427e8135051e348a6ebc271017d36a6ac68ef093c7166c049804f007e48e411e80f32b1a278a4fbc3ab07ad278e2cd883d00ba017c0648f431eae06cc46a80c304aa09c47cf83010f6b1ed409648d582560174030806308aa11a46d48fb3025e0eac3c5880307ad166e06c8f70834702643bd879f034513ee105820d040e376c7af40639f5a5a6403141a987e64972031c4fb0352018c7e482011bf23d52031c1a909f6375c0d488d50402278c27d8fad1fa627dc2cd8e151ea615bc0314e159bf213ea6edc6090bee3ccc6ed955a9c0346dc6ff406380c6017c6fc8ecb1d3a4afcaad82c12c4523564f181a900c6017c27d8fad1fa627dc2cd95771db62354aad82c105ba3e440c88e0129023ab2622c0e31889380627d81a91baf235411e8df91ed9278e0d484fb2afa23566fc92be835313ec7d68fd313ee38042cd858d0b22278c7dc81a92b0a057c754947b1e0e57ac65b8eee8353278c46a8fb11cf6166c7d68fd313ee3ee406d8fc90b1a1644ad28ed70072) (ReplayFast.packedGroup 6 0xb140bf801d00ea31cc502886f043608744ca83632b3a07bc4bc85f5249622ac42e96a32dce284a437c1e910ea286c4928c73140a184c020804512e625ac4378d950b32425416682cb22b20e548a2497383d221d450d892518e6281430982c50c8a0104021804521025c3c51582cd06c6199c4ca886f06f21d02492c1e9124a28822d6c5ad058924960f4887514360b144b98a05124a53724b9c043008a5d224b7c6b703d2511c4bc496b83d225ac162496d822e273a4b5cc8b12f124961bd8978924701cc03a891d923a0ca445c491d8082010c16382c920f922e60208043220a0b348424685855651a22d6c64503d217944bc88af1329117e36a8353058a07a4a3482ab06da2582162c2c502fe07a4b64893e858b07a40bf893f12460b1449c862108be16b445c445f82fe248c0208685125a117c846468582fe07a41b8893e858b05fc162892c8b5b05fc1a983552b3a089c493450586e25c3a162c17f124605fc0f4893f108624d430986370d82010401f804306e2092414184cb12760b1436a85d12a0e04d6163813489971b14a0942c582fe07a449f8843126a184c36085850e360104021804512761b542e894e70b3a41ec886884d09960b1222fc117117107a648e86850b5a14140bf845f124e07a4492445f923a117a2d6c6af0d761ae42d689be923b1a1445ec03f0086089c1b195468d0b24744d7868506e60dec4b6896b2392327c4b746858d0a14144b988bd12d625dcbd19368917b1a1445e97fb0a0925ce34288bd0a0a18dc9c5896c917b1ac435d89c88d0b24742f289b1130e1af428286150086536c92397fb112a25cc4b691a1270248b44b8868507764dd445e49b18a0a26744ac896a935f05fc471491d8a0a05fc22f8929125a249c9b488952342247222fc505135e260c4b486bb08bd26be282861506f21a041ac88c10a0a18dc35d938b1179261e28289451296256635d97fa9257045c159468186f21a0248eca15124924161b182488a0b21d428289c69203089cace4681843a1a02282c50510eb189495a45058a0a25d2346c379281118461a992f28bcb010402180b506c246f2282c03f0086240430885050bca27bc00b8875130d179603a8073065205fc01f80450aa6157c68b868d1276248c495830d092e17948a29003229210bc494468d8dc21aec01f804306f61a3415482ad10ea251a308c9010dc21aec0bf893913da24144ad45058dea240403a817f003a07bc35d92d7256a184428284b90e5222548d0924b12460aa448e45058d7605fc499850513d5247603a817f003a07bc370871b11364f2c684855f0aba256448e89b113ca0f8c5074959935e27841f18a0c923b011495592d713f924161bd82a90d19240663180b5008200fc0218901002e0db48de88771321240601f804317960db443b48d580824b120bfc17f007e010c64a47d5855234220bfc17f120224120bfc8d5123a2aac0bf8727008201143ea85230a965eb2480c91d0aa62402466c8cd022e25626e2c8bf022e25226e0c6c70b5936a605a886282ff05fc48b45ad8086011431485ac9b33256c08b88d09b2b18dc3334d7f8c422982639c043008a31ca555caab11aa010c0228c73137d2aae555938702fe273a658c18503063fa2555c895234224744b692c9138e28546bf4989937e25c4089898c91ab244c48e88d51962260c00b896c91ab32c44c4835311a9262655589130d6200fc021898904464b241488991049a2614318862b113a2604ba5898c9313247455589130d621b5438d803f0086005c11192c911aa0a444ba836d049a26144a2862b113a226c155897110a6262264ac2230c623252555c17f155535fe65889829557273c5108aab278e278c03a80730652258402092b9210935ee4aa85d112b535b601f8045203a461421791969a47172c4fe4ca18d620b341658ca09a131614949491da6622472658c36311a9201e0b688f282ff0dc4403401b93322374020801b003205b40bf906e98e71b1c2d54c638082010c9634bdd9fc641cc0c2906a955725e40898994953326344218994952b1b5c2e5929893c725e44b0830d144127061c1960892c71afc6d948fd87ce141a46ac2912e1d210e3658c62900f088c317959c900323ec2af89028fab24042ae88fc802b166400a88428f6f03943db43cb880a0f2a3dbc40708d212b23d3c037008e55823a6c25d05111c4e33184012685172690893f703dd16c6068946e8a07510c05a95ee891f050caae422ba51e067a0f6cd17153104d6165908a82631b949f5406188c211748bc40139dee1d3403085b101921d3470d8135026201843a680130d361aa434a93cf17f607b47e38fb31c4608ac11e82ed0e263f3cab487a72b0508ae3a681ed026203242fb860904961aa434a81cb05de32c20f6c061279e2fec09a80630e9a004c1208f6b1f8e3ecc0678e231d7a57f421581ed099a3b640ae836d025107b60318dd31ba215444004135a82201846de801282631d340b18061002600fc06486090bee04c409a957d024637ac1258023004e08648ef80b2826b1a6c3a6806102621a9c2bc81ed0a061a6c2ff8743023e15e41158c5c826303246c140618e9a004c030848f026a04c435386090d5201740878391072e166e1a4817a891f018c1da86070bee1124afe8fbb01a23af2178c1650aea06ba0f5d4110a95)) (q (ReplayFast.packedGroup 6 0x114400d891711ce185447986bd06ae3572130c03511ce21d450e801f1366098444a89d32396006c513861500e601c4020804300ea01dc16a833b14460cc44d48dc1141627c446e896509724dd42cc907c8663006c01a8a27066231cc503433b806a010c02285d12e92281a16ac01b006a289c35e817f128218ec91985f313320aac1ab821d06764bc446e4261806a21d450e801b144e239c35e8ccd11b9007e01a817f003e250416a8999043a006c51388e706ae0aac43a8a1d0c2a237413094d885ab17cc01a801f05aa22f44d442d5806a21d400f8a1d02fe250431d88e700e601c403a807705aa288c1b182272b3a25ec315950514150b56215801b006a289c0398071008a01d403b88dd06b631cc1b18a0b05aa456200fc01f23e2244a00fc59f003e17ce141803f008624122cfc01b122e1144473817f11c61854476830d0d6e5c042d6859f131d17ae30a85ad86ea5a92228c875121d007e473887502fe007cafc845112720e044ba899106ae04d4506859f8dde47ba228d1f1003e1854afc88e702fe1144471861506e61af4b52817f003a01d41c081ef12d20c34b808505ae322d2a228c37302fe24ecb5283811325007e00f801b23e2278a00fc01b10ea286c00d817f127e18ec32b874906e60e044bc8995003e10b637287d2885312ec29f4261912a472c978833a83d300d40bf89410b8e5c6449b401fa6f2284a00dc37100361b14a0a401b83d20dc400d804100860984175895d110a007c4a34261ad9201cc03a832883d30dc4039804300ea0b0426581e904c2442416583292281098626582c1124507a626582c106e201cc0208075123a423209ac21d10bd01862d68d22803f252c08989448037007c01a84cb1446006c4fc8073008201dc4e985390a22259484e401f806a132c511801b1086281c038807705ae4e142598a1d135217446b6401b8e4200d40bf8019003e04d4b3081e90b0a006c3108261023e25044d482d513e2186c38e92bb136610a4323806108f21a3c10d9541256d0186a81803502fe01c400c801f008a01dc06189b307ce0182162c1e50bd50186030904f08ae413200dc1e9026a598401a8071003e01dc00d89d3133a271c37491ef26f226ac25689c307ce11f42e28d5523120f544db401b806a09844f881352d9254dc4b2801a84c304d437493170d8a1d0c9ef85f5071246b20f4c843121104d64218135140200d403a807300e201dc4218a0b110a262209ac17f00e601c403a8077026a24ec45d81e914f624a20f4c17f03d224e4499892d0ba2184c02080452dd226f41dd8189212507a60bf8035128224cc35982c52a0224a4496893124ae12e428686ef1b66171c49b4135826a234c020804513925b244ae811714f62aa44d24135806a04d41308a7b03d2274a130c135118107a60f481350b0a221431796c906e2252cace89c7133a26ec6b9898305560d54403821b0c76105cab54135826a07a401a88dd008200fc0228a1d0ba2098416a9093201a25940ca836f22ad098601a8041270a15044b2909e826b5b242c287210032007c09a842b0c360eec03182610c42192c216871d082e495c37792bb0ce219bc228842908f255042e384310436228c4d6442d8b3e231a130c3bb0c3610ac0bf8071008200fc00c801d008a01d403b85052636030c256937903e216b42ef90931f564034828917f224621346cc88cd085a0984b2845ad8ba2171c506450580ee0eec0398041008a14d422885d11b3214144f0445187764af209ac84300e601dc2d684510a6a04d46bd894912a215048cc44518de21d0c47b86030bea00fc022854108a104d62d68041026a2784461899f0ba2045c2a0909e826b01dc03985350b5a143453d8041134604d42e8909a8b5b0b14a8088bf129226844cf88850e3a1b648e789808b3f26ec0398041008a01dca8089530a6a275c08b85058a1a424222fc71d0be50b5601a89a90776274a162c54125b907a61508504826b37144ce4035806a132c09a82d512ba0dc4317959d044e264c0f4835511a507a61628035099604d41b8862f2b3a089c4c983790c0a086cb87828305aa2574322868510fe1b4c36e87e32e3a283a09ac035026a0d943178900826b00d416a81e9026a0a0c28241e98daa21d4162899112b61a141aa88d0826b00d442186d505aa0b140f48371026a2a644aa868506aa232a09ac6d5058a191402086b30c261744a6e86672a0e0de44398947108a04d42ce42d5ad9200d616281e90082010c01a85e512f2265410e80170b5a1844510403583d225840f48035144221d450d82c5008601144b79749140900d601a804100860b5422f907c85ab07a443a8c73140a1b0450d861305aa00d41628645007e010c4bc86e124961a14455899510a621841b188bd0b3e19a47fe842f134d117e22f8035058a07a402182c911720e3c4bc837b2215117e16a80350086440216ac03503d20b1432282832e1e0d4c1b188d9132a0de410e82ab0d0a1d0433d87c912da0b5201ac1e910ea286c45982c50c8a010401a804510de0a0c14282872e1e0d4c1b1836d11b226544b08379043a117c45782ab0d0a1d04510867b0f9231cc50289cf022e45c484a908f07720e348e89076924b0624866486f924a0b1432281e90082010c43789610bca0c8c4bc899505d608741a988ae90df24940f488751436) (q (ReplayFast.packedGroup 6 0x25e460784d30cce2184412473b8d821614160888513261c7444b81c311821cec7048d5f0972228c40f84d509a6366c4cac979181d1cee39d869928351cee91f82830c5e0d941138251110a047c390834f26be1ceca6386332a09225e36d830d112e2654113888506ca38244ccd7dd054250f470791c6932b264c38e830d05521b042c282c1110a0d9425c88a3109a1f242f782d3022e357c54297dd0a825fac5278d30932722145d649918972105c1dd85ef131e21542b488110861263e1dd932b0bdd263638e921a879b02049d443b387660f324c4c219042e092215bc2ed056e07ba3dac0f51f511ece21f83c8846f03ac11b809729211c4e0a3851f254a030a05bc58d0d8e1ab2007c20b0e2500360fe87b30ee202dc006800f0f69261e0b0960e9307117405d49818dd625ee363870e92f30d9491a497782a657123e9c16d0fa525d620b952b264d25ce088830905dd25c68db960092df0bfc24749698d7625a49b994da92db102c256496b8a461bb4980496989725d124b2c037007a187421a4961828a0bf4487960323e9257617f9434803300646ba495b803234a24aac0191921169600c85a48cf3006433c495380322a8210fc019043d254600c91de9297006494a4949803259aa4a3c0192ce905f600c817c928b0064a9d494180324fa249fc019261924ee00c930a852b006414a493980324d4249bc019261124d600c92a29267006493b493180324922210c019084100ce00c8032810b0064042492d8e4a05ea491c0b5071a0e444918929a36a249e34f870e924703fc0bc8393071a025431280ff28ee093a48ecbf106f60de466448878992228c44349178e465ee2489d5b92359243e0a2812c92131afc5af42b180760ac20d4c04d035100fe1ff803e920b1c7454e4901ad8a520a308c1650c2107c60a781f0891f03e42474015840e005247bc61b2ec90bde35982f6915b1c7445648f38d4610b246dc72511b516c602385b091db055c0d748e78e7e38ea471c6bd1999237635a93d289ab1afc26a48d98c3626f229ec61b0a7923563588c7683af0dd40eb48d38d764e62468c61b29f504660a081188d1f03dc34745ab81ca16aa466c3f113ed232e0c18a5a84c30ad41304035881200d21a3c383068d217e1c1885e918f02d49d348c3816a4e3a176c0b505d90bce05a82f285df02d417746d1816a1b42460c2a106c65af22e0c0b50b81162e05a858a85630aac15848bf84465b5245ecad723f1146638c8518917702d461748b98d8650aa459c6bd2d2922be38e91ce91471adca7a48978d66539a43fcd9100c521d605a94ea90df185cba1485f844630ca421d5df0ada4a440d0411981ea04620d4c0db0351201e21784628fdb050407a84eb0be655b201fc569007d1f4e1ac931e8f8f285c993474d8d8a01ac02a805100de1a4434b8cf48e9707f43e3874c8e8327ec4f9855113691b4e0b095930da61bb429846d382c2526a347c18b1f51030600c91d2813b4c1406280c1096212ac04e864f2cdd1a1622a8e3b2f2e15445d6467f89d64a82308d2510a6d17ce3b98803017200441eb45e582960b2c18b45ab88d203022cfc42b07520f221bec12d0fda0df2282c0b30486025a281c6b10d76379226bc6b10d7a225a268c5611721118e0698e4888a30fe4200917a885b058428143678db2143c63643038fa21b6c1868d8506050c6e18d8133ac0604ca19dc29127ee09e49079678866342340c7900884c302d41b382ec83e3061408141e9828e05148a541bd97722cbc1bb8b4682ff00eca1340c3828e04ba03bc4d70cfe134203ac62f0492093c038c1bd03b1010600c804080870064556404182fa1c3a01fc14d09ca32d4952886c806b13dca3f802f07d1007617e8dfe80371aec99e96d28033006400d82a7016a0db4bd9401b806a006400d897b00e20db401f401b80ee006c02086b90c3200d40bf801d12824bbc10e8e7106b2237200ec01d00e20d4c01fc019016a5ecc34f803f0086030c1c7874b00c317d43028250803b01dc020801b25ca22548e5806111362144038830900ea05fc00e81ef0d72299436d81e90dfd0186030817f127629944bb407780ee006c9c3804080ef07c44b48061132605fc4938035133201d400e81ef0082227442e96b50a0901ce9bc8b4a80e3006402188d4808b0dd4231404183e200640228041273e2632020c019006a05fc0398071008200fc00e8043008a01d403b8261273e282c1b680c303de25c4175887705060dd418489ff2e3218ec21689fc85ab299493391a684c300640bf8045273e24d20f8c5e50031006e00d80c383e2006200dc019003601149cf80c30542286a061c01901860a0c0f8c36d2e1d030e00d8a05003605fc49f863b006a289c00c801d00ea17944ca81ef12f208741ba971925ce284a030cc630031007e061906080330984473801b02fe0104021845105aa49cc0f88061003224fc49b8615003e24ec36b90a31942444a0f8c043008a16acb5585a88033007403a817f04c20b5493981f10032030e8bb82632251018613082d524e6114443a8061003e283c2e28a00803f0b549ef826080330b5400c807102fe007c0619049003a01d40bf826105aa49cc0f8801900e2007c06188e70082010c819902d203e096c16682cb206e41141ca903e85ab05fc47188e711da0aa4130838106e6) (ReplayFast.packedGroup 6 0x198c8514db3945a28cc5188a490b5a28ba6cfcf231da9366e87b9099030643726cccd8f21d134a669490fc9b2b428487e818321c136464d78d89030642626c7d081030643326c4d1f321d1361604f80bf0bf600ac56a48bd889652dc20f840d117a0ebc2364d7ba03206348b44891948628ec51c8a371122291a6afc1451abd35d65bd8b6b16da5d5459f4d73832243526b6c17b110111262fb86070891358e4a382ee99d71b6436d86d719d5357e17f800c9ab3020c6ac4d5d80fa01e429a4d5980fe14d20f9c03103e534c66b0844c9a533fc483681851fcd29a60b3832894b728cc5178357149122064408a5b14d23fb48344d0780520762128c5f70c12094217bcd0705ed348e11a82430c1d34662fb8609049d3436b2680b285ef290c5208a3b146e0bdc5234d07a1f645a40c8909e9a0b17ec9dc4c958bea5f5a414cc95105241d264ad007032606447f3482990523fe2639c5d10b963622383c65f0e0d255e6398c948e0f55944ab470588120faa04cc1830131196693986592fed19ee382867b0e0d33d630986b329c631b2653d0b1227a0c0488b484f8cbe213c2e88ca6813330449048098930b1854a8e898495b32b647438e72930b1af44c24cd1809a012c0239030999b00e401e80371fc93286b0e94871941325664a9063028a41c21f4c46f08120fa25ddc167042e0ca22e9c5d3177e172c5dd4ccb85fa123a2e9c5d10ba5327e5bd8b3f06ae2c32117c591045d114606d8049028651bcb1544258092327a1f4c65708e611bc21283e88353036c0d087a10f461d7c0d48450997b11848a34c73829231ca501c0890206280c3cf4ca18b261ab264fc04b008e408a512c63b14492fae1068bea992b052c0a48141214d32467ba8f710d59201e8668fff100e44c2645c9a517e91de63bc919707ee462a3bcc40107e6463a3b5c7790efe1db43b5960108fa58ea63bd0392bb244ca619cc332052032c7fa4c73829e050c8324c63809e037c0424c3381a603347ed49cb8c2a1ac44e54c2fa5ca1ae4a2c440580aa10140424c118292067a5f8c0cf01aa3f623b7c76f2c010a2e05c876d05152fae201959a97cf03ac259496181f225825eec86d286652225afc1652c1d2b5e1cd823d05d92ab62fb860708992aae22c95d92992233223dc0d70ea61d7c3b687692c0211ec05442db816a0b6c3564aa9a23207f48954aa585920b348814aa182b6255223ac4e72b9211d41ee4a9d84de0c5e10881ee803b050417e801d2c060c5a54dca9911ce154c64683e315ee2e045968a9b17492a6668b8b829103296c0c9888094d7161c2e5888694d3062c0c68fe094b73fdc5ee400d84ba00323f6c4610fd928ae1f984570fd91c262308708944f465480d842f2305288e81c84592265288622e845720ad28761028209220124964928ffe9437005c5704a1783ca2352509c40b0965283e19183a0941b1b0ca0f4421884247f2505c2230b1a18ac30748a5a396468415683771149281e91d924a940b03fca17470981961fb21d9c40d0e121c2c0df83b30d5928061d587f10ff2527c1ec411d828a03d4164811c93ff03e41ff8e29181e1c4a13fc20d0072052ca4b40a18136028413f49fd888a51e24fdc0eb081658424fcc10502b127de0b2853093e72cd41868bca93e31b9c53949ef82da2d324f6c16d16590c461888b5293d70aac1568c5293c70aac4f1496fa10a41dc8378fe920fe419c0c2896e937f21144df8bb88adf43ac8a6856f229127961bc8be693c70aa466149e18aa22cfa098c2a902610f461e597b507a1275e31b86e10cd248bc91649d38d7e46ecb7c48e78ace239a4e7c63b0c7218d460849c98932125404249c78bf617d4027805508ed270e35f86c3195926febe58ba0937b2afca7f8aa4937759644dbc9b509a22dba4dac55d0abe2db24d9c32329e20bac21693d090730eec41d8839101e208c21a819509a926c62728712935f433486e866321c521164d78845175926be2ab8553172126b62b6856b232526ae583837b15d126a64d48d631a0e0dd461a49a993522ff41bd8cc293530de41bb8bea934f268c59149a586ee2c124d1c37906ea2cea4d0c21d2e75142e28585590aae2db24cfc20d2bd5239e473855316dd2676041807f0a612666535855314d1265666582a918b509d613a93050c1d264e6b18d590aa234da46cd107227a0b2c84348c1a142510c8cd45b3835616cc29585790cf116ce0d68945094a54f226ec6d910b62144a0085b309ba1bf2451c6412f4d0b4eb6482d2912f1ad468242d385a6221459048458a9e2e7a37fc6b3108a21442ce86ff03860c2417642d386ca4754169473b861a1b6c38042d38996221439d8dfb0e76221444b8d8f1cfa343418682a90d6e392c317822706ca50f4569816926be045cb7c81c310721f341694897910a1cec73e8d0d0db60aa435b8e4b0e3a18bc113872112f237ec7328c0f15a612e42a881171b86134c8fd881f2df639d239dc2c10e76225c4428979191a34c244bc8851b3e221472d84170c5e089c1b28e0b262a209465e84d48e77089c44283650e76225c4cc8d18912f225c0e1888514e61b0430985d10b3a21544138ce5110a33fc36084b9022e1354269899519a1225e4428a7319fe1b04317822706ca230491f82511a320a0c14880a319ca184c2e88bf50972045c46c863b19a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376a140d0fd2036061487042719b263632062c00d02c24de42848705018a0a04b4482710dc60bdeb648128850303149bc8705001a0584284852f2d12109c17b8281285a1504a3686e2884f03146ae800d02c255e417b43e9a97a530a17bc0c5001a0584b4493791bae0a046c495f3135e06144484281818a32c213ace89230d09a619183a6818b0a5c391800d0dd217fc216400d85ee09d42139379001a11040628447087609a4ad183e9088a0a0444881f50482388c0bd85d3087d109e006827505ee111c062843b04d24f7c1c585d5089614b4295838f0702109a225c00d04ea0bdc06293df0716111c2ea854685ef09d400693790cbe0bdc8f8896f07d24cc4ad142f7801a0a04062827505ee4de412080e928f202cc01595e31c46174c6e9843fa1fe37c46b9906e85ef031400682f70a5a14ac70a4427847a24dc175844a85ef0a5c2fa800d04ea031412085d50a9109d6236828104ea11c400680c501d21c8c13a91ef0d36195c282427588da0034062828126f2142413a84270afe10fc1208e230ba60bda213c46d0a5d09a699782692cad09d6062846d0502197c13a842688e3109c248852e884f15fc29740c588e200349bc87230cbe031421391ef0d36532c1f4844112dd109e0628471050200349bc865f093222442138d908dc70f3461940c588e20a040069379018a374420786e30e0a119c234889301663a3429746e39ba2103c0068471050203149bc93312b461c2432b86e28e13109c238828126f239ca371cce3112602ca2eac6c5235911c68f8800d0dd251b49bc8705052e17fc9ef837323c20a04391865f08da126423880951b123754265838102ee522c05a8e4903220f346ba449988823a2a238d1e126f247c44e793df09960e042388a43147628e451b8a2d149228cc51886e307aa12dc35d8719055a0794af2447185023642236d1f127be0a042ea444b90be23d2140c28107264f7c006861107261d1c3a485750bea4de434893df047a169c6ed442783ea05ea140ccb1001a197c8f8828101ce059474381ae879b28846764281881e15e4a5440e381a2037481c40c788e238a2062c28101d615fa006d3b5001a031c9bc93310a5e357407180c5017e195c6fb933281c7038c00680c70a5e15042b993790a123a343828d3083eb0e041b193aa827f1a443a340e3801a031c29780e326f215fc248978f1121038e0b295e9089614d2006d3b52662031c9bc87230cbe1c248f795f90cae1a4434f869b0702109c006838f07160bbc0fa8c4501c6599c05f88810bf600ac561846d12de04fa0fac70923de1a7cafc800d07160e3c1779379018e4cc421383810d22197c1f4896f105204fe39c8e48801b4de406393310e12109cafc83810cbe1ebc4b783cd093200349ad948d1b2a0e9c1a98a47148628b4518830f1465003632f80c70f5e0f34384896f26f24cc421395f907023564a16948d03ea04fc0bd8d9517e2280c00647afa6f2031c998870923de1a6c32b872307d235746c244278cae57a41f480e1017e00ac2138ad48e13031c3d7865f04ea09c49989379139e1c1428482830e1228846e48b5516f230cca0594130d962dca698d3790e12288461947afa6f2031c32f852f1aba34c471f896f0f5d38fea16976d0afd34c60638cb18a5e57a474345d5870205ec6ca8dd284eb103c2ea427184e24cbc8f6409f84ea027a1e6c40f07991ebe3d7889098672dec5bc8c8316e92d7e06a80d722690cc619890f092df103c2b983cc83ab07542d347af9cfe36223bcd2d1196238fc83747098ef24304809909923161c2482d40c7a3e2031c9ef838b0702197c14b8e8516be05ec4408dd2818f0a5c64a865f23e20a5c74287af1a622d7c063485f91e2246447285eb11d1031e9ef83890702132c14b86050bea47848f886e9049a483c619802b0302031c1c4896f10bd30ce4bd96ea8f5f180c2fa87af089a15cc73e4bf197e230ca73ed1c51ac134c6374872302b604e40178109020e39f25afc6030bea3a448e28b5f1a613a462ba857929493a3e0c981911fd13a2e2b984a89d0b4f7c9898e849407280c8614e8988c24162743c5751ba135d66ba8b269d0b132c2a591f11ba63a0687090a10312406a534c21914d111c6860912505fe45221e5c3cb2bce11c2225c40d089539fe6eb818f1ba939f605b96ea9cef063c7ff400da1d240ac73b90a9001a439a15dc2bb006539ee87b9013031e426273bd0eb21520bfc8734e75948e28e45188113146539ce6ca889090bf217c1b1836d1c9139c60c1819121ad08e631882390c1d39be0a0814b216537062a38dd09b2336244d78d9103063702736c6350c762bf2724ca2f146628c452485eb145925be4b78d9917e303645f8496f92de39249674e5d8312062c8044e4f8c62093a724c96f030638fe0c78ff29c77198c8bb47af8bea1eba714d135224a4524860905b019e05140064e2786020bfc8a14e25a17e42b417d90b29c4708f4ba44e218592450a70ad581126d09c613891ec9c1f43f48b5818721c1010607480409bef00ac5614df1830e060c8454ddb8ba6467a6ebcfff203a198c809453780de01ac29b4dd59baa42021e6c3cd0a6d375685186632131374e51b8a3d0ab628ea501c1432036280c82f4dd1a32a373e89c8663233d37265b5847d16ad371620784b29b87038c0204dc1a102) (ReplayFast.packedGroup 6 0x1dc02285290a4e07344838932839b01dc0f88bb2836b013c02a846e830314a4293893680ef060437680770e8a0e2c022407780ee06060c082a1008906060f885270a5201144ca8a1f126d011602286ed24ae011403bc1f117664c6c5bb8551174d01161b1836d008a149c376833700ee5994265862523ba1534944842d03e219dc6a686710c9a07342dc95a900f60324072824d05ea0764666803107ce334489c91832142467c82f90fd224e082c1fe8149159d01de94486c725564dec1179712808b0cdc022807706da4bdc376852706a6060433b96c509462e0c1d281b50e1e03044f2894f116624ba0dac6af03690e9662a86bd036b1cb444a91cb0ab234ac634868d1815060697b84cb1bde15646d2407786da060419b862323ba4bdc022852706a619dc1df96c5094618cc03b8801018101de28286ed0a121c3c3638479074a26a403b8bf10d7608740da8c4f193a0ab44c541b5822e5a940da86191c7101de5a58c571986356c5fe811713c60794972889d1136217441187cd10f201dc2cc8514874b501444a889f23421d5c2b8819b0ab20e941b9924524561b8466c450594661aeca02835d112a295c52691cb0d19060619b804509964bdc38b404586c60db43cd84cb0dda0cdc944842d0a52149c1a988b9008a153431286771a9a19c498c864d039a16e403d8d29049a06041e492ab296a0762022c50906a6149c19b879b1172189437680451a8627546408677255a128c61080c112f637ec30c85ad19c9011697b86250dda23043a08677255a128c060897b11ae01146528e65135223f461a40458d7614146568be318a6186410e80448a0b141467f855119b9141628281170b5a0dd430c81b51c95230697b8992917318942938aa314f2299c46088b9150923068ee8adb0b0e1aec38c861d0e56225433892ad0c9a2954bfc8a92917323843768677255a128c52a80c112f62b4c30c85ad14e51e6e1b684cb0a12353c3cd433786c60cda3cbc2a911710cde1b6879703e20d4ca218337118231ec4e78d3e9183132c35d8ac511821aec1ae8a8914dd2b1662c8a771513045c2a390a0939f1af41ae8ce091830d7462841b58d7606d425c92828f37151c4604337899607c419b479783e22f3a0cbc2ab032e1e5c3cd91cb114230924cac553174d23f630c96a488bf161410e845e90bf2b1484241f186e207c23b3c04f1b8511c62df88fc84e709cc8f643c185fa42120f8c1f1132a4c6c1cc83c108e209042a6901b0a9a43f468a876710be273c5c18ba1030a31fa238c99503e20f04120854708e126560f8838b2a4a1a12449c6152cc653ba362c6c50a710f064ca83c106ca05ea1e0c9950a8e197c0f8840f07820e64120931b2be6224a4caca890cbe07c420783c10732309c0b08994984f07c42078a89073224dc1208281116d265698d8994982b18dc31a8bc8981b22f41bd8aec97e330342af8c2697cf36e412d825f20692dce847900b03124362492c92521012d760478842958b063c8014ab59cee4202547c56d03412a363c2879d1a692a2e0c489ae83e307c4544c3710a8d288643685f30f15280e84b818f2021067e0a1819e93d7132c2a3422b845604ba4f0c0f9295527464f08b44939f46cc5ea49a5964e156459d438986c605ea0f8cdd103e2103c29c816502ce0e940b0865f1aca4c6c1c449959b2a1d9a4c1c105285d07c626581f11b8125c65238a4b1466005c51846858d0a5e5c473c8e716f925be06681a09087036c421491d8e3a5de2479c619185d235e4f58994917b0dd44d2482981a2260a3e2c615151d13462af84d08bcb08142f244538282114a1f4c0e707d11ece0ae8e188e97102c3d947058dda355200cc04f00311b8e025874a8087103c02146a3a66e33da263c6b5098d180601c89d08b831acc46b44a98dae1702007c0dd001d119e35e8d00847318d468141f19fa614a429381f1263608e402884a901ca030423344a9847213dc0f8931b0a5218044148467996e4c641d283898ece4e946ca423983e24c6c3768529263208e423485070d4623cca658892847307c4376852709b208e219fc33f074908e622a865f1faa430c21690a10e7221b44588be708721e2c8c182391006119c466918c83e3197c254842b0f8a149ca5486e30dda1c14391874707120e0421681f08e0b3f54376842d0cbe1f1429394a90e09224ebc78766912338ec8b748298e1620a20f8c17b03e1217e5ad8b690aa62d72414c52915051d9e51e8a3f0aa6292a300c6010c1611da397c72f0d765f4a0f8cbf121c243f4850914f2036587c3b381f08f8b103c3d7c0ef09611dd620696408513417c22e91948177033c05d877505111ce680d90a120be430c4b8886c8e1344bc85782fd22551c16bc784988dc703946b045d588de38cc9664003800652aa282cc2b0aa2305224cc4990a0a2a4c2a98a8a8a0b15442ac8abe89332b24546855f156911c6b7894a50bf222f2236d4e90b39112e48e844b1ade0dd468e444b923a3122223ca8915662afc2ad8a9284e331cc138443fa8da568cafe841f19d110ee5628e34884f16442c786070bfe2b5217bc7c5034d09ee2fa85fd04f5070657689a515d5031601481c111190036006816105ee03148f8852f084e00340b0865700164ccc2a54427818a47c400681610a6a10349bc91ef0d22195c66785fb2372)) (q (ReplayFast.packedGroup 6 0x15c62b88bd49987330c87c4c679796143c5cc4aa9966a319c5a64a1f943e2aa26a6ca0512f5350e64a82491a0a489c0ec4d419a821b6c3708bd29a832cdc36a8b3a9a7355c474c8f1b032a3b1a10fc0290042009c114821e9a67101c2dc4ced82da2d3a66ed1211c4e42fa53bca7719da337483b4d318d32016c0df4379920e0de43ab4d2b93e62c6a2dcc4410b710fc61f883fb1f612a9e5538e1a9a530d6c1ac8b0886f30de4400835b1611204e4098da0823b1dec08e4d119a222d3a693c1f10019347607681ca984b33bc6124d1182da2ea2684c0e71b051a0e5e58b99179a2c6c5a68683174d340e47985d506f60de45914d0197962cd45e78017169933eeb2a832894fb15a48b147018daa53f43804097a82218bcb3c80968c1b2f2c346860d0daa135c53e4075a3aa01d267cc16d1695327636d8c9c99ef00e401e909499eb0c0488c4cef99de500c8644cef830e064c7f94185a1d643440c2900290bf33bc42f82412281217e42f90ea99df43ac0c89084997f59ec6704ca7997e329c85a82ff223532ae7eb8d81195533b6738818b219133861988e8f1ff6065483b4cdf84821de266ec18720dd336685090e1031645aa5f3cbe7225e4454131903899a7148c97e4cd18bfa4b0a666c64d1a1e19d252bd0c3224e453c89c8a5720bd330e86f8185202d31660748c58997f329c17e82fb2155316662c96f299631e24061431b8df60c6a2e4c2130b9125062808c930d562502656d13f219e06348004ca585fa1becb024c9d8dae344a001c003034d324e34886970a01322e0688c8188ba515218dc2fd063531ee27a92cc800701243ce87a10f0a000c3af427584ea115c22e905498bf039462f4c6998f631a48c883fd22f931ee1ff8c7a88ff1a3423f8a29945234da62fc46918bd31ee1fc8401230131cea41920f245131a61fd840322fd316e29485270109306ead08f1a954b306ca0342c7954a41e41639082818b06ec0624c1b837e5aea600d41118b518363068e0697df300460d811317dd30de2e585d1186d318688e915304c6410a09ec3ff02791fd6094812728861fd228fc3ff0a3d317e20384b08dc7033c3714c5b844e18bc64a8d050c1d316611a94c698af05749a34c5582ce14c2628c4072ced136e26d976a98571b5c45747c59bc2044c67c473b8b96536c91887c48d6f1adc39d48a1914229925ebcc2b1aa51d5e3ab835b06b22f5a627c6c726c1312627084eb217111b6309846c984f51e44708d5d0b011b7e36f8c26988b1ac4a6d45e3913e1af49b585e30fe5113e24f8623089d310e6db811319a530d61b881a49867174467a4a7f94fe396a617cde5002e337a615c01719f5309e36a86e119dd294636a88ae8cfb1614528416b8cfa05aa612d0f12012061486b4c05996e1de256cd01b22d60654850460b8c9a324cafe860a87a32b6474143b187620f4237ec6b10df9300e1b6893704d11a2e3f395528d131aec3588d408d071ac436c82ab17c64f1229fc4b7180505ae34486830d1605ac29f4c038e3e0aac361945e97fb044c5fa4a299b9a28a46d3489986b222625fcd15b09ca42da536c6e114d92fc6699855b1aa52fae1ac8615245a1a04453875517f12f8e44a883511361c6425d951894db0ab41ac8377114b2294b478a6c8587214435b86130ba20b0c684481b90365bfa181c2a90605223e44788d497c31a7ca0344ddae420be426e488f911e5c825d0c81b0cc92e0e32996e695bf1a7c3884ad381a246a4a2a4acfa2ce139485e416b8e3e05aa562c4bb2aa52ac62e589ca955b18dc4c2489991324d5a545cdd91e4d2a26ac48f1a94ef4234878818321ad29be97f90e88e670d6430a8732914349bc45094ee92f725ec8b54a57819e357a52ac64d036a2954667867894ab17ec301866e8c17182c2394929816a24a2448c891225d294e6ea8a8b1bad27ae4f5852e92c345d4861914f227225848704a4d8112391250fc1ff0412445250dc2a12d85282e5d58b4506ae2c4a4fad4ef280a2e224f2c063076a2ab216dcd1905b609224eac08100f212c24d6cd410a1e34e2479c5ad1601175e47985d68b77282c11185ba91e726b44ea45d7935a43e21dcc5d7077223ca4f1c40b2dc919b6045808f1fb919ae982866d0cd659a2249c4930c9a57fc4fa49d58ad243da4e7c2fd121d1dbe044876e939b089c558439d8e4a0dfc1489349073a09246828c95141606fa4d4c4e107ea147a2c5c5d10b15269e948945493270a9c1774877a336430c273918c80e30a843128877049e2624038498ba1fa064c80d497ba1fa0644850468d8d1a2f2a4a7c8d7179d241e1578c5b06b232fa47ed3b314c62b7c1ab8a7691c303aca3c48d7966a0ddc5a648c1934e268c6068b528517033414548b999162bb20fdcb7f03f62e6a459c15317d521e69e8869f2369204e6938c031b3920066308b508f372d2c688886b18851d5e5298be1180915c62b88bd08e832d045a483bb16791c5e0408c5e844b089401946c9a1fa15ac8cd468d902638222eacbd316a62cec0898b8e866f0cdc57245ad95e62bac0898aec8ae31b245a845059ca63f5a17bcbcb14ee286c537428d851a036417b425da042097483f43a5939a175219bcaa314f2044c539409d81ca0272117d02504ba42b20ebc64d08ed0736207867680ef0c340eb4045899601142a38fd2808b) (q (ReplayFast.packedGroup 6 0x46b400080ff02be08644a8854a8027000402180ff0ae615dc2b3823b072a0f9c9968013239a0e2c1b081550bfe1a6c3a180412a9e597424a829507b5004e0208063007a163c00993cf17f61d3c1478dad257e38acbb094508003010c2fb8695000246b402e85ff2a62152a000c0ff008617dc02e92bb00ae0a3c2b983f10aee159c120823b04da250c00040ff808617dc2ff80ff0ce215cc2bb810f0242142c1d341218ae615dc087850b265a010434d86090b1a17dc126836d06c614a417a91cd0fea01fc5fd81211b5a2aba087c6090bee043c125957d074d043eac680270082163c2c6869b26964cb45e5836d239a1fd45fd85d31a922e6a07fc0430bfe01740ce81ea8003342c000405d8ae60172021c04100c617fc2c685f70b1e010c4f2866f1fae3f04757887f085e09c2058c041031e257a021c5ff008615d430386a901fe02c4af99443021e08f407482ed06d214846678527088d043e30486a9069e17dc34d85ff0e8615d402094af1b5e149c17b40b18bee03fc2ff80410d5202c411e82f30cde32ac02180ff016208f435482f3008229a2058c04301fe15d434d85ff0e8617dca5783a702ce163c6d786090b26092c10b9551021e0c141ef85ff0bee52bc6d7869b0e86047c30380b12be214846678ca887bf387c020869b0bfe1a9c2c895fd28f2309c719807d08e1043e02086090d520d3c54482f681ff010c07f836d288503fe12080430bfe17dca5780ff008209141b68caa81ff010c34d836306da50441848daf0bfe17dca5783530e861424020860c80bb018c1da8add1fae01042c6858f15c6109a000c063007a3cb495f80008087010c2c0805d021e0f7c07f89e70d420e4c6af43df8b02010c02e8609021e1aa41a7869b0bfe1d0c0208d1904a255f41488393265a0f6e2258fa280bb010c2c0810f0d523464acc839b05dd010e2c086a909a2017402191cd15ae1d82021c4d100ba160430486a91c3e0d3c2ff869b0e86010435480432d8e2b5c1cd823d1955010e08f85ff0bee19d40218daf0722235c7d1405d89a216042ff869b0e86047c35386090d52140402e83df0b36018c1da86a907220bbc0218c3d07b501762c086a70d361404268841100b9111e2ff869b0e86111a208c15d00c60ed42c785910ec224dc14884112b4638cc1f647618c1217dcabf804289a31604087c3970732010a02ec6a70d3614042ff8743023e1aa42c78591021e017471983ed1b5a134403183b515ba368a138c2711b151a8628580428a4f3cb47ca81871e21113602085ff0bee3942213c0410b1a163c5ed4043808217fc2fb86751c1901063ee804107361a82020c7dd260e0104191944280833f4c3b08593084e1aa43b382f3047a163caa885f70d2a4c1c10c81670082018c1da869b0c0e149caa280430899149e3b085930b1e554410c930702ce010434d86950a4e03c4021c04312aa1ea2293c4270d2a17dc8d685270a991ea62c78ded119d149e9838761084e1aa43b382f3047a1a5434d852b0a4d1d9e2fb84270ec2565434a91ad0082018c1da86a90b1a0e3ca038f951bce2b423b0c427074e1a8619184272ab6378a213c4271fa5142eabe850a808b148c0224427884e1f72294c063076a1a6c35386a10b1a1a541b68ca08a4f1d9c0318f2d1f823afc75783f9085e59fa213d307084e15cc022840f18a90b7616e850b8c1217dc1264427884e163c2c89307008a2b0c16e804100c60ed42c68df91bda379c5654427a60e17fc020869b0a461d0c21384468003000494d428f851e20f47304449aafa094216ec063076a1a6c35386a10b1a1a5410b82dd19410fc61f8806287cf11247188f24851f01340238eb684db5694ad34041a60e09b40b2804127fe0104983826d051e395468c426da60e142c29383e70a4e142c1369307008235e4af987a88a4f142c983816104da103c02080450a61142e136828f1a722a24b3d8f8d1e4e064476c428fa60e010402285ff052e26fa136d30704da0584147812887cf57cc60d428f8d361a54431426d80c60ed47d3930700821bd401e869b0d4e18242fb858f0b22142c0228cb30a4e14a469c8a891c3e004c28383e71c66568c06f8c6304aa0a3c0fc91ff2bea35cc10b8d5d1c261d84136920c8a174c1c02085ff052e047c213850a8f5339ac793444982a6054478c40419fa6132c02093070ae6018c1da86070bee11342a5404180c60ed430393070a5a0104091802708921ea407385791a191ea6983852d00823584a21852b1805112634d93070a4617fc2b98743084e26dc08f40419aea4c1c0208a8b0a561a6c34a857f01d64be4060870e814b1ea43fb80148083181c6ba858f0b224c1c2918ac30a56018c1da869b0d2a039c2bc84491a1a5604afe802700823af47dd8ed91f665b6405283f90fda3bc26bad3070a4614ac34d85ff0bee1a542b98743084e047c6ba92f9008252bc6d78ca89aeb1a6c98385ff0e86047c2918573084e15d42fb86951512367c337870f072a35f46544d73809601247714a899512562477c818b1d8d306ead08c1b1d32063477c44b380de01a42594d65820a5cca6b0c02300d6048a6afc17b28ee48124d6cc0f135928660af831f1431063e7968edd031e09047574d5d9aba3c640a28ee09abb050c0a78ee69ab72874ae24d59a866114a39dc6b10e75355671282fd19e9) (ReplayFast.packedGroup 6 0xe9a001c0030b02152c24895d28edf161c10e89668ecf07aca0340038b02152c24880030ec3163c5ea421f82da2d42000c001043d1d3e0008c7a8e87000462c47118002315a305c0010c151b7e00093468cd7000433546d38002348a356c0012de5027e000809e8843000421043b380020eca354c001136508de00082368d4f000446d409d80020272351c001122d1a8600086d2885b0004216469b800259a234ac001150519ce00094a28c1f0004b5942e580020b92306c0012ce1182600088c288cb0004232426b800209aa303c0012bdd0b6600082d88bff0004b1945f78002533219ac001299507b600094c682030004080418f8002183a0c2c0010d59000e2c084790a961244250849d093e110400181ed02f61de40c7833519de330c0c289f50abe22745bc8b7710c21bec30a833c866b05ec3bc8cb719a626d20f6c0030b02152c24f849d0942124438e894503da11ea001c5810a96110424f849d0942124421e85f7093e127425084910ace05ec18883350bfe596426c8c252192437c7f9877921b60b9c0a880d3196e063c1fd90cb214a06141028002866b0c440608607120e596437687110d5e1b1c19a872b112a20d48e586092e222e3a304cda71a6e31c4b6985f11501181e9ec96588bef11044a285f70bff0c145e745f788f20d846128ce102d2063c1d38b8f16fa2f3c14188d30c72185443886688bdb2ddc2ad8b988b7b0c7c19089c88ab3157451d45138d262ea2025c8510c2a1aec31a96ff11aa320cb9085cb280207f402585130cca0be42ac45b5955209b22cdcb2705522c3225ec4bd16ed164e5948411170d16465fb8c1317ca044c605458f8abe2dea2c6cba90d262e02294c5030a6e226c5d48ba717021f341748b2d08762b049e38b12886f10dc5e5423b967e2de45b58113164d07b60f688a70eaa08ec29441ed83da14a62af8b7683db157c11d8b79113a226c43087cd0a524f1c0f6452985d21ac430a85288ab303744bb423b852a536c358823a8a672bfc9258b348a5314cc294924b237d14ce428837306c614ca29bd4db27ad14a659393e51665149e44d87cd158233fa283c47b0a062e9c5d48b8117221b7ca6d850d1136208c42888dd125631b41da8b1327c62e8a23dc6df0a0e31742ae86bb29b6226c44a8835234248b41b987cd17361aec25c85272da605a40b68b43191211ec58845278dbe17b443e82a7280e07ea285d3e31c95141e2ae8b988a0b1ac435d8e0a89f7536ca6b86bb18e91376394824b2781134640a848a897f1b543708a70897b2dd45bc8b6d08222c9a24acb91165a2e945d384111751124ea6d932716c511ee5608b2a88eb2d945a78ba9158a2e6a238cb43002e2caa233c37b1655113637d81848103049c094802f01020f22224c361118d111e1b08a0e88772cb41bd8af6886f2f5c72b4427897e12f2208c6b129b6226c42887190c6a172c26e88d487e31b5c1ce43db87b62f521f3cc091a4a5a9463241df83be16d21efca3d1476157452543db975615745ce439d8c6a5fb211dcb8b166e0e744ac93c704750e765c58b37191e25621b4cc8716810c165908b8f16762f54128835b022e0aa430a846685bb35145e9429589ae536a147cd9104e3337c53b426d97322cd45e68b892ffa2d32128cb2117a60c3459d424ba9b61aec3588a9e84772d3c1bb8b3683db2c9c5868b6b15822de20f5c69915bd069e0a181a6831f28644a6415f892619da0aac1830b790486065876e823f0d8c1ce410f8daa327207fc363139903c621b89e281632a6c4df4047808e11ea031c6bf1321017620786a280af09ec45f404387ea11d2020c61b107100661fe8a0080271afc4c740019fa6010434d86a7000201bc00980190aea32cca5040138002004c02140198002384402a805300a2163c00c40438082015402980510d361a9c2c6858f196614dc6d689e913b227744ef85c72b6637f2009c00100aa014c028869b0d4e163c65980130ae600666d68e3680270004353869b196601ac03780410a6a1602000c0190026000468e805d0086004c00080410bee1a548d6806301e2112402b40638bfe17dc087405d80320e6400c8395008600040208057a65a04845da404380260004020869b0d4e14bcac98409196e141a00cc0130002010c0ae931900020062021c013000201042ff85f70ce2015c7968dc71fae3f342b58e52802701742fb8695235a004c1cc804280bb00042a34013802625fc00986090bee02c412740198bee17fc33980410d3616342c7805c80275044021800101620104031803d0d3617fc35386a90bee1a543a180130ce20b7408f8c911dba3f5c7578f8507fa13ec72980d50312052c2ac85571e22312c7ae804b0ebe49743b8878b2c0221b475f80191ded02c600080410d3617fc2c685f70b1e03c4339805d8e8636bc08f8bcb1c9a3f5c6d885530b8e391a021c00100ba03fc0588d39089a05540218c3d04a1055602081548163017415080b082ab07b4090cf2d0ad63f32087c66f00ad03fe000805d282203c41508056814b02943ad405d800201746bc8d0b002503c60008dbc80bb17fc2fb867500af01042828fc10ada3cb2021c0f1081e05f2009c0410bfe17dc338895e8003010c2fb8695002646b4000857300ae4cb42ff869b0e8615cc0208cb70a964f3c248843a80af010c2fb86950026)))) (q (q (ReplayFast.packedGroup 6 0x1854039881b2fe5178e12187428a770e04039838307022bb41c08b4f07160e041b98b5123aa2d24b6482a116122d3418682a924d104d61c088f5071e0e2c1c18393026a23c42e185e30a760d6445b453b8bda14ec49e8113125d17b65088113138914ee10e81e50c8214ec3dd885b123224548ea96b51215178e265891906ae1ba438780b511d104d61c1828311e223942e18135121916f61b585b5a46a0cf22c8cd5910d90b9637682e525f9028692a934905220dfc0508c308ab30d8cb5d453b87420e9c1b992d28a6f0144825452d801a4f52281c63515610c66442844c856f0514b1e831884fb520c15b4229845209f461f85d1188108a661d8c3718710896114822488b3034422c85f289f71ac4a94447b800615cc03885250a4219e2182cba914ea2f4a038c26d000613ec03881f50a121c9c2a583050a6e149c23d8a3d17022e4428193c70b2111ee38c847b0ab1140e281843b2ff50c163938b8f179e2e7c5258bd30a0a536c54883051136174405a8823178618a47214513abf217b2038c4fb000609b438c852d0e7e25c423d851300e114b639385d51cea003499885b489f713eca9f87270a965fac4dd44fb84da000c2b984fb0e4e175429d854a89f7317413681fb0aba144a223c55d162109b6001852309f614b4295826d088e00345c7800d0a121c6435d8c6b173e292c3738c031642045c15484d3104e178a223c26d09f6000c291800d167509b6001852309f6003413685090a4e317435d94db2ff6226c1b98823088e0f7c2c88b9123862c422c8c6bb29b6226c411855d096e470458944818d765f5424044fb89f6000c136951b0a4615065e78537973215745d3452997e2351a293cb2d0aba2caa285c8b913462d4a136c0030a5a14ac49b84fb0006148c393850b27be00341b9826d1489142e27d80030a5a14ac29185731806510c285817b129e36441ef450b8a460f7c0bd85230e4e36441364507840e442227dc0030a5a14ac2b98678897b187c33744a196d6156c5bf449da77e1256307930524e9124e6218d2e88eb2fa43988c2888bf49f4203965b25c2130221bc6390c76164214ec113160d04c62e2813080e330bc69d4003800601c421b96a9053a2e042658512853b0a74226c4cb1ce90a76b64829d0a822cf45858b5702da045c1aa83712fd10a762a084172d92132ca0986910d5e1b2c8f791db11e60a74226816d2e62087441f926f150221ac583444d969a2d3c59f8741169211f42e88c46853b2e245878b41170a0a7431d835508bd0a7630b861b1be9049e59e8b2502262d92038c003024e1504b64862128260a841b886cb074e519c038829d122600a4ac68676886f000c2a0833d86d65ae43178227287a4d7c489807b042a2ffa093c0030b020cf40938433899625c2093c17b06e2309453b958d2d92009c093433d8b0211e42a096c926460cf42198a35148a0b4c2658637148e290451c83bb1b7d10ce1b283e7997e29da19ed1f7287905ae6108bfd180d000e001858102d60cf41f3849f092e54049bc93311492290c5198a3b146e28d45188a2d0e32161c31f821d0c3a10548eb82c487cf0cf40b5800326624de41f38a49148628c45228a47142e28b21f3d3d5149228c45228a33145a17ac517433d83ea000a187cc4917f1092e5a88bd1171a044c59c423996462d2c2088b4e82d705ac11c800304960c3ca808bab16f6156c5ce430fa6624de40fa8bab179a2c0c5a88bc717a2087cc008b3882d708e42c080032662092c1879501109254fc24f8373067a1ac421b83e7086610645ac8b4315ea0d640b6816b26ad10de5b78b5b168a226457b4433867a1ac42ad83e796aa2cfc578861d26410cf65bc8ba90ab62e6a187d3790a961274220833d2a4a07d4187433da6f20e040bd833d0de23014260433da6f20c3e24a84bd0ab607ea125c5810942152a11cc581000657e498d91f126f24cc41c082391756125c10f8bd1049638b46118d4b1c5e6004678424b843e124425d824b0fca20dcb7a8b668497087c24b879b179a2ce4581980116a108e60018581263647c424b9379092a000c2c095f90702355c9988373263647c4248849726f211e419e824b04721a0c6948b3d164a2d841878aee8473355c12583e70d0608e45cb43e78d6212ec341823919f225d2125cbcb0c2a0f9c30a841704950cf600185812bf20e040bd933106e64c6c248849726f211e42de833d0d62124c44e880f10c210cc5ac8b63164a10445b044338d6218742198437014639b4332844d19850cf62c08491000647c419e8b64886f2bfc9908b4c867b105c30e8581000657e41c08d572662124498d91f1092e4de45e5824b978a11d45808b4f0b0e20ec10e8e6d10cd000e0018bab0b02092c24f854a862b0dcc8e4424b8006160423c85670a0e152c21e84a1086e2aec46488c5152e2afc55e86150c6e092c36a889d113621844288669067a082c2e585db0ba22ae455b86f327c61fd452e8a09062a1e0a21bc5810006152c250843d0a1613ec2c68503086e22548d0852889f7395c64d8e5b1bd2149c27d450b8922140c23c850b086e22548d087a8886f536c29b84368f5314a42c6450b9cae36ec72d86150c72536c44e88610cca174428544a1894212744a24507800616042a58491094212744de87192cb225142834395871e0e541a4433f867e) (ReplayFast.packedGroup 6 0xffc2b387f1105e1d7c28f81f9080a44cc89d84570b9e0f72047c45d024100568668091002242bc0288509000615dc89a83ff0ace3dd419a80092072038c22e808f15a602e43b887770efa20bc40e87ef0916159430b8637002a420401c814d0ebe147c28d97470d6a1b542ee83132a0d024600890af00a214240018577226a0ffc2b38f7501220cd4004903901c611744c190cd011e2b4c05c842b0ee2585c01394c32102190401c814d2256062c8968245143a1d7a048c011215e01442848003002a2494021c105274500560088cb7215d00460089139002a44d42b9913709ca000c29b88fe802b010c00a8011227235840014043808640e400a801121d23dd4af98161219a1174ad784d909d644ccae1842d0812002c01795e080873dd419a804f002a004489c8fff0122010c5374091809e005400890e901b611e40a1856703421e7c94580912c1a02a4898842b2c2644cc2c0867f2be64332048c0112272022c8668043abe6000a00ac01121d2036c89c81430ace3dcc7b7908101ea00547ff8ab5034256fc3ce879f0f0a4a2c3bd94ab1bfe046425b86e705521b0c3b1881f008640e402780030a1202b426740438112029a00ad08101ea004487480db0ace3dcc7b78015226e010cb14955703061e74950867f253e56fc3b684e909da44cc15486c308121d8c40f84cf08a207e4185912b02ce318c1d840439eea0cd400890cd008613b427480f521d2036c0a185671ee63dbc81c845d01260684adf88430f3a1e7c048876d108252b43bd882902320aa443d86c30fe6229c41b924b0852158a049c01121d206441c4912c8087004487480db0286159cb10886c802b004423c85090b0100462b38743226a004486680f9227215d489b84e507fe078406187870f164a2c3b98015210229640218fff2c361114049961318ed010e5af81892b2d005689c8575226e139400890cd01f2030c3c587730ace1d0c89a815d002a3ffc5af804301c20ec6640903880870ffc0a3804909ca030c3c294b903f21e2c4028713076210bc8988405226644ec22b85cf00850ec624685dd2275005689c8575226e159c00890cd01f213943a1913507fe057409494c3004e030c3c387f70f1a1eb438996172c3610ac898913b261e00541709100802344e4b4d9081002244c43a191350ace15d489b84e507fe0ec481c80e30fda21b4899878b2c26201421587fc87635a6c84091351eea0cd4aa1964b1ffe196c22a8b5f077a10ac1d8817b2646152a1dec3ff09ca03d424483b599622062008c3b52d36004452c857522710046b4d908102821d0c89a87410ace3dd43c18011066a3ffc5af91390aea19bc89b40118e8644d4b4d908102821e0c3a083f9007a01242b380e309125b8c40c881703f21df43fc845307860ef41608595038e004488094b303b23ffc016942e8f071154b25874588ba40e23a0c42b085e1d023a1c57722711d06bf38ffe8e6f1e743c2947d10d91cc67ba8cb7066a2ad2387c143029242bc65b90808da70cd481c460fa26a4334b3d91388b73568c982860e800356343fd85b90c4a0002365d6c90a8d190684086cb0c824332365c09507220e5c341c17902f6042c9c8466f89ca398a320c18b072e44b2314c6292076115c81e462988ba32f22f9cffb0ad6405a252c63b0b962e84bf943d58b8e258a180c1ad0356021210cc5230dda4abc34b8ddd0e2a086433b84a5094e030210cc3d50a461c5410c86ed255e1a5c6ee83270006252c18043d58a460f522dbcb4b02da290a29fc41f0c9a1b4c97b43d58a6e16ca1e9c6e90c961d140c0819c860f24d42c043018e2a0e6c2c1429f811e03d43ce879f0eda1e143c8877b1fbe21b40b9811929121b9c29f427da3ca06ec908975c84cb0c0470095dc83030e3c09a829f053609943378373071e09f40c0826509961ba4150830717122f345cc975506ae17cc58d430784ca0e3c31442658542060413e838307020dcc1e98265263600345c481131795099647982a1050616dc1ea8647043a0ab42c386e503ca377c3418265041a1eec3dc87d110b61f7c18382c510d6051407c812f0f1a16343ed86410226241418e464197125d345c543d384fa0e0c1c0818106e60f4a2dbcb7902262daa1e9c2a105060f4c1ead3790cf90f4e479821d055a1b9432081e504ca1eec3e8885b060e16dc09583d3263613ac0fd43d387a61b2c1ea84ff03f51b2e5bb974d16f11a0e32081e5244519f65e28113170d18fe81a82ff20490d9e5f78bca830309f41c1837306ce06045968b370d622bac10e87d3146117de2fb87d683031ba41c781810c52495c59a4181826a0e3c0c0871488fb2c9c39d8b3286cf0d9c1c58679167110de088899286cf0d9c2658b3886cf2cd413e813507160e0c1c0839306ce18fc59c91d5246a10dc5938b2515d61c7c10e8b2908fa185c33e8b308c7f4c6c31f436795322cd41c1838b04fa0d9c309868286cf0d9c341cb3923aa2cc21b3cb37166a2bac2e885850e3e0a0c10e863b0cce21cc438885110ca0d9c595931b164e1064596427d870209f45914679ad4e1cda31fc00d0bd914ee291800c84fb14ec13e8135071e0e0414d829f0c7e19be62d87148c7f2d34314c00d0e2917ce05a870e8a775a4c13ec2a10a760e0c1c0827c8bdb000c2be427d969e17b45a64211842209f22f6c28315da)) (q (ReplayFast.packedGroup 6 0x172204dc111145e1fac43c850f148d0266043912d007200648748011275e00fc89b8093215e01247ba80e71a120cd4895839f0592026417f9115018a07bc89d871506fe0e0c459897101c6062c3074099859203d448782b70f0e303c08e4087803243a41cb8093071a44ac85780f5225e00fc89b8045994a44ea01fc01921d2024c85780111eea059401f912b263206bc928913501c2039c81c8fff0d42420407a8045032a44b41c6912f139e1e2c3b9845d2c01011600c90e9002249440b28539010e0114a1f4087803243a404990af02ca00440d780e71ffe038481c9319226a00fc895912d04920b243da895d0ed644544808a44807f3dd4008801921d200fc8408165012642bc0d792511a1247a41c88397019203847ff912d2072065404482490a72099419184cb222a31cc52d403fa98617fc5534019803244d404c80110149006600c90cd007e44dc043949d215d021e04d803f226e006486695f32102103c05c8fff01a60264008812b18221e743cf87370f0a4a2c03c81671bfe58ec054912b0e1240e404382ff017e09dc88a409b807e44dc00c90cd2be6420405c8fff01a6026438781032072026c2d59133020a42bc07a84eb0455041600c90cd007e527489b410381723ffc04c8019219a00fc89b870f0112040c857810528fe44cc230828a820702e47ff842b007e44dc00c90cd2be6420406980990e1e004407a810309b208aa081c089081e14c438b8455051502e689c809900324334008967b226a02962b68a3e81330064866803f226e00447ba91392be6420455a81912cf60cd48969135207211742b68b71199a2ecc0f88d27137d006601f91370e1e066c0088f7502d204ec00c818714de363c19a9443225a570c00482e71bd61a840139101225601f41f7840d016600ec1029131227610ac05240198206048485780f9009200fc89b8167013204ec3878011227602e400c8c5509b204bc3c5817f2202085c63194632071006604c803f226e44ec207840d039a102489a9131226600447ba8a3f066a291481c8a23090a576400c8770824300fc89b8f7502be05ca081c03f226e04848578cb702e64204081804527690486895813b007e44dc387804902420fbc2069131227600f492f4121827644ac6658099007e44dc0088f751ede1a84840810306a60cd481c8c11053e123a081d12b027644b41648154813300fc89b80111ffe02640b08cb7215e040c8958121028614c2090c03f226e0fbc2079135133e44ea081c03f226e026465b90af01f23ffc3878011025a020c1f7840f0812040c89a913b295657ac103820109b2440488a827d0a5d02660908fff027605a401f91370e1e05d48578099025a103c89a9207100d04b601f91370022050c62a4099a25642047ff870f027600dc0ba90af0132048489892072c3e0edcaed804901ee1df43c4875f11960c2c0964175a102048401f9137033600447ba815b02e6057c89581750a6201141d34175827605a401f9137081e102489a913b2266201c13f876882e700fc89b815b00222a6429c840f2931057e0ad870b0d2904867ff9139007e44dc0cd80111eea103409090af02b6130c2988045074e09242a391d50765048601f91370e1e0044090852f09b2057a090c03f226e103409d870f0022050c4ce8c55130e44ac840815f02e6048488a92072c3e10acb3283c9130207ca0b9c0f901161e1c3c287930f3a05d42a781a082bf03e409787872516557a0a1c0f90e1e1364081812e827700fc89b80111eea036c06980cd226a3ffc81c840f028644e204ccf750132034c066813a813300fc89b809902c228e4094818706da44b2081c7850205026604c9080828716e43fd413b8da63ffa081c79d020500fe0cd803f09b21394857954f0276366455a89f9067e359209dc56b002228fa01fc56b002228fc008856b172614247ba813b215e00fc1728a98807f44e40cd80112102366455a967b007e44d209dd139033600443988cb72072366455a967b226a15ac0a883ff196a20bcaaa412185fe050ca2b411b89ca15a44ff40b9a276004420083fd07ee44d4898913313f622c41d7815e812700440ab8093263244d2056c0450a71024e0ab8011035e32dc8408093072e44ac0a58043219a11e401c801100fa03840738745207219b47ff892528e628fc51b842b085e12142419131148a011c97a864d143a16841e5409380a232dc04981572102066c42b912b225a010c8668137005e009c6b182c9031628ba049d12d008643340ab8137020e0d2c897832d196e42040c58a328123092464a8d050b75023e27c84f305b1005606689a712dd004689c8011215e159c00a91370aea15cc65b90e9226a420406d81490122024c3989039011e13dc89983f308b24aa2049c091002a44dc2ba90e9002242bc65b9081029215cc89a80db0ace06843ce87a30ffe2014049852109ee44cc22b96392c6e57b42cf9130812728ec048c015226e0044857815b09b204ea047d0e9002242bc0ad808f282e4332047c14903062d7200ac011215e01442848003002a13640089439215d005600890af00a214240018157253a024400890af00a214240018577002a32dc8668fff002242bc0ab8567226a0ffc840814d01ee046c2848a59011e40e4070808b16be00dc45a80930ed21e54054817308560cac2268bec8127) (q (ReplayFast.packedGroup 6 0x28b20dac1b9149228c407e8a4b025622548d081ef14660ddca9c8a450c4a25c414981b5043228ec90994e083df1c940dc8a49025622548d080fd14960d8c518924b145a0dfc9e381e785220cec19a8090837306e40da41bb86d608b41bf8291238e10fc19d41b981fa16f4219412b825606d602280fd1496154c51e412b81fa04ac5228a3d036a28d4bf595d2836b03f452593270abe1ae451b95cb148104ae64c8a3881fb0c64524871914721aec07e8a45025628ec25b93791486326444d82bf14620aa41568a2f273628ca095c12b0de20c6452480fd148a4c94516951b146628c42f58da9145d04ae3788747070239d207ec0fd2a0228ea07ec1b5008a28e425b831914921aec51886e701fa28c4325831914921c648f8924d23c204ac1e98a37146628b4520835f146a105432382ad043a397a0dac4d90c9628e418c8a490ace28c407e924d2d6e47840958a3306e6060452097550c320d4c6d98269287e4f5207ed53f1ce9008601080fc818b0084062418f80420c1a0bfc021060105f601085ec82ef008423d4071804201c2001c021000505d6010826c82e700844a0415f804210820aac0211391050e01085b282770084b1241378042256a09ac021044104ae01085a4824300844a9411f8042254208ec0211295042e0108948818300840be40b980425742044c021127d0216010893a80eb008449c406f804224d2036c021126501ae01089308067008401940698042021202ec021018101560c0884880a7014c59c84cb16524c6c595800d166e14349bc8b371666172c8ce40538e3223ac477865726f22ccc0288297166d014635886150e52226c428889d10c221742c386350b96235464186d72dfe5c8402780890cca054c209968b10ce1ec412b81b903cd013e31a85cb073a54843324025804247ec1f0822480470b8c1144021804623ec010810a804706d4010c06b00d201540d7804f004a0154259862d00a61d3401180210a6e24440f880510e790156029804f023e01742b9853680a701ac036806900de015449088ff0aba240a028c17900e9013e035806d00d201bc02a892100a6008402780511206157c47d8491016615746b0854b0e7101560909525024257e40954053804a2444012806900de12c402a80b9024211e445b806b00a6013c0368919124223d430a863706b21a044498bf311c902e601280b880ab0d8c012806900de12c408e88b7025a048403580550046013c092967d26f904b61f3897a82434be4090802500aa0084027806f025a1ebcb3b8391083e0e4c1c68477026a563464a413580a6013c0288a56825b048408fc05500a215e42bb84ff023d01d645b80212b1a01d2090c12d00d6008c09a812511d2048447a8371116e0d54012891106e601ac034806d00de246435e86152d4a23941c1892106ba23c209ac8b706da383c45b836d00425634612412d80d6008c0969703024904b61b18121916e220470784412b01047e08f88fe823b01ac03481ae8217015402783cc804b042c035806900da01bc49088f1004a22dc08e88e52496229c3aa93c5270e242c17188e8821754fc45b812100aa013c96c884906e65a4c325802511f6245447a810b026a1ac4472819d113223e2090ccdb0a6e23fc022854f120501d66b08778804b246416b8021004a01b4a09950b06e20a84adc87652b1a01d208ec2230526193c981405d8afa01a4090811d0e6a271c02e412b91f6240c2ad88fe823b01ac037811c824301a40378d7f14c259844e384ac8133186c04c411f80aa014443b411d99fa14d2085c64b0b86013c036829907064d32082c37f0726550c64a8d0508e5040e37288a281fb042c15d817681c72a1c39640a5883e0292062c0b5128e061205cc04f00aa06d467184b2814b18c40c7409b86b22a1ca6f40998972105c9b6408f888a0fa2044c209041a199a023c5f709f24ed2022c047147e023c5db8089168e0d640228af911422cba022c08f176e026c1b68627175e1ae4022872307060262022c08f176e026c3138baf0d7228fc0448b4706b20114023409b947e023c5db8089168e0d640238b150d7a026c1c1804481372c540478bb70d7a28fc0448b4706b2011c597804523c20d1c9398bb503b630b45d840998522088c51f808f176e02245a38359008e011419d8659066a0922044c72506c6022457c837f278e0a4419d9549066a047c049d3af1a850226023808f176e024c5dc8b2f147e492c453875511c64e1c0444093965e0d8c0478bb7008e0e041c293df24e62be45da8a171761023e2658a9881132c5419c8bae808f011c5dc8bb3010f192c50d404797661cfcbcb864d1435011659781bd1b0e2ee201fc157196e04dc15c82ee803303f40478138802300648748093215e00fc89b814700920044043908102ba1ecc0e593191ffe032489a803707fe011c8968397071a44ac897870901120494079804481130b041738d5a808f00648748011010e42040e587b31ffe0d4c023818d2d3a4332023c011003243a404390810f663ffc0e580e12072022401f913702ba4c6489a83ff006e024c8578147147e0924023913901320b84895820d2275026600c90e900221ecc9d780750a8d021e00c90e9002200fc89b8093215e021c89680991ffe065451f824901360b248958d8323d20e4406480e12072022413291150376) (ReplayFast.packedGroup 6 0x4ac8468f99066a0aea007c06722ce42340a68039037a458c1ff856928721364004904701a20624804829f001e0e6c8a082bf2f2a0a1409e42bf93fa0a1c9de90d6801f45548b3908d029a00e4008825f001e45b214fc06722ce42340a68039037a458c1ff8569287213641c883932282004410497bb2c850626095908d03120a7a15dce5d053d0abe234915e83af000472e41bd8436055c98c40f1af2a03c4205843d142612acb0981d680cf019c06ec57522d5019e0ab9319276a13dc8af916308ae0fcc021804d09e613e426c81571f321f5c65b802f020e423401c81bd0726004406e82af22b22334404839122820a1c0a58066855f1034b7580b70a7106f68af916308ae4554a92834b037a0abc155846e855f26945be8377167d0aae0708e1a854b0f948af429f8086435a149c205228109be65b8a76836715cc00140df81be3e6411e823504864424232957504aa0a4c137916d12da1edc88f915922be06ccb42947529810a6606d80cd22d6458cac79046833f43c48a0814f00721d7c3d0815b033e42f2143d141050b08348b6427b84f6137a126c40913ee13dc85e84d902ca05c47cc80b912aa402407780e122c6411c22e96010ee21e24436842d2119089615c82ec843715dc8b541f3863e1c0c17640ad83ce15e40b280ac83cf103c2bc89f6838f523c3a541c58dd61bcc29a41718a621bb429c416f81b62a3a098c40f2909001606d84570009029e07c89b081470dfc9e3872506c6079a04cc6130b15006e2bb80028027006c009859501320c440bd8131014e151c78580a30d0904c600989b90035028e33992fa81331c9400d8013044e0a8430693f50d090236a2195690b01006e00d84cb17aa2e3c00d84cb002618c404c8b21011a16544e18b53044e0d8c27796b928ca028c0b785472dee1c9425c871d145a2b845648a7302622b6c8fd8a4e82df18640b7835b149505be1b1872b113e1e645258117033242240cd817480372f3c5c780a701322c8404684b9002610ac309816f132e266c6b88c071ade29e418882af0c76174408b83b90036272c4c2872f08320a1c14285112e1905be0098b8f164202640538bd30972161438e85d1110e2fd42e8871d0b0a12e44438d1f0c76174438e85850972221c309859513864e1c91988830d9e227444d8283050e0a140e1885310c2208c3e6885105861994263897d28de1f640b783531f3905be343816f099a1be4168416f8e5e179433d40a7811a0b4c5a94099811a2d4c00986310b2a0dfc1b18291154a0e7a046c32b171e292c0b68b2105560d5401d889525ca2f5426585d480c7132c19b403b906a472cb9b81f280272e3c5b483bb0972004c590803b14f228341889739103d00ee5b4841709722c8411383bb0c3604ac5069375104a2f541b5862f2629004e14f8b2100261664031881f007635dc54284b9141900ee031881f10160a7c00985991642071c2cb803b05561b0420b8b8f097210d450684d50532133c21880d7059a100c46f875b2516565c053808d2d21018e5c78b21053e0cac15580130076165c0e3859900c620d4b9886c10b0a1c7425c8763013212e420b86c10b0a1c7446f82af15ce490c44e889b101e208c21884350532133c200856901ae1bdc26d964281332c8415586c10b0a1c7425c8763053e004c03188352e62105c2cb816f0eb216bc56d89f115660f8c24c8a930e0a116c57286f7013105be590801300c620d4b7c817102de0aac36085850e3a12e43b197310436087451689f111be18bc41a96f90972105c14f8599164207142cb803b03861b041128099099e1004412880f086a028c06b824d2b2e0a4c3b48ae10fe21d442e2886f0549089637b84cb15c9018e8e588351aee2a1454085f103e5004e00985f1057620d40318d77150a07ce25c977080c70aec00985f10bce2c84155829f0d822e3c41a85850e3a12e41dd806311a217bc29e97310ec6089442a84e30dee204441384310532035c0f9851e85772c8442682bb0bde2e3a009c01309722e3a009cb2105561b042c2871d057e004c3b142bf9642213415d85ef1546554c3f38a8085771f241558d77150a0d5428a40139642472c5408a851642472c540829f0b0a1c7420b861b0eb22a8c1dd80630bde14f400988550806138c408843101ae198422d84d0856f196c050c36301410a961ee83ac853f2e3c5b485df10aa209c26a884d106a5be414f82d306210a7e07d8d4e853312e41dd84d5029a133a14bc57d0afe142423c809884cb107c35340a586ca16d416980a51702132c2a98a98814b132c05285bd1a2d029614b82d3110a1c849918299053e0994116856717465dec3428b5b0cb60292132d323052e09945d1429f8ace09b214cc4cb110a323214bc33d12f20b4c13b8979110a0a2ebf5868484ff111c589427da88655a4001426585a610ec132427784da265471e426d8aa60112132c2e91156214c30986b30ba253742ce8283038648fa025c4b9009508e62ad8b3e845708e45a640718aea01c20ddc757145902c659d8a7b099608ac0dd80b0845735042c68b3716522c1c4578b228453045c83742258d7e4ca42674221909e2c720f9ccd71059027e072809e83df01c42c141b9828619dc2c182a5054601ba0dac32306c60ad48da97032be61c52095c1b9149204ac44a91a101fa292c51881b52496))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2023c019000a2b3c00c9167000a42f4007908d01ea01940f0808b0102019400c9167000a42f4007908d01ea45ac3898c0f008e000a045c0650032459c00290bd001e423407a814100720124033408180ca00648b38005217a003c84680f5028200e4024828700cf1d4c3c280c280cb00648b3840322d9011e8b6820b073644b200cc005217a003c84680f502823e5c7c980190ace011c878806701020194adf81a10f3a1e7c3c2877b10da37fc08c84b70d860aa418595270f920b3c103916c80cb0194045915e80cb0064023800f025a458c198808100ca43c40338567000a42f484680f50282115c2758a2b025e411c3c595fd100a58ba045c00f008e0cc40408409011608f407480c105264422045c0810022082c8b640818032011c87880670ace001485e800f211a050401c8049011604b48b180810ebe1e840d3408b8032011c87880670ace001485e800f211a050401c8049253602040669162810310048b6404781ba006600c9163008e43c4026c56d0089011e155801922c6001485e800f211a411c0688a2b008a457c2b690f1275e093200cc0191c3a43c200cc40f003201340b790d7000a42f47cc916b00024024045800f211a050402384d9238a14bc90380a908561534a968dc4809b435c007908d1f32075c66c40199c3a006426c8005217a003c84680f5028204bc3c2879d21e2013469a9008809b59ec8b54019801e006470e812c803345ac00c80ef05e100668b5967b201200648af967322b259ec80490f101a6103c0988c5522da4504007908d000a42f402483fd041a067a00cd0f1000a42f4007908d01ea13ac54694aa801f003c00c916302ba01648b54019809a0064007916b0aea27aa026c005217a02ac86b80f90092459c0a383ff009a020480494b90f0a029a040c04d001e45ac8b38005217a051c05590d701f2023c8ac8081208e16c43c580a7959e030a040cf99066901360409009009a45b2040c0a7085610bc8ac8081050e0b84283916c814f017c8b383ff000a42f405590d701f2029c05b848d159e0ed205bc56922cd029e8b3856922ce0ffc00290bd0156435c05385dd22d902aeb4d800e8033003cb4d801880b315dc98c401980b2456400c916707f6001485e814709b2003c7cc90d701f2030c3c5878f100a20cc05b8cb522d615dc8b180ab07d210ac3fe8335208d02ae007801922ce136400290bd21ae03e4061878f1066051c02c915907f602dc65a916b0aee458c3c3928b2012022c21780d7015502de00c9167001e05742b385692632458a00cc0190a4245ac365944280333e6400c800e80b3003c7cc8059081a00668b5815d0aea006202cc00f000a42f48b384ff075e01648b595bb2d36458c08d90d680b3001427f83af001e0164804808f0e9615ea02cc567000a324c27f916709b2003c0ae90bd1f325a6cb0990d7085603e4061878b100a45ac2bb91630c0e0ffc06b84890de63812026c20b040e44b411e9108808f27843c3928b08c600f62158544801f43c47cc800f0ace15b42b5916322ce103c350401982e210b2007c045001e058400290bd21e23e64033801909b2048caf9842d005e03cc86b84f529564a848af878b22d6309440185732bc6458c8ac84572c71006600790f100ce058400290bd21e23e6409195f3085a00bc01380f321ae00548af867f09d63094a55916b2b1a1e2caf19163100657ec8ac401588120714561400f82fa0112002c0472a9e001400a800f003204b401ac58100890066002800f02fa005451f4005802a0014023800f21e2037caa795d5211a068c86b4015801e43c42b591670ada458c20780470ace056c2984005808e003c87880050ada15ac8b1916b22ce056c0984005808e06f400790f1000a459c0ad80df006a47144ce853115421034207915f22b2458c8b6804d007a575409c801921ae00b40d4801504160804823912d153a447a01ac00522ce003c878806701b60164204815b008e003c8788f992a9e575409c83e5006a423486b802f004e041c08481c51706555c05b94cf018a0bd496f40db801e43c4033800522ce037c0ad8047037a457c02680db22c60fccaa781390032423401781a10f4a00e43ce87a308564a6c3ff88052e26122c8ac83ab027a0f6206dc005019a459a033c0db00ce458a06fc047001e57541374005801e14240be800f21e205442848047037a390454c954f2f2a45ac06f915f07ea13844d4882b10621ffc40283dd07ae0ea4add916301b6122c002813d8b9a45b206fd36f23b2468caa68b82808f037c00790f1008e04f20b7c0d305324022023c0df02b6003c878816f0ada458c207916b1f32011c362854682df011406fc00f21e206cc846814901be160427b915f22c6159c26c816f001e037c2c0949d04dd05be1f981bd001e43c40b787a50f3a10ac3ff96392c0e45641d497128367037c007858109f23e6421640df801e06ca066c57322d500660ad800f21e23e640a7814922820064846406781b2034c0668067225a4024823849101bd06f60de800f04d606ce0d9916a84d7003c0de845522c6160422b82a4837b32dc00790f1008a15b48b18189825a04aa09ed1670ad60112033cf9901b2034c066912d2012411cafe95750872110c135400f996e06f48b1806722ce15a402281bd22c604f4823845d00ce15ec0d6800e827b) (ReplayFast.packedGroup 6 0xe64030829100da33d48594089969e132c5a8406d862e478caa49273181a142a030c29100620184164802480c30bec17e839907360e4c03084492a9226ac18b8b21284a010c856406187320e6c1c9806d06ea22f49398ae923c60182036c39907360e4c584821100c300fc71240318062007c07688ec80630e4c018908e80bf475426582f501a500c6833839b0781007e076839b003e0a6c055401f853606ac00f803101160a441cc80ed07360e4c0bf950b00c21484a1c806d011208cc02f408985220e4c681917480db49cc9d5800d23c62cd447e8ca680c3007c0d5808b02520e641c98061275605ec035ccd9025501860d5801f0af6047c148950b011604a41cc839300c25524065406182fe007c2bd8407081606ac0aa808b072626ec901927d280e1a44b0e808880bf03b402f81211375017e2bd8155137500c600f81ab072601b4151811d109215ec2908a551375007e1c9857500c200c400f88490111007e01880610aea0e4c00f94bf027e022200fc05f006201842ba808b05220e641cd8393050601ac04495f924e647b48f1801e811306ac045812905220e641cd83931a06031406b8b1c80d715d40d58129246a06948d68d0302f603140618b732c2e009c9d18c9304fe175202fc03100c206ac045812905220e641cd8393050617d42fc87490bc6340c06282a10c5e18ac05b80c2806308fc10a80610356022c094829107320e4c018952500be4e8c0168913047a02dc095405f8726549414894830aea324ca09805e80630a44a41821500c20e64076839b072650e40189437017e57e495d80291226029a018c06107320e4c01881a5013d00c6030806b006250e4148948307320e4c02f95f924e62124047405f80c215d4045829107320e6c1c9805e80d750e410a8291290601841cc839b0726244c150806b0d221d1c053406b81160854030857703560e64076961d080a11bc06d800080c315d42bb808b05220e6407683930e4a552411983170112037c07280f10d320af49d185012962037468791b900c20854650406187320e4c2bb954901e20af406e806b01da0a4411984730c0a0d34079806081bb03941cc8393011215d407882bd2746140406e40f3812a1a0a078c393280d03961c98be081bf15d41cc839301ca1a7c1a580df008613fa072c393073215d404484fd01bf0e4c1cc80ed052208cc2bb846f07320e4c06ed3ab1375022634b86ab0d3a0224262834a80cb019485f40db879a327a02fc00502560de402f80d7a28645cc37d9176803f001447e812b0ba6007c3ab40cb800a04ac56c97e70195034e0628b1c819b0d2c15e93a281970de406040c982f63362062c2c711b1030e5318b1d14ce537452f40c1a1b2062c84740b7800a0de4054d00b032a423a04ec37916e5022e0d583990736022cb6482a1013a0e4c644839b07320a440d580ed015224a40918225042a02ae0378714815300fc10880a79a0639d42ea824b1a8234045f590bf2242389c591409f8baa07ec2ae858c813b0e4c644839b073200fc1488211035657e4a92874724e64f7c42481a523da1a7c1778123005e023e1f6812b013a15d412581fb011e0c3a04ec8f3049607ec630808f86b208aa045d47b118e05ea033c50b100230341ac8b2280bf017c2258cdc80cb0bfc890405f9a360d6466440258732000200ec6310049003e0078fd50669003e87082811d02003c00e40478af22b5200ed7bd004e530a007c00f1d02019c045800f01c23a041c6804700be32dc00e8391195a072c2bd846908d613fc032809f09ce17f41a780470e2a35ec37d8ced1c2d022e070815d0726072c2bc94c3004e02fc1bf8a551ba202064f78ba680cf0e3402f83930d321a7c35582db0e2101968ae818d201d017e755818d1f1d003e8ba8e810502406c0c6800f00be0b0416f8cb70732258202fc18d001e057407091cd024a430c01380f3072e02fc8a7825505fa05144f6837c808f40540c69164803b3fac0c690ba8033087c5d54001800200140b790f0800b000400e9047019e44b4065900901a2458c0648019000a42f4007908d159e45ac2bb823d073603c496f8590803b3e6419a80012012035489680d722c600648b3800f000a42f48468f99159e086c1cd914100be0504928866b013a4c141c98c5f2cee11ac8aa95f909fe1a6c18d8b9f173218b400e8aad1739000600c9167008e29f40339047008e159c00c9167000a42f4007908d01ea0504000808122be2b3c2b580c321e245ac3c5878f01de03c469988330b224024032851d0f4e0c4c6c191408103019c823801922ce001485e800f211a0fd43f6400180ce411c00c9167000a42f4007908d08aa0194000915f09ce2882000c45500ce411c02385670032459c00290bd001e423407a8f99080e2b3c061916b0f161dccb0080012011019e02385670032459c7cc856922c6019c1f783f5055e0272033c01922ce011c2b4916301ca45ac2b590f1000a2b3c2b390bd001e42340a0803900923e640339795081610f4add8081013a584c1d4875308aa372c8af40678032459c023856922c603942b590f1000a2b3c85e800f211a03d40a080390092022c22a846922be023c46691590102019a047c019000a2b3c8b390bd001e423407a88090f1e030a045c00f211a001485e964b28da435c72e8bdc8103102c0fc828702c6)) (q (ReplayFast.packedGroup 6 0x313c02e4033806e0084016c3910e2900961a6834f072207aa010c037044e1c94010834d2e060d3c1c086990d3e0af4052871127460094113834f0d3e05cc2a58cd907bd009601b822700420d3c34f82bd27465c0c39286990e220d341c894c524aa008c31880af02be1564019920f004a07641e2805a804b01fc9d785670856568c52b80592c360092010c02301ce089cafa8047005a01fc10781d11c32279c0118725066a5f9c04a8043006e039c113924100420d241c08023012a05e408693f50c62089cafa872500da0dfc02b8491046e197473389ba80af159c215857b13fa00966348024805b008c07382272bea011cbf3863108561c9419a8043006e01b41bf9483140a112402b802d1226076402f8a99035605fc08f83ef078e009621280010022287c67b8025019e031c22e80bb2dc639bc12e4025a0a6410482e8025204213341648c4c80bf010c2b3854714ad015ea178022808f058c1c8821727060ca201bc02301ce089c01b8047072251049c18bbb2be9011e0b2802301ce089c0238261111a57d4013812505e201aa023c1650046039c1138725008e5c0c1a782f10d321a7c36f806a808f01b401197e7006e0594073838106fe0d0c70c8d2d05e24fd46e88a050892039c178950b1a5a059470c8725066a02542a096b90a42021405c81d30da206141d2874f038a03cc3148c6f00be000201bc1650046039c113951b006e0d3cbf395f51c320bc4291806f2482074cb7585e9137500de01180e7044e027c02e8391081a510469895f48047008c01b8e6901160922011c023006e5ae40494023849239a401b82f500ae008c06b82271a0a3254291852b011601d4b73809f069e490402389ba81170e9cb5c85a280af015c1138e69049206fc1a48391044e39a41248057037e036c1a740578e2a008a01bc02304d25c0c011969b2c9d008e06e83a71cd2022c1138e4f2f9e035c06e80570d3e0d241a780e5118e00dc9e3824901f232dc07681d102ba550c0088023137626fc0aa810480470b0426c86f300460514083813323e9041e17f85d3225103b65e580ed1669008e862822f004503b657f8bbd01da2d8a01bc0dd01ca231c65b824903a2089c02b869f069e393c04593c701f20e9caa1914f2be615240bf83ef0022400c88c90b32082453401b81470dc5039611380570d3e0d3c06e810701c903b65e78bcd0d661f1a072c22700ae1a7c1a7934901ba0e9caa197cf1c9e341464a80e501de03b423b8c5100362b6409540e5844e015c34f834f01ba0e9c1248e6905ea4d24aa1801101ca00041a480d7192a041408493cd1375042673482272f9e03cc0958dd7032a3752076c2272f9e393c25680832d72350a072d003223203b4526904080af039402b822709dd041e4f383a681f34f1ca4140e580ae5c0c06e969b074d037e072915080af09247348c95044e5f3c06e88c705ea16fc02b915101be03b60009003032a421202bc2491cd2089c06e88c705ea393c02b80dd118e39a411397cf01ae092417a8c950b7e04ac07680f397962cd44f98cbb2ac632bc5038bde81db037446382491cd2325411397cf05ea16fc04580ed07a20884078c35b000103b6000901d032a428a072c0010592428a02bc37f00ad037e383902f1795036e3df80da81bb09247348227037e0d241a787bf0722036e670812a81af32541c097b12721034e33e8b4a819b33145e740cb86e20002062c325064e04740dc40c3ae260f24205857a8183000c2f98044817f0ddc15686e1114902de29f97888163001433b40ab87760edca2740a986460a841b683a700da248c0a1969304aa0e1c22482b502ba0d3c98c8cd0814f0a841b08268813f1a64493403b82da00ea00ac4f50029023e37281de81171c94600401b8ae6006a036c39f000a0e82033c355032d01960a7828c804b18fc820401f80262f0a002c02507320e4c9d5817b004a0e4c09f8399000a0e4c0129425003e03b40d781cb00ca0a84928927328261d24a9295f904e627541f580da80cb0e641c9802507360bbc34f8746804b01941cc8005003e03b41c981cb00da0094148806702f60302012c06d01da007c0e58399000a00941cd8393118e0a44047808b1a3e0d6c629408fa286423c1648b06811726ac1ad8b3880db02941cc80ed003e072cb6484cb000a00941c9829105422cd468180b101825f9c0544065804a29cc012801f13310186555918c80bf4284164914e804b00940ae801f27fd00c66aa8cdc804b0e641cd839300c20094aa4803119ba0a4418b403180860332012c29100c200c400f839901da0e6c1c98025099606bc70d8157282602d406b805f163a3884653402580c20e6c1c9914307320004030803107320e6c1c98025011e0b24584402580620b24012806107260ab4036809f00ca076ca418317221600b40d893a3217e022c3bf87ab29a10196164814b224201940ff804321b21a3c3c087db063a005c590409fa4e6478c89081e51631022e16482830d1e1ed490b83590fc60a845128cb880db01841cc839b0726023a012c06107320e6c1c98aed00da022c01281bb011f084401f806481170e6400084cb00620b24a0980b5163a044c5ec406d80c20e6c1c9914280c30e64076839b07260184148806d0002022c02193a3004e041c05f834b22324344820832d04c62bb2045c3930736) (q (ReplayFast.packedGroup 6 0x234a6180b50201005e0098bab175a2d1405f8b2c8027004c00b4059963a0a745874029803a2cd2009d21f00525b2426580130112029409586d514f6027402c83690b0a1c7425c805d0ba201e44578887164501e658597811611015e50190f48053132c53d8093243e542c04e96c904fa16f40bd8371025600a46b680050002294c03d4029825605ec014800504e100a60958371011205ec31796c90e4201e405986ad005259e448985a301060e9c12997bb00ae01ee64b83551aa501e603d807901ce02541d3409d959a024e00d950a81231d845d5401d803a2d32031cbad00821ac430a8729112a4684174889b00c610ec5968cd5174a1954050406380821ac430a8729112a468403140778cb62baa031cb45142a2cb202dcb9b0a9e2ea2020c05b163a018c0208bd32d922f449e38b37191e54e4453875506724e1c5df4063969e016c58e96c917a200f601e812a80b70b040208bd30256016c5d4404197521c7407e808917a2010458e86bd11c6226c44a91cb00c64de45e28b372852493c25d8b9a80c703f45e88b1d06b62d3c68897c526622c02020c0fd01122f449cd8b4f007b0d64048402586c600940be40338ba20b8c5984017811202940098033002e01142a98b448067011400985531659004e009804105a6018a009c033002600f4a85801b05a65b2413e817b051d00ce01e950b0082006c1b896c923aa2b34019401385a600f40bd80132a16001400d807719a2471a03bd6c905a60104a85831100360014020837123aa024a009c0132a16001403b804108560b4c26597e706e25b248ea8a9900360c4433b8093935e00ca03bc5670079010601e96c9186a542c02081810c42192c33c94af071a000a020cc350632542c9bc82d302f60e0c0c080410112006c1b891d51662024c03b89af1909010661a809d0f86010204ec0130632542c13e82d3013e05ec0c080892a0231f400d80a700060a3c2848081013a274c69f40a78bea004ca85842b0aea0e348d68c932746009cb0b8c948083004c18c950b05a6027c0c08089014e000c011838d2f761284020973104722d0a053c573001a19dc04e8528807b004c01e950a813f029c009809f0c3616141698089099633045c0937926621c7c3e283bb08ea4d0410e884d10aa5f64413849311ba4c6c67340a7813e004c16980891702044c9bc933115da212c5a540779a7a31e46f980771831027e044809f1702044c90f8b30813f0b4c90f8d5080270b4c009809f2d9202bc0538b22815f029c18c937916962c242c380890db6132c18682a90b1a2d045a48d21183d029e18c80890996029c089937926622c3c06985ad00ef0d5403b40a7863202242659379160e16345948c2b1665027e26582d30ba9004e169801316a62cf404484cb14f62a649bc8b4b0b8e274498d89ad0a5e4672009c2d300265aa418c8089099605ec04e85d121c605b42c6409d966a00760898b888027004c5b48a7b0515004e5b482d309961a34265809f002602d41b796871532211c30980890ba218b4359858505a61c8419b816d013a339436d80a7184221acbff87e30fc2380c45686ff14520ae4329869f0039029e111829109be4fe433981ed038611fc319846c813b027c16984cb066e05b400980b506de5a1c54c86130b0a022408984b90aa2303c514841f19d205ac31d821d131a107420d854f19e60f8c089897d0972184c2e8871f0d660274689810f061235ac2e08c332a0e07f4158409f899629fc5c04089814a027c3938088813f032c265809f2d922c7204fc3550255027625c86b5021e05b40898d13152a22244108ac7086e134a04bd17504be417a04ac4cb27fa0ca2049cba302da2d22048c36d0001022e150808580ea19da03fc5d7008901a6190831f00d101d603f80752a7e26fa03fc0752a7e125c4dd407580ea01fc04280ef094e128ca998a990a861b22042c2b5044e0d3c042831f03e65a6c4634085810a0ad4113834f253a01d4034840709fd0216190844902ba4a1203fc3230e2a01d620782b500ea0bbc0b382f3042e01a4077818880eb103c0b0807500fe01a408e849b1b6a5404342407f856a534c0f94075a9a6029a035cd150afe011202fc3eb26f226ea02ecb1b115e2d3202dc26d163a016c0bd8d11163a438413e82291715016e0528bd1278a22548d0855f16f2016c59b924b056e2c0202dcbd106b62d3c05f8b3680b32d2458b8bbf14a22e12023c7cd00872b04095402382c6008a019ce57002639e2018cbe700622baa012c0050041008e0118397000a00840bd40238066008c0218025072e34240028047072e0e448e48058806700941cb91d500650166000894d11fa015e6ea818b135d011e0738059023e02cc013812519b1010e0118d09072e001433b93f5023a085ca334033804634240738397246a015c68380b28047009419483970046010c1c88005129a00cc64a94412d6e0272012c04700f6085c9d7802500af0e5c0028721008648d404b80b2808f0e5c0008213275e085c03d83970722262449680052fce57d419a9235044e088c0234025864a084c1cb8391000a33ec8e480252b460004023cbe70ead010e1cb84cb13120ca2019c397000100961cb8391000a085c109827a804700141c88223049e17e404840218046089c01b8021004a039cafa97e7006655249c1806d0b46) (ReplayFast.packedGroup 6 0x3cc0ce886b0d1602ea061c059014902ce059868501f2039c5b58c991136030c1c08b270e9249cc3028b7526fa161c3728b0d0b3624145b740e796ee030c05980452a7e239a06cca6d0255030e59f80f916d61aec593823b01862df48f086e915e2038c1ab8da91619030e59380f916d61aec59f802906b902ce07c8b2716d602cc44d88950f9a4684061832b019e2df492587c1161a03640218b7881b3033c01285231375033e1c080028187030c5bb80b3112a472c8d08b27167e08ec50a8b7d000614ec8f093d506e62bc4a048b0c818702cc44a91a111362dac35d8b270e32030c59f823b055a08640a18b6d02ea12dc3738c1681871c94a9f8b7d24962bc41bf849c81672dac9b48b55016626e45bb40b399322daa056c523021d00b60be802d27bd02ae430885d0cae0f8c5a5804f8dae013a046c2b312e65b7a02cc181000500c60188b970e762db2018c031164e10445ba40318a1e1ac42a7888b174900a61ac812a80074cbc001400d80522f2a001c849001a000c5d3400d800654942894003aa4a0034046817d2bf25494006800324e603f4002805904624e0ca1c81f7004600c202cc005002203f4afc9525001a000c93980ab17ce076c056801900b223549ef8040815b436412f9026811b0234afc9525001a000c07e817b015a4e0c01140ad800a54946d592732d5e07dc018408daa4a00340be4003811a50dc00140ab95ea2bdc2ad8af081134d544ed9352807f00fc0be40738746550c5f3406d8a1e0104633405d8d62536cc0297fa80af1044039402f805e015c5d6402f805e148c5c7850907c62f245e980db175a320c5e7864d0972496c25e8b6907aa2f0a02bc02f0a4601742ba812b16fa2e3c25c80db0a0a142402b84d3103e208c41a889b2e224f140b483112e062c8202bcb7d171e044408b8b21016a01b422b808928da33843bc805702f60d04496874e81130f3427884f50c121752036c0b51f86366c73d817b28da0ad43a783cc80bb04ac5be802f0afe0224144402f975a00bc5be85790ae611e429180db0a0a2f4c5c7891b123e14942b38509097201745e7937f026e2da414b8bc30c3e04ac2408b21016a075202ec4b90c2a536c31c90fd113a226c44a8861104620d4334866509a65c4406c85dd0bb605240c1929a805f148c5e980db0a120f8c24b8bc919062f3a00ac09b0255003e00781ad2389003e09580051c360bc4696815d28f6530c0178fd5001e017400a86771ba209d42378b7680c30c8c036402b85be008a013ce811b2a039c059802b2bfa002466c82450482004487090a120be444401c80cf0406030c056802723360534300875d2f5a1eb41e78595039d009e6ca90a119b23a0412291110186090400882032bfa417c067803901ce02cc0158009048e5c4c8c18027081e07348ca8dcf233e16a42cc8df51b16045405540279b2a3a0409d802700c24eba056c3ef0792460c1fd83f90159009e7408d9501ce02cc0158cd9048a090400895fd21c2428482f9111019e080c013919b018603dc1f783fb0792460a07bd0a12336053401c95fd20be00243a986010eda5eb4a2a81c72c2609d2061c2c10596008c8a740279d02336412080111b2a091407380b32222080cafe905f019e428401c90e1004e00ac00481e72e2646548c183f919161dc43af81410296430c0ac914e80c313640758d9501ce02cc0158cd9048a090400895fd0012159c0618cf723064384850905f222203dc06782030232430c030919b2f5a0fec6cb4061a1c213646ca857909ee01848ca411990da05043c5933b28de56f41f780ada32a02b48cd40eb87d215f4035816101d655e2048c0230255004e00980908227004c1ed401980260062087c01304950436009858e8213004c40941078026282a082c0130bc104060098b9c81f3004c5bd40f380262c0a077c013167103b60098bd081cb004c2a340df80262eaa06ec0131719036e0098bd481af004c5a840d380262f1a065c0131799031e0098b1e8177004c5b340b980262f02053c0130a9501662db8ba4807f004c0539379263654043788723000a0e040d5838d0722117c02e8bed0e2a00fc649944909820bbc9b08059000223f405c870701bd00fe98d9379014e0e4437881ab0e2a117c1c68381000a540401f80590256000405cc01302f623f41ad8019135d029e1c685750af21bc4391838102560174064405980b22c22052c0a5014e02be0208bca814f004c05280a7171a2e2438c8615015e31f498d93250c6619445b58af3170e172c9278b4116522e0420c876e815f029c0528b8900262dfc5c693790b25029e00880a5015e029c0fa81fa814f02e4992931b26f21ad492780a7014208ec47986150d26536c46a889d04ae247205ccb99249e00a2057c50d014a4de405381f50052320c05040a7802607d412540a580260294a9f824a814b192c0ce80a7014a2d5ca9f8b4116524cc447982d506b203f2052d53f014e192c0ce950126f202840fd80a50fd24da444e86770ce2217499884970c3e23cc11d82c51661029e325819d2a022e6c5c58b6526d2226c9bc953f178a2d3cbb782ad166d02960938b568143034c599409f802615c204ec0132df902565a28359002d024e19c8bbc81170d84045408da63a50dc2c14089ac96003a041c3531a9a262a03dd387174501e619c8bc280bb)))) (q (q (ReplayFast.packedGroup 6 0x42248438175000a0082004c045019e032c5e5800916360d6c9e1889b0f9a2b0459a4009979e032c9e38533114e1d549c38092800b04ac1c58001000a002453b8c250056004411a84ef1a52027406b402b87160014004823d184900461c5838f05da1a9415081810d5200aa004c009000a05f4af9817b068a00141c58009054224b40088181071e0dcc0968ce112f6231c07485e3048627f414d818f0c6602bc6a082511a56503c91588a70eaa388c14a80b880130e2c002803319c2260c0044033854206041c58373000a00cc0008283010632dcaf9807f08f259ec060880d032642a427280cd173e0404595861513ad00ce002838f07162814000898b2be60a8465b92fd018202bc0c9934480230e2c000838f000a43ac095885f229e061c0c990d1200659ecaf9856f00690026002838f12ae0604008800119c204b453b897b10be03a4a3c8445047a0bac0049099009a41da004c19121ee0b2485490e51e5e43cc59083f9008a0cd410280f50072002481580d10aae4cea015c0330056027a019c02b006600041ac833705ee12fc30a8291145a5f1c453875509b900ce0158689050600cc3468d6f0c2a536c148889d15da218431d86670ba25d9a019c02b000228cc34480b50066331c148836724961f1c453806b0eaa18c49c385a71acd00ce34482830c6e536c919889523420a44576924b00663322015c875117608941c78c8880230e2c1a9801100aa49ccafc93df2a4a1cfc1418045015e012405985551732140c5cb4011808a211402282a100220014011c0e50d9100460f8800f84ee2f3a005c1ad001601bc0fc80850aea00ac2bc8005002237440118575229e003c850814b007215e48ca852b0ace46948c6805f23e21502005c02b001e15d42bc8567000a008c0b28535001610346e88011232a453c850918d19ee082401b402b810a04ac01585750af200140bd85230a120294057802f0022465487080ad0daa020430a866309f500de0a591a48057001401b4023804615d400281ad072e024409580690a42003c01b80c8804738740118611005604aa011c023064602c41cb816527fe0e44184809700e602dc939931b276250dc5f340b7918202da039c13527924ec403940b782ca4ffc33b850911222f2c5e780cb0c8a1ac438040978cee549404b889115fd025e05a81c10e4a4f2490282b50e9e550cb3e83cd0165008e01180b102ca4ffc1c88e1b01c228b400880e5012d02c60b28d6907220e5c19d406b967a0d6408440498032036a015c3230045009e013806500e2157c03584970165009e015800500ca01c401385fb0c06484c0ce80b30abe156c5b4950116b1009e013802b089e04ac024835901fe2cf2024c065005602140388001071a000c5b4855f039202ca013c085025615ec24f88e101d6009a015c0490056021600285790ced012621580050256012456c97e719b10126215804901d6406a024c001031a43840bd808513cd00ae032807123360014008819b0cbe0d4ca0c889d113e203c3cc896510d202c4088812b196e430c0158199009207a48a780d5288902c6032807128322274407919b214215ec23c84972cda02cc266855f014a2e3a032c5670cbe0a840a1801102ea43f40628065229d006e5e9801b17361574038401b854202c400d8676816308647ea83050c9a125c0e480b70afe1dd45b281ad0c16289a038c0bd01ce02cc0388b7f0ac2030c5c7407181ee02f405880df17522e449b4889b1046187c38c86d90a1a12dc72180b500e2162458940719fa201c47e540f781ee039c05980bd172a15840618bc281ef02c407380b3017a037c5d48b8126d21fa407d889d0b8e203c5cb88f70c9211e4b6340e7817a2ea406f80b117022e443f495cb174502f605880df17521ac405e83e3264e2e045d2889d10a6572c9a08ba2817b2e0406f80b117524da444a91a1016654045d686d50c8648ac1b99501175a02cc3219369113a10ac0538fd5159a0a847e880110a32096424a8af68163037c5ad80b102ee4dfa058c49f016102761aa80c680fb01f4044c0450032036c2a980de806f0d8c01b407d803201f4291811280fb006406d80f7022a01f407380f680fb03dc00c80db01de0ddc06b808906f603cc07c8373013a040c11686ed01fa0e541a882792db602f403e84c081fb1bb434c870c81f3006406d810101fa03e2081c2312aa103f608180fc822b03bc1bb80d681fb03bc0f580f70032036c1bb837b01fa035a081c323012205f207ece5901e503de07780f70032044a07bc01901b60274069863d0dba4f6406380dd055248ac00c80db0dba161c07b88a881f3155c022409d8032036c07780dd01f2035c1bb809c811303bc00c80db06e60dec044822d01e503e6375870d01ba1a64a038373013b0274375870d0d8e02e42c293db018e03bc154801901b61b8438a83090d5e1c6c3ea87cf1152076c91692d7019503de48280de81cf0dcc3b3409d8972037a00cc01910ba1ef407380cb266203cc31d80ef26f2034c04e97f3020603b4a8d93df23e2035c1b980b3043a11841334019a66203cc3f180f7008a04ac067801901ad03de3f1812b01ee035c998801901e503de06f854f0aa204040ee80b28033006443580ee81cf037c07380450a9e540408040e7aa7e540408080df097604ac001864b01ae00641c1805901de) (ReplayFast.packedGroup 6 0x1c64199805d2e9a5bfc028825b00ed004600480070026003c38c82c10036008c0318c450aba007444e889b112a21848d0801100ba23ac0258b2880231b54011922d06e600949e380112496119c59983610269009623883e30141008e0038071000e00740138004803b157c0594005800e0024053800480372e3c0038013001e175415a83610036226c4118851011a2e7c00bc02f0049004e0098017000e148c01240178256002400981b500320d6c1b180008027001c0048065002e04ac00e8b8f173e2d4c5d68013167500760958017001202542ae800916860d6405f8b2a803309fc5904017800e4f9c291817d01221c52009c6bb0dce0ab45f18732800f004c0fa8007008a002400b84d7025634a40378041188a226c00c9331003a49cc1b9830316461b34575401d80820024622889b10a20074029847c803b01040fa84c90b96028200cc009188a227442e81f5160e2c240718ae907060d1c93981db2e9a2c6200bc0450012004c02a93df03ea001c0958d290002349c1c68022802b34a40004013800e004c5908b3b0552002435e8bad002a0d4c1b18b5302561cb444a803b171d00560048013000e006459040078026005400b8b53000e01fa00dc009270e01e200bc03d001100569bc8007007e005400381f5008a002438c801701664cc400d801d0c3a4eec20a8555113a2d0c5cb89a115e90076059803500d215540338b58803701540fa8009169e2e6c5e28b01058a21643ef802914c9005e0038055008a016c0228017006e2e5a00bc00700d2005401a8045002e171c00d8021172a153c5d1401780d200e400b8b590a9e2d6a00bc6db00121ac430e932709f62274287885d25da00aa00ac007006a0154034804500122ccc59b86b1002a005c5958555036e02cc44480390eaa4eec5924017808a4c6c2ec40158b8e006c0108b30800f011400480170082001c00a801d0066014c0184033802a005c020801d19d6001c0048045006601b462280090082226c42886fd0b9600de2a78ba4806701040048b97142e00ae9988af4803b001c3288749000e1bbc00e8015008a0e0c095802b0a9e2caa015c1f5001218542a78b4301362bd200ec00703ea002430a8b45165a04ac04d91db15ed005600381f5002e002430a801d002a19443a48383168a2bdc095809b165900560fa804100124cc45968015142e2bda00ec00703ea002400b80410d62011438c94db1136214400e85510166270402983e3111e0056004861515fa00545a5401d808a00741f1802a803b02d400384b50d46002400b80410d62536c44e804500560074029402b8aa202ca00ec86110ba07d402080090c2a195c4e0810b0156013c00a8afc800f002400b80410d62011430a80130e322cec48f891b00c6311444e889b10ba218442889bf09b200745e482dd182a235439d972119060fc4047866503c6054c17c8517090e001ca0084270eb500764df83e30d09005e00b852d137d005e3768da8802700ac00e801304da00245a28b2d278e2bdc92588a70eaa4b9400b402b801209b406c8b2c803b0024014826d002600740048b45165a4f1c57b924b00e6229c30a875529aa2e0200ec3530026002439f826d168a2cb40318ba9278e01d40348af72496229c3aa801d174a017c03d401d80124f1c57b924b056a12a400bc3391745004e39f801304da041c00b401386c60024009801981e204aa009c26d16250026004807d021d0026195804901de1b8400980bb003201f407680371152214406e801d018e0024082401d861a01ac44b400981de004c05d8019006e22ac42e807d01da00ac0348009067202e4b5a80d30066007201bc02b0092492c07982650166157c06f401980fa03b4024832b01de1b8400c80c7056a04141b0837b2f4a026419c80b88033037c024803700921c6c06f80dd097203bc044807d01da29ac069801301764f94086401381be012401b806100260dfc8e440138032004c02480ef01e601841b18227069e0f8c153869f0d560cbc069406182d2028c02480df01de1b84079837b2f4a229c21196f901b900de2ae8100804f01a401b8060800b009c002406580ca0012038c071000901b632f806c80ff022c00240098012001203ac075000901ce054800480df021c002406b93720012034c2a10009019e1df800480c30674002405f895e001202ad693000901369098004807f54040024039a5ee001201bc64d000900d6325800480671924002402b8c460012010c61f0009007633a8004803719c400240118022006c57b871b0abe09b407980b30c2a2bcc35d84b929b6225400e8aef27ca2bf42c386dd248e1d8c1b98ca2803b03cc57986bb29b622548d0889d101e28b463f890902d22bec4b58041062a0ba200dc1f5160900460fa8af7160a157457a400f803602ba006c03f000500261b08074800b2e240028567001e2cd406586bb26622bfc0048bcb27be0e045a6802901c5002659a80050ace032c37a8c0f003a0e043a4860526fa2c6c69586b7025622241ad87cb0f2d00160958045000a003459a80111636045c0658b4d06b200245cc852302fa02040cd80668013032c60e80088023032c5a6835927ce2e641b68061166a0dccbaa4009aeaa2f3c1b98002800b01140678009000a4f9c2a04005966a033c5e780cb16360d6c08b80a315fe0dec113836309de)) (q (ReplayFast.packedGroup 3 0x292005c4790012003c30a8005000e000c1c181f50022002c1c6812b00024de4016835900822d2c59184a515d900460078007000a0164052853b02f9003e0378005800e004c007807100220014013801c800b003c0028011800e004c0078069002201c400f8021009a175400b89ba801f004400480070026003c00c8b8f16422cec622804711350066004801300c600240038013001e0064594801d003601745c3401b803215741f18b7e8033001c009800f002200244b48c45003a226c3e6801b004600940218018804b00240958ac107c62c62011c52707c62cca00dc6d50012311444a91a1245a2274430885d0c2a) (q (ReplayFast.packedGroup 1 0x3c0fa81ef071a04ac000852d00290006003800500060044095800d001207bc1c6800f03ea010400083591686015c5914011801e001c00280590a76) (ReplayFast.packedGroup 0 0x58007000a000c008800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33628 : (runProg 6 (evenMask 217) (s33628,get4 s33628 0) p33628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z6835 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z4682,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z5231,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z5781 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3840,(R (R Z7117 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1180,(R Z4842 u78 78),Z1180,Z1180⟩,⟨Z2040,(R Z5381 u106 106),Z2040,Z2040⟩,⟨(R u57 Z2918 57),Z5863,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4090 u15 15) u79 79) u109 109),(R (R Z7511 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z4934 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2238 u111 111),(R Z5489 u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3075 u64 64),Z6254,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4374,(R Z7810 u116 116),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1583 96),(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5687,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3418,(R Z6526 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z6900 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),Z4722,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R Z5276 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),Z5800,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4866 u78 78) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2071,Z5399,Z2071,Z2071⟩,⟨(R u121 Z2939 121),Z5990,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4120 u15 15) u79 79),(R (R Z7604 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u96 Z1432 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,Z5525,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6322,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4482 u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z5029 u15 15) u79 79) u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2605,Z5707,Z2605,Z2605⟩,⟨Z3471,(R (R Z6597 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3750,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1965,Z5304,Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R Z5821 u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4010 u78 78) u106 106),(R (R Z7282 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1288,(R Z4883 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z5423 u91 91) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4250,(R (R Z7696 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1479,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1479,Z1479⟩,⟨Z2388,(R Z5548 u106 106),Z2388,Z2388⟩,⟨(R Z3233 u64 64),Z6382,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4567 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,(R (R Z5045 u15 15) u79 79),Z1736,Z1736⟩,⟨(R Z2663 u116 116),Z5737,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3546,(R (R Z6670 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R (R (R Z7036 u64 64) u116 116) u128 128),(R u4 Z154 4)⟩,⟨Z1141,(R Z4794 u78 78),Z1141,Z1141⟩,⟨(R u47 Z1995 47),Z5358,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2865,Z5839,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z365 68),(R Z4048 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1328,(R Z4900 u78 78),Z1328,Z1328⟩,⟨(R u47 Z2194 47),(R (R Z5469 u91 91) u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3012 57),Z6174,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4306,Z7754,(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2418 47),Z5570,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3355,Z6454,Z3355,Z3355⟩⟩,⟨⟨Z928,Z4606,Z928,Z928⟩,⟨Z1803,Z5206,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R (R Z5763 u106 106) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3593,Z6733,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R (R Z6847 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z4691,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5255,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z5785 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3859,(R Z7133 u46 46),(R u1 Z176 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4850 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2052,Z5385,Z2052,Z2052⟩,⟨(R u57 Z2926 57),Z5867,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4098 u15 15) u79 79),(R (R Z7530 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z4938 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2242,(R Z5494 u91 91),Z2242,Z2242⟩,⟨Z3088,(R Z6278 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z657,Z4393,(R Z7821 u116 116),Z657⟩,⟨(R u96 Z1633 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5693,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,Z6542,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z6934,(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4731,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1919 u109 109),(R Z5289 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2785 117),Z5806,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z250,Z3883,(R (R Z7201 u64 64) u128 128),Z250⟩,⟨(R u57 Z1239 57),(R Z4870 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2077,Z5404,Z2077,Z2077⟩,⟨(R u121 Z2943 121),Z6010,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4206,(R (R (R Z7632 u64 64) u116 116) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1444 u91 91),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2278,Z5531,Z2278,Z2278⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6342 u116 116),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4510,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1659,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1659,Z1659⟩,⟨(R Z2609 u116 116),Z5718,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3489,(R Z6622 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7007 u116 116),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1123 86),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1971,Z5311,Z1971,Z1971⟩,⟨(R u117 Z2833 117),(R Z5825 u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R (R Z4019 u78 78) u109 109),(R (R Z7306 u64 64) u128 128),Z334⟩,⟨Z1300,(R Z4888 u78 78),Z1300,Z1300⟩,⟨Z2140,(R Z5428 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2976 121),Z6114,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4266,(R (R Z7722 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1495,(R (R Z4973 u15 15) u79 79),Z1495,Z1495⟩,⟨(R (R Z2398 u78 78) u109 109),Z5556,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6402,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4578 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1760 u106 106),(R (R Z5050 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2669,Z5749,Z2669,Z2669⟩,⟨Z3563,(R Z6682 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,Z7053,(R u68 Z160 68)⟩,⟨Z1157,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1157,Z1157⟩,⟨Z2010,(R Z5363 u106 106),Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z5845,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4060 u15 15) u79 79),(R (R Z7433 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1334,(R (R Z4921 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u47 Z2202 47),(R Z5474 u91 91),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u121 Z3026 121),Z6194,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R Z4314 u91 91),(R (R Z7764 u46 46) u116 116),Z599⟩,⟨Z1533,(R (R Z5001 u15 15) u79 79),Z1533,Z1533⟩,⟨(R u47 Z2459 47),Z5576,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3375,Z6474,Z3375,Z3375⟩⟩,⟨⟨Z940,Z4612,Z940,Z940⟩,⟨Z1815,(R (R Z5214 u91 91) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R (R Z5767 u106 106) u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3599,(R (R Z6747 u64 64) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R (R Z6868 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4700,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1865 u116 116),Z5263,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2753,(R Z5790 u109 109),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z188 1),Z3866,Z7147,(R u1 Z188 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4855 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2058,(R Z5390 u109 109),Z2058,Z2058⟩,⟨(R u121 Z2930 121),Z5954,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R (R Z4108 u15 15) u79 79),(R (R (R Z7563 u46 46) u64 64) u128 128),Z440⟩,⟨Z1404,(R (R Z4943 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2254,(R Z5501 u91 91),Z2254,Z2254⟩,⟨(R Z3101 u128 128),(R (R Z6290 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z664,Z4406,(R Z7835 u116 116),Z664⟩,⟨(R u96 Z1638 96),(R (R (R Z5021 u15 15) u79 79) u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5698,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R Z6562 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,Z6964,(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),Z5295,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z5813,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z3935 u106 106),Z7238,(R u86 Z270 86)⟩,⟨(R u57 Z1253 57),(R Z4874 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2081,Z5409,Z2081,Z2081⟩,⟨(R u57 Z2947 57),Z6042,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,Z4218,(R (R Z7666 u64 64) u128 128),Z517⟩,⟨Z1455,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1455,Z1455⟩,⟨(R Z2290 u106 106),Z5536,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3183 u46 46),Z6350,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z811,Z4542,Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5037 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z5724,Z2623,Z2623⟩,⟨Z3498,Z6634,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R Z7014 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1127 86),(R Z4778 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1975,(R Z5323 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z5831 u109 109),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4034 u78 78),(R (R Z7352 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1311,(R Z4892 u78 78),Z1311,Z1311⟩,⟨(R Z2158 u46 46),(R Z5453 u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2998 u106 106),Z6130,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z564 4),Z4278,(R (R (R Z7732 u64 64) u116 116) u128 128),(R u4 Z564 4)⟩,⟨Z1499,(R (R Z4977 u15 15) u79 79),Z1499,Z1499⟩,⟨(R u47 Z2403 47),(R Z5560 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3321,Z6422,Z3321,Z3321⟩⟩,⟨⟨(R u86 Z901 86),(R Z4583 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1764 u106 106),(R (R Z5054 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2677,(R (R Z5753 u106 106) u109 109),Z2677,Z2677⟩,⟨Z3575,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,Z7071,(R u68 Z164 68)⟩,⟨Z1163,(R (R Z4810 u78 78) u91 91),Z1163,Z1163⟩,⟨Z2026,Z5372,Z2026,Z2026⟩,⟨(R (R Z2907 u116 116) u128 128),Z5852,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R Z7452 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1338,(R (R Z4926 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2217,(R Z5479 u91 91),Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z6218 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z619,(R Z4346 u91 91),(R Z7789 u116 116),Z619⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5005 u15 15) u79 79),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5586,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3385,(R (R Z6490 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z966,(R Z4646 u109 109),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z5219 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z5773 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3620,(R Z6775 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R (R Z6879 u46 46) u116 116),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z4708,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5271 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R Z5794 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R (R Z7162 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),(R (R Z4861 u78 78) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2065,(R Z5395 u109 109),Z2065,Z2065⟩,⟨(R u121 Z2934 121),Z5970,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z461,(R (R Z4116 u15 15) u79 79),(R (R Z7587 u64 64) u128 128),Z461⟩,⟨(R Z1417 u32 32),(R (R Z4947 u15 15) u79 79),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2261,(R Z5505 u91 91),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6306,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4418,(R (R Z7844 u46 46) u116 116),(R Z678 u46 46)⟩,⟨(R u96 Z1646 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2576,Z5702,Z2576,Z2576⟩,⟨Z3456,(R (R Z6568 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R (R Z6981 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1954,Z5299,Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R Z5817 u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3982 u78 78),Z7252,(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z4878 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5413,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),Z6078,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4238,(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1471,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1471,Z1471⟩,⟨(R Z2294 u106 106),(R Z5542 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3207 u128 128),Z6366,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4557 u106 106) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R (R Z5041 u15 15) u79 79),Z1726,Z1726⟩,⟨Z2658,(R Z5730 u109 109),Z2658,Z2658⟩,⟨Z3538,Z6654,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3786,(R Z7023 u46 46),(R u4 Z145 4)⟩,⟨Z1131,(R Z4787 u78 78),Z1131,Z1131⟩,⟨Z1984,Z5336,Z1984,Z1984⟩,⟨(R u117 Z2847 117),(R Z5835 u109 109),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4042 u78 78),(R (R Z7369 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1317,(R Z4896 u78 78),Z1317,Z1317⟩,⟨Z2189,(R Z5459 u91 91),Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z6154 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4294,(R (R Z7747 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1510,(R (R Z4993 u15 15) u79 79),Z1510,Z1510⟩,⟨(R u47 Z2409 47),(R Z5565 u109 109),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3341,(R Z6442 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z914,Z4596,Z914,Z914⟩,⟨Z1788,(R Z5198 u106 106),Z1788,Z1788⟩,⟨Z2681,(R Z5758 u106 106),Z2681,Z2681⟩,⟨Z3585,Z6716,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,Z7086,(R u68 Z168 68)⟩,⟨Z1176,(R Z4825 u78 78),Z1176,Z1176⟩,⟨Z2030,(R Z5376 u106 106),Z2030,Z2030⟩,⟨(R (R Z2911 u116 116) u128 128),Z5859,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4076 u15 15) u79 79),(R (R Z7482 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1343,(R (R Z4930 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2225,(R (R Z5483 u91 91) u109 109),Z2225,Z2225⟩,⟨Z3062,Z6234,Z3062,Z3062⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4362 u91 91),Z7797,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1568,(R (R Z5009 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2498,Z5673,Z2498,Z2498⟩,⟨Z3412,Z6498,Z3412,Z3412⟩⟩,⟨⟨Z970,Z4670,Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z5225 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R Z5777 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3635,(R Z6789 u46 46),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z6838 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),Z4683,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z5232,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z5782 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3841,Z7119,(R u68 Z173 68)⟩,⟨Z1182,(R Z4843 u78 78),Z1182,Z1182⟩,⟨Z2041,(R Z5382 u109 109),Z2041,Z2041⟩,⟨(R u57 Z2920 57),Z5864,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4092 u15 15) u79 79) u109 109),Z7513,(R u65 Z422 65)⟩,⟨Z1363,(R (R Z4935 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2239,(R Z5490 u91 91),Z2239,Z2239⟩,⟨Z3076,Z6266,Z3076,Z3076⟩⟩,⟨⟨Z653,(R Z4382 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),Z653⟩,⟨(R u96 Z1588 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2506 u128 128),Z5688,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3420,(R (R Z6529 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,Z6904,(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4726,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1907 117),Z5283,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),Z5801,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,Z3880,(R (R (R Z7172 u64 64) u116 116) u128 128),Z228⟩,⟨(R u96 Z1226 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z5401,Z2072,Z2072⟩,⟨(R u121 Z2940 121),Z5994,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4190,(R Z7610 u116 116),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,Z5526,Z2274,Z2274⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6326,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4498,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z5030 u15 15) u79 79) u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2606,(R Z5708 u106 106),Z2606,Z2606⟩,⟨Z3472,(R (R Z6598 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R Z6997 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1118 86),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1966,Z5305,Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z5822 u109 109),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R Z4014 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),Z330⟩,⟨Z1290,(R Z4885 u78 78),Z1290,Z1290⟩,⟨(R u121 Z2125 121),(R Z5424 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z6102,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4252,(R (R Z7704 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1485,(R (R Z4970 u15 15) u79 79),Z1485,Z1485⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5550 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6386 u46 46),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z864,(R Z4570 u106 106),Z864,Z864⟩,⟨Z1738,(R (R Z5046 u15 15) u79 79),Z1738,Z1738⟩,⟨Z2665,Z5742,Z2665,Z2665⟩,⟨Z3547,(R (R Z6672 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,Z7038,(R u4 Z155 4)⟩,⟨Z1146,(R Z4795 u78 78),Z1146,Z1146⟩,⟨Z2000,Z5359,Z2000,Z2000⟩,⟨Z2878,Z5841,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4054 u15 15) u79 79),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u68 Z366 68)⟩,⟨Z1329,(R Z4901 u78 78),Z1329,Z1329⟩,⟨(R u47 Z2195 47),(R (R Z5470 u91 91) u106 106),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z3013 57),Z6182,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4309,(R (R Z7758 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z4998 u15 15) u79 79),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u47 (R Z2425 u15 15) 47),Z5571,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3357,Z6462,Z3357,Z3357⟩⟩,⟨⟨Z932,Z4609,Z932,Z932⟩,⟨Z1808,Z5207,Z1808,Z1808⟩,⟨(R u53 Z2722 53),(R (R Z5764 u106 106) u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,Z6738,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R (R Z6855 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z5258 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z5787 u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3860,(R Z7135 u116 116),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R (R Z4851 u78 78) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2055,Z5386,Z2055,Z2055⟩,⟨(R u57 Z2927 57),Z5868,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4100 u15 15) u79 79),(R (R Z7538 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1396,(R (R Z4940 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2243,(R Z5495 u91 91),Z2243,Z2243⟩,⟨Z3094,(R Z6280 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z658,Z4395,(R (R Z7822 u64 64) u128 128),Z658⟩,⟨(R u96 Z1634 96),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5694,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,Z6546,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R (R Z6945 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z4732,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R Z5291 u109 109),Z1924,Z1924⟩,⟨(R u117 (R u86 Z2786 86) 117),Z5808,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3884,Z7217,(R Z251 u22 22)⟩,⟨(R u57 Z1242 57),(R Z4871 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5405,Z2078,Z2078⟩,⟨(R u121 Z2944 121),(R Z6016 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4210,(R (R Z7642 u64 64) u128 128),Z493⟩,⟨Z1447,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1447,Z1447⟩,⟨Z2285,(R Z5532 u106 106),Z2285,Z2285⟩,⟨(R Z3180 u64 64),(R (R Z6345 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4514 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z5719,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3493,(R Z6623 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R (R Z7008 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1124 86),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1972,Z5312,Z1972,Z1972⟩,⟨(R u117 Z2834 117),(R Z5827 u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4026 u78 78),(R (R Z7319 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1302,(R Z4889 u78 78),Z1302,Z1302⟩,⟨Z2145,(R Z5430 u91 91),Z2145,Z2145⟩,⟨(R u121 Z2977 121),Z6118,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R Z7723 u46 46),(R u4 Z560 4)⟩,⟨Z1496,(R (R Z4974 u15 15) u79 79),Z1496,Z1496⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5557,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3263 u111 111),Z6406,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4579 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1761,(R (R Z5051 u15 15) u79 79),Z1761,Z1761⟩,⟨Z2671,Z5750,Z2671,Z2671⟩,⟨Z3564,(R (R Z6685 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,Z7058,(R u68 Z161 68)⟩,⟨Z1158,(R (R Z4806 u78 78) u91 91),Z1158,Z1158⟩,⟨Z2013,(R Z5365 u109 109),Z2013,Z2013⟩,⟨Z2895,Z5846,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4061 u15 15) u79 79) u91 91),(R (R Z7443 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1335,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1335,Z1335⟩,⟨(R u47 Z2207 47),(R Z5476 u91 91),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3027 121),Z6206,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z607,(R Z4322 u91 91),(R (R (R Z7765 u46 46) u64 64) u128 128),Z607⟩,⟨(R u86 Z1535 86),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u47 Z2461 47),Z5582,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3376,(R Z6478 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z941,(R Z4630 u109 109),Z941,Z941⟩,⟨Z1816,(R Z5215 u91 91),Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R Z5768 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3602,(R Z6760 u46 46),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,(R (R Z6873 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5265,Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z5791 u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R Z7150 u116 116),(R u65 Z202 65)⟩,⟨(R u86 Z1212 86),(R Z4858 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2059,(R Z5391 u109 109),Z2059,Z2059⟩,⟨(R u121 Z2931 121),Z5958,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z447,(R (R Z4110 u15 15) u79 79),(R (R (R Z7566 u64 64) u116 116) u128 128),Z447⟩,⟨Z1409,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1409,Z1409⟩,⟨Z2256,(R Z5502 u91 91),Z2256,Z2256⟩,⟨(R Z3102 u116 116),Z6294,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z666,Z4410,(R (R Z7836 u64 64) u128 128),Z666⟩,⟨(R u96 Z1640 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5699,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R (R Z6565 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z6969 u116 116),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),Z5296,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z5814,Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),Z3967,(R (R Z7247 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u57 Z1254 57),(R Z4875 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2082,Z5410,Z2082,Z2082⟩,⟨(R u57 Z2948 57),Z6054,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4222 u109 109),(R (R Z7672 u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1461,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1461,Z1461⟩,⟨(R Z2291 u106 106),Z5538,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6354,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5038 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z5725 u109 109),Z2634,Z2634⟩,⟨Z3501,(R Z6638 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R (R Z7015 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1128 86),(R Z4782 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1976,(R Z5326 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2844 117),(R Z5832 u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4038 u78 78),Z7357,(R u4 Z345 4)⟩,⟨Z1312,(R Z4893 u78 78),Z1312,Z1312⟩,⟨(R Z2159 u46 46),(R (R Z5456 u91 91) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,Z6142,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4282 u109 109),(R Z7737 u46 46),(R u4 Z566 4)⟩,⟨Z1500,(R (R Z4978 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u47 Z2404 47),(R Z5562 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3323,Z6426,Z3323,Z3323⟩⟩,⟨⟨(R u86 Z903 86),(R Z4586 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1765,(R (R Z5055 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2678,(R Z5754 u106 106),Z2678,Z2678⟩,⟨Z3577,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,Z7072,(R u68 Z165 68)⟩,⟨Z1165,(R (R Z4812 u78 78) u91 91),Z1165,Z1165⟩,⟨(R Z2027 u111 111),(R Z5373 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2908 u116 116),Z5855,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4066 u15 15) u79 79),(R (R Z7467 u64 64) u128 128),Z387⟩,⟨Z1339,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1339,Z1339⟩,⟨Z2219,(R Z5480 u91 91),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z6226 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4350 u91 91),(R (R Z7790 u64 64) u128 128),(R Z620 u15 15)⟩,⟨Z1553,(R (R Z5006 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2491,(R Z5668 u106 106),Z2491,Z2491⟩,⟨Z3386,(R (R Z6491 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R Z967 u91 91),(R Z4648 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5220 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z5774 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3621,(R (R Z6778 u64 64) u128 128),Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R u53 Z1888 53),(R Z5273 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2759 53),(R Z5795 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R Z7165 u116 116),(R u65 Z212 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4862 u78 78) u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2066,(R Z5396 u109 109),Z2066,Z2066⟩,⟨(R u121 Z2936 121),Z5974,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z462,(R (R Z4117 u15 15) u79 79),Z7588,Z462⟩,⟨(R Z1419 u32 32),(R (R Z4948 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2264,(R Z5506 u91 91),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6310,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,Z4419,(R (R (R Z7845 u46 46) u64 64) u128 128),Z758⟩,⟨(R u96 Z1649 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,Z5704,Z2581,Z2581⟩,⟨Z3458,Z6578,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,Z6985,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1959,Z5300,Z1959,Z1959⟩,⟨(R u53 Z2810 53),(R Z5818 u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3984 u78 78),(R Z7253 u46 46),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z4879 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5414,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),Z6082,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4242,(R (R (R Z7687 u64 64) u116 116) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1472,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1472,Z1472⟩,⟨(R u47 Z2308 47),(R (R Z5543 u106 106) u109 109),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R Z3208 u128 128),Z6374,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4558 u106 106) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z5042 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2659,(R Z5731 u109 109),Z2659,Z2659⟩,⟨Z3539,(R Z6658 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3787,(R (R Z7026 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1134,(R (R Z4789 u78 78) u106 106),Z1134,Z1134⟩,⟨(R u47 Z1985 47),Z5339,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2848 117),(R Z5836 u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4043 u78 78),(R (R Z7376 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1322,(R Z4897 u78 78),Z1322,Z1322⟩,⟨(R u47 Z2190 47),(R Z5461 u91 91),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z3003 57),(R Z6162 u116 116),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4298,Z7749,(R u68 Z581 68)⟩,⟨Z1519,(R (R (R Z4994 u15 15) u79 79) u109 109),Z1519,Z1519⟩,⟨(R u47 Z2412 47),Z5566,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3351,(R (R Z6445 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z917,Z4599,Z917,Z917⟩,⟨Z1789,Z5201,Z1789,Z1789⟩,⟨Z2683,(R Z5760 u106 106),Z2683,Z2683⟩,⟨Z3586,Z6719,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R Z7093 u116 116),(R u68 Z169 68)⟩,⟨Z1177,(R (R Z4839 u78 78) u106 106),Z1177,Z1177⟩,⟨Z2032,(R Z5378 u106 106),Z2032,Z2032⟩,⟨(R u57 Z2914 57),Z5860,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4080 u15 15) u79 79),(R (R Z7484 u46 46) u116 116),(R u1 Z404 1)⟩,⟨Z1346,(R (R Z4931 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2235,(R (R Z5484 u91 91) u109 109),Z2235,Z2235⟩,⟨Z3072,Z6242,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4366 u91 91),(R Z7801 u116 116),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1571,(R (R Z5010 u15 15) u79 79),Z1571,Z1571⟩,⟨(R (R Z2501 u111 111) u128 128),Z5675,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3413,Z6506,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z973 4),Z4672,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5227 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z5778 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3637,(R (R Z6792 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z6843,(R u1 Z7 1)⟩,⟨(R u4 Z984 4),Z4686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z5233,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z5783 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3854,(R (R Z7127 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1189,(R Z4848 u78 78),Z1189,Z1189⟩,⟨Z2044,Z5383,Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z5865,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4094 u15 15) u79 79),(R (R Z7521 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1364,(R (R Z4936 u15 15) u79 79),Z1364,Z1364⟩,⟨(R Z2240 u111 111),(R Z5492 u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3077 u64 64),Z6270,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z654,Z4387,(R (R (R Z7817 u64 64) u116 116) u128 128),Z654⟩,⟨Z1594,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5689,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R (R Z6530 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R (R Z6916 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4729,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1909 117),Z5284,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z5802,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z243,Z3881,(R (R Z7187 u64 64) u128 128),Z243⟩,⟨(R u96 Z1228 96),(R (R Z4868 u78 78) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,Z5402,Z2073,Z2073⟩,⟨(R u121 Z2941 121),Z6002,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4194 u91 91),(R (R Z7622 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u96 Z1438 96),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2275,Z5529,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6330,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4502,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5031 u15 15) u79 79) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2607 u116 116),(R Z5715 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3475,Z6602,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3757,(R Z6999 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1119 86),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1968,Z5306,Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R Z5823 u109 109),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4017 u78 78) u109 109),(R (R (R Z7292 u64 64) u116 116) u128 128),(R Z332 u79 79)⟩,⟨Z1291,(R Z4886 u78 78),Z1291,Z1291⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5425 u91 91),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2973 121),Z6106,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4254 u91 91),(R (R Z7711 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1487,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1487,Z1487⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5551 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3259 u128 128),(R Z6394 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z873,(R Z4572 u106 106),Z873,Z873⟩,⟨Z1744,(R (R Z5048 u15 15) u79 79),Z1744,Z1744⟩,⟨Z2667,Z5746,Z2667,Z2667⟩,⟨Z3548,(R Z6673 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,Z7042,(R u4 Z157 4)⟩,⟨Z1151,(R Z4797 u78 78),Z1151,Z1151⟩,⟨Z2007,Z5360,Z2007,Z2007⟩,⟨(R Z2880 u64 64),Z5842,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4056 u15 15) u79 79),(R (R Z7410 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1330,(R Z4902 u78 78),Z1330,Z1330⟩,⟨(R u47 Z2196 47),(R (R Z5472 u91 91) u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3014 57),Z6186,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4310,(R Z7759 u46 46),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 (R Z2426 u15 15) 47),Z5572,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3359,Z6466,Z3359,Z3359⟩⟩,⟨⟨Z935,Z4610,Z935,Z935⟩,⟨Z1813,(R Z5211 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R (R Z5765 u106 106) u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3595,Z6740,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R Z6861 u116 116),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4694,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5261,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z5788 u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3861,(R (R Z7136 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4852 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2056,Z5388,Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z5869,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4104 u15 15) u79 79),(R Z7544 u116 116),(R u65 Z431 65)⟩,⟨Z1398,(R (R Z4941 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2245,(R Z5498 u91 91),Z2245,Z2245⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z6286 u116 116),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z660,Z4398,(R (R (R Z7829 u46 46) u64 64) u128 128),Z660⟩,⟨(R u96 Z1635 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5695,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z6554 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z6957 u116 116),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5292,Z1928,Z1928⟩,⟨(R u117 Z2787 117),Z5809,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3885,(R (R Z7226 u64 64) u128 128),(R Z254 u22 22)⟩,⟨(R u57 Z1248 57),(R Z4872 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2079,Z5407,Z2079,Z2079⟩,⟨(R u121 Z2945 121),(R Z6022 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4214 u106 106),(R (R Z7651 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1450,(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),Z1450,Z1450⟩,⟨Z2287,Z5533,Z2287,Z2287⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4534,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1680,(R (R (R Z5035 u15 15) u79 79) u109 109),Z1680,Z1680⟩,⟨Z2611,Z5720,Z2611,Z2611⟩,⟨Z3495,(R (R Z6626 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,Z7009,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1125 86),(R (R Z4769 u78 78) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1973,(R (R Z5317 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2835 117),(R Z5828 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4030 u78 78),(R (R Z7342 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1305,(R Z4890 u78 78),Z1305,Z1305⟩,⟨Z2151,(R Z5451 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z6122,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4275 u106 106),(R (R Z7726 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1497,(R (R Z4975 u15 15) u79 79),Z1497,Z1497⟩,⟨(R (R Z2400 u78 78) u106 106),Z5558,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3317,Z6410,Z3317,Z3317⟩⟩,⟨⟨Z888,(R Z4581 u106 106),Z888,Z888⟩,⟨(R Z1762 u106 106),(R (R Z5052 u15 15) u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,Z5751,Z2673,Z2673⟩,⟨Z3566,(R (R Z6686 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R Z7064 u46 46),(R u68 Z162 68)⟩,⟨Z1160,(R (R Z4807 u78 78) u91 91),Z1160,Z1160⟩,⟨(R Z2024 u111 111),Z5367,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2901,Z5848,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4062 u15 15) u79 79) u91 91),Z7448,(R u68 Z377 68)⟩,⟨Z1336,(R (R Z4923 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u47 Z2208 47),(R Z5477 u91 91),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u121 Z3028 121),Z6210,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z609,(R (R Z4330 u91 91) u106 106),(R (R (R Z7768 u64 64) u116 116) u128 128),Z609⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5003 u15 15) u79 79),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u47 Z2463 47),Z5583,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3382,(R Z6486 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z942,(R Z4634 u109 109),Z942,Z942⟩,⟨Z1817,(R Z5216 u91 91),Z1817,Z1817⟩,⟨(R u53 Z2731 53),(R Z5771 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3611,Z6764,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R Z6874 u46 46),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z4705,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5267,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),(R Z5792 u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3873,(R (R Z7151 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R (R Z4859 u78 78) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2061,(R Z5392 u109 109),Z2061,Z2061⟩,⟨(R u121 Z2932 121),Z5962,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z453,(R (R Z4112 u15 15) u79 79),(R (R Z7577 u64 64) u128 128),Z453⟩,⟨Z1410,(R (R Z4945 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2258,(R Z5503 u91 91),Z2258,Z2258⟩,⟨(R (R Z3103 u116 116) u128 128),Z6298,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z669,Z4414,(R (R (R Z7839 u46 46) u64 64) u128 128),Z669⟩,⟨(R u96 Z1643 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2560,Z5700,Z2560,Z2560⟩,⟨Z3445,(R (R Z6566 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z6970 u64 64) u128 128),Z35⟩,⟨(R u86 Z1105 86),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1949 u46 46),Z5297,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),Z5815,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z291,(R (R (R Z3975 u15 15) u78 78) u79 79),Z7248,Z291⟩,⟨(R u121 Z1268 121),(R (R Z4876 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5411,Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z6062,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z523,Z4230,(R (R Z7677 u64 64) u128 128),Z523⟩,⟨Z1469,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1469,Z1469⟩,⟨(R Z2292 u106 106),Z5539,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3205 u128 128),Z6358,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4552,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z5039 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2635,(R Z5726 u109 109),Z2635,Z2635⟩,⟨Z3503,(R Z6646 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R Z7018 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z4783 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5330 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2845 117),(R Z5833 u109 109),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4039 u78 78),(R Z7360 u116 116),(R u4 Z346 4)⟩,⟨Z1313,(R Z4894 u78 78),Z1313,Z1313⟩,⟨(R Z2161 u46 46),(R Z5457 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),Z6146,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4290,(R (R Z7740 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1506,(R (R Z4991 u15 15) u79 79),Z1506,Z1506⟩,⟨(R u47 Z2406 47),(R Z5563 u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3331,Z6430,Z3331,Z3331⟩⟩,⟨⟨Z905,(R Z4588 u106 106),Z905,Z905⟩,⟨Z1782,(R (R Z5056 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2679,(R Z5755 u106 106),Z2679,Z2679⟩,⟨Z3582,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R Z7078 u46 46),(R u68 Z166 68)⟩,⟨Z1169,(R Z4820 u78 78),Z1169,Z1169⟩,⟨(R Z2028 u111 111),(R (R Z5374 u106 106) u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2909 u128 128),Z5856,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4068 u15 15) u79 79),(R (R Z7473 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1340,(R (R Z4928 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2223,(R (R Z5481 u91 91) u109 109),Z2223,Z2223⟩,⟨Z3052,(R (R Z6229 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z621 u15 15),(R Z4354 u91 91),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z621 u15 15)⟩,⟨Z1564,(R (R Z5007 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2493,(R Z5670 u106 106),Z2493,Z2493⟩,⟨Z3388,(R (R Z6492 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R Z968 u91 91),Z4651,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5221 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z5775 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3632,Z6781,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R (R (R Z6883 u64 64) u116 116) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4718,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),(R Z5274 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),Z5796,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R (R Z7166 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u86 Z1221 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2067,Z5397,Z2067,Z2067⟩,⟨(R u121 Z2937 121),Z5978,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z464,(R (R Z4118 u15 15) u79 79),(R Z7593 u46 46),Z464⟩,⟨(R Z1420 u32 32),(R (R Z4949 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,(R Z5507 u91 91),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6314,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z773,(R Z4474 u106 106),(R (R (R Z7848 u64 64) u116 116) u128 128),Z773⟩,⟨(R u96 Z1653 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2582,Z5705,Z2582,Z2582⟩,⟨Z3469,(R Z6585 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,Z6986,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1961,Z5302,Z1961,Z1961⟩,⟨(R u53 Z2817 53),(R Z5819 u109 109),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,(R (R Z3990 u78 78) u91 91),(R (R Z7256 u64 64) u128 128),Z317⟩,⟨(R u121 Z1280 121),(R (R Z4880 u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5416,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),(R Z6086 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4244,Z7688,(R (R Z545 u79 79) u91 91)⟩,⟨Z1473,(R (R Z4967 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u47 Z2310 47),(R Z5545 u106 106),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3209,Z6378,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4559 u106 106) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z5043 u15 15) u79 79),Z1734,Z1734⟩,⟨(R Z2660 u116 116),Z5735,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3540,(R Z6666 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R (R Z7030 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1135,(R (R Z4791 u78 78) u109 109),Z1135,Z1135⟩,⟨(R u47 Z1986 47),Z5356,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2857,(R Z5837 u109 109),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z353 4),(R Z4046 u78 78),(R (R Z7387 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1325,(R Z4898 u78 78),Z1325,Z1325⟩,⟨Z2191,(R Z5463 u91 91),Z2191,Z2191⟩,⟨(R u57 Z3010 57),(R (R Z6166 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4302,(R Z7750 u46 46),(R u68 Z583 68)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z4995 u15 15) u79 79),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u47 Z2413 47),Z5568,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3352,(R (R Z6446 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z924,Z4600,Z924,Z924⟩,⟨Z1790,Z5202,Z1790,Z1790⟩,⟨Z2684,(R (R Z5761 u106 106) u109 109),Z2684,Z2684⟩,⟨Z3589,(R (R Z6730 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R (R Z7094 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1178,(R Z4840 u78 78),Z1178,Z1178⟩,⟨Z2033,(R Z5379 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2916 57),Z5861,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4086 u15 15) u79 79),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1347,(R (R Z4932 u15 15) u79 79),Z1347,Z1347⟩,⟨(R Z2236 u111 111),(R (R Z5485 u91 91) u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3073 u64 64),Z6246,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4367 u91 91),Z7803,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5011 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5681 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3415,Z6510,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5228,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z5779 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3639,Z6796,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z6844 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z4690,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z5234,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R Z5784 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,Z3858,Z7128,Z175⟩,⟨Z1192,(R (R Z4849 u78 78) u106 106),Z1192,Z1192⟩,⟨Z2050,Z5384,Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z5866,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4096 u15 15) u79 79),Z7522,(R u65 Z427 65)⟩,⟨Z1367,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1367,Z1367⟩,⟨(R Z2241 u111 111),(R Z5493 u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3078 u64 64),Z6274,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z655,(R Z4390 u109 109),(R Z7819 u46 46),Z655⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5016 u15 15) u79 79) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5691,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z6534,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R (R Z6931 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4730,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1913 117),(R Z5285 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),Z5804,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3882,Z7191,(R Z249 u22 22)⟩,⟨Z1235,(R Z4869 u78 78),Z1235,Z1235⟩,⟨Z2076,Z5403,Z2076,Z2076⟩,⟨(R u121 Z2942 121),Z6006,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4198,(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1439 96),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2276,Z5530,Z2276,Z2276⟩,⟨Z3158,(R Z6334 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4506,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5032 u15 15) u79 79) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2608 u116 116),(R Z5716 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3488,Z6606,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3760,(R (R Z7000 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1122 86),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1970,Z5309,Z1970,Z1970⟩,⟨(R u53 Z2822 53),(R Z5824 u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4018 u78 78) u109 109),Z7297,(R Z333 u79 79)⟩,⟨Z1299,(R Z4887 u78 78),Z1299,Z1299⟩,⟨Z2138,(R Z5427 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2974 121),Z6110,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4258,Z7712,(R u4 Z555 4)⟩,⟨Z1490,(R (R Z4972 u15 15) u79 79),Z1490,Z1490⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5555,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z879,(R Z4574 u106 106),Z879,Z879⟩,⟨Z1750,(R (R Z5049 u15 15) u79 79),Z1750,Z1750⟩,⟨Z2668,Z5747,Z2668,Z2668⟩,⟨Z3550,(R Z6674 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R (R Z7052 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1155,(R Z4798 u78 78),Z1155,Z1155⟩,⟨Z2009,Z5362,Z2009,Z2009⟩,⟨(R Z2881 u64 64),Z5843,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4058 u15 15) u79 79),(R (R Z7422 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1331,(R Z4903 u78 78),Z1331,Z1331⟩,⟨Z2198,(R (R Z5473 u91 91) u109 109),Z2198,Z2198⟩,⟨(R u57 Z3015 57),Z6190,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4311,(R (R Z7762 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u86 Z1531 86),(R (R Z5000 u15 15) u79 79),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2454,Z5573,Z2454,Z2454⟩,⟨Z3373,Z6470,Z3373,Z3373⟩⟩,⟨⟨Z938,Z4611,Z938,Z938⟩,⟨Z1814,(R (R Z5212 u91 91) u106 106),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R (R Z5766 u106 106) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3596,(R Z6744 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z6865 u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4698,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z5262,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z5789 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3862,(R (R Z7144 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u86 Z1209 86),(R Z4853 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2057,Z5389,Z2057,Z2057⟩,⟨(R u57 Z2929 57),Z5871,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R (R Z4106 u15 15) u79 79),(R (R Z7560 u64 64) u128 128),Z436⟩,⟨Z1403,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1403,Z1403⟩,⟨Z2248,(R Z5500 u91 91),Z2248,Z2248⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z6289 u64 64) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z663,Z4402,(R (R (R Z7832 u64 64) u116 116) u128 128),Z663⟩,⟨(R u96 Z1637 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5697,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z6556 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R (R Z6958 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z5294,Z1937,Z1937⟩,⟨(R u117 (R u86 Z2788 86) 117),Z5812,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3886,(R (R Z7237 u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u57 Z1250 57),(R Z4873 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2080,Z5408,Z2080,Z2080⟩,⟨Z2946,(R (R Z6026 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z515 u15 15),(R Z4216 u106 106),(R (R Z7659 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1453,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1453,Z1453⟩,⟨(R Z2289 u106 106),(R Z5534 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4538,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z5036 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2618,Z5723,Z2618,Z2618⟩,⟨Z3496,Z6630,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,Z7010,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z4774 u78 78) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1974,(R Z5320 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2836 117),(R Z5829 u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R Z7349 u46 46),(R u4 Z340 4)⟩,⟨Z1310,(R Z4891 u78 78),Z1310,Z1310⟩,⟨(R Z2157 u46 46),(R Z5452 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2981 121),Z6126,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4276 u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1498,(R (R Z4976 u15 15) u79 79),Z1498,Z1498⟩,⟨(R u47 Z2402 47),(R Z5559 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3319,Z6418,Z3319,Z3319⟩⟩,⟨⟨(R Z890 u22 22),(R Z4582 u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1763 u106 106),(R (R Z5053 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2675,Z5752,Z2675,Z2675⟩,⟨Z3574,(R (R Z6694 u46 46) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R Z7067 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1161,(R (R Z4809 u78 78) u91 91),Z1161,Z1161⟩,⟨(R Z2025 u111 111),Z5369,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2906 u116 116) u128 128),Z5849,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7449 u46 46),(R u68 Z378 68)⟩,⟨Z1337,(R (R Z4925 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2213,(R Z5478 u91 91),Z2213,Z2213⟩,⟨(R u121 Z3036 121),Z6214,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z618,(R (R Z4338 u91 91) u109 109),(R (R Z7786 u64 64) u128 128),Z618⟩,⟨(R u96 Z1539 96),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2472,Z5585,Z2472,Z2472⟩,⟨Z3384,(R (R Z6489 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z964 u91 91),(R Z4638 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,(R Z5218 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z5772 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3613,Z6769,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R (R Z6877 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4707,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z5270 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),(R Z5793 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3874,(R (R Z7157 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2064,(R Z5393 u109 109),Z2064,Z2064⟩,⟨(R u121 Z2933 121),Z5966,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,(R (R Z4114 u15 15) u79 79),Z7578,Z459⟩,⟨(R Z1415 u32 32),(R (R Z4946 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2259,(R Z5504 u91 91),Z2259,Z2259⟩,⟨(R (R Z3104 u116 116) u128 128),Z6302,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4417,(R (R (R Z7842 u64 64) u116 116) u128 128),(R Z675 u46 46)⟩,⟨(R u96 Z1644 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2573,Z5701,Z2573,Z2573⟩,⟨Z3451,(R (R Z6567 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R Z6980 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1951,Z5298,Z1951,Z1951⟩,⟨(R u53 Z2808 53),Z5816,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7250,(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z4877 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5412,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),Z6074,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4234,(R (R Z7681 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1470,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1470,Z1470⟩,⟨Z2293,Z5541,Z2293,Z2293⟩,⟨(R Z3206 u128 128),Z6362,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4554 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,(R (R Z5040 u15 15) u79 79),Z1723,Z1723⟩,⟨Z2639,(R Z5729 u109 109),Z2639,Z2639⟩,⟨Z3505,(R (R Z6650 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R (R Z7021 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1130,(R (R Z4784 u78 78) u91 91),Z1130,Z1130⟩,⟨(R u47 Z1982 47),Z5333,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2846 117),(R Z5834 u109 109),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4041 u78 78),(R (R Z7361 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1316,(R Z4895 u78 78),Z1316,Z1316⟩,⟨(R Z2162 u46 46),(R Z5458 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3001 57),Z6150,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4291,(R Z7746 u116 116),(R u68 Z577 68)⟩,⟨Z1507,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1507,Z1507⟩,⟨(R u47 Z2407 47),(R Z5564 u109 109),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3337,(R Z6434 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u86 Z908 86),(R Z4590 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,Z5194,Z1787,Z1787⟩,⟨Z2680,(R Z5756 u106 106),Z2680,Z2680⟩,⟨Z3583,(R (R (R Z6710 u64 64) u116 116) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R (R Z7081 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1172,(R Z4822 u78 78),Z1172,Z1172⟩,⟨(R Z2029 u111 111),(R Z5375 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2910 u116 116) u128 128),Z5858,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4074 u15 15) u79 79),(R (R Z7478 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1342,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1342,Z1342⟩,⟨Z2224,(R (R Z5482 u91 91) u109 109),Z2224,Z2224⟩,⟨Z3060,(R (R Z6230 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4358 u91 91),(R (R (R Z7796 u64 64) u116 116) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,(R (R Z5008 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2495,(R Z5671 u106 106),Z2495,Z2495⟩,⟨Z3390,Z6494,Z3390,Z3390⟩⟩,⟨⟨(R Z969 u91 91),Z4663,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),Z5224,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z5776 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,Z6783,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z6899 u116 116),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),Z4720,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),(R Z5275 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),Z5798,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R (R Z7168 u46 46) u116 116),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z4865 u78 78) u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2070,Z5398,Z2070,Z2070⟩,⟨(R u121 Z2938 121),Z5986,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z469,(R (R Z4119 u15 15) u79 79),(R (R Z7596 u64 64) u128 128),Z469⟩,⟨(R u96 Z1431 96),(R (R Z4950 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2267,(R Z5508 u91 91),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6318,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4478,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5028 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2585,Z5706,Z2585,Z2585⟩,⟨Z3470,(R Z6586 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R Z6990 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1963,Z5303,Z1963,Z1963⟩,⟨(R u53 Z2818 53),(R Z5820 u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4002 u78 78),(R (R Z7264 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R Z1282 u91 91),(R (R Z4882 u78 78) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2102 57),Z5417,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2954 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z546,Z4246,(R Z7693 u46 46),Z546⟩,⟨Z1476,(R (R Z4968 u15 15) u79 79),Z1476,Z1476⟩,⟨(R Z2320 u46 46),(R Z5547 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,Z6381,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),(R Z4566 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R Z5044 u15 15) u79 79),Z1735,Z1735⟩,⟨(R Z2661 u116 116),Z5736,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3545,(R (R Z6669 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3793,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1137,(R Z4793 u78 78),Z1137,Z1137⟩,⟨(R u47 Z1988 47),Z5357,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2859,Z5838,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R Z4047 u78 78),(R (R Z7391 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1326,(R Z4899 u78 78),Z1326,Z1326⟩,⟨Z2193,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z6170,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4303,(R (R Z7753 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z4996 u15 15) u79 79),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u47 Z2415 47),Z5569,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3353,Z6450,Z3353,Z3353⟩⟩,⟨⟨Z926,Z4604,Z926,Z926⟩,⟨Z1799,Z5204,Z1799,Z1799⟩,⟨Z2689,(R (R Z5762 u106 106) u109 109),Z2689,Z2689⟩,⟨Z3591,Z6732,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R (R Z7106 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1179,(R (R Z4841 u78 78) u109 109),Z1179,Z1179⟩,⟨Z2038,(R Z5380 u106 106),Z2038,Z2038⟩,⟨(R u57 Z2917 57),Z5862,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4088 u15 15) u79 79),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z4933 u15 15) u79 79),Z1349,Z1349⟩,⟨(R Z2237 u111 111),(R (R Z5487 u91 91) u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3074 u64 64),Z6250,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4368 u91 91),(R Z7806 u116 116),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1581 96),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5686 u109 109),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3417,Z6514,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z978 4),Z4678,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z5229,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R Z5780 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,(R (R Z6828 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33628 ok33628)
