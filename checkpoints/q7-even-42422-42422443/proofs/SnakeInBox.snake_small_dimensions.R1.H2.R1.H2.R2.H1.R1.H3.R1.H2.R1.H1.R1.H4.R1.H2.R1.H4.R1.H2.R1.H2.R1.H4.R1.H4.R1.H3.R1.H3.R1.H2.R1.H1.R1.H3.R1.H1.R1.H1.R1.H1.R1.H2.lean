import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37856 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260709) (lf 936852086116024334) (lf 90119)) (node (lf 1319057) (lf 9060614222) (lf 1044953874765250648) (lf 1319057)) (node (lf 139100905971885) (lf 136347495825462) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454227529) (lf 846754801915494414) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646737) (lf 3490127) (lf 936845489583030294) (lf 1646737)) (node (lf 8560118009301034123428) (lf 783720899605282860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 17046683726) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 1022421579755667488) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 3449251) (lf 999913477223727136) (lf 5570207763)) (node (lf 131403519221903) (lf 138550143057966) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369429) (lf 1135019264605716556) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 1022421581634715708) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 8926396470) (lf 936856486444302384) (lf 12550627475)) (node (lf 9002857885867424645268) (lf 9371927873127721943092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698504347) (lf 1144031961552814166) (lf 14698504347) (lf 14698504347)) (node (lf 140204310257855) (lf 6493947545257412608012) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335431) (lf 3211569) (lf 6789077440436839301140) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 981902375437156438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 8043699252721969889338) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 846758100450377748) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 3391835) (lf 936836693758312474) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 11543642156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 138552827412566) (lf 14698504331) (lf 14698504331)) (node (lf 974931) (lf 114360215953444) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 936849888569131044) (lf 10182981044251920580612)) (node (lf 62125695672337) (lf 1144009971320127534) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 1135024762163740750) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956283577) (lf 1022424880303865918) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684845197) (lf 638983) (lf 936853188446240824) (lf 12684845197)) (node (lf 66524279136281) (lf 639030) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451407) (lf 138546787418208) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 6936768482219049484300) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3473723) (lf 936839991890591764) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 119855827943514) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 9371909862027747311674) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 1022418280549646358) (lf 1958091) (lf 1958091))) (node (node (lf 112711552835723) (lf 3359079) (lf 140751448260634) (lf 112711552835723)) (node (lf 103915728511141) (lf 8043744281021662281772) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906513101) (lf 917604) (lf 15906513101) (lf 15906513101)) (node (lf 2056371) (lf 1022439172344627238) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 810743599498428462) (lf 936845490656772134) (lf 1253401)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 138546787516494) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 140752723689542) (lf 1007707) (lf 1007707))) (node (node (lf 12819112091) (lf 1089636) (lf 972891881338503228) (lf 12819112091)) (node (lf 34638710399003) (lf 1144026463994478646) (lf 34638710399003) (lf 34638710399003)) (node (lf 811075) (lf 1135043453861691504) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 936856484028383244) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335889) (lf 3293509) (lf 999913476418420756) (lf 335889)) (node (lf 3288670245) (lf 138547525812320) (lf 3288670245) (lf 3288670245)) (node (lf 963880284776317062) (lf 13690994764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 1022420479841370138) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 3375473) (lf 8560081971703559094304) (lf 2214731789)) (node (lf 26941189349415) (lf 11677384750) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027423888) (lf 112156897558604) (lf 14027423888) (lf 14027423888)) (node (lf 16980582645) (lf 140754334122032) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 98961684070407) (lf 140751448358950) (lf 12416393365)) (node (lf 101716973740197) (lf 9371864822732938641460) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006221000) (lf 1144040757645852756) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980549821) (lf 140753059471464) (lf 16980549821) (lf 16980549821))) (node (node (lf 14966841495) (lf 16912539772) (lf 1153040264614051902) (lf 14966841495)) (node (lf 9224218816401005428890) (lf 981902372551442486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805324288167) (lf 1022420478901846028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277079) (lf 1153006176531857422) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 936856484162600974) (lf 155659)) (node (lf 11208532131) (lf 117656804573268) (lf 140753059315816) (lf 11208532131)) (node (lf 1564735) (lf 12482887738) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 114358739558414) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767374980) (lf 3490133) (lf 7305757412386998288406) (lf 7379454317793767374980)) (node (lf 3020251147) (lf 11543167020) (lf 3020251147) (lf 3020251147)) (node (lf 15638077641) (lf 819284) (lf 15638077641) (lf 15638077641)) (node (lf 62129722695729) (lf 1022435873407041568) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 3219847) (lf 1153049058693939232) (lf 10403094675)) (node (lf 131403384938639) (lf 95663149400110) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623764) (lf 9371981929517390020684) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 1022425979681292348) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 12482723847) (lf 8560181059691454447664) (lf 14698373275)) (node (lf 65425170178103) (lf 1035926877187637300) (lf 65425170178103) (lf 65425170178103)) (node (lf 2072795) (lf 9372062999808240975958) (lf 2072795) (lf 2072795)) (node (lf 9445881521099733975230) (lf 6125039685380314759180) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1153003977911222292) (lf 1597579)) (node (lf 99517413499043) (lf 117656804687958) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 102260219166778) (lf 14161584323) (lf 14161584323)) (node (lf 1007727) (lf 1022425976996937748) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 3539291) (lf 1153012774407028762) (lf 11476885643)) (node (lf 26941055082509) (lf 918828888695078956) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 126458467762266) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 1044959919126413348) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 8926167047) (lf 7969840206738331500580) (lf 12147925139)) (node (lf 97318524526761) (lf 95664223289390) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 1117012562409111630) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956185305) (lf 1044959920871243838) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894357) (lf 688135) (lf 972891881070067768) (lf 12684894357)) (node (lf 11511308765289750265880) (lf 786486) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114587355) (lf 139646433362016) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3277117) (lf 8191147083631627206676) (lf 188423)) (node (lf 127005338443943) (lf 1135026961791287386) (lf 127005338443943) (lf 127005338443943)) (node (lf 112163408068740) (lf 9371927876426256826426) (lf 112163408068740) (lf 112163408068740)) (node (lf 1663147) (lf 1022424877619511318) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3506535) (lf 936838893184253984) (lf 1171471)) (node (lf 130304812916909) (lf 981879283209945132) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 15435956326) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 846773493613166640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 11678048302) (lf 8560118003799113007142) (lf 5972893719)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 117654455763028) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 124809469624414) (lf 2056411) (lf 2056411))) (node (node (lf 14966595735) (lf 15436128358) (lf 8191327249606954909756) (lf 14966595735)) (node (lf 94905178124558541550665770) (lf 6443089974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859747) (lf 124807724097604) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 972891878117277708) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3227975) (lf 936833394954944534) (lf 598057)) (node (lf 7046832169) (lf 136347495727111) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575395639430) (lf 136353133035596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371571884) (lf 1022439171539320858) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 11879456911) (lf 3482023) (lf 1153022670414479392) (lf 11879456911)) (node (lf 34637904994319) (lf 8043618181331607306286) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 1144026463994544204) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 1022421581366280248) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 98965107015732) (lf 7231952435987167510576) (lf 14564139161)) (node (lf 103916265447589) (lf 98962489638964) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117012018962432152) (lf 1144050653250650196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 69826975227999) (lf 936826797213990924) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 999903581619568790) (lf 17046757502) (lf 1153030369411907652) (lf 999903581619568790)) (node (lf 68723570860085) (lf 1117010363385823286) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266394310) (lf 124808529543180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 1153009475066789902) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 972891878251495438) (lf 548899)) (node (lf 12013854883) (lf 9060515924) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672815) (lf 12483035194) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835915945) (lf 140752723230734) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3473751) (lf 1153024868766679062) (lf 2885787659)) (node (lf 11611234467) (lf 112161729380396) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 16912449620) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662171696) (lf 1022408385884373028) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 3441021) (lf 7010555471708161441828) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 1035923578652573742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 117653516222542) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 1022435875286089788) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698373275) (lf 102263641866298) (lf 1044949474571255856) (lf 14698373275)) (node (lf 34638307581975) (lf 1035926877858742324) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1035947767908565082) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304291885304) (lf 936836692818788364) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 6789122476433113088020) (lf 7158066364012550996100)) (node (lf 810740302977712260) (lf 1117010363385823239) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 1135009369000886330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 1044959918052671508) (lf 811051) (lf 811051))) (node (node (lf 42334217707533) (lf 3473761) (lf 1153022670011826202) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 1116987273641574444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 139652607492186) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 846767996055027750) (lf 2007267) (lf 2007267))) (node (node (lf 10256632912558071889926) (lf 837764097751072812) (lf 936856485638996004) (lf 10256632912558071889926)) (node (lf 797232803100295312) (lf 1116988373153382446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804653068439) (lf 7516979278) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360920) (lf 1022435875822960708) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1548449) (lf 14630821978) (lf 1153040264211398712) (lf 1548449)) (node (lf 101716906541208) (lf 16643981366) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556818520) (lf 1135033558256894052) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260681) (lf 936849886958518284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3244351) (lf 936852086518677524) (lf 1237127)) (node (lf 1035920284480454790) (lf 9060515936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 1135009369001066554) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 1022439171270885398) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961593105863866925062) (lf 3309929) (lf 936839992695898144) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 1135001672419639340) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339946054) (lf 16643981424) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121131093) (lf 114361021259824) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825475609) (lf 1035923580867362862) (lf 936853187238281254) (lf 3825475609)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865689) (lf 138546787385428) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050675347516) (lf 17181573243) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403111055) (lf 1106032) (lf 936856487383826494) (lf 10403111055)) (node (lf 105016045559987) (lf 136347495546934) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598382910851810972958756) (lf 1022399588180606988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 1153049057351761932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3375437) (lf 936836693489877014) (lf 1384583)) (node (lf 12416524455) (lf 1135033558995271782) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 14362001486) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 1022408385615937568) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 3424627) (lf 7305793446681575456800) (lf 11879587985)) (node (lf 91277957943850287122169894) (lf 11677630510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 9371927886321861476428) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 114361558130744) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270046982567772170) (lf 1144013270325116980) (lf 7010609521500759752752) (lf 1270046982567772170)) (node (lf 134702591025301) (lf 1144013269855010868) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 9150566962934502342742) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1318945) (lf 112159246516300) (lf 140751448604740) (lf 1318945)) (node (lf 1423205656064065580) (lf 1117012562409111606) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1908841) (lf 140752723214348) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 7305658328797149446158) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 1153040261392826382) (lf 1335429)) (node (lf 24741763391523) (lf 136347495596039) (lf 24741763391523) (lf 24741763391523)) (node (lf 140200551866543) (lf 136351925076026) (lf 140200551866543) (lf 140200551866543)) (node (lf 1117020816129196200) (lf 1022407285298987028) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2885902347) (lf 3227993) (lf 999913476552638486) (lf 2885902347)) (node (lf 12550791339) (lf 119858310889516) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 14362116182) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 1022420480512458788) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 8560081973902582349860) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 963865983540953134) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 981902372551442510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 1044959920737026108) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1319067) (lf 13691297868) (lf 1153043562209460272) (lf 1319067)) (node (lf 1515577) (lf 981886979388424246) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1135026961187209306) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249059064) (lf 7969732107153134878732) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 303109) (lf 3309881) (lf 6936714443421567451156) (lf 303109)) (node (lf 30239321546787) (lf 1144031962157006934) (lf 30239321546787) (lf 30239321546787)) (node (lf 55531042054213) (lf 1135009369000935482) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 1022405086409916438) (lf 1941731) (lf 1941731))) (node (node (lf 9887797121270128132100) (lf 3391845) (lf 936857584479551514) (lf 9887797121270128132100)) (node (lf 103915728511147) (lf 94565516869676) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980293) (lf 16643981408) (lf 13758980293) (lf 13758980293)) (node (lf 2023635) (lf 1022425978204897318) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 11543830572) (lf 1044949473765949476) (lf 10268893331)) (node (lf 1466419) (lf 12080037940) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 139646433263694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 124808530018374) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1548429) (lf 1089632) (lf 936857586761252924) (lf 1548429)) (node (lf 136351858360472) (lf 112156629106742) (lf 136351858360472) (lf 136351858360472)) (node (lf 193520556769312) (lf 1135043453861691492) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195149) (lf 7969840193544191967244) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204807) (lf 3178821) (lf 1153029266679037972) (lf 204807)) (node (lf 2751782949) (lf 7516979207) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 13690847308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693645) (lf 1022407285701640218) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3441003) (lf 7305703374689027883040) (lf 1187857)) (node (lf 8707709976289488486540) (lf 9372080991117006307372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 139654620758136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 1044959919931719728) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 12080021509) (lf 8191246172719034187814) (lf 10805780631)) (node (lf 64324987297813) (lf 139650057355316) (lf 64324987297813) (lf 64324987297813)) (node (lf 103972048137830297584074776) (lf 136347495727188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436585663037500) (lf 1044959922616074328) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14966546575) (lf 16644104312) (lf 999913479236993086) (lf 14966546575)) (node (lf 105015911211163) (lf 126450682986550) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563847118798918) (lf 1022408384273760268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 7305586271203111387150) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3359055) (lf 7305658333195195957270) (lf 1384581)) (node (lf 15637749925) (lf 1144052852273938439) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 15435874382) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 1130500274231050272) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3252619) (lf 936857584882204704) (lf 1204243)) (node (lf 97318524477583) (lf 11677761582) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1117004865827766348) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1044959920468590648) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269907) (lf 1105974) (lf 1153024870511509552) (lf 1269907)) (node (lf 9002857885867424759972) (lf 9298122882434240004148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070923) (lf 1135024762163822678) (lf 14967070923) (lf 14967070923)) (node (lf 141304358953151) (lf 1153002877862707212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 158336117121040) (lf 9060483150) (lf 140751448621126) (lf 158336117121040)) (node (lf 12685107373) (lf 139646433230902) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642343) (lf 1022407284896333838) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506467) (lf 936845489046159374) (lf 3506467) (lf 3506467)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 1153024868229808142) (lf 155655)) (node (lf 1335331) (lf 136348502523982) (lf 140751985573976) (lf 1335331)) (node (lf 16980091061) (lf 1135043453861691446) (lf 16980091061) (lf 16980091061)) (node (lf 62129454227497) (lf 1022420479036063758) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1384601) (lf 3375445) (lf 1153018271696814102) (lf 1384601)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 14362001492) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 1022424878290599968) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 3473785) (lf 1044949473497514016) (lf 1812127763)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1144026463994675276) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 882808887701962812) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 138547525812278) (lf 8560172052492199690288) (lf 14698111123)) (node (lf 31339772796967) (lf 1035926877187604532) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 9150621006130030886998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140203773386943) (lf 936833394283855884) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3260721) (lf 6936651393026784149524) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 981902375571374166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 918836585008037946) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 1022420479438716948) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3440987) (lf 1153009475872096282) (lf 10403045515)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 981896882577490058) (lf 139652339056726) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 124808529739812) (lf 974899) (lf 974899))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 1153022670682914852) (lf 83418980840614172431630340)) (node (lf 11215841098488869093392) (lf 963865985285799982) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 1144031961552699470) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905641238745) (lf 124808529952830) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269901) (lf 1105998) (lf 1153025970560024632) (lf 1269901)) (node (lf 66524279119897) (lf 688182) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825364418639) (lf 139646433263712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326211) (lf 7010555458514021908492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3506491) (lf 1153012774004375572) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1035947770123173978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 981886979791339578) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958059) (lf 846759199962005526) (lf 1958059) (lf 1958059))) (node (node (lf 11611021453) (lf 3408231) (lf 1153043560733065242) (lf 11611021453)) (node (lf 97318390243469) (lf 963864884700430380) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 16643981412) (lf 14027432077) (lf 14027432077)) (node (lf 1859795) (lf 1044959919260631078) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 95666571755566) (lf 8560081975002093977638) (lf 1677910037)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 139646433361998) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 118761215254616) (lf 1007675) (lf 1007675))) (node (node (lf 14966595739) (lf 819207) (lf 999913479102775356) (lf 14966595739)) (node (lf 33539064487963) (lf 5637783606) (lf 33539064487963) (lf 33539064487963)) (node (lf 811043) (lf 1144052852273938544) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 1153029266142167052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3342661) (lf 1044949472692207636) (lf 598033)) (node (lf 3825541157) (lf 139647037456480) (lf 3825541157) (lf 3825541157)) (node (lf 1035937878814244998) (lf 13691027532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484301) (lf 1022424877887946778) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 3408241) (lf 1153018272367902752) (lf 3288473613)) (node (lf 26941189349391) (lf 981880382318624814) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027391120) (lf 1117004865827618892) (lf 14027391120) (lf 14027391120)) (node (lf 16712114357) (lf 846777891659677752) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877013) (lf 98965106884660) (lf 8560262118987189125158) (lf 14563877013)) (node (lf 101716973740181) (lf 1135006070466002996) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311374549144) (lf 136347495825492) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980484285) (lf 5903597691702104670220) (lf 16980484285) (lf 16980484285))) (node (node (lf 14966841487) (lf 17046683653) (lf 8560289153779092930622) (lf 14966841487)) (node (lf 9224227823600260169882) (lf 117654455762998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608413863) (lf 1022421578413490188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293463) (lf 6125039686479826386958) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 1153029266276384782) (lf 286731)) (node (lf 11476967587) (lf 119855827861588) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 12482936890) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642281) (lf 124808529559566) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3359063) (lf 936852086652895254) (lf 1138699)) (node (lf 3154468899) (lf 94564442882092) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 15435874388) (lf 15638143177) (lf 15638143177)) (node (lf 1657386792662171752) (lf 1044959918857977888) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013707411) (lf 3375485) (lf 6494001601647080685604) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 981880382318821422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308434414017740820) (lf 1117004865827897420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440295481) (lf 114361826566204) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627475) (lf 12483354682) (lf 1153030368069730352) (lf 12550627475)) (node (lf 31339772698647) (lf 98963563511860) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072781) (lf 119853479100506) (lf 2072781) (lf 2072781)) (node (lf 9445881521099197104318) (lf 6493974566855176880140) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335443) (lf 3473717) (lf 936833394820726804) (lf 1335443)) (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 102261292908602) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 124808529608724) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3318163) (lf 936845489851465754) (lf 13624369291)) (node (lf 33538393350157) (lf 9371864818334892130348) (lf 33538393350157) (lf 33538393350157)) (node (lf 1495254455082893380) (lf 14630649946) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 111830139851395718072385586) (lf 140752723410980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957909) (lf 136348368306183) (lf 8191201135623248773156) (lf 12147957909)) (node (lf 97318524526737) (lf 1035923578652721198) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976631447) (lf 1135026961187029070) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956185273) (lf 140750239850558) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319061) (lf 1106004) (lf 999913478834339896) (lf 1319061)) (node (lf 11511308765289616048152) (lf 819254) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587351) (lf 1135043453861691488) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 8191147079233580695564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3309885) (lf 1153018271562596372) (lf 319495)) (node (lf 127005338427555) (lf 1135026961925505114) (lf 127005338427555) (lf 127005338427555)) (node (lf 112163609419908) (lf 102261293056058) (lf 112163609419908) (lf 112163609419908)) (node (lf 9224444023323630321834) (lf 1022425977131155478) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 1153011675298037792) (lf 9961448974183116652550)) (node (lf 130304007577741) (lf 9298140892434703007788) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 136354877866086) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 1022420481317765168) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 95666571952174) (lf 1153022670817132582) (lf 2214797333)) (node (lf 837768498751226002) (lf 119858847760436) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348761) (lf 1144031961552699476) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056379) (lf 127558584238184) (lf 2056379) (lf 2056379))) (node (node (lf 12819112079) (lf 15436144742) (lf 1153040264479834172) (lf 12819112079)) (node (lf 94905178124558541550665754) (lf 6711525430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 124809066274904) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293455) (lf 999913475881549836) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 8559982887014198624278) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 138547525812324) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1044959918455324698) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 3506545) (lf 936852087323983904) (lf 14026940559)) (node (lf 25841409253391) (lf 837765194913890350) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107603027) (lf 981896875395989580) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 882806688678707256) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 936849889374437424) (lf 1269787)) (node (lf 103916265447573) (lf 98962758074420) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354006106264) (lf 1144052852273938516) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544902529118) (lf 1152999579327774732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581619568782) (lf 112159246368844) (lf 972891881875374148) (lf 999903581619568782)) (node (lf 68723570860077) (lf 119853210615862) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394278) (lf 1022435872064864268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 936838891976294414) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 999913476015767566) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 126452897726548) (lf 12013887651) (lf 12013887651)) (node (lf 1432213954964701230) (lf 12483067962) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 136355080093896) (lf 140754333843470) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5033271307) (lf 3490135) (lf 936853186164539414) (lf 5033271307)) (node (lf 12550774955) (lf 11543363628) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 17046683732) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792662138928) (lf 1022413883442593828) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161207443) (lf 3473789) (lf 936845490522554404) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 95665028448302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775720983) (lf 126450682986574) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 999902478013808700) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797013) (lf 102263507681338) (lf 140751448440880) (lf 10805797013)) (node (lf 93696104730989123407855654) (lf 9298194940028278063156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690034767) (lf 1117012562409193562) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304291885304) (lf 1153009474932572172) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1089541) (lf 3178809) (lf 936836693355659284) (lf 1089541)) (node (lf 810742502000967812) (lf 1117010364392734806) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 963872580610719802) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 140752723279892) (lf 614443) (lf 614443))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 1153024869035114522) (lf 9887652990688889487364)) (node (lf 90673421238059478307651596) (lf 1135001672419491884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1495254455082844172) (lf 819296) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007251) (lf 1022420480646676518) (lf 2007251) (lf 2007251))) (node (node (lf 10256777027746147745798) (lf 11543085061) (lf 936857585150640164) (lf 10256777027746147745798)) (node (lf 97318457409680) (lf 1135002771931299886) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804116066455) (lf 138546787385422) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 1022439174357893188) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684796045) (lf 14630469639) (lf 936853188714676284) (lf 12684796045)) (node (lf 136351858458792) (lf 16912449590) (lf 136351858458792) (lf 136351858458792)) (node (lf 1585320401457315872) (lf 1144040757645852772) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293449) (lf 1153022669072302092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3309887) (lf 7969840197942238478356) (lf 1368199)) (node (lf 1035923583082487942) (lf 126450683084807) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 1144016568390025274) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 1044959918186889238) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745239183) (lf 3342697) (lf 8560036935707285307424) (lf 11745239183)) (node (lf 6936768500368374268044) (lf 1144008871808598060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322848423038629232654) (lf 16912449648) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8121131061) (lf 124808529838128) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972959257) (lf 95666572230702) (lf 8191210143922015158310) (lf 5972959257)) (node (lf 33538930286613) (lf 12080513076) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769369) (lf 139646433230932) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711436586065756220) (lf 17181925584) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12819062935) (lf 16643981317) (lf 936857586895470654) (lf 12819062935)) (node (lf 105016045559963) (lf 138546787237942) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076771388835266596) (lf 1022401787203895308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 6493920524759159963662) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646727) (lf 3391821) (lf 7969714098252183502870) (lf 1646727)) (node (lf 15637749927) (lf 138547391594608) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 14630469710) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 792721501991600160) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 3473779) (lf 936856485370560544) (lf 14027071633)) (node (lf 105015240155307) (lf 117659421818926) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 112156897706060) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 124808529903672) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064574753816586) (lf 1144013270459334708) (lf 936852088397725744) (lf 1270064574753816586)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844702937114) (lf 9298140915524447191126) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457101795695841518534718) (lf 6493920523659648335884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 158331889188880) (lf 1117004866834595916) (lf 1153049061109858372) (lf 158331889188880)) (node (lf 103916399665325) (lf 1144034160575987766) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243941) (lf 1022398488803180558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 936839991487938574) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 1153043559927758862) (lf 1597573)) (node (lf 29140078338083) (lf 136348502523988) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 138550948364346) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129196200) (lf 1022408384810631188) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9597722763) (lf 3277145) (lf 1044949472826425366) (lf 9597722763)) (node (lf 11745452171) (lf 11543511084) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 126458199326806) (lf 14698520779) (lf 14698520779)) (node (lf 958547) (lf 1022421580024102948) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 3383707) (lf 1153018272636338212) (lf 1220629)) (node (lf 62125695688749) (lf 95664223191086) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 117654187327566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 140750105632828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094669) (lf 13690830855) (lf 1153049059767681072) (lf 10403094669)) (node (lf 31339772813353) (lf 102261292744758) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701903) (lf 9372081016405773746266) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249042680) (lf 8191093036038052151308) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 565253) (lf 3359035) (lf 7231862348601457147924) (lf 565253)) (node (lf 30239724216359) (lf 119855693693018) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042086981) (lf 1144016568389894202) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 1022407285433204758) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270329483268) (lf 3424613) (lf 1153030366593335322) (lf 9887797121270329483268)) (node (lf 97318390292621) (lf 1116987273641623596) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 16912449632) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 114360350171174) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 981879285827190828) (lf 140751448342564) (lf 14429659287)) (node (lf 3691421747) (lf 98961684086836) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1117019159478976590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854496202495295672) (lf 1022435875957178438) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 846764701211852940) (lf 786439) (lf 7969885255928744820796) (lf 846764701211852940)) (node (lf 1116994424494424216) (lf 112156897542198) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1859683) (lf 1144052852273938532) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 8191201122429109239820) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598023) (lf 3195205) (lf 936857584076898324) (lf 598023)) (node (lf 3288670247) (lf 9060614240) (lf 3288670247) (lf 3288670247)) (node (lf 118210990497987) (lf 13690896460) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693613) (lf 1022408385213284378) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 3457387) (lf 936845490254118944) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423944) (lf 139654889193596) (lf 14027423944) (lf 14027423944)) (node (lf 7852564565) (lf 140749300326448) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 12080685108) (lf 1153030367398641702) (lf 12416393367)) (node (lf 93091568025198314593337380) (lf 918833285667848244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297449857048) (lf 139646433263700) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304224719037) (lf 140751984681048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966841499) (lf 16912449541) (lf 1044949475510779966) (lf 14966841499)) (node (lf 9224227824150620029098) (lf 7516880950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798886) (lf 1022413881831981068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 1153003977508569102) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646725) (lf 3408207) (lf 936839992024809494) (lf 1646725)) (node (lf 12416589993) (lf 1144052852877934716) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 917582) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 1022418281220735008) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 3375481) (lf 8560181050895361425440) (lf 1543675923)) (node (lf 131403519221927) (lf 126455514972206) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 1144026463994642508) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 140749837197368) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 119855827861558) (lf 936853187909369904) (lf 1269899)) (node (lf 9002857885867424759956) (lf 9371909858729212428340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070875) (lf 1144031961552781398) (lf 14967070875) (lf 14967070875)) (node (lf 141304358887647) (lf 5903633720499123699724) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1297089471455625232) (lf 9060515918) (lf 1153040265150922822) (lf 1297089471455625232)) (node (lf 139100906021037) (lf 126450683117622) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243913) (lf 1022408384407977998) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178789) (lf 1153018271159943182) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286727) (lf 3162407) (lf 936853185627668494) (lf 286727)) (node (lf 2617548835) (lf 138547525812302) (lf 1044957173300133982) (lf 2617548835)) (node (lf 16980091053) (lf 1144052852273938486) (lf 16980091053) (lf 16980091053)) (node (lf 66527500738633) (lf 1022424877082640398) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646745) (lf 3424597) (lf 936849887629606934) (lf 1646745)) (node (lf 3154485291) (lf 810742497637990444) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 14630469716) (lf 15638012101) (lf 15638012101)) (node (lf 17114718383) (lf 1022425977802244128) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570256915) (lf 3506553) (lf 140751448309792) (lf 5570256915)) (node (lf 105015105904783) (lf 9298077843139431333934) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 1035940071998275660) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 1022424880169648188) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 12482723845) (lf 1153029268558086192) (lf 12550627467)) (node (lf 34638441930791) (lf 98963563479092) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980336845) (lf 1135024762163953750) (lf 16980336845) (lf 16980336845)) (node (lf 9445881521099734106334) (lf 1153006176397639692) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3309873) (lf 936831195797438484) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 117656804655190) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 1022421578950361108) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3473755) (lf 936838892781600794) (lf 11476787339)) (node (lf 26941055131661) (lf 138550008840236) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 14630518874) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1022435873675477028) (lf 811091) (lf 811091))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 7010609514903689986084) (lf 10182981059645083369476)) (node (lf 11216124826914795094032) (lf 8486484154289517969454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 119853210615886) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238713) (lf 1022435875420307518) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1548443) (lf 688133) (lf 936857586492817464) (lf 1548443)) (node (lf 11511025036863824265240) (lf 14362001462) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612375) (lf 136347495825504) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 7231916387398939181068) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3522875) (lf 7305703368091958116372) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 119855828041818) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 918844288368394372) (lf 981886980059775034) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 1022420479572934678) (lf 1859787) (lf 1859787))) (node (node (lf 13758734477) (lf 3424615) (lf 6493992592248802672672) (lf 13758734477)) (node (lf 130304007577765) (lf 9150548925446248644652) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 16912449636) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 140752723427366) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 11677319173) (lf 1153018272770555942) (lf 2214797335)) (node (lf 12148170899) (lf 12080234548) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1135043453861691470) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 124809066971224) (lf 2072827) (lf 2072827))) (node (node (lf 10805764239) (lf 1106020) (lf 1044949475376562236) (lf 10805764239)) (node (lf 33539064422427) (lf 117653516173366) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892579) (lf 9372081032898448162936) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 936857583540027404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3162439) (lf 140751448211476) (lf 335897)) (node (lf 7046766629) (lf 126452763508836) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 126457528238156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 124808529657882) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 3441009) (lf 936849888300695584) (lf 3288604689)) (node (lf 34637904994343) (lf 95664222945326) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912656949392) (lf 1144026463994495052) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549813) (lf 1022420481854636088) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 98964972798004) (lf 1153040263003439142) (lf 12416458905)) (node (lf 103915996995749) (lf 1144013269854961716) (lf 103915996995749) (lf 103915996995749)) (node (lf 136354006220952) (lf 139646433362004) (lf 136354006220952) (lf 136354006220952)) (node (lf 9445872513900345131196) (lf 6493893502061884063756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 855771900466610318) (lf 17046741118) (lf 1153049060707205182) (lf 855771900466610318)) (node (lf 1548349) (lf 1035945568885194806) (lf 1548349) (lf 1548349)) (node (lf 131407143297191) (lf 1022424876948422668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326231) (lf 6493974567954688507918) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 936857583674245134) (lf 548875)) (node (lf 12013838499) (lf 8926298196) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 117660227125306) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807751456828358694338600) (lf 1022435872199081998) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3408215) (lf 7969840199041750106134) (lf 1006739467)) (node (lf 3959808043) (lf 102266124582956) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 917588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577312605488510992432) (lf 140752723378208) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 3391869) (lf 936839992964333604) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 95663954706478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1144026463994773580) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 124808529936444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 963872583899070522) (lf 972891880533196848) (lf 14698111123)) (node (lf 65424767508519) (lf 1116991671688265780) (lf 65424767508519) (lf 65424767508519)) (node (lf 16913219788) (lf 119854284406874) (lf 16913219788) (lf 16913219788)) (node (lf 9408965512754617893054) (lf 6789122472035066576908) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1153006176934510612) (lf 1597587)) (node (lf 6641602578041397330052) (lf 117656670568534) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 102262098214970) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 1022435872601735188) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 1153018271965249562) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 94563637772332) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495237412451287052) (lf 136354072559706) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 1022413883576811558) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 783720902222528556) (lf 1153024869706203172) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 95665028595758) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 1144034160575987790) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 1022425980218163268) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12684894349) (lf 14362402902) (lf 1044949475108126776) (lf 12684894349)) (node (lf 136901614280873) (lf 15435874358) (lf 136901614280873) (lf 136901614280873)) (node (lf 139652943790294) (lf 1144050653250650208) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211529) (lf 1153018271025725452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3162431) (lf 936849887495389204) (lf 581639)) (node (lf 783718705347707014) (lf 1144034161180262490) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 102262098362426) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 124808529625110) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 6789149504627947126816) (lf 9961593089371192508422)) (node (lf 103915460010125) (lf 9371927868729675431980) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 138553901154406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389599349) (lf 1022424879364341808) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 963865986829303854) (lf 936852087726637094) (lf 3825410069)) (node (lf 1482805) (lf 12080382004) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 119853479051348) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 17181573219) (lf 2072701) (lf 2072701))) (node (node (lf 14966595727) (lf 917509) (lf 1153043563014766652) (lf 14966595727)) (node (lf 94905178115550791936065562) (lf 126450682937398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 1044949472155336716) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187975) (lf 3293511) (lf 1153006177068728342) (lf 1187975)) (node (lf 11342766245) (lf 126452897808486) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 139651667968076) (lf 4899528773) (lf 4899528773)) (node (lf 7584211047) (lf 140752723329050) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 3359091) (lf 1153024869437767712) (lf 11879456909)) (node (lf 34637770743823) (lf 112161863598126) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107619411) (lf 981896875664425036) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1022424879901212728) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 1135006071204577332) (lf 8560118009296671146032) (lf 50031738707987)) (node (lf 101716973625493) (lf 98963563380788) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 981902372954128470) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 5682263784414951669772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581619536014) (lf 963882479503720524) (lf 999913479639646276) (lf 999903581619536014)) (node (lf 68723570810925) (lf 119853479051318) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076843046387410583718) (lf 1022439170599796748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 1153011674090078222) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1044949472289554446) (lf 1138821)) (node (lf 8338730055520019054755) (lf 9060614228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1432213954964668462) (lf 126456320278586) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 136355080093864) (lf 1022399588717477908) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1812062219) (lf 3178841) (lf 1153025968278323222) (lf 1812062219)) (node (lf 11611234443) (lf 11543412780) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 119861129461846) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792527921200) (lf 1022418281489170468) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013756563) (lf 3506557) (lf 7969786163542802956324) (lf 12013756563)) (node (lf 8781505959233624260750) (lf 1116988373153202222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 136347495596110) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 1022439173821022268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797005) (lf 102263507779642) (lf 8191327243009885143088) (lf 10805797005)) (node (lf 93696104730989123407855638) (lf 9371981916323250487348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701915) (lf 1144034160576069722) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304291885304) (lf 7010501415318493364236) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 106501) (lf 3227961) (lf 7969714097152671875092) (lf 106501)) (node (lf 810742502202318980) (lf 1135024762768031830) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412128323) (lf 102261024522298) (lf 46734412128323) (lf 46734412128323)) (node (lf 109412288176133264657432618) (lf 140754333892628) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 936853186432974874) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 1144008871808450604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432139) (lf 15435874400) (lf 14027432139) (lf 14027432139)) (node (lf 2007219) (lf 1022421580158320678) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 11543814188) (lf 1153030367264423972) (lf 84023517546404981246148614)) (node (lf 97318457376912) (lf 1144009971320258606) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798002144061571270) (lf 139646433230926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 1044959921273897028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220749) (lf 14630838362) (lf 1153025970828460092) (lf 1220749)) (node (lf 136351858458776) (lf 17046683702) (lf 136351858458776) (lf 136351858458776)) (node (lf 1585320401457315872) (lf 136347495825508) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326217) (lf 7010609501709550452748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1153024868632461332) (lf 1630343)) (node (lf 1035923583015338118) (lf 126452897726560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 1144016568390123578) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 140752723296278) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745222795) (lf 3359083) (lf 6936768493214165762080) (lf 11745222795)) (node (lf 8707709976289488486564) (lf 94565517000748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 17046683760) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566565) (lf 114361021456432) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 98964972421172) (lf 1153025969352065062) (lf 5973155865)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 126450683117652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065690684) (lf 999917871176597592) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966546583) (lf 16644087928) (lf 1153030369009254462) (lf 14966546583)) (node (lf 103916399648923) (lf 6443139126) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 1022405085738827788) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 936830095883141134) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3457357) (lf 1153009475603660822) (lf 1187973)) (node (lf 11879653541) (lf 138547525812336) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 786510) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 1022413883174158368) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 3506547) (lf 8560172043696106668064) (lf 14027202705)) (node (lf 97318524510351) (lf 119858445107246) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 1035940071327137868) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 972878681226281016) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834265106) (lf 102263507337270) (lf 7969840213335401267248) (lf 1270064576834265106)) (node (lf 134702322458773) (lf 963869282746941492) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 9371927891819419615318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953199) (lf 7231790286609372577804) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1297089471455625232) (lf 117656670355534) (lf 999913479773864006) (lf 1297089471455625232)) (node (lf 12685107381) (lf 6711672886) (lf 12685107381) (lf 12685107381)) (node (lf 66527500755045) (lf 1022399588314824718) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 1153012773601722382) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1153049057485979662) (lf 1138823)) (node (lf 55528894341157) (lf 138547525812308) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 139650460008506) (lf 17114325167) (lf 17114325167)) (node (lf 136355079848104) (lf 1022413882368851988) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 10403029131) (lf 3342681) (lf 140751448227862) (lf 10403029131)) (node (lf 12550758563) (lf 11543543852) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 14362214486) (lf 13758980235) (lf 13758980235)) (node (lf 958515) (lf 1022424878559035428) (lf 958515) (lf 958515))) (node (node (lf 46732801155093) (lf 3408255) (lf 7010591500505180471332) (lf 46732801155093)) (node (lf 62125695688745) (lf 1035923578652622894) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110882003) (lf 117654455763022) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775325369) (lf 140752723607612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684845205) (lf 13691314252) (lf 936852088934596664) (lf 12684845205)) (node (lf 31339772813337) (lf 1135009369000722486) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909938767) (lf 126450683117664) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162371) (lf 1153011673955860492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3391803) (lf 936838892378947604) (lf 1155205)) (node (lf 30239724199971) (lf 119855827910746) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 8043744288718243676218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 1022408384944848918) (lf 1941675) (lf 1941675))) (node (node (lf 11610988683) (lf 3457381) (lf 999913476821073946) (lf 11610988683)) (node (lf 103915460059301) (lf 1135001672419541036) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432133) (lf 17046683744) (lf 14027432133) (lf 14027432133)) (node (lf 2056419) (lf 124808529756198) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 94566926385196) (lf 6789194543922755797030) (lf 14429642899)) (node (lf 3959857203) (lf 98962489393204) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1144040757645852750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 1022439174492110918) (lf 1024123) (lf 1024123))) (node (node (lf 10805797015) (lf 1106016) (lf 8191246184813662093372) (lf 10805797015)) (node (lf 1531963) (lf 1035940071326974006) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 1135033558256975974) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 1153024868095590412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204805) (lf 3227973) (lf 1153030366190682132) (lf 204805)) (node (lf 3825541159) (lf 136347495694343) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 117661435084876) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 1022413882771505178) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 3506539) (lf 7969786161343779700768) (lf 2214731791)) (node (lf 8707709976289488437388) (lf 810743595673223214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912656949392) (lf 981896874993238092) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564533) (lf 140752723509296) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 12080701492) (lf 999913477626380326) (lf 14563877015)) (node (lf 93091568025198314593337364) (lf 8043699249423435006004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 126451354222676) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050861) (lf 140752723837016) (lf 17249050861) (lf 17249050861))) (node (node (lf 12819030159) (lf 16912523388) (lf 140751448555582) (lf 12819030159)) (node (lf 9224227824150620029082) (lf 138546787287094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563297027211302) (lf 1022418279878557708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 5903651735997144842254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253521) (lf 3440975) (lf 1153012774138593302) (lf 1253521)) (node (lf 15637815465) (lf 95669054717996) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 16643981390) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 846764697520144416) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 3408249) (lf 1153030366995988512) (lf 1812111379)) (node (lf 105015240155279) (lf 11677859886) (lf 105015240155279) (lf 105015240155279)) (node (lf 981902380672499858) (lf 1035940071327170636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114800375) (lf 140752723574840) (lf 17114800375) (lf 17114800375))) (node (node (lf 1532059) (lf 8926298166) (lf 1153025970023153712) (lf 1532059)) (node (lf 9002839869819446395028) (lf 981883681256456244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569931) (lf 1035945568885309526) (lf 14698569931) (lf 14698569931)) (node (lf 141304358887615) (lf 936831195260567564) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1297089471455625232) (lf 126452897726542) (lf 1153049061244076102) (lf 1297089471455625232)) (node (lf 16980091067) (lf 138546787418166) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243881) (lf 1022413881966198798) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 936849887092736014) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548871) (lf 3211559) (lf 1153025967741452302) (lf 548871)) (node (lf 87650737709102135901454371) (lf 117653516222469) (lf 140752388227166) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 112162668904506) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66527500738601) (lf 1022425976594284558) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646761) (lf 3473749) (lf 1153022669743390742) (lf 1646761)) (node (lf 3959791659) (lf 8486313016404165951532) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 786516) (lf 14564335817) (lf 14564335817)) (node (lf 139654017630382) (lf 124808529707040) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10134659219) (lf 3187075) (lf 1153043561135718432) (lf 10134659219)) (node (lf 105015105872015) (lf 9371864819434403758126) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623812) (lf 9150621000632472748108) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 891816086956720188) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 12483338298) (lf 936857585955946544) (lf 14698111115)) (node (lf 34638441930775) (lf 1144013269855109172) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794253) (lf 1144031961552912470) (lf 1794253) (lf 1794253)) (node (lf 9445881521099734106302) (lf 6051252709085342334988) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3375413) (lf 7969669061156398088212) (lf 1335435)) (node (lf 99517145063587) (lf 117654455762951) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 9371864826031473524794) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 1022424877485293588) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3490139) (lf 936839992293244954) (lf 13624270987)) (node (lf 33538393350181) (lf 139649520484396) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 14630551642) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1022439172210409508) (lf 811059) (lf 811059))) (node (node (lf 10182981059645284720644) (lf 8925921287) (lf 936852087592419364) (lf 10182981059645284720644)) (node (lf 11216124826914660876304) (lf 9298140893534214635566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 119853479051342) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 1022439173955239998) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805747853) (lf 1089620) (lf 8191246182614638837816) (lf 10805747853)) (node (lf 94300641405253634983526424) (lf 14630469686) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070935) (lf 138546787516512) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 936845488911941644) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3244349) (lf 936845489448812564) (lf 122887)) (node (lf 88859811120685952419553286) (lf 1117012563415990362) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 109964384813188) (lf 9298140900131284402234) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859755) (lf 1022421579084578838) (lf 1859755) (lf 1859755))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 6936714450018637217824) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 9371909854331165917228) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 17046683748) (lf 15906480325) (lf 15906480325)) (node (lf 1728691) (lf 1022418282294476848) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 11678031918) (lf 936849888703348774) (lf 3825410071)) (node (lf 12550824099) (lf 12080283700) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1144052852273938510) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 122059750137950) (lf 2089211) (lf 2089211))) (node (node (lf 12819112087) (lf 15435874309) (lf 140751448539196) (lf 12819112087)) (node (lf 34638576050203) (lf 119852807864374) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859779) (lf 138001326563388) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 1153030365653811212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3211591) (lf 1153049057888632852) (lf 598041)) (node (lf 3825606697) (lf 126452897726564) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575462789254) (lf 13691125836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906480301) (lf 1022435873004388378) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 3457393) (lf 8560118000500578123808) (lf 9731956877)) (node (lf 26941189316623) (lf 102266258800686) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 112156629172300) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 855785090914435128) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 98962757812231) (lf 1153049059096592422) (lf 14563942553)) (node (lf 99517816152213) (lf 981883680853753908) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117012018962432152) (lf 1135043453861691476) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089087) (lf 6936615359831718608908) (lf 2089087) (lf 2089087))) (node (node (lf 999887088542466190) (lf 17046683655) (lf 936857587298123844) (lf 999887088542466190)) (node (lf 33539064504365) (lf 117655261069366) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805189808295) (lf 1022425976460066828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 936836692953006094) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 1153030365788028942) (lf 286739)) (node (lf 11476983971) (lf 6711574535) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835915977) (lf 1044959917650018318) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812045835) (lf 3424599) (lf 8191201127926667378710) (lf 1812045835)) (node (lf 11745468587) (lf 837764094328520748) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 16643981396) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992432) (lf 140754333990944) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 3416479) (lf 8560036937906308562980) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 95664223141934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587159) (lf 9372062994310682837068) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 972880880249536572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 981886982408585274) (lf 999913478297468976) (lf 14698111115)) (node (lf 34638307680279) (lf 1144013269855141940) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 1144034160576036954) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 6936696424625011425292) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597603) (lf 3424567) (lf 6493974571253223391252) (lf 1597603)) (node (lf 774711505958748292) (lf 117656804786262) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161633475) (lf 1116994970222968890) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 1022439171136667668) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3408225) (lf 936849887898042394) (lf 1155085)) (node (lf 59927477723173) (lf 94564711514156) (lf 59927477723173) (lf 59927477723173)) (node (lf 1495254455082893324) (lf 138553095848026) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2056437) (lf 1022418281623388198) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 810742499986800684) (lf 936853187104063524) (lf 1237015)) (node (lf 97318457409704) (lf 1135002771931267118) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609976533143) (lf 6711672910) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904835801273) (lf 124808530001988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319053) (lf 14630469637) (lf 140751448506424) (lf 1319053)) (node (lf 136901614280857) (lf 917558) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690018337) (lf 1117019159478976612) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3211583) (lf 1153022669609173012) (lf 1171591)) (node (lf 8486285992611741450374) (lf 6711672839) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 1144016568389992506) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 1022435872735952918) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 3260777) (lf 7305658338692754096160) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 1035922479141093420) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 139653412798566) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131109) (lf 1022425978875985968) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 95666572099630) (lf 1153024869840420902) (lf 5972893717)) (node (lf 31339638579221) (lf 12080414772) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865737) (lf 7516979284) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065756268) (lf 17181728976) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966841505) (lf 1089648) (lf 1153049060572987452) (lf 14966841505)) (node (lf 94905178124557991190806554) (lf 7516831798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280612) (lf 1022398488668962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 140751448145932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253511) (lf 3342663) (lf 6789122477532624715798) (lf 1253511)) (node (lf 11879653543) (lf 1117019160485757030) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 688206) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 1022407286104293408) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 3391859) (lf 936853186835628064) (lf 14026940557)) (node (lf 34637770711055) (lf 11677581358) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 9150566957436944203852) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 1022425979412856888) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707979) (lf 1144013269854748677) (lf 1153022671488221232) (lf 50031738707979)) (node (lf 134702591025317) (lf 1116991671688134708) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 981902373222563926) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 5903624713299868942348) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581216882830) (lf 981896878013235276) (lf 1044949475913433156) (lf 999903581216882830)) (node (lf 1423171021246464044) (lf 1035947767908483126) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076870067985174806694) (lf 1044959917515800588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 6936723447322287325198) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 140751448162318) (lf 1204357)) (node (lf 1351717) (lf 136347495596037) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 12483166266) (lf 12819325103) (lf 12819325103)) (node (lf 128108541313192) (lf 1022405086275698708) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2885804043) (lf 3211609) (lf 936857584211116054) (lf 2885804043)) (node (lf 11745452195) (lf 117659287601196) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 14362083414) (lf 6107521035) (lf 6107521035)) (node (lf 974965) (lf 846766896543399972) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 3539325) (lf 8191147092427720228900) (lf 14161240211)) (node (lf 1450033) (lf 1135002771931119662) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 139646433132622) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299993) (lf 1044938474623098940) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12684894363) (lf 13690830853) (lf 1153040263674527792) (lf 12684894363)) (node (lf 93696104730988573316399126) (lf 12482723894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690001999) (lf 9298194960918998990938) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249059068) (lf 936838891842076684) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 172037) (lf 3277113) (lf 1153009475469443092) (lf 172037)) (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 102261292957754) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958125) (lf 1022401787874983958) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 1153025968546758682) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 963864884029325356) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 917600) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 1022424878693253158) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044238889312262) (lf 11543085063) (lf 999913477492162596) (lf 10256777044238889312262)) (node (lf 97318323159184) (lf 9298194936729743179822) (lf 97318323159184) (lf 97318323159184)) (node (lf 8191327264458147414166) (lf 138546787418190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 140752723673156) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1548437) (lf 786437) (lf 1153029269363392572) (lf 1548437)) (node (lf 1116994424494424216) (lf 981896874993221686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 193520556818464) (lf 139646433362020) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178765) (lf 936852085981806604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 139271) (lf 3547567) (lf 936853186030321684) (lf 139271)) (node (lf 1384489) (lf 8926396512) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 9372080998813587701818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 1022405086678351898) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 3391851) (lf 7231916398394055458848) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 1144008871808630828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879339945998) (lf 138555109113976) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389566549) (lf 1022435874480783408) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893333) (lf 98965106638900) (lf 936857585284857894) (lf 10268893333)) (node (lf 33538661720085) (lf 138550545711156) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 7517012052) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675347516) (lf 1022439175700070488) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819062927) (lf 16643981319) (lf 972891881472720958) (lf 12819062927)) (node (lf 105015911276699) (lf 6711574582) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273252903) (lf 1022407284762116108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 1153002877996924942) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3490125) (lf 936838892513165334) (lf 1253509)) (node (lf 12416524453) (lf 139647037456496) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 819278) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 792721503602212896) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 1153029267484344352) (lf 7674638256168252850316)) (node (lf 105015240155303) (lf 11677728814) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 112157703012428) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1022435875017654328) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265098) (lf 1089590) (lf 8191201142220318539824) (lf 1270064576834265098)) (node (lf 6936804533563976614036) (lf 963869283015376948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070931) (lf 117654455844950) (lf 14967070931) (lf 14967070931)) (node (lf 141304358953183) (lf 936830095748923404) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 158336117121048) (lf 8926265422) (lf 1044949476047650886) (lf 158336117121048)) (node (lf 139100906021045) (lf 7516979254) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498697) (lf 1022405085873045518) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293473) (lf 6936768483318561112078) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 5903633724897170210836) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 139647037456468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 918836583800078394) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 1022418280415428628) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3359067) (lf 6493974574551758274586) (lf 11476770955)) (node (lf 12550758539) (lf 126455380754476) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 136353804124246) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 1022425978070679588) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 7231952429390097743908) (lf 10182836929063844724740)) (node (lf 62125695672361) (lf 1135002771931168814) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 1117010363385823310) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 140754334220348) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269909) (lf 1089614) (lf 1153024871048380472) (lf 1269909)) (node (lf 66524279136309) (lf 13690830902) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 7517012064) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 936839991353720844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3440955) (lf 1153011674492731412) (lf 1220741)) (node (lf 56628540203047) (lf 119855693725786) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 963872581281824826) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 1022413882503069718) (lf 1958115) (lf 1958115))) (node (node (lf 13758472331) (lf 3506533) (lf 1044949473094860826) (lf 13758472331)) (node (lf 95119232770189) (lf 1144008871808499756) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 15435874404) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1022435873809694758) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 1135001673023848492) (lf 6936768496512700645414) (lf 963853893275631750)) (node (lf 3959873587) (lf 1035926877187260468) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 136347495825486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 1044959921408114758) (lf 1040507) (lf 1040507))) (node (node (lf 10805797007) (lf 819205) (lf 1153030368875036732) (lf 10805797007)) (node (lf 34638710399019) (lf 1117004865827602486) (lf 34638710399019) (lf 34638710399019)) (node (lf 843875) (lf 9298276032309361573990) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 936853185493450764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204817) (lf 3260741) (lf 972891878654148628) (lf 204817)) (node (lf 7046766631) (lf 138547391594592) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 119860458373196) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 846761398985261082) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3285391) (lf 8191147090228696973344) (lf 3288473615)) (node (lf 1433647) (lf 810743596881182766) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 112156629123148) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852433461) (lf 140749300523056) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780629) (lf 918833289090400308) (lf 1044949473900167206) (lf 10805780629)) (node (lf 93091568025196665124454420) (lf 918833286473154612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043033) (lf 1117019159478976596) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249050813) (lf 1044959923018727518) (lf 17249050813) (lf 17249050813))) (node (node (lf 14966513807) (lf 16912449543) (lf 8191327250706466537534) (lf 14966513807)) (node (lf 9224227824150619963546) (lf 139646433132598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407277777063) (lf 846753702403866636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227927) (lf 936833394418073614) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384593) (lf 3457359) (lf 6936768487716607623190) (lf 1384593)) (node (lf 15637881001) (lf 783720898799976492) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 16912449614) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 1022420480244023328) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3424633) (lf 972891879459455008) (lf 3422724115)) (node (lf 131404458762415) (lf 136351119769646) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972369477) (lf 1117004865827799116) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 855787289937690684) (lf 16712130791) (lf 16712130791))) (node (node (lf 1794203) (lf 126452897726518) (lf 7305793455477668479024) (lf 1794203)) (node (lf 9002857884217955877012) (lf 9298140896832749518900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 1117010363385938006) (lf 14698569883) (lf 14698569883)) (node (lf 141304358756543) (lf 1153003977374351372) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1319065) (lf 8926396494) (lf 999917878491463768) (lf 1319065)) (node (lf 12685058221) (lf 1117019159478976566) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642341) (lf 1022418280012775438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 1153022669206519822) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246c45685b0a6cb4a4425548c5918a240443e48bd91d222f29b1c5950ac91f0e02389070f8603323d7c8f90f5e01aa995c06b2656087a9b0c8bb120224429afc15b01114d7617b824ea6b7148429381eca68b07ec9a285588fb7241c3ed533982ca4ce2477c90f11de1aaa5a0cb41151a0fa45414b4187d60fb45a053598a0a1ec63d8806aa68707d49a187dea6af0b9c28a894ca6ab156c0909353912e1f4648487d08ab711cc2ad535180d602cc9a7d33f0f5934d63f981fc9a4703ec0994d1b9a3616442c985951a45346e68d8d350b3a35ea68dc59f0b42346a692cd250b4635b268ccd750b2e34b23dcc5990b3634620bbc1770f7120be480882ea69b1b74478c90111e21aaa44cc8f911314d2e3f79349920e1f0a9a3c1f5268b22649a1c8f90fe54cde99b8c1aa683231c420533f92121ee299ec4cd0b194cee0b3933981e2022299bc40d17654cd62438730a66703cc04453318f7224243ee532f8b2a35ba51fca41147e022268ec59f0b423472996c06b04424cae3fe87ac8f631ec409088df0fa949fe2ad806b24fe226a994c7c70fff23e43ff532781d60222992c1b905ad4c8e0b48088a643485436b86230e9d4c7e279842d08c14c760be921987f2486298dc349068e126296dc7470d0a4b6a422c84510ae22a297cc7470e061a043c348b38e8610344595237a46e227a95bd2f90f0d223e480888e91ab18d434592b711a94c668f885cb2275220645a8880a62f03d4044531590ae211294fc831118f23a4463529b8c6a4a7c42049198e86103494d476d923220ec39f876d0d460f222dac8af0b694c4e91c890aa62313b42c8856ea61f021c19b530d921e22ba985c90b10f3246c43c5309855a3e8a983c6f10cea1daa982c4510bb11f9e48387e6a6071fd4980d27f00d54bfe3f9883591f220d246bc8d7121e21ea41cc8ab10714bf63a584190f154bee2f18618a5f31aec1ed52f78cde1daa46dc8db0c694bd63828784a59b1d2c363834706924b342c14b6f8dae2dba3d2c7a512194bce14c864aa5e31d2c14c84190d0a0f6c35d878ca5db199c97652ef85260fe4976c0c505b14bae48d889e8ee31cfc3b852e9915e16da973c67b0ee122ce37a876e8f4f1e9c459528180d64a041d552e58cde1bd43b552dd8a86146a2b2c65f25ba1daa2b0c561010a1592199c74b08361e32197c33300fe0cba971c74b03224b023d4c89f0f5214f647086908a6f14f435c8536a5c319f439f86f508221db296fc73f0de219d43b645dd8b7e17723acc65d0dae1d6296ed2ab0ea94b6e20c8786a5b317142e4824ea5af1ea446a8634a5ab18d4485891b11a9229e3d388a6a5a7168439f92d10e9e242c3d4889f123248a2968c5a1092a19ec39f86970d361dac270856e9143243c45052cf89424b3624f80308933127424c8030a5971dac270c4e111414b2636480ab085e045c01852c787f6199416a52c5a552247a961c5c70b9200c2960c4f30b4e160a95fc6f30b461daa43ac8e910e94af634692bb921a243c471511d84d6099488e52b9a422238295bc91b11c14ad63339264a56719bc958c73f0ed94a363a5928ca55f084412a52ad85320c42955d28912314aa648088c4a54f0a3417852a5850a0c6c17843b5876a18d2951c0ed06694a8631a88a5253f23a446d529d818a0b6a94dc33f07914a6631286330d220b8c26b5297851a0cfc1e7529589d214623b5c73f0ed54a4e2b784af2523227c48d8870a51f05a41dd528d82fa0f8a945c89f2513246c485481d91d22072943c24d0d060942942c10702594a0e1d4806b250320dc93fc8df0f61177e212846285f7014c2ef82fb049d49f6020826d041208c21c0c03b029e1414093437786ee1ad41c0527b80a609bc17b824ca4f3052c07e811f03ee49de3e8817792121fc20bac177001205d293ac0e103e50436086810b0d910006000800302e149ce1a083daa4e31aec3638534a4df147429186c8a4db00fc0b08088a4bb178c23f925ca4d70824117526780a60a3c148824ea1f709bc13682d4a1eb499c88150f1a1e243ec23690f4a1e311c423a90f0a4d310ac230526788ea43ca932c74b0526192a92ec05324b9498e13482652189498602982710111497e13383a4a4bb09440178464a4b711ec271525980aa11fc04442c7858e0cda92bc5c50e8e1c0c364525587720ec4371837ea4a70da41d852518e56493e1dc80850c354936244872b0c351ff648487fca49709b4029820904a1492617b805304de094a432c90710c9491e3d4875792161d5a922c29305b6068c1f0524389120222920c8f1120220fa91fc07d0ac548f643b86350f4e237291dc4f30e92160c24f8462a473246c41d5225a44a16c291bc91b115913863d2891c89b7136c04084e0a46b1244257520fa41e160a90ec5bd0dba196c90e523386820dfa918c1e905fa079a917c0af042e0b6a916c5430b6148ae3ef88f90f8d48a639f867b092a1dac350856ea44f120c3985225a42222b2911c6d90cbe0fb43a85221923a20f6487883ca43f0cf41e4521d843a174a90dc73f113e22843d487a5121624743a7861f0ed5486614983dea42f18d448e83b5921e235a1d9c3b501060eca90ac74109d615ba909c42508f2111a908c91b1231483e27c84fb006148362158468a417165c248845109a1185603e8083066d184e30980870c29) (ReplayFast.packedGroup 6 0x153490588fd0e294f6e30a93d984f60ec29ebc25f0f5d4f5614c83daa7a74f342b948258f5a209419253058cb24c1299cd33924a54f4648e88a124a54f3e84a851523c14f369458750a797197c3a8520b91421e9490553c98f3e1f129e3c685278b1bf43c253c3892623a29e0c5cd277f141c44488bea77b19743a753bba5161d3a9dcc87f11494ede3318764a76b15342d853878f4e16c29b4c4930add4d9e3708732a6c709f430b535d892a15ba99cc5072643221445153118da2153438843278f5a209419353058876173295bc5490e2121f643e888f0a314a9614288daa53b10942325299876a230a94bc8a70add4a4e2a38710a4a7124c90a52518dba4e1a922c03526cd48ee33f9298a4531d0494945658e7a159290fc74b2489483e39e9362a4171cf49904d238e92483a48dc6f72609243e3a392b6921309ec928490780aa48ea480c5a1245123fe33b920a91f31d2c9b448f78e86487a47ac0491a4523ce029935c91db09ec99c48e98e824c42473c15b0761237e33992a491bb199c94e48cf88164a5a460c27724a50b1e07682c68b9b16f42e6411f806e047a2ecc5bf0bb1088601c8220844700e4111421f8072087a21fc03b087d10f601d843c888300ec22040b7806a02da05cc035017102ce01a80b2816b00d405a40bb806a02ea09ac049026904ce0248132826f012409b4131809204c2091c0370245032e02380ca819f011c06740cd808e0332068c04701a1090e0258242848b012c122424180960902093c037024d110e01d8442844b00e411242478096091a092c0370249048601b812088ab013422a4457809a115a229c04d08a5116602684588edf1cfc3b745db8b7e176a439c90f10e522e648788b88f6b246c3da48b592362302445c91b11151e8646f87a090bf237c42f480b91be202a400c8df10011ef646f87bc90d7237c467482391be208a3e4c8df0f9121a646f886a90bb23e442e480991f220223efc8f90fbd1f4e47c87d290af23e4434481790ae205a449c8b51125222645a888890ef22d443b48db91d2236a469c8e911cd22ee48088fe90532404414488592022212431c9011175215642a886291a32154469489d90aa2272437c85510dd22ae45588d090a722ac429484b9156212a412c8ab10492036455880c900722ac401479f92121e7a42dc90910b51fa648487e88f3b241c3ce484d920e2132402c90710091aae47b86aa91b323d435547f991e61aaa3dac8ed0d5518d646e86348f67236431a42078ff2081a035c7b500d51eb63d9806a8f571eb403547a38f5601aa009c7a300251e863d080128f3f1e7c00953b38876196436d84b1015e0b6c10b85d2a5cf1cfc97343c98e860f221e7c743079d0f2e3a183ca879b1d0c1e6474f8e7a1d3a3aac73d0ea91dce39f87728ae71d042b9456f8e8215ba2b8c7410ae115d63a085748b9f16f42e745d18b7a17422e9c5bd0ba54e7e02a939ea723171c9c852ef8cce4bba98fc055263d48663a59218a63b1d2c98e52fd8d0a4bf297ac74725e94abe02992ae85f709bc17d528780a64a1a942c03f2509177e02a85dea58f0a4c96352bf8cf64afa960c749258149ce3a59272a4d30154934526b84da49aa92ec27324b9493613f924c849b014c126424f80a6093a128c05304a10956029825488cb0154232446980aa11a2231c05508c5118602a846088cf0154233520d80aa48323c4c7470f111e1e3a387868f171d1c3c547858e8e1e123c6c7470f19094e0298252845f010411743e38e960f8a2c1c7490b0508562e482148863171c21840d7809e035a2f7c5c50bdd04fe028813e818f00f4063412d807e04b22f6c5c50bd917ae2e285ea8bd317142f4422d808208b211ac041046908c6020823084670104119444580861112224c0430891111e02184468897010c22543db8e960f6a1eec74b07b90f7e3a583de87c31d2c1f052238e7a488a3b2c7450ec94e6639e9398a71301049c452d980a64b62909c0432425235e46b86349f3b0aac1538f9c8f3b1e7400953b1814e192a9d7c06b023e1f443d653ad99a62c0418d8aa4a75711942e3842d0d914ea6364811927454e9e323829f053a1b249d2c4f509ee00c29d1c64727454d560a7803b26a94e8e32280ad25854e8621784a3004a13f29cfc42b08c54e7635886b70e614e6e0278053061d4e663a08743188d4e5e32d821d05614e5602a8536a7271724323823105ad401e24884d69af3401c17391549a4335e42cd85991a4135e669985a31af11cee2cd85951a551ce639c86ad0e754e4623e848308614e3e0ae815b0e694e363988733271705a41d8538980e20084118483b8e7a20ea986c5bf0cf21be49c4490da61a24329c4c23f0bb51db639e876ca507053494153878b7a22dc41385cf06b617c41cc87328eaf1b5432b873d0ead4e1636a86570ea31cf43a853838dfa4b6a9c0c82b102b23a440a537fa25a41541aa919ea6fb125490a537b88a23cf29bcc3f526ef00fc02086e324654a263f381708ea71cf43a9521f851a487a15cc2b90c951db63a892890ed921fe474887ea48f167c3b5483ba48e20ea9aac50526a94dd61a586c8a6e71d0c146840b07914dc601f804106820fd41bf536f91762404409536d903a2102920d2410d554dae12c8ec2a69f4d3c035536985ea0bf41f1536780d64d3c05d489f913e)) (q (ReplayFast.packedGroup 6 0x1c4445a85d8ab434ac431683c88a0320a445d88f106ba140438a559f8e26567645d88e48ff3236c3fc559ba99a4ac2accc8bd1149565e2e695958956564e43b88bea44f112c2429226ab2321fc268558fa6ba229c48a8754ab1b21dc475558b8cde194c3455589850e0f22ac3c5f1062e1a32ab9c66f0dd217fcab992b0ab0b1aec1bc48b99172238aac1c5ff0b9e55fc38955818bfe1732abfc8b911f955f690892b0aaf70d14094837aaaf30b7416c8229052a00c2abbc6d907d21d42abad2b90ed551d63a59474aae74ae434553f98dae1d3a308c61127f217ba088c11102261c6e391871b0d9155c61778240aadf03740f9556d86aa087aab5c13f2ad3044c08886c8aacf114c3e6c86f0f995596282956381f6048aa31c6370c821332265c61728c6187225dc4cb0976192aab0c3430761557e1a3829d07c1557608f83a52ab720e43eb555988da108c09095350879555e2eb8242aaab056c13883b6901f175c121845910de203aaa9c7db026151862b0856b0106518430d555189121392aa7c36d025954662459518aa9b21bc3f2554b8a0a108c21e55498d021e32aa3c61b2a8b020c2b453f58912121c043808527ea0ee2aa1d18b099e3feaaa0c0f509c954fe07784e2a947020ca51553d8262003c120553b84f60cd2a9cc47f08cd2b16342841d0f152aee55d854d0a922ada55dcabb0a862b12a9bc667290554d642a87d8aa6706ac825532d81fa53c22fdc0390bf617cc99655318be610fa95ec651257954be23887aeaa5b03d4271952b810e0cd2a94c63b0c920b52a93c4b7098a192aa92c8c70ff1538e07394e2822b0454364552381f60482a85c0fb2a1554861068230aa3f09b4126551d823e0024059551b8a4e04faa8cc72f0c35545e03f8616aa2b1cbc1db551390061efaa88c0eb09bd543e07e8120aa1b14bc230550b91ea54263ee95078fa20482a82c0090169540e40187d6aa0310dc64454ff8716081412254fd884a111aa7bc08d29ed53ee99f87c4a9f3047ca5c8132a9ef0334a7987c4a9eb040c0b981330fbe1faaa79d33f016953c604780b302e61f9c3db54ef8d3e1a9ca76d2b1244348841e454eb84ea08c295ed2bd0e9d53a613b822ea9cf0514a6b81030f8e1f7c09954e596822d5c55283e71835538e04d80c6a9c31bb42a485910a31537e2cc859f1b15490630f92b091ef490447b54dd8f6a23eaa6dc1030261536606f80dd21b5535e04a80cca9ab05841bf54d39e763afc2eb8f58a9a3046401854cf80fa0ee294ec4792539533645d891ea997081410f54c9858608baa63c3571d45531671883571d514cbe6c0932f1aed530e17e80e9065952fe2a6940ca9330a4ca5f9498a9830a4c1ef54bf8d6a0f82a5ec4e90a1152ee08f94b98fa21f72a5bc317015e0b62a5ac6e507ee0d043b2863d07c152ce2c48caaa9630ceca2e544588325112a57c29928f152b61329300a957106414c92db0d760f8aa54c6d72795529e1ee83df0d76190c3c3547b8cb251eaa52c7bd0fa9528e03e8334a9430a641f1549f892612c2a4ed3011136155aa4dc6e10e61526633283fb0ec951be14c946f27a9525e32183e2a92b19943b2541b8a82506aa49c6f5175d524610e86dd0b9d523e19d88f0a91b16f447846a38d461dcaa45c3e911ed522636b8752a90f1b943b254478efe0c52487d447121e1d92a2cd4590799521614782d8a9070a3c3255481843a0d6a56ac6570cbe2b52a3fc4eb0ae151f634284190f1951ee21d85d2a8f30fd4939547787ea516aa3ac341274e49caa39c275066951c634d93bca88b0a6496d94450d7651be0d283e2a8db4e9c1f0546b8c5e15ba67bc65d19ed51a637e8788a8cf026c01854658cbe1d3aa31c6ff0bdd2db636c86d716d9518638385eea8bf151c28d52c5a58a4c3294fd29f072551762df86f911e1516e1a083dca8b318cc2b952a58cfe4a92a2bc5f10bd5131e263864aa8ab211c3e9811ea8a71ed44855303a60607caa28c7af0f8d513e37793dca5bb13a496e544d8d9a4ef2a25c64905b10f2e19f83caa89309c4129490f8c6e18f448754478d5a1ad43c3864307b551163428299121d4b263be877925924992a21c1650771510603e84e4a87f0d041bd53dfa7be1e329f1c3f927c50b3e167864aa87b1f443d5543b80fa15aaa1cc6d7277a4a2c929543789d2141aa1ac29307b550ce1a086c8a863221445d88f10a120d3c38a542f923a1e943a7542d8cae1b543a7542b852649caa14c22905a9509e275941ca84b10a422254238e061a043c2521ba43615bc311862b0e9e4aac3b5541d8dae482c90d856f123a5072a10c8af115a1e94908874f0c3e1daaa0fd2110ade5076315876aa83717c439854198be211342f45417a5561d42a0ac6830bd1504e106822ca823222448a540987d25022a07c42508c150369de940ba70e2452a04c75126260f2aa03c6590a861b6c274843b0a0e12aca02c875110d500e44988d8a8031a04381847d091617a29ffc6810e0617bc2f482730c394ff6139824ca7f705841d853f9842209329fbc8a10add4fd639886e307614fce36b93bca7e3246c38888b5916a23ea9f7c8ef12394ce621d9338a7db1b849b3848b0e694fae3d288fca7d305a42b553e784fe185a9f2c6cf0bea1c4a9f1c29307c116d62a1920b0b694f861fa83e0a7bf190c1ef53dd8d9a) (q (ReplayFast.packedGroup 6 0x58be132825f1d2158b601d80391d3958ae23a8f2ea65708149955627ac4e1eaab14c0e11bd154763d787ab0f761f44a8e56278fa2049ab12c4c90891588e01b803b1c4d588607482fd0669587e01b93aeabeb0db461f4d2580aa191c2e285c708f61194a9f82db05b2010413b80f51a4a57d4044561d8136035ab0dd61b1db2096c761561b84d2097c7564a4f8096293c761537b88fa4deab0cce872c2f3d142d78f48ac2b1f840994e159c52145470a561381fa4d52b08c8db10820f32b07c085010e0eeaab9c64f2ae558362e28d631ab217cc6af560b8be6332a5c8c5f5172158265a38b4f08762d0ab03d34901955816070808f0166580e0bb81f4ac03554c3f74c3f8b9230faaffc5f50bf2367aafed239104d57ee2e58e82abf3051409955f7809a012472555f582b657ce35b86c30b8a171c231853aabe317142e48250abdf1dfc3cc55e98b9209e411853c18cb210ec9e055e788763cbaaaace830a0a3a222b8c59109da15c2a8dc5c7088d53f645587aca6f717142e3852108c94cd699f80b2a5f712f42408444a53b0e2c71c4a19807e286280dcea91c620d5477c4e518902384e07784bf09c935962e28d5b1aca17cc6b04a598b8a01cc038861694a73a542e58eec94a3171452a8a510be6296a527c5c5149e294c2f98a589a4b05a4044827b04ee0b5a621c0ef09b927e635b86b109124cd20c7c47d0e6106360c7818d2585168e35b86c30b8a014402a8a550a7e28942d189f8987f09dc1184a698ece346c6924a5d9cf639bc1aa8e1694633cf47ab85151ca12866084809d2585283e2e280850106185a2d1c5a326f5275e244896781ea138a0c1c187030600c2494c66f0dd24ac2392c59f0b2a30fa2f3cc3d0b32310a02bc04900ae3f6a2f2c6370c7a0c4222ec21106950dd60ae951a80b70574293847d0acd015e026900f0bce57bc1ba8fd70bce0134807845d0a4e4064297901b0a1a015c0258ff50a0a24a402d896112ce179493e8fed0b960d5480e8fff0e4a55524b3c0510b5e3fa480b815901e60224930826d1ffe0d547f6405b8a0a406c28680070006016402d834d02461f543ec885f113a10f42aa84a50b5e3fa480b892b81e613721bac5e7009a403c22e85272032015c0258ff5250a0dd41b886e31fda3ffca7e900b1256407413992fa92571c3c2e58a688bcf0134807847b202d1796003805900b61554220885f1135117602b804b1fea0134807925d203a117480c85e7010a021c23c813f201600ac08382511fae17942828a190e1e0ee47ff45e788ba4064026900f00963fd492e901d0bce04fc0ad8fff0e721c3c50c8a310a8629722f3c057009a403c016802b020e11947eb85e50bce111c80585051432283c38785cb1ffe0dbc7f645e780963fd4aaa8fff0e1e2864282844720151796026900f00963fd42f286ad0dc6484caf0900b1fda14142e58a0e88bb0134807804b1fea497480e805702ba11f409f8567020e1b8c90987271fae402c7ff927d1fda0d542e5896680af012c7fa804d201e384c708805702ba149c23e813f005a55a42f3846480af012c7fa805704e209cc39c8fff1256406202bce111c260134807804b1fea015c7f4815908ba3ffc4eb813f005655a42f3825093af012c7fa8159009a403c7098e11144e084412895e90771117602b8fe908ba03cc80b445d80ae3fa40ac845c9257275c80e445d80963fd4026900f1c26384422e825100560844513813e88bb40640258ff5009a403c0288e131c22178c2f395e9203a55a4387813f125611740444a278a5a14cc3644057a032012c7fa804d201e384c7088a270a5a14cc364821100ae09441398271203a1cc47ff89d78e1e275a02bc04d201e384470985330a5a1b2428690192bce012c7fa800300ae01642f195e9203a4a743878fff2aaa0d341b18fd7268b07ec3f887d1023d4a7602b805900b64d12513d01900963fd4026900f144e178c2f395e9203a3844709956900963fd4026900f253a3ffc3878a19027e02140ab8fd70a0a57bea7e900aa53b056caaa813f068a044c3644a27a032012c7fa804d201e4a7480595ef249649747f6901d0b96283c513854714d157be92e95ef02b61ce2af7c13f24ba00ac39c95ed84e20942af5c10702ae04faaf4c5e30bce1cc2af3c04d201e16bc80b901b08f65434297802d027e01f492d528582ae4a12af2c209045944fe177913eabc709bc13e85eca9c313b4a7055e1846249f413c85eaabbf0d1c14e83daa7fb17bc9fe85e8ab03199c16d512b8d9e56027ddcfbb22560aa48bb55dd81da03d426655db8e321c8436455d980a2013c0f755d783224b340c8829f07c54b3636392cc853f192414e829f1a45565e21d9596a83b13ac2d0941cabab1bd495855d3805608c2ae8c7c90fd9573e1fb9486ab9b23ec38a55cb8de613b490d55c9a82e1daaae3c4ed2b85246e2df891aab8b0e7c8d855c38e9e5706945935ca76b227c9ae5237a46e4ed2adfc74f27d61c42adec66b0f0d56ee2d2878cab73567434553f18ce216fc2fc93f0ab6f16fc2fc8713116a246aadac91311a61a2a966c58309424b32ad9c4f30a69491e3799246ab631ebc69a55afa5c6064432483e2ab5b17fc388530ba6161d3a492d315124a4ac2ad5c49b258156a6abf85ceab4f09d4196482181c60c8c059933f10415696abf8710ab47) (ReplayFast.packedGroup 6 0x28542f98f4a93d727ac4fd93b5148127aeaf389ef13d64ed627593b492bf02b4074895ea6ab013c036831506693c9635b85c50d621cdc9b18a5901024e8c961895f81aa0cd22d1c1f10d8a1ac40dd837b0e5a258c2d1817982f2257a5c6c40d1751168e35b86c300e6015403684e50a7616b4b0b85a292c70144087895f82f64b0a112c5c70892359432396490d861b1435882a30346030c05e81b505860dfc792964d12be4b0c08c822504f6239a4afc5c7089201cc4b1896912be54fcaf342258d621b141bf93550296171c2248051258603e408f87d510022e349b582252c8e5964a658e98844b089474a4b8d8d621b141bf93550b8a4d8c2448f0d171a3bca9aac5c70892582471342259df2294c13282249e4b0b0c2e285c91c3e09ec39582511e49387eb188e951dca0d5c70f4f25858658c4151936b1e4a38c47138e1b1c3e38642e5820504f6088419a87fb05be2014aab8e291a4a38aa792c6b10d8a0dfc35b8f252a7e0214043848707621cda792d4c71e19359632396490d6e1b0c36285c90d620a8c16c82d5034602f40da964d1aca30fcaf4823127121cdc04380832586158c09e81189cd703747054d65ac461b14358834d06f60e64395872d2c6e586c9ac8f251aca39ac7668e631d6e039407e804b2c3d3c96235953f2c5539ae9ac96231aca35747338e5b1cba141402580e52c4d359670e8e1b01ca012cb294d5d81fa51521c0c665080a191c6ae81af05b235740788665080a1ac41f887651cd60d343c787090c8e592436285c50b8e0a8c3a6858b033206bc0d5844905b6588c1bd822b0e561cb4925833507023c647308e231e0a37847598f1108ea58bc07e804b04be053c2829355023e35943e787d50fce4c040b980db0b2a380c0e68f148703171c224960d0702136c732438185be58bc1c084db1c550e0607e8f250f9e1edc1c0811f1bd6017c059562f8d861b140458095011e373402781c52c5d3c963f3934901fa05c41e096431e4a37ac0e58e0d01b6032ab21d65107015836b118de51cc6389c79a8f311d6e03f4047814f08ee012c12f811f0f9e1f543f3930102e2036c1e08e0503963c82735c647035e38de16d963d05b136d670b814f1d1135762c58db487e3162c1f88d5d1b6b136c7434d5d8cca1ac420286470d8a06bc0d582db05b209d4b1e944306f52e2e1a9814d023d2e260a184a981f604c21f8c665080a162c2e384490b12191cb2485c50b920a8c3a68e370c262e2416d82752c7a12a40cf836d02520fc478c8e611e0a3784772803b08ea0384b20815104d61eec3d7804b008a3acc9d182f9049d0fc633284050c8e2e2416d8e372c7a1d342c585890952067c1a685c708920a8c5c583f090930e141d243f19cc63794070808f07e202cc3de884897171d3415184051c6e171433286130c8e2e2416d82752c7a162c2c484a9033e0db45c58d0bac8639aa254c34d0b8a184c0f885c708921b1435882a303760dec0b584a91aba342c6f28b8b971617146da4d0b8b8e11242e28d0b1c4e2e2c6daccc3198236762fc8cbe9a17342c0a580e101660024a2a4d5d89b63d2a685d64f0f7d12a62e286131e32388c6f085c708923c1418b85c5171612a46858d9d1aaa15347868f111aaf121caa04d0b8b8e11247828b8b0bf257fc6ab854d1e223c340b487a9890e15aa254cb8b0b8a58346d78d9319fe36d4281866d092615d425487a89a0f234c4524b8b8b8a2e2cb06843b1a1634162f98d06971717fc2fa8d05087635725c4c5c50cca1ac42028e370c26162c2e384490c8e592436282a30e9a068c05e81b505860dfcb2b9655171658c45c68f191e0a2e242e58e98971317145c44b8dac621ac4362837f2c8e03e44ae92c2971717147728ef91d2a294c1ab8b8997122e342fc8b8aacb33acc72d80fd2c8d595e2e384491c4e1ac4362837f2caa387cb189608acab1b0c362827b077601bc0ad962f82324b0ab15d62b1e954daeb17936b1d5158d61ab94ca9c6f199435884050b16171c22486472c921b142e282a30e9a0b6416a81a3017a06d4b268e372bd209e4927837aa6b3054c0a58e2c9c6f58d4b1b961b2caa4d6477c8e3104ee38dab2ac14102a6052c716856b090e38aa9acd62326b2387c7138e1b1c3a30fc23a804b01ca0d34b29c7af108f211c1f85359ac4638dc0438071010609dc961856b1d8e3bb475780f926b23bda71bc5c904620d34b29945501fa03ec71b565380a24b0c07c9454aca31f5cb27c84b07e1593632385c50b92592e87d8250ac6f588c2e285c91e323b2c7728e611c463c1413480e504ee30fc0a580fd08ea0d3408f87d52602012c1288eb2ac6b588c36285c90d620e640a8837b04624e2493e80870106095c961856b01f258d478c8ecb1c463c147598f1126b3039423a804b26b158d60a883992c965934b1a953f2c6d59361f88847106a1f4c1d5811f0e1e38b2b25c1512c463b6479a8e311d863d640728353023e012c239943c8b47168c5315649808200f416d5647829658c4a2ad45507e1591641b83aaac873c6436285c90d620d341bc83f1299221246f787bd2c830384b1fc08f016558f62e494eaac77058c2b5563981be382ab1bce2b0b8a184c1a98f191e0a1c3c282960cac6b3bdc78883531c5958ce0e68314ac6358c471183511c3158c61a983551d3153561d994d50771)))) (q (q (ReplayFast.packedGroup 6 0x1d0427588eeae330ee41be571781d20cda9fbc299082e0f8a923d24709da167c9fb891cae2b11fc30e483187260bc440e8830ab0b1ab4ac25429852250a2ac3c683061a561c2f55713853249cab88c6570daa173a967c6c7068a4b3c2c1570fa9aa0de2b86c03100aa5bcab85c02f085a5bcab84c41f2e0f05f4b82c34127c558463a19610ae0709fc30e5701850a4e5ab7fc6dd0bfe5bdaa75c6672b0253ac16c53d389264f4aacfd59f0d195bf60bf8582adf70fb4142831b24464e5c40bc817122d505ea0b92b0a53f1be411f929f2df1522eabb931329155be62f9930cab130cf41f39588adef0e7c37787128bbb16fc2ee495f889a257a692c6391a4917ee2fe85faa8c3122ca30546d8e9651b290bc73f242d50be328942eaddf1944b77568f82965a3ab43c14f2d0d544e12c951286e305841b8535580e24d52792c14b1e495b5e23d8562ab1f164cac7555d829a5572407c471101d184635d8610a7e31bdc9f853a78e964e9a9d5c055275548a62499228924b1bd4492567988ee5b5aa1bc6d7286d539e08194e68e4b040cb3c45e78e4a179ab7ac1512add546613f9518aa8f122caa354ef8c4e53ba2dac5910b694ce636d9338a72718e49c95279806e49e2b79c6812de5575633795d4adc30574b7056d3829a5b4ab65c4812d954cce0289332ac630534b185637829258dab1ac2592c695bae0a296049a1703a468556e982960482a7bc0db29ed552e237954aaacb0524ab2555784be555aab6c2632ad94f9637593e4840f170c10356e38e065baab6dc0ed2dd15a160ae96e2ac0f11fcb6d40c1893a0302a87c2772a1d545613f9514aa9f09ccb4254cb84b2532a895c64f22550e0631c8380aa1b0584aa7491b8cee246aa64c47b2a1952661fd949895ab09d4a6448f58ca22b52479c14311e9233e13788f2903f1d0c46742c784f60b1a192c0df064a581c40f4057808e015ab0ec0e72c395526241951aa81f1c0caa4447988f2503a2efc4790bbd49ae020926a924b10344928918ade71c0c9fe52178b7e485c96f542fa85e5752b63c3452d8d5bc624c931b03020f82b77d4172ba94d4e0a7935283ff08040ff8088a90f1004a4356ed8c3e1894a7656eb8b565522991c27b26455ba613a82c3066d5b9e13a822cadcb09f430e56e38a5204fa416c8ef105a0e4ab70c51f027d5b7e23d84668bdb1c1c2f656dd810e0214126802b027d4ec612f85cb040a0882921c0e901ae490c9d840cf801a033ab6dc5e308c55b6613d94a307715b5e13581550f5d10f601d885d0f5e001c21e56d582ee49d2b69c355024d1f0e3f780090f855b4603e84e2ad9f0b9c4fd56cd90061fdab65c04301de12fc044802308895b2641187f4ad531c0429f4d6581de5aa2055c27d1ac902a605580a90c955b1e1a18030aa3f0824a8f56c5884a4beab61c65d092612aa999c159266550ce3a59432ad831a1420e8786ad7f4f8c93296bd830a060496156bb892212aab5cd2bb0d215ade2e385c50d861adc29a8d3588f6118a189c0dd1a690c2e189864306155ad637b854727e15ace328957681830304b58c29501595abe2d48788895303ec25455238286548ab56c89b0ab15aae99f967aad5312fc06356a78bae2eb208bc7c713f5045608b8114ad470234b5156a581b63e82b51c0db01695a86252965c857f0afc325569f840a0902a73c09501ba0514a7394f50b2659e2b4ec47d0111597e0a2965ead371c74393810cac07580c05a569990de01aab4bc71f0e2e55a2b4ac4a508895a4e1aa83aa85bb1c241d942d385a618f416e5691891615aab47c08d00c64cfc3e880b5086e0482b46c4a518855a2e09a9689aa9a115ab43c5572a0e225aa8ac1692a295a162f18250ad0705a41dc5681836a0b622b3c1690e5e122c2b35601ac0207cab34d669023d59fe2128479088959f62418562acf7023c05a5679828a4d0c099567784fe0222b3ac14704d604c4b39c3a92a1320e43f144a982865424254567184e20ec2b37c08d01b60332b36c15d027d4bfe0f992ff075159ae09096698fa2599e3f881f2accb11f4230566384f24962a97c04d2a5d5986106834a86df005400e808886c30dbc1b086c8aab7556c093565f80924c0ab2ec4871255596e21384448bbb23bc46185dcacb3121c271550f86c208c21b8c12d06c60dc436440a18296543a04fc09f0142192ab2bc48702ba14942b15655890a111ab29c2ef0195579613695e48f6300dc3d8564f85920cbab26c48709c9591e20e824cac8710a422442f585ea0c0432556378a2a04caa89c0b92a26532ab18c0fd06aa047a424c25d109158be3d688390749589e4068244ac3f00bc118560d8072052402484772959579e0a28103268604c29a9c12126a61552a85c46708d20204a63c02901ad48fe040923ea8ab09641028222a4ef050ca855243814a0bd406b4f2583ea49dc0904e378e5a15826b2c0f52485342e17c824f14a3009c06b4a41807611cc98049fb812a032a4f5ccb30be632d24afc5a329a6175c2d78ec08b473d642d78f5e87e3028c96143818c8e38da112c3810cca1ac4202876507e21e3c32396490b8e0a8c3a6858b0b1211246b2822505b658f42d1819f06da04a413a963d03e219143238f250a821ca44af92c300e60144027806d09ca079c2c789eb14a2342a4f5c5c7089217144f58a111426) (ReplayFast.packedGroup 6 0x42dc1c7858f2bae32eca2f8cbd17521bbc652941d18e90e3e85b8cbb28be32f438487950e7a2ea437789bd13721b44a138ca52b5e158464b855118ea13a42a39763257e3d6c28d891f071e23c2ad7c1910b4e4b34ad750b79976517c65e87090f2a2ea437786d118220cfc2068f2b0aa242dc65284eb23c142de65d8f2b0e7a05fc2c392c1216e318463a848f0cba4ef433d941712260f1446d51e18e7a23bc478891d12224782bb1c88d0f4a1b44c18545fb0a260ca8efd7952ec6228a7aacba9067e151c27486ef0da216a47aa91df11b21ed444988fb28be0e1c38a58518e121c142d5980eb09f1ba497b584d8dca0fdca3a584b8cb618d2bfec7410ed6247cbfe891cafaf1b4427497d6b093184c7b0536f8c9e0c6ca48936f272d57f619e8287043a0f34afe835ea9db103c33e828d29d9611e47888a30add4c8628493210add61162ff85bd0dd21cfc3688921123e22f445d978f11e1610e91c88b6b083194cc1d583f8dca100c3b2583d8b123292c1dc58b18c15d8e27486d125265d8c65a58398cfe124496b5791892a5e42920c64305b14786920874e8aa31c242b08795192e151c8f043a38da215441d18714b06f061c2508582b06b4a4c45153bba7764df2c19c70930525ad2949c6ed0a8e13a444788bb0a3250649495831a77a161c630582f87d652a2abbc33d28a655dac16d28b28fd5ad63688cb7192e32d4b5a8c74b057193c46d58298f364be2685c26f1a15609e358926b06f1609646185dab04706249f145dd847e19e42ee56cf81be5b3ac0ed81d242d608621396430b05607ebf3981d82fe6062c0dd1cb239e1c3c8cf57efafde5f9c1e998198c826032c0bc7050d9160561b286c8b0271e6c3c25811834a160ac07c79b0f11603627985a50b05602e0c493e10c924b8ac04c5a709e61d2429c81d32f5a4b02c03c041007e0dfaaddc685242f1c14add46758cea485abadc875117a16f432c975b27654b2e9659252b00b229c92958038cba522ac00c19127ed5ffe2d0937caffb23c4450946a8d571cfc35557fb8b3e509aad0c67d256155f6abe890aa9df20fca7746ab8c621aac478931529df247cad052dfa5be5d7c48e46318c6253babfcd71b123907b60f681e90146035abfbd1cb236e141482a57f58346133205bc08d01b602dabb4c5bf092a5da2bf9c7470d0a4bcabf8c18928ed5fbe38285a50f1154ae040952aafdb163ca1157eb8b561e22bf4c50112215f9e2d292f4ae8b16a420d81912e895f963bf83e2afc71c142d58332afc30d041fa93d4ade30ffc1a082932d7e237411496f0afbf120422557dd83ca1dfc0f354bb81f6050ca5d571387ee5c4abdac5472f695f6eb9893fca46f164c91b97c2a7ab10649ea57d98d0217a2bebc6ed29ba4a4aa41c665044a520abeac483089548f691e96baaf7f1c1434297beafa7234c45857d18b561e32be7c54d0da25d942ff97c7117a1a844818710af7f16acbdf57cd8b26227c929571388325c4abe5c41b2f5d5f260b5811b03e206eabe3c6d108764efcbb257c588364c72be1c59326f95f0634297bf883a1e32ac6c4af2b1a1a42bdec8e50d215eee16997b9836a0dda99cc4eb2671177622885dca7d3583c9f457b780da00c2bdac4510a315ece0b0812caf6316fc33b849511b55ebe0be9476af5b4b3cbd5c6450d915ea638086e306824e9c9f057a7886e12aa967c343259d5e96b6386c8ab0f092cac357a391561832bd0c5cb087d4f861a093e0af3f10ecb5d579d85325e6e20b83deaf331bfc2f4549f8876527abcbc6b50d761cdabcac59d26f95e4e24888daaf2319fc46d578f8e2213fc895578d80a601542f7578b8c920b5abc4c2411017202c3f056cdad9a088abc2c6ef2f095e1e24984aeaf0b0cec28057838412093a2edc66d0bf21bac2ed55b38e0a56cabc0c03b006a12ca9a5d34b03e9580e04780e12c0552eea5d8130aeff03f408f534581fa052c9a2577d806e00ec285577b8bf21bac38957798ce21a32bb1c5bf2ec54dd6016802f26e9527e285949f023602bc0dd57778876124c329887509555dd638c8370aee7046c28440d381a603dab8ec5bd2e395dc6283976f91122362bb6c5bf0cee236abb5c4f30d915da633b92d6a5271b4494957358da25cd2bafc6d12ebd5d9e338868aaecb10ec89552938dda4a4a45cc8b90d155c562f597150bdd5d8e37b88f0aec32104a2bc81d11a60bc4346823728ad5d7e2df86eb2e355d7634087030bd55d6e14188da8a031b44280575989061112babc63b0c920b6abaac041007a0b4aba9c2370bd5517e376945e9a03194c3278d00aea3105ca57548f8dde523aba7c0ed018d5d3633088daae9708a416d542b87e650aaba4c6710d2122d611f88b4a99f01fca67574788320a641ef429f853e4b341f04dbf8bfe36faba2c3e30c8619243c686b90b05528620c94a0ae7f1b6c21d973f09d65d12ac1c64f2b055d162498574ae87193c2ff912b11721a32ba0c7b5116d5cfeacc85d2884f109c224573d84f60ee2b9dc483088d5ce6339868cae6f105cb8957358dda151c38a573382c604b2b98c05508be00c2b97c271049d5cb63208582ae5749ac186831504ea5c5ab94c27d066d5c9e2758574ae4b4ff43208430ae4703d419b5721885e13f2b8fc17d07bd22d6375866d0bf2176c45a87129deb3bd4b8ec8fd2e37)) (q (ReplayFast.packedGroup 6 0x24a463d46abaafe1aaa1cac30f083d08de1ca8237071e55cc2c48d4d195508de1ca858b046e247445089210e8616245ad8a9518b61a94143981918dd2d6e6428c5b26a6321a11bc7090ece0e5411b82c58cca1e64c1f4237872a247445082370d361b44369858b16b616245b3935316d108deb19856d0e120ecc48f88bb105e247420687670dde0cfc3a183bd23c2523496f971b073e5bdc2de8ee707265cd42f88c99197e107c11b82c4a3c322ec8f05633923e22ec3779633190a2d2c1cf87150a9a3292b19c589072947865a38c892dfe32321cac3950d9a0cfc377840d123a1e94b1991e1285a3222b19c91d0f4a58cca168ca6ac67161c366891d0f4a4ef4a168c629aa31e94a1648b3852209321cac8b3072a55cc64848b3871e35421cac3950e121d9c3ca8ca1116632429d9c1cf2c650e566628caf0b7a24843a18395050e161cc1d43958e860cfc48f86cf0dde16f447884e7124221d445e83950b4e05fc2c385830c76123c3248c9118d64ecc552583b98d6606463f58338d4a4da2c12c6530d21606633d8f2aaf27166c2db56ed8dde1c4438a870f0b615086a1085b0ad935b240f94397809601241cb55ad8cba5e4aa77c5bd0cb253baab9c6ef0da2454aa77c7430cfa0a3446d4d4d881a24a449187a72ae635342a694ef0b61568636996f6a9df166c693548f8e860a1c32a88daa2a70cfc3a1859509d6454aa43c6cf2b5950f60729302916717742a686d10dde1c2419f87430a1a16642748561304a22ca9e8d3d10ee51aae36786590b9d18c63329486872b0f94355943d291e0e54b768b56872b0f94206833f0dde53bc45d882f105253b4318839f0da65bdc1ae835b072a0e4c12f95a10fae548aad0c2052b415dc62a485b0ae3f11dc3d756ed87fe2a92a1ec6ef2dd9048ea1e8122addb1b3448c53538b2a4da2355c6ab0da64d4a355c3e5081a0cfc37794ef117620bc41494ed26a60e7cb7b835d06b61aac38a83950726097c1028549291e23cc3f195a1901a200c12193e50441523e1f28631050e24943378c8ca6a7100c3188b468d570f94377840d067e1aaca7788bb105e20a4318839f2dee0d7438a839501f611dc28793528c6318c41f286d1291e103419f8cd32e3e3312318c4030da20f9420686ef067e1aac31884eb0b122d2aa46cb4b169e13aca4655258b3616c2a0ec2872839523e3778919867e1034b768751123260f2a0ec66f12490b1638386830bd50ade15b82c50c9544ae2df9525261922d62de843b2ee117765d4838f871e177420d88b5194a13ac65e873f225650742ee86ef071e1b4465985bd082e2bdcad0891f291e2d340be94b4916b22d489557e7b0325f9a895d833225632f2a0ec5dd071e106c8ef512b8bba106c1c747f991761b442de912a8bbb50741c7841d15ee32cc2ee8cb70ce630441469851194a13acc20833f0e861bbc36885bd0ff2124cc1d58518b121776c22941d0dde0e3c368841d15ee17746528cb3197613ac608833f0e861bbc36894528bbb304419f8743303e16a464b942309d232d42ee8c74b08b1c243cd541d9822611465e8cb30b7a0cfc377838f08121b442c4941d1949611665e9833871e1b44c198cbab07b5bb4a0b51e189d6478248cc90b0c5a48e448c5833881256cc65b512ba25623c2bb1d2ab285955f600f9762907720ec1e451e1a3c21884313957d0e9d1546368843b0aa160c6320830eb04b247c7ad88f0b03b06d416957f98ca21cf4368874f28a6244c48888bd117644aab77c66f2ddd5d4e34087032ea55ed6414835a93730cfc4dc578f87be190cbf157858ca21d3abb1c06f02595d7e13d926ca8a716f4a29942cae9b014402781e4ab431044ad04631873e103419f86e90e8653bc3189784ae3f611449456b5850e2492a35c23f107e20bc1c94d6d89d613a46b6541989221a2ca0c84d083f3244448588f125d651aa0fbc1f700be07e2affd3bd25564afaac3c2972b0d56ee0ad813eab6719bca1755a5851a60e28f1c5a52b6544ae36885ff2f1d26e614383eb305e4c4c1e445518bfe5694895438f871e154445ac56d307915462a8838f175222d465e91e31371517e1fb92730c7a573a4dcc8b5197a32942a8838f17521bbc36889b9196616f4a0ed71b123a24a465b48b5916a15441c7890f87fa243a8f1c41115ee0a6477ac3fd2e3d22d66528709116a1e624dcc3fd067226e245ac551071e22d477a83fd13713bd664b85470e1215845d486ef0da20ce41a08b4d07660e7c77a9734937305f41ee48b5996e15441c78ba9137a26e43688705309a2d341cf96e32f7e32d445a8af69eab1d0c1438f2b89225d322a8cf5518222ea42a88cbd081a0cfc37786d123be32dc4948f2b2ff1477e3848798a2a722cc48f88f10c4e5ff27aacca50b120e3a2a8cba918220cfc2a8858f281e32d47aa8c972f7e607457b8ca5196e08fcbaf98249eab15442c7940f196a16fc5d4833f0e8657fcbeb455197523d5465285510b5256ecb718af7196a32dc205823f0bf2478c8a990b784e6094a2edc23f0bb53d562758ba9067e3d5497c8cb52ebe223485b87890e0a5ad285bcba90dde16ac64b97b518e93d565d4833f0e8632dc7aa940f196a16fcbaf85f911865f5c9868c972f7e2bda7aacba9067e1d0c3bb85ab0ef6325c8ef8c748aa31d0c38485611eaa325a1c7c9bd1372) (q (ReplayFast.packedGroup 6 0x2704aeb582388fe09e430e4aa995521772949c65127f12f2e615816d17952aa6c2d8aa90b1e331cc2f86e30dca482e3cd942295532aa42a69857194e482c9f54aa9b0ae1ab4c2f8cc70d021b2cc11929312222aa2c11cc990b4a6182554d3f328ca2aa2b8ad51f04565c52554c6b53046161c55458618d6a1acc1fa818907c219242c15289a5121f3ac2dd85b1825617e2ee8cbf0d96615c2a695bf198161760b68c14b0b705b45d555bf8dd619442fc95beb0b319ec2d0876ab0af1b946625855991a32242ff8c8e9b7317e42f98db8a80f1244a035853a4a65664a3d585188fa1192c22c7010e6d6106412826704d21c4ac1ec0f1066d59de2449676b07719bc92358278b321bcc97b57f98b2e5e7e32885b1121a1d3ab9bc213069556762ca9426aa7b0cec36f88eea97f1bd4965c595259552d63b8920b1239523634d874ea7bb1bf43c6532b84b24caa9e9c7df101254f2986c08d01954a66252967ea3c31c9c28f86c8a163465c825850523093bee1fc979a8247053c07e812293cf03b419b428982fa4fda10dd2992619041611f8cce812f5bdc60e817d012e336cb7b8c1d0dde162c6498cbd0da215348ef8589196213ac3a094b516b20ceca464097adee307404b8cb103124f7463686cd13d2279408283f5053e324c65e858f297d0416ace86ef020a244445d86cd23c104169ee944d18d9025e6408105160619fcb9b8b590676567438483b327ba31b4366873d0e9a279c4f196f7183a1bbc0be821b0f2a513477d90b1122607e443f95ad09e213bc1459007012e5fb210dc28919010416b9b8b59067656749ee8c6d0cba320436696f7183a1bbcbcf83e507f21d44553891110520d6c10d81050513164c65e41058cba1d44489873d13ce278c9e981f9020a1a9427797ed05123cac3388cd4afdb1e843f68170af3f5bdc60e979b853205f4bcd5737a7ba31b464096f7183a0fd4bcf97370682124432e873d16065fac55392a50b7a331abcfd3dd18da1b3448993bca7bb4f742c38cb0a7bb4f7455386cd197a519448592eb19025f0c64953dd99025bdc60e86ef0526161c6588cbd1926164c9ee959d2f3e4f82bdad22307da0874bda8910afd705f49f157d989da16749ae57a1ae224d84a16579f996205ac65e8c810b2612542b988a7122a50b4663576988e65b0a458c8b10b615cd624988daae3b2a9c10e8b58ae370fa45ac56ff8d8a609ab70c7412ed1572e23a97a0aa1f1654ae5547b8db651eaa48c7052fd5520e3a29482a60b1b6c9824d018ca23402a18c65b2921044e08996e0841b0834a8752c98e964b229f2c6d328611aae2fa86ab27c95bde0b6823719255bb632c979ea6834dcc9a085daa8d70cfca359372ab3b0e7c5ac54dd8c6e1d926ddc7032fb136de13c8376871f05ac0dd416d9b6e13a4275816d192a53746dd959d0da21bbc1c7854d0b0e31749de8911122a22ec3d39311193a17e42d897ed193553766dd874d30893d6e10782549b7705b46db84e909d632842c48c949b6f36eca02874d02da1c242b08db70f363d6a6dbc6d11b761bbc3a1833f28a623c44888db69b77501436886ef067e1d0cb76838f1b76334c96f8cc49b7756742c585891b7616f42df8c63194e32fc2c893c30d021c0cc1a4dbb8dde0cfca6e85911b755bb6a02816d0da21bbc19f8743193a4b7c64c54058a9a1772258d405096158ce27584e91ae956760b686d1046e1bbc19f874319463354274854725be331a283c507285953e603c8041007e01dc1dc837682db05b4a7c981f0e1216243cd557f922621d4b5d45078bea141aa1dc081287548f6248923caae717fca43959d2ecd221633685f9110953e6a7c823719b63354377833f2ff2331aa7cc58902d94fae45785b091af4c4c9b9460b8922235a2a8c09529e9141e9f5931087430314169416d82da141c36886ef067e26cc4d78cab071e15342a88caf0ca25fe46db89131222245463988d311761e9c33893110e2a16e4348860b0c120e84a1e455182da141c653838f0a9a1bbc2a8858b18bd53763a186d11956153496f8ca69b771bbc368854d067e5c6c45788fd2dd9141e36886ef09d61d0c19f850728a61d343848db7122207e4a2e858f071e1e6c2c9942318f136de3a786218ca23302283c38f0dde1b442758709067e1d0c3108cd30f3616acbdf94231602141c66646218dde0cfc3a1858b0c413436576831b152118862a686210b7a318cbe68c76910b56e498846218a9a13ac368971b11e223f445193112f8631dc36888b50bfe319a284cb5315b60c6c54145078bf244aa0b6c2371962343436882370dde0cfc3a184eb071e1534a6e858d094a36dc310862f0b82336c9fc89111216221445d92eb0a12141c98887150aea11d421f83a1073e05b442a87d9023d36de3a1833f0dde08dc2a694dd09d61b443da890b1b764fe43288db69b7708dc377833f1b754dce19f93729b771b446e18dbb2e3a521aa6ec4eb0da216f4a29971b1b8623f4a43548d998e22d46364d0d846e32c41c782370dde0cfc3a1858b0da23434988890311fa234cb8d85bd0c42189c3458db69a1b13ac2a68d0d1a065f3469c4d0d8da217fc45a8d0ca5bf16f4a6e9486a3c31c4c773ccc70bfe33526a6c0fb29f12da614683c896cf194cba44b5b996e1654655492998e6165463a4237881a1bbc11b92b10cf6) (ReplayFast.packedGroup 6 0xa7a52dca5714b60a7a3b0c76116db16246e1476189e6163c0c88c7b0b36295c52d8da71a9e1d842ee870119a1280602880550a7d27fe50089ff00612cb627987012f552ae69668cd5189a06442c78ab92bb22db4aeb4ab9989a105c0c8858f165a24743d293c914ae296c55c53c98322163c2cd8a0113fe2ae614f83e515712cb6596859b179e4b845894b2d965a4b845fb4ab983222ae262ad3c901992db64ff859b14ad2ae63a9875516da1b5c32f9705157131369668c55189a166c61652cdb0ea106c60b4761853e4b343b097aab0eb163c60b974583225d1435d86c730e9269e4d389ab011161761c58244ad3b0154b4e584b8b2e136c8ff5217b01a190490b40cf80d61ebc43787c7019e1152178c67905e160d697586a526b960ae23d8464b0270cf436c883aaf4b141c3a4864509425e92bd6c1ab06fd5eae3a497ab0b055dae283874909e6169438297ad301951ae37c946aa6c316f4c1552d58b7a195c96a9384896703bcaa844ad8966188c25646198b8a1862910d3f326c251ea3b6c913117a50c234ec76d2ed61a74910576ba5621a5c3b65719881a5752ad1c40306f155ce3288750a89b16f43a1828730954db62de8659092218d2178c40b26e608fc9b682f0a8871944a45542184f208ba14ec347053a0f8aa05c27129a94b6e283837f06f609dca214dbda5b60cba6d6c6f32b91366604e80309b131d24bb54d51a80a36b42a18d889a83141c020803f06f934ae0be93e09a33141cabd812929d248ca3c8cd1b1a311b8e2838079008200fc03b97188c4349ac2f798230bd5151ec2e8bac8a0f151c3718507289a1e4431085dd1b7a16442cb8c72978f16442cb8bc68a8f1e44a2685470bb91b962c885971a55151e37187910a0e1bb4a2685472842188437286cb0d5a55cc6a08d511b32502c2c98681306955ce327957318fd502e6a097c31b3136f62a3940b30bd35466de95a31a811b8ea1086e30d02513428384e90f221bb42a386210dca1b2c2c398790e224f0447e8d5118d51b8ea1085a90dc61b943569812b0e705b46044507a89a50843c886210dc61b9435698730bba61ec283988102da61fc9058c14b10318843c8944d30f661cca1086e30dca17742838bad241716ac9054da58b7a3692c3fc5ab30fd61eec3994210dc61b9435685ab30f661fe20d980eb0fb43ec129587ba89a1e443729864b0f317fc2fa8cc8b0e75084be5944d181a1e42c36d873175d3036c368c0cb0e705b460b586d82da2e92c32cc1b02da2eca002c005043d37062c38c0e8c0b012c99545cd8cae0a346e04439887218142e6544db0da302cc3286210f22321ca26942d122a1e9cc3998778b225dc2c39d8650c425134a1689130cae1cf4a1085bd19065efc57896c318dd0e861ff83a0a89b61b4605879130ca188432b85bd30e631bc642858718b65134ad2890ab0eb5cb43c65873a8421ab45789857190961c695d9766b0df17fc32b97671aa2238a989d3132709182e2de86590c16401aad1c6ed08a219dcad1586daf96508295bc6ed256d56963a195a48a0f1bac283586ba60a22f4481854d26221a849e0586983721332a10c7912842025e04b8bb4b0cf46142e5911aaea3315c0b68c04a8435d44a1087910dd2188437285dd280a166c63f865727f2244445d948718f55d8e2079762a86f10ec9f99411286d6166aa9883324bd568e2fa95a2aecb5d949b093f2aec710445cb5751b0ca5d4457886212ec64b845d157518f225d4411b8ba2aea35d446054bd5986a08dc5ea5421a8421e44c2c8621285a242c908984f19190ac615a80e305610ace2db80e501c20acaa10c79130b21ba436585dd280a50825e9cc31046e2f4aa0fd2eb283d6166372879119221884a02986719a558bebe184e189c26162190c321063e58bac33c6e9309e5334a4358658dca3242c2fc65727f152f62a194bc92330fac48c575b892619ecbff975b1149616e21d923cb0af16a4be056c3851a5e42abfd42d122621d421d96c29b574f349be4da58876196491e4d3f83aa06ea67cc4eb0876142a351c73f0cf6124446d884112421a8c1e44c01900220da3c8c6e3191e30043718cad0b0e188469f87670dc61b943c8957f19f2163c67184db087647c40bf982099f334fcabf859b1b561b8c6d286211ac6161c3718cf89b5755fc37186e51b561b8c3728d3f0b363512abfc6e52afe1b8c66b557f8c42615c32793f91a7e615c337890b24221dac37a86e31761358e327843b2afe4fca600cd3f0dc6617cc2d8d631b4a567437a8c00a6cb193c21d849326ca494a8a9c6f522a55fee37997fab0c719bc3b85861a7f22434916585f8dc61b9466b58578dc63342c16d82d27f134fe3718d3f19b1370639e85bd2f22244ca164d3f8c421b8c37286cb0d5a1e6cb60985730b634fc6b18dc11b4a164c27586572b85616e31086e30dca1b2c3278c8f19ae32e463e980189d66002c2bc79b19ae3344a168913118e32b42d494231762332cb7c8afeb003164cae1566981fa527e0a59668979713aca4f46218dc618846614aa98dea2462310cc8930ae1ad455486e90bba1534ace8cc10ca24fe448a87a72a4a188465398011795188657c9857155219f4374985b256224743d2862127f1616e55485dd0a9a615c37486cb0812103c20894210bba2aa42c786e930ae56745cd8ca7138a))))) (q (q (q (ReplayFast.packedGroup 6 0x6244b8e49718f2617143b686131dcd1db635b85c50d62622439943738b8a1724137825083673ab473d4105820a25cc31f864703660c3c4b78ad683670c9408286c50f2606cc3b68b5906e6191c31f939b0b92171c06a812900611db66a0897086e71e4c36286b106e60df221ec43d0f750dce323863f27361b0c36285c50b92171c9258373061e0c3406a81dd03ae53420d9c97319b62aac19283e503660fe46638aa70eda4e12051c03f0b92171c051810900613006047882083670d34323863f020a4e6c4b983250f2618e42e284071556300466789e51c060b5cc5e81b3203662c44b781dd061d380e31f86470b8a17242e3924b2bd208c4187830d1d86021c1c5846303ba4a72600c6470c7e4e6c3c986391dd23be4af4896f05ae0c3c01e81dd31792e56143883a820b04145814973864a100c4b94a19b12e5ca24b9c32507fa0c943af82250f261adc5ac8c1d198e336455398430be24d9a4b7c5c50b9222d61398250864b041460088b5064a3c021cdcb593142331a192c7931dca25cc36286b1073639141928d4106f6041c0e381dd258639fc701808b02a2209606e839daf42032a192c32516b10e6e19287931dca1b142e285c90d6201241c581471d66094412a83072492492c12b82731c063b2c1bc8f1901be25bc5c78b950bee2092192c7931dca25cc2e285c907360e74759825104aa0c1c924924b04e6380c7658e991c3e3c641928e6114323784154808d10410c9604a989106490e763c98ee5073a0e2c72281d3038e07747308e7f1c0603744fd97a1a6925c463f781f292e7014402998f0916b1e4c45a9711003e01bc9c48973025a387ab88c8b52d7e08944f28b59154e0f9cc538c1cad7f5afc66d48b598021be43c986470d8a18e42e486b106f20dec10b89e9198e22d42f89421044a336c32b98c52e220b64431831719aa2394b8ec66d0d1922d666c8cc70f261b143588d410d6e1ccc39b8541314e30746498743067e1b6c3cb858b0b1231b465884eb11694a7671e8e530bae392a75ac5f32f413ab694e8e70820b17142e482df04aa041420f98cf1d69041616f86470d8a63cc75683e1311a17142e48255198e041474883f527c65c72c79c9e913ca5af2756c2df0b8a633c2e285c905be09547568d0f0d8a5faac78ce4507163acaba8d7511ad563be04280870771625604280870761343ec4a8cd48f27343c3c985c70b161122bd6c6c50d62100cbd658e9b1d23ce2c72d8e51d0963b67a584771e8963ae2e392fab1d33d2c2eb8ebcb1cf171c2c38448b1cb39c42eb8e8ab11f623c7b058e388ea11dc79858e19d3a515475b53c982c24f22c6fc1690e5a0ee2c6ec5c50b9257b2c6dcf2d0b963a7a70ccea50a0a3862c63cde51bd614146e7588f9d8a175c7a047938b921e4c13b822f044a343e6878ad795561e5c7b04aabb12233523c9ccd53122636cc478d0f1d523cd478c8793044a162c3cc872d1eb263740da8def055a2aac56b4793b1b6343c78c8f351d52623c32386390f261cb47ac98dd036a631ac6ecf190d8a1ac41bf94c51c6214145b858dbb11e63663af8796b1af09ecb915555aaaa385ac6acf611e6e172c75558d3887631b2c68d5fb1d15623e6878f611e6e623c7554cd9812e3362c67c1051605628ec518ed6b19b38ccb098e6c9cbb584c72e58a78c8e1b14c534105820a2ed2927c5c5249d627e60e840b1769493e24493e69a1f343c395989e9a1f171413f924e99d32f046748d0f02da309ac21d43130865622c35c6db30d5622e2e4988ab1971d7c74c58c999b65c6eb8d8c1cb18f37bc16d82ad154d63164f4803f0c8e1b142e485c714320f8460e83eb154e04a405e8030b187375473a82a91cdd5ede2e485c700ea5edac60c22f06d20b62c5fc273049d396672c8e5d0552374ac5ec6c30c8e1b1431c85c90b8e0b5c0d980bd03425342c5dd43110c6244491158b9817a0b6ab5fcb5913ca18fc32286c50c725c6c1f68c1d2d7e2a9ac5bcb4119b562d674c8ecb05523782c59c26304ce3a4ac58ce9b1dd20d5471258af9d5e175c77758ad8b8a171c2938464b1573a442e58eb6b15351bc20358a7ad7a0f82afdd5fb1cdd2e562e28b94b14b0d54aae44cb84f22ae424584ca9a7b0d547524b95971e17cc5ca4abf8cda19c469e4aab957e10ec55558a39c3a141476658a1843a2a9ac4fc5c527ce12247a7589d9d563b741548df0b13706dc1bc58998d6e1b0c36286bd0d62071c0e093a8b12f1714a8bc0812a2d30062e28cce874f0e9c60094cab1231714c488cc6b12b2c0c18d8aa6b12716446ca58918be6333ac47c5cb198d62362e482c1311709d41174ee79ec23b9c66c58898e6a122c9b143f1821e0fc2c43c7350916185ac40d43b2cb1601ec408cb8a6df0a149b7461989121862a3ac507300e51d2c42c0e13107052c0f958818bba354ac3fc5dd190d61ee249849518b14c9e2439326b0eb194496956638bba32e2ae6d28b291156d657a831b153151c637485950da25014a0f95cca7930dac1d852cdab6a4ef26e1d017099e47e26c2d1f5240e45743c785d70c3648126a7c70509e62802626c59327d622843d2947126d12db634087032f192ae6020966294b711f41ba8527005a1182516cf9f1f6209c41264761a59a313455c876116da28b46c285991b4d28b61fe81890b1e296c2cc8a2d145e) (ReplayFast.packedGroup 6 0x3cbc3e8811f00be053cb3d96a11e61493e7228e83069a30fc74e835703623c12722ce630c3237947978909267e5904151924931ae3b3230cce6301fa568c79789090fa258b4741814b023e0d3461f8e9d0c3254ec132924f1e69186679785c50b8e11ac72286191e6a11c4796c4631e593916077803d1e62638c722846f1e6a056c796827f24b1568e02595a2ac5b58b476696c91e0203f448487d1023e0d341ab8c3f1d395b260b28f2f01de00f448487fd029e050c7988e49090e49849998eb704ee3a740d68f05054e58d2b16cf2f007a03f448487d104f658b408f814f02863cc47248487266558b62e48ad51d3a0d5c780553b9cc603f448487d11d06052c08f834d187e3a741ab8f052a760b1c766553b9d06052c731803701ca1ebc3e3953b1c0a27ec17395a3b1ba3adaa9dc0371d06052c07287af0fe600f4797811b0d861b142e485c7009e026c018811902b6077c79981f50b5e3cdc79884870e5a15aa924c5c905460aa4a748e9c9d5b03f47564aab86ae047a484d8dd1e5e2aac16f8eb7121239240a19249006e012c3ee95a30f56036407d962d2a7e3794071953b1d9958b63ee848708f658b47984aab9e5e2aac6f287dd1212568c7248eb7100e219ca9f848708f612247988f2d1e6a1454aabd5570bae004422b562dac6e3cb2ad1ce490b8a171c2358f2f1c8a186479a84711e5a1194a28c50d11e5186613f872f0c31391623586b70d8a1af42e286b11e6211bcaf98e4495571f1455594c91c092aae4848e4901f6050c3ee8aab1e4204cc0f196bf1e652aae75b89091c921f741c88b8892132aac79094511bca2424ad15451a8a23b3413d815b02361b142e48ad5058e4952484c7c51212532606d930ca8a32aac790945101ca50aaa28ceb704b62aac790804b006e5324a2887aaa993171423596b327ce3cd2a28c14b2857071c741490995563c8475b89091d9a0b9cad1490985be2aac79087c504f6239c1a6942b12121dfc79b490984f63adc01b86b70c7e17143c289092d92637c19a8f351e6203640a7962ca8570414a2881dd03c2074c7418e051e66398cb8e94d70b364d12555ceb715560b7c4b982e51c0a3b34074953a95573cbc79b8eb728563b3412d863f0812012c01b86b70b8a493479a96b315561e34a6487ab01ca037c74181c51c0953260a5814f1d063cc439698df07661e5413b97ac9557201c3e285c72992077c7968e052aae037c0058aaaa857102475b804b006e1adc31f86470b8a09eca1581050f0e1e3448496c91e6a637c12f8f31029e1eac06c833503be0c52a15cf3704f610240ad8eb7100e17144848f350762097c79798d71a6a50ac79685d7048e103460a4d358b8a171c69a524984be492479a56bf8a1a17142e385130a2e3cc4c288f2cac5b012c12f87aaa493171479b872b0c2520ce94688332492514472494bb0356389aa28c1c7038a3c844b98e04a65706c43b24833ad7e3cd441985c517562eb42f98bae90674cac419803f04ba012c32286470b920e2c1c28e491e42014408392c3251a07740e980ad1d0638147318ad502a25c744fd962d28a15afe2e2827d0c2e1224797532b8b8a11ac9b1846b12ce58aa419c3990b8a5344419838b1c925afc995571d81ba568e0ee8e04a657568c741839929a220cc1c28f211c4e3a741aa86c50d620df40a6962304ba012c2e28adb169e2d4417e8e0501ba4c04995883705460eac50c85f51e695b262e296bf88d65acc9b18f34ad6711acc718471315a3cb2ad1c39929a24a3441954d18d8a1ac4c46837b2c7920ce713814d04ba3a7410283550482201441983a4a75f06ac74153ab81f64eba924c34d2c7a3a741aa9248a64b1c24773528d87160e1472481c71e4149261a88e2703523c12780c1ad1e093b9e2e286129d5b052c08f4e45a7563cb26fec2ad2995350618a8373062125ce2e285c905be0bbc4b94aab8b8a1724065965305be25ce12a8eb68bef0394b648322864f2a742f985f7064d25c606e80e51bf90e6e323863931710c9631f86470f2504164b98971020a102431f864716060e6c1928793809e014c18a439b8c7e191c2e2924b2c7a0c32192c32512e25afc5da81050c8e18e42e285c90f260e145558e991d66592c1cd4aab92e2350460e83250c8e18e42039325064a336c663865712e22aac5ac4793864a336c663865712e25afc5ac8d41183a25cc082840916061e4c77284071c8a2aae18b8cd52d664aec5554e458c7e191c31c85c50b92171c18682d704a225bc06280871df211145294d41820a102432386c5251925ce5da81050812191c362840b183a27a44f2897292e32ed408284090f26191c3628d4112e2102c60e89e912e75af41f1497196060c9408284090c7e191c2e2897324960c343cb897092e71e4c36286b131360df2192cbb5020a10243c986b70c7e191c3588225064a25cc60e840b19b22c0c399896f14320c324b9c5c9044a0414204832528be08cc3588bb50f261adc66c839b0e6617c44b94e0387223902192c3251c060ff460e4e03820a102432386c507b6307256bcef9070a3b0a192c325020a2ed4205822508121e4c31f86470d8a1ac4581972b2b4525ce74a8ea9070a25bc7484325844a17241198aa716b20e6c1f398ca820b2ed40828973064a331c66d8657062e0f949c2891311a63354555c5c5199e)) (q (ReplayFast.packedGroup 6 0x491400482a3023e08bc69e4d83919e0274c758f4b1e5e38acb0b80e1006a1adc35887371dd263b402186c30b8a3bcc387826b1d3a3bb479c804d2a5e1eac3dd87d12492150c741951b1c1601cc04383f12be214ecc748d82a493548c0ea8e4c9ddb484c04e4e9d919e0274c7580e11cca3a7404780350b8e54bc3dd8eed01693cbe46780e1006a3ba404e98eb0b8e112490984a5033e399404780b50f763cbca978f389e6f171430b4f3584d209841338ea92bea3be2799c0b52d46023c70680a31ccd3cc66eb95f51bb93cbe13582651de657d475145f580a217d2796c0e501c2376a790c153028a393a782c04d00963ae2780d663190d3ba60a98e2782a23bda701ceaf1c063ba26e4c75f0f35233e713809d31d6233cc7386b70c7e072c0e281cd0f1a37247a448cf919e0274c758e0a9c4f389c04e4eed894a11226ccc27f24d9233e04e88cf1c4e0274a8d84810b8a177c6cc8f4900e603240d5809d00861adc36186c50d7a1ac40bc81c9035e4ea2766c1431a993ade2cd8a689a6f379c2678dec919f233c04e98eb1d3a0272557cd37155e0fac6154e9da4263ce2467c09d1c4e06ac70298eb1e9611c4226863f0192191c2e288cf1e463a741b998e91d7a0c541778b109d3b3c8c7a580c90c7e191c2e28ed306220ba45878b110be62c4a467ce2b019217142e48e9d119e63a42e289fd008606bcc4c4e9d806e3d2c02380c91da658e413495491e8a053c3d787bb1d07171c22484a509925a8c6f44e63901a1f2a725c51729e939262e293629c4f63ac7434e058b8e5952285c4e90a15379691588f29b93041435b86c30b8a177c29f8d1b0f731ee45344a319462372428885131c95372679d85171c9d0406028810f020136662678f3892e753ec059454f88fa62b2193c0e10e490c9635b86c300a2015429d4109820604ca04ec327013a389c01f86450c8e0424028810703aa077c96181b50159042672481090a9e398a084c327013a389c01f8109014605ec0ed92c31c0a3c8402983251d6e25cc4a1c3911285153e04e8e270356153c7414b91809e519a543c7db2e21153e0a2809d1c4e06dc0da8f051bca03842a79641150b4cfcb33496f890e158a47ec469091920ce243963a8beb041c961455583be14ea193c09d1c4e0c9c0da8de4864f3cbc799809d1c4e155424381630ad61c240d58e8301c23cdc394872d1e6a3bb4135815103e61fbc3f987db106a0c9c1d5834d025915562aa8f33013a389c79885af275d155604e8e270bea3cc40cf81b7035606d47318f051d0637940a985548147013c05146198b8a171cc1545f59e5e027471386b70d86121c0b1856314024ebc04e8e27036a37940b184870ac614340cf8e630ad600fc36286b101c21c947248107250a4e8c0db93271e0a0eb4776837902a209d4b0282ab1d991556b02854f85460ab41558e9d31163b32193c09d1c4e03e40838e492d7e57e20d6c555280a156204ec09d1e5d04062e485c7007a366207fc26f05f24b6204ec0ff1cc603f404e8eed029a04041a6811f0fae20e408d86c50d620df419385c52aba492c75b884907163c84724942b01fe398c07e809d1dda04041a6811b0d8a1ac41be814d023e1f443f894d10be9040607f8e6301fa0274776814d0202047c3e887f1035a3a0c2a785f59d9a03940f9454f813a046ca6880ff1cc603f4776814d0202047c3eb88390faa200419385c507564c941b98f3531c217fc5c841ad813a3bb40d6883306e63ada0d6c54f1d3a03fc73180fd013a3bb40a68101023e1f543de8ecd035a379415481a0835b3b342a78e9d01fe398c07e809d1dda0534080811f0fae20e43ea8801064e06b42fa82a71e0117d62e28a85150e532c2fa8eb712de3cd20d6c54f0c8e18e40d682d48beb0274776814d0bea0eaa2a7c0ff1cc603f404e8eed029a040408f87d71072046ca68927d1d9a3adc946925e8343023c07180b2820303fc731809d1dda0c9c0a6811b006e17142e485c706aa0d4c74e8f0529a208c4af48233059a3b340438f3505463794071963f02021eea07fc0ff03323a0a07fc09d1dda053408d80ff01ca038406e8ecd1bca3814a68803d0342013c0ec83f11c3e3ccc72496bf1a9903fe04e8eed029a03fc0f943278b8a095c1358f350912185a07fc09d1dda37242dd87f3032a3a74193834d01fd0c9e04e8eed023653447668267029a00dc2e285c90b8e57a41188f35010e0406a978f2c81ff0274776811b0b7637240ca8e9d29a23b3413387f3106a1fc43e8814d006e047c09383ab074a000c07d810101fe1bbc36887af1c9223bc2a796b3043f23f438841958fe620d43f887fd0fa2053401b826306aa5b4c08f83ab074a000c007810101fe1bbc36887af043e088c3da865b116e10e204ecf37013a0654741814b0c323cbc01b85c5249a3cd4766826901ca568c32386390b8a068c0d28de505b249241938a9eaa7709a4a97524f811a02ca484c2d7080d06560cc8618813b186448487d10b92493c6f2803d013a2b540d08e9d1e0a0d5c0ca8e830296047c07c80fb25860144724524f9e5e242499f953b249e38140468e450165493e927861912121f440df8e830296047c07d81d11c9154ee30c80e101b63a0c0df8e04a49f0d3461f8e9d06ae3c140d286189c8b0a8cc6b4619a49e39147418909267e398c30c8de501fa) (q (ReplayFast.packedGroup 6 0xfc624380d909c504060808de707e24dec6f486190beb11ecaf943f18202379c35b86c30b8a171c1f8853908fa118a1f8c6191bd104066e886b70d8611340808dcf01f60fc42c7853f0a2e163c04e8423089a028c6ea86b70c7e1b0c36286b112e234dc6e681cb037e1e34bd58eb702090fc66f680a31baa0fc40e68dcc87e304046e883f10146375406f8ddb1b9e017c0d88de11a9a0d341ab963d1bad0fc66f480a31baa143428a8deb058f059c4b74101814606ac6ea40a380c6027407080dd02020b1cb148dcd1c9203fc6f78dd91a6a379c21185d707e237440518dd3020617d43eb84572a9a57e23ebcd351bce143428a8deb090e058c2b145f5858e03841f88dd100c658a406e8dcd020203fc6ec8e491bde34d46f385d70fae0274211804f01b21b142e286b11b9e17d428a8deb090e4c8ca688ddd06fa375c1aa838b167d028e04e8d351bce108c05181d91b9e37b428b85f5ad1223ca1f8c0e1058e0404b148e491bde03746e680ff1bb234d46f385d70fae013c1f885f48faf02742e280410fae29922fac2c701c2040406e8dcd01fe3764b148e491bde34d46f385d70c8e1b142e28dd30bea37841f08c15078207746f147d78b96375a2fac2c701c2040406e8dcd01fe3764b148e491bde34d46f385d7013a1714c468dd70b9632fa163c10100be02742e285c9007a2b541638e6b03723a8c027809b01fe3c349618ebd01f236442e58f4b034639946fc85f503ba2aac7158f230fae0d5c41c92791092077c77995192c2d37e61638e6b009e00f404d8e9d25852aae786803d155536462e4810115aa0b1c7518e6b01fe3af4027803d01364b0c07c81b91e1a017c32386c51b223c8c1ed8df90ff620043ea8dfb1c9a2aae2fa8aab1c5537ee02f83912aa537e6102806101b2515411082a307da0f9c063858b18a1364608082c71cd60bf4b0e48f98a2604ca163c10106e6037447c8d911a3a381c04e81011c92383c2e48ad51bf2172c03180611bf6175c70d82c70c1a23343fe98d705464ec2163c27b0b922b5436286b10e120b1ca6a4e1b9c1a383c35b85c50d621cdc6ff8daf8e1e36ba6c8c0dd11f23474703809d0202392470785c915aa37e42e5803d01b217142438d911bea0dcc6fd85d714ce4c8c6ff838b17f53646243809d01ba23e468e8e07084604047248e0f0b922b546fc85cb007a0364028815d264602246ff826f1bf6175c12288612d1a572a122c20500c60184406880311560914a2a839f0c1925c602f806312e1347623d953e91f3068c47c4ad7813a10ccc6d85d7315523e6027803d01364b0c08080ff0b922b5406c86b70d8a171406b82fd11f22b5c69a8e9d03be3474be08e911d3e3a6c08285d7182a10345d64d1d813a2b5c2e5809b01b2035c080804f007a4b0c07f86b70d861b142e286b10bea077c09e97ab2f8218640828d911c5e386c68e8e289b23026c35b80d901ae5f0408286c50d621b0cbd5809d0b96013c01e92c301f203fc2e28e3106ae06e478a8eb31e12347668e85d71b2138c602f8061023e1f3c3ea87e7100251541118e5b1d82002c68e817295af040404d80d901ae0bf416f8eef009e00f496180f901fe39242e48ad500be01847298ec31d523ca42fa8e311e5a047c3e787d5100a2004b4f94cb1c8a2b5a796ce310b922b54754835720360b1c78c4e9d8d861b1474e4e4989123922777c09b009e00f496186c30d8a04bc74e497192e204ca776c42308a53ba6bc4813092e31f8443484528203039436186c512e23cb4769804f013600f49618101025e068c74ec1b50231040671f81df02021b1435886b70d865eac26194e3044a16320fec25704d209ac1328e9d1d8d027604e954903f9381607080a1294a59ea6c1c0fd1e4934f6238930083fb027470281fd1b06097c04e98eb1d7a637469e4e9d8c8e18e42e48e93318230fa467d22b171107f604e98eb1e8a0274c7588cf0b8e07f4b12962883fb233c0fe8d3d013a63acc768eed1d06360c0a985c71dd200dc3d5933f08920274c7588cf2c2e054c25284c91bd23a74b5181d91c153ba64678d3d013a63acc768eed1d06054c1cc85c72c4a11247978ee91bd2129467ad6ab0f5507f604e81fd094a171c22441fd813a63ac77688cf0b8a07f40728e6b2c523b4c26480ff31d233d20fec09d31d663b469e8eed1d06233c0a9839903fa3cc47748eef0f564cfcb3d98eb1e5d3cc604e85c72c4907f604e98eb31da34f47768e83119e054c01b87af0fe607f2777c09d31d637a20fec1fd119d3ba601b8039006a3cc46e74e83b1ba3c126c1c09d31d63d2a3d8c0fd0f6134f604e8d831a7a63ac2e38449099237a26c1c6470c7217142e482571b0609a4135826504be3b1c74a8eaf045e6234b254d8384ae17142e48ef904ba09447614d3d9b06233c774809d31d663b469e88cf01c200d404e92131d063cfa69ec09d31d634f46c188cf01c200d477498ed24263bbc741c04d2b6134f66c188cf01c200d435b86b10e6e3ba404e85c71a7a3a0c71684492426129479d952f0f763cca797ce2b033e399269ecd83119e1adc35887371dd20274c7598ed242634f4741c70f197134f669e8f3a9b07233c774809d31d663b47a58f2f1c56360c77b8d3d24263cea69ec26b119e038401a809d009a54bc3dd80350f561f442e485c72a36112404384a5016a) (ReplayFast.packedGroup 6 0x273c4c389dd2e324aac1d1443995560c821d1c439007a0104ab993f307ca56044cc432180660edc5328539126a25dc21c832113ba0e8c37a8918864324d45328075007a010c03c89c10642162c4cc850108760ab415383371f490c8601983b712ee35344c38539126a0c84b5a44398db627021dbc95b076e270449a821d087227742c5850194ca01d4020804300f6266421d84e5226110e649a821d0b7a299429c83ed270a244c488890b117a20a490e89770dbe1cfc37a833b0f6a140c1af43b78a7200f400c8041051e273c4e083b71332199ca7582d707ca0c5c21c864f0cde5ae49c243b7939e0edc21ccaab13b90ede5328d63133d0e8e9bc898686bb1b549de43218cde273a019ca6506ba26c46d7865f0a72275436686e905be00cc1db89270a0225d41f5982f1226244445e8815117610e41d189810cde17fca438713257a055419043a3887222ec14386e90e7e0cf410e939707461fe415898408a030edc1ae8daf1362275437189552446244c45e94310bfe26021dbc53913aa08dc6e689b113aa14e4374835d0b7a1cfc6d7895b24460fb41cf833b2fd10d766d785391362275436686e90e7e01dc02180791bb2244445d8993076e28344be8965073e0fb438a8829073e0cec280835d0a0a3baa4c9c9d50dc628344be816d132537664d88daf0cbe2754366875107ca53e44d88daf2446256a6d7c935139e0a3c29c89b113aa1b3401e80410cde19446d782d72c920c5c1f295731226234c34685ff138136be53289b113aa199c4e09765133126c64ee89b10b1626624d8c9dd13822754532843b00f201dc1dc807512ee05b44d882a3066e36bc1cf895b1b9b1b8c4c34daf807a0104021911f1f5e0aa48b449b18a7210ec01e804102da26c43379743126a0c5c147866505ad26c64ca89b11279364624992468dc70d043714d7fa6324822350c6a125ed297e2cd867b2b91295e2de934c94930aac88b4a3b89da563a51ac4ed0ca2563a4fbc6510ea914e629c89f713c9288686491030b9643ca4fbc6fd2f7e5b04be098570f1e163c53289f7133e28844e749f7947627dc52b8a5f0dae19449dd4a219442292451a97c31a6f150c44f4a218dae19449dd8d37144135f63288d369a9b0fdc9bb45398a72275269bc59730c12ffe8f792010a0a418a29cc53914ca261c0b689768a7314e4532c07b00ee01e403a89a693630fec53245398a720ff44f281a50f3652aa29cc9e5083252bc14c83df25e206242c78bff2cc625dc4d8895b0a7227525ffcbff14ca27725ffc68500ea01e419b81d906212fee1f99376972b197c5ca4be9811a036c4b9930c97cb16f496b8811272d2f6636d93c097af118c29f4bbd851e0cda5c8d4052b7d2cee19e86df0cba502255bc43b24392aae2028a65851e1994b244a5380a6013c3248641062925c607589708317062c1a493f692e311ec26f484981d611eca638462907355b4a8196308faf0514b0046f98df244aa29cc39f289d06ce32c9596820347b426791e6801f028c0078101035e38e2080c00f036a003c0d1800f0146017c04e84330d861b142e4811901fe040470b8df701f6037c7438e7515aa39241b98e6f31a239c40dc8e7f06ae047ca819454820306bc00740ff807a17242e38b90801f028c02f809d0866191c31c810101c620e429c85f50c32003c7678e751c7e3b5c28a81ab03623874c5182d901f655640588ab6801f14e441c85f50c32040406d80a301b2027421985c51c9206cc0078373109238e46fb8e891d1639c4c728e85072214547408d7d2bf6075cc4695f50375003e41c810101b6028c04e800f01fe37dc6fa8e0d0fae06ac6f947d78a0a12a2007c1b30a72392441c85f50c32028c02f806300c2036404e87d710923a2473898e51d0a108c28a84572d1621b40079626909339240b28849273a5cf2424c27b0d6e18fc32398d7066a08949d997c10f2d1f5e29c8e49107217d430c810101b6028c2e28e391bea4a740e68a3117c906ce29c8e49107217d430c810101b6028c1b981b30fae1adc358873712e239ea3ebc3731c9217d430c87d7035621224b8c5c51d123a2cc72870f17fd1f5e0d594d083670dcc35b8e490d621cdc2fa8619036629943eb988b044a1e6c72a838b1d891f5e35b86b10e6e17144b88e4f1ca64a743eb8dae92e31adc358873714a625c2532c3731bfe072c7014a53813a10cc1c58eb91d8662ac28a870f1afd17d635b86c30bea14ea4facec307163be24b8cef707163afa424c09d0d621adc39b85c513ea38644b894d310923d624fac6c50d620df42e28bd717b22cec56b901a92e3027428294051c2a2fa229cc8390202038c06d80a31d0e382c76980ff1d7a3d1472686b70d86072c79181cd07223d2429c8513174920e61f8810101c63b4c06d8e0b01fe3af402780a31d0e393406c86b70c7e1b0c36285c50d6220e403d8087091611f4c748971039605e479181cd2f560e44c6f8f490a7e1e1468d8bee92e304040718ed301b6382c07f8ebd1c9a027421986450c7213342e28ef307162fec5de843b17b120e607f8ebd009e059c726809d0b8a171c231883926460224779827504fa0e2c7518f4b31d221262e58bfa90733ce472686b70c7e1b0c32386c50d62005406b93b32f8206fc7a4853f020a5eac28b8eb713e91f5e04e84330b9662ac529838b1c75)))) (q (q (ReplayFast.packedGroup 6 0x386632c973e97fb050c5fe4e1581fa2e2a707c46d1dd901d62838074806711f40194e0d84b25a7a705c0dd13f5382620d97449c0f141ca1f4e038a0e50ca6a7c5072af50de6283837886ff141c1bf437b8a0e0dea357c5a51a9d1ab635786b10d661ab41b848858dd622126ffc73d28a507e63a081f89bf700bcb924df98e7a56b26fbc73f303137d636e95fc9be71d04bc84dd98d9e560a6e6c05326a9203e12f880e9b5f165490d4d4d8ca65aea67ac015091609f499d4bfd81f6047a5fdc50724f927060a180fb0a2e2704b0a4be58e0e5e325b7c06d003a10140634aab8a2a47fa539c05500a213ccb544a65a4a6566498248ffa7864ee447f4a2da5264aacc134839840a20e21bec50706f928369a381ac93cb141c94249dd802a59da392c5170e492756238807a939f00d467a49c9829a03840ca927493831f2443480cd001a114a4cfc64f0ca22ff24ccc26105ca5a7a4cac42308da11024c3c27102c20d8c1d8497d84ee0db4ae9950c92ef00d406d87a292b7058c241856b0ac61c74b4d837109ea111a4a3c0e11f9d24fe22894e0918b020403f861a8bb3176446284d0927b1b3436c8b6e926b0384b3d47f9806e00d47b7461d8dda1524a4344658ce2234c43f9418872722ec41786ef073e56841c984398be25d4a200c4910ce213421d4c3a92a1204da1dbd3c30b224bac456977086b30054360931b25e50d16a6593292d9d01ee01c94ac80f3141c1a2837e80ef0524099407587ee48ca021c2990619010600a8089264609f4399403f802a03d405593230e6500f600a805126bd00ce2938375005a119200dc3871711006636b93cd2e4d005e31b864305b5005600b80150066251c4c3803f003201dc03c83b8803327042008033003201e4126803d139e27944a38977067e102c0208399253e2724bae872b0035010601e8033128e005401fc9770c3a270401f804106ee0f949899372807b005c4c3401b8066006400d807b2de625f4a114017876e005600b89dd002a266401e89350066251c4ad89cf2df6270201ec03300ea01e419a803d0082010c03d866705ae192427184cc85c340748f282ef22cd00564cf8439002a0b82198c4cf230d005603a803300f21fe4198807b094a137c00a80d712b600f41ac831b141a0aa44ca8f6886b319841428075006601e43fc83310cfe124403d84a509be256c00b803f00823b5482391131da20d641ab83b51e56238c48986910ea229ca170c7f9002e24f4170893e932b00cc01f803d003201047bb8f971f4e0d541738a2c8ff327544ad807500f6129426f80150066035c03b803f00f228343fc8fd506aa0ec47fe47f993aa005c539865d12b61b6439e807500f6129426f87f905d20bb44ca983912161d3a4cac03300ea01e419a8ed08ff3005c539865d0ff2256ca4597c51329283600b8a730cba256c36c873d0cfe01d403d84a509be1fe400a803301ae01047508feb277a244c48595ad2b4a0bb44ca841b225d275630e82e18ca6256c39e86d90e9e194c33f849100ea01ec25284df0ff2005401980d7003201e4489890b10fe234c348868b0be2275426a8e09089a60e46dd82e1049e3fca4eac6530066006403c82e305ce60e41268eba9363192426649a786365c024c9c6d92f09260632889758816522a48cc40925f1187600b89dc8777562410e923924a1005e30e8017006601d403c83bb0dc21d943328331128e24d44e7831b12e90eee00b94f912b6187400b8077008201e41a689811326246489683550776467a48cc981069a187403b80791231264e4c0834d0c3a005c03b803f00f2415448cc3bb1231260603a807b002e187437087650cc6139401980790cca0cc402089471382273c49a821d0636444a493c5210ac52466493891892eb187400b803d008224968bc8fad055a446a30ec0170ff200cc03a803d008201e43c794f9066a0b4c03c807b0c3a00cc4a389c112b624d44ea89cf0bfe249200bc403002e1fe4019801900f201ec12689750c3a5d724bec5ab08c10bc614682f092eb005c1f2840513aa2704c3c8974802f0ff400b49758066251c4e0895b126a4dbc4e749658ce65d824aac6dd2901005e3fc878f0dfa1b8403c807707621cd49c68019002e0d2c03d86170ff21bf43c786e10e8a00cc00c801b00f61714340942327fa49bc2304925806601d4020807905460c6c10e833122311fe620089e48e275bb494897c282030404804469d8cb62f9229cc49525425f0a200c4390a7210e43898401139e00cc03a8079066a19f43b3803d00821a7449a831b0ff235344c38977083e5ad498491108ff32704019807500f20cd4020807b12b608742c584e522251a7621c8713006601d403c83350cfa00f402086652eaa4b1c16b83e5130e0a0c492897688032754374869d1242234c019807500f20cd438984390cfa01044e789c10c9e17fc346831b126a1004baa92c712b6261c1f287f88d3b1a7421c4927807e01041a88353207d246601f804122460d5c82747f9867a53b2389c71313b91006019807500f2100419a97548e2710e429c807700ea01e403d89a7139e19bc36b942f12ed1b8e36b95b28d3b4b844bb45018de6140229cc41112ed140e1f5869c8a0316643b544398066251a1dbc50726e10e8e19d8a568643133ca7b4033887200cc1db832117f60a3c532853912ee) (q (ReplayFast.packedGroup 6 0x51c22edcd13178634542ed8b0880170b9c00549c1899e27021d3cf891ede3dec7c68f8702860e2c12e8355074d3f76047808d1fb94106174839100153dde26793cc868b4104823903d1eee3f5481582a906893e763c786fd0dc24cac3c2c785039e1e1a75cc26304ce446a492c9251f3a3ae298cd193227646bc98c91c6a65718dc995542f895e2fa426b5347851a4d1aa15d2d52ff91a6632f82850e7a125433f869911b62294489935d0d36519234cc6a50d32570aa0dd4dd0f0d37de47297668acb166c33d865d07d60a1c2b287550d3e37dc48952b589324ad2a0cc16501e627721acc6c506b14a2ea3f928b2951140e14385029c9b12543388e4ca813141cc0a53fd8d06520a962d2c525c14f4e3a084930d22238c4509833076945a60279168a79b036c4e044558846215c42e953108a94f062c684fd2e4206d421484cca77f00dca8e47c1900a2194aab44858912138a17dc86f0f810ade10482fb00a6121493582b70932596a9ddc0fb2bf14ee628a80fb2d0d4ede0b38562a52b1cf4abb5225aa3e09cc97945998a86609c2cc9224911b1144477888d25294e9e01393a6a75f084412851379fce434417390da959b44dc1aa91aa95871d9c5608ac29593476c89785cb23a12b1e2d6879123b12b0e5618ac895832b1c2ca859915812b1e5668591158d3106620859118914ea60748088a74f00941a553a380a609cc04452b986761be2930d1b72fbe471a7ddd2b92565142e274976f0a153eae36d91529f374894c3143bb867a0f9c1dd4b81adda10ec9304b7d9d764e8a5bac6730ce219b45884ac38b3e2b0a5b9cb750b2a16645b94b7596fa167c5ba4b7b970e2e042c88b7a971f1b6c36f8b8e94933eec52482a7055a3eaa524ca491f354e9615685cb15394e8e89382a91f6d3ee61548fb8a73b405ca648fce9a3716bc901479383a206ea307c63d0c6e1e4a0c7c2531d7e1bfc307818f0bd11e4668d8790a72713f438d5381810e020c2b147918f721e446c753798c461a6c2b7537792461e9cbc953718be25e5a9b7c343045d4d7e2798eb6a23f127c88f490d8b6e24343aa53558dc21e3c9db534f8dfa615a03ec07d07614d362f99430a697194c34a533ba67609329a3c67325ad4cee13882730e654cce249843b2b2a51ea994c87709554c9e21d93bf28f54c9637e92f9310e1cca991c08528814c6e13c827f06f9295e19e8a56a6330a9c1a88a82a62f0aa4b205313890a4c36214844691670a3c459530984f609dc169530581fa6292979c37906860932978c0db2c7d4b6637485950ed516162c28b0130de2bba2c2caf70bfe2bc4c3592d915da161457a52d98bfe193c5788af7280a4b644f18aeea5b3164c57749e38ce2278a96ac62b0c4e611a967d76315c2103457352c9820605ca961cc6706362bb295ec76f0b2a601294fca6528364ce2774c037029603943d1400b84b64f4c3e380cb0012002c774529182c659f247cc10311f1497e06d934b29911dce37a876f114e165439f84eb0ade18ac31787732a7a2472290c5210b591dbe2ca89230ede248c37a859530c62eba81dc26d2f0525ceb37808d12e5027e04f80c68bc3178492549e38b625f4c34542419c16398c12049cd86365ce24e3c7412e6926de1c587d692b31c5c93745d1806a00e401d80371ee2132481d44b1938e274c4e692bd135e497c4ed89b70ba21d8c3af858b132e2694c1f84b10dbe25622e8c6e113c61d944df86630ba2265a4f1c78f13c61654983892110ea4a4494f52bda4be16244ed525fa4be27342c38997252221d448992931349497e4d789cd24be26922e8c5d12b264a4294fc58b132d4a4601a803b0959497e36b925f28225e1226fc48109bd4a3613b83b0902f205c15a44b1806a00ec24986530962497a2e8c64f0ba149e637e96c0a4df0434b9945d1807200ec2f985d0a4db00e401d86dd0ba54986ac9921ca4bf13acbbe525986be4e0415a524d828e0e1cc2c5249980e0fa45a15233820605c2915c2e91c1547961c594baa3c3038c12d934f034121f6b1a835710021f545fe41798dee114433b859d092a13b443e84d0802b00540bc5169802a4c9a8b3c0152d7944c600a9898a2570054c535123802a5daa88fc0152f4907fe00a81fea22f0054b4e5113802a5f6a879c0152bad0a7e00a829ea0370054ad75009802a61327d7c01530113e9600a97a89eb30054b784f49802a5cc279cc015259d3cde00a970c9e6700549994f31802a5b1a797c0152645060e00a8182815700540554963802a258a0c6c01503193cb600a95789e570054a364f29802a4e92784c01525913bbe00a93a69ddb00549c94eeb802a4ea276ac01527453b3e00a933a91db00544764499802a1262760c0152585348e00a8d229d7f00549304ebd802a4962018c0150061022600a80889d770aac1538f969d733ef4154912c9d6f1d1cc0b4ea982fa106cbc74ea184a6512413987389d3f13e427984689d3b1a14340824e9d37005424393169d03051c0984e71894a612a735c5912b8d396e38091e08faf040c3eb4e53868251d2727c3e93025393639e92d48c0b00e43024d19805634625eac5dd17a939163a096c29c7f1b64bda4e3b8dae4eea6d5c6d71b5538c636b98009bff1b546ff49d5809a27524add54912b538a62448f3699f31b6c67c4e1b881651aa6fac3e71be9) (ReplayFast.packedGroup 6 0x56a65d18ba1174e38ec5d955a39d6a08c40159720ab43126caccd6590999565e2b095458f1e4ad62d4858c85730b2415c51e5a802479275ad40922392e4e2b087170e3e120c3a397d50ac601bc223802f085200b495a83ff26e92dde60a8c1b1d6a304a1eac0872a890f4e51090f917264404838851716ed0f461e886c50c7e5eac1e993dc87a31d1c36483d107aa5cb49ee4b6386ee36fc8f38b63169a2d145a48b4b0daa39aa940c1512501565613793aea89707540ef8ed4859718e432382da85770aec165864aa48318e432382d8a06318eca2548ef8c6e490210fc6d311de087a67ec5ff0bf233f2810d021206141de83b9070859f11f423342bd857a0b3aa56c15d2959564e2de85bf1b6555e6abc8aa2a90f193c36795a9290d560e2c28af8aaf32a24b7b8a8caa1354245514abf8cde2afa8edc28707d63932824d04923b546e61f68a90a09346b41c3909a85a3412484042bf85a20afa59cd07b16713ede31d978a9eef41448dc91c52116470c8008fb708e23ddaabbc6510c9e3312ab6cc150be6304aaaecaef06362a4a77ac41b1de94d0618d8a89153e4d0454651e7997e326463b8179194d44de0a59302a24f4344881913721f2175c57d512188ea11c48f3504dafa61a427f3c14b02a24132067cff12066440c89b90e521f23f9c81e930521a200dc0a684710bae033a171c2a505c62fa26dfcdbf224241441aa9126a27346b489c835520c52e4e5c99032a07b44047f384cf21f136fe890835306a240f26dcc7bb2d4536c66dc8dbf1b612e4e872835521912de6abb903296c72d8c5c98b7f02f22de23d8c14b0f614bfe2e28ea31e1a3bccaae8f4aa28f054497f5121a24241341ab919c9fe3013402580471fe10b06160832e9eeb00dc01d80351ee9447611895212ad93e9e7d3911ca0df47dc23691ee9fb301347ec45cba06643bc87290c920e2428413385caa06341bc80f81472061425e0268049212d3676abc8d9d19853e7e12b825322793e5e7be8f971f3e3f327d3c0e51f4d44767d380e31f213dc601b8039006a3dc276cd75d08ba495a749d8d131862a726edc09d05a6376c7658ed9274a3a4a191d11d06463efc154912e93032bb46358b9f180e26045a15085ab6a421418d8a9115460edc54b508595e62bb41db8afea0f741ec8d090930716454283dd147210a0e1483d5147870e0e448a35581828a05448425467812a519aabdc1191d814dd62e39374aaf317fcb05506bb1061fc43e89523014241aa04dc0e701365202abbd0d121ca428441c90c8a0f3012483c54ed899e4692a55d071028e43927b9c0e51ee54c16a768f72a3132a1cafc5021829640821e8c7470ef20f4436445cb870e4c12221c4750b96110ca55439d811a49d41ce87f106364cd28c1c7d10fe2620a8bfd17f230611b48c4517f88ea11c48bf556d8b921b22aa9c26304d64462812c26320493e7e0a88fc11f063e7c9d881030716554c3fd555d86a22d465a885f3169d45ae5a08b56a04b0d548124b3f8bae2cfa83cc04d009641e2886c05304de0222221c4430f7543d68c690db0b5e463a68dcd1b240d110e42e8442a1a7099412f910ca19b036c80b4fe3a1ea3f8c86687aaa0df05340a5814320dd433686690d2a08f45ac823555b9f9e493c80b53a9809e4ea2aabc0d91ed2013c044436f86de031aa9ec053011146468c88475230149a68059003203a4e947f651e5a4d236ea8b5d16b210247948a0551da41211c48fc54d99ff653dc7d6518784ea09ec1bb4fa7a1b603847d3517b9fca53dc7c546958d2a3f9406d8f8a9ed33da47c880db1fcd3da607080dd1ed141268b5838722f51f0623887c0a08b46444999186a04305440a290209fa7037480b4f73a9b23fe27b2d26321c135962408d6493ab049c4ea87d48d2b038406e8f648d2741247b98fd30642411230fc6950c3e1a4a6b2c0ef1ac9546e7a48430a5874b0c548550986362bfaa81c949063624e2a7dd0c12cd24412a7cc6832f193cde3a3868101523cda839c14b20e540960a6955b07551c36826870d204953b606f8fe6a9bb186c5b68088a9ab1ca43cd409f8cd2027aa63cf7d0556422aa56c747027e1de4ab45345a17e4d1483150779efa41dc98b9068a9570aa405d4fd9808e3f62a52c26926053d8e06f80e31ec55206be080d6a49b03949265475953a0c6c57c54718e5a1e6aa36c2ab249d51ae9ee879aa0e7053c0a19072a8cf5e840665027828a054c813524d81be3fa26b2c36f1ac934f62e486c5045e0df24efd697027d276e2e582a9153924de23b93029267013469e481795360c6c57b470da056493482b46098fe61fd441a83ab0e1a182403d89330f5e26244ef8817126d24ce4c289db1266205e3a88287102d51963f89884a49b040c9264b7ba59e2c0a5b9cb7316f5514e02480370f4651463ed94510ac515a60ae8568a89f0134981543fa87e3d4aa20c1672cf950fe3a387450f2d2b8e206840f15c550ce2c9859b19614f3631c864509994cae283916d86ce1b228a4c2c32e9d3f8e02580471fc5433e026804b219d44f6995913d04d2096c8a4513da65644f412f916ca657097413582672285439e8a5825b22dd433612f826b2199434e869825d21cd49ee104927a9f1b54d44ca4f8982ba445a7bdc2632d253dbe17c826f04990e960a18387003654241d24d1389d6))) (q (ReplayFast.packedGroup 6 0x4c0a263d549098d1826a4081e68bcb48fc9c09659276e072c0e3847d066606bc0d88d41046a3ddc6df916a8b970b4491f85610e2e596400193dd0b96373491f965905a2158400193dd0b962e4ca3145cba88206bca3142d183de48fc2b0878f0e5a000c2e582d10376538c0638025224d0b460f780030ac21ca439687170e3e1e3c16885cb0b1a15b491f9381066e1c24b2c898103723e9c2f284071e720df4bd586c309f252b4bac96652fba36ec81097c12496035c89e808b0c12425c1e9919122424b0c83191ef086e41aa304d0a1220243e472590708bcb106c16845cba47e4e04b2c81b10b950b462b080030f1e16344c090f303de48fc9c0872d2cb21d1c2e581b1080e0b440f445cb9a8208d46df8eed1685000e001819f00061584396938103de172c0d28d408b97000c0f7877f0ac21cb43c7959702fa48fc0ea96590b1e161c19195e51f610c8e2038dbf16ae2d145a48b471afa2d32188c57b0b19000e2b0878f0e3e1cb4394923f2cb21ddc3bf81ef0e8e565c00181632522158ca00800912b2043409f9477247e59642c785410b0e3f8c824899e801306d49e64003ab2e07bc91f93810ac21e3c39687292cb21d1c2a08587000605747c485631b76120c1688235001206e45b142d182ba1cb469e89de801305743a393cd13bd000eacb858703de1dfc3bd85610e521cb43c78311247e4e0419b96590b1e5f7419194770bca3e9c0dd83e5069a4084252899f20f64124168911d0e1a2944125822f0006172c93a949f0fe20024a7945e583723502191c587062248fc9c096591302163c3a38541064602fc0dc961d1fba12ec11a8b6306065d72191c587066e1d9c0dd8407077a0a741168fa72042267c83d904905a209342e582df03e61fbc3fa884d1046104c19140038e1a09a434490210b9603940f9949f000603f430490ae862348fc9c083372cb251049db81c9039a50040d781b11a8208d4188825316710c4618885e5136102b624e80ac967336fc59c5127acda079a88ed24b275e0df2198c3311ff13f8e8f385f3182a2a7c63c8ccd23b632a26a0cd4106f52d8eabb8b629a834dbc1bb43cf8c8e35020f7c3cf018a07ba7efd86519213f7636286c32af53f66798837a83df07bc2b045478a8e322a067d13d019d07be1e781a30e520f3c38f954503de1cb438b923f2c9a06bc7ec93810136079c0ae813f295a00ac6a7823125fd3f6638b83cf1b9b026c0f54b779c3e58224c0c07300de158a1e7c561247e373438b9381130207bc6e6923f270215846e893dd079e058c88b8563090e11ac3948dbb25221c7c396870924820b4c75a94ad249641e40d5819f05a6492c89e82a316ee5604a554b779f4e0f4c86890a121b647847c843cfa47e59641e7400b8716002a1e7c5611b9a48fc9c08717079e2606be08334879f07bc2b08dcd247e4e046e893dd13023f640dd816b0b0e199c204878f0e3e1c5c39687290e121d1c2a092ed248240c41698fa725de0a0c14a828f052252b408a84cd042e075cb23902109065d7423c913d0ac601bc01884290d920ce45ba90792aee12c45bb83cf1082234c89391e70d1618049814fd98cce4e0491f9441099a107419a90309303158439481ef1b9a1cb438b878f130206ec6f1c17f0b1926062b0923f270237449ee8541276e071c23e94010382072c20e8333066a163481882d30b06085c27386c706f63ddc4c08b771bc63bb65a28b57168e3b066b18b4e9bc70fa46488cc50dbe4c9a6e8c685066a23ba6e6c1ef0efe1dec2b093810e5a1e3c6e886390d8a191c322954924820e046e6837b02c63a6c6f14dd1a47e59642b0878f0e3e1ddc0f787471ba22564948810d2b2e199c2c384cd278245b4bab4dd18ac21e3c3968729270248fc3bd877f03de16a42c686671d8206ec77684cd0c9240c4bab91e5066a07646e84eed8b1a075433387472702163c25c864b08f236ec9338fb09d83199c9c0923f28824edc26694010c9240c4bab81cd066a3746925831483df07bc2e28ec103723742760c7292a8d37460f78dd1044a552432286c30c7248fcc089659267937460db81ef044a552432286391ba2595c6f1c4cd256937469c0923f0efe07bcaa486b70c7e191436186470c721ac415187472be20ffc776911d1b9a56649b585c50b8e6144afb85610e5a48fcaa4964d2c560694007809d00761b0c36281191d82022c0d890210f5e4c043dd87e10166373c6f18ddd003637427eac0491fb13f0689095b09f2f120cb2d4eb5807600d47e041ef834a07ba528d4011b765d74230802f049907be0dc85610e8e56b40f743a784123a720f7c3a70efa190c9c08637247e1a1419a82d70ef60ffc0f78a5104612e4e241856302ba07a21e9c4b126050e9e91f96590ac21c7c38b95a10f1a52b43948b9327021cb4384923f05461d1c1ff89591d6a06c41e9833505be0bdc17e83a71f2e2fa47fe8fd51fd63f7c41c8ff2874f3da48108f75074e3f8c7ee933487a7158438b878d03621cb41ff8729270248fc1518fa7204210740f380d7004e022cb23975d059e0f4c7cb95a3950a02ca75ac3ff27021d1c15e8eb50afa568aad0cb93247e565cb2c923f0cce15843c795a103620ffc3bf858f0e524e0438f87170e5a1d1c26691e52b463edcad495ad82ba277aad4d7dd1a163ec683d899f933e56a27cbcf971f61) (q (ReplayFast.packedGroup 6 0xc05293c50e8e1bf431f86412702136c2c68235030e06242bf87830e4e0c8a6a0c14b028a40a269ec47508e247a25c9cb9321a63f9c1074b93a2724d125b7c14b02a2413a25dc003014a12ec37093c50c822d8e35985830b1912ee00180a5278e1bf44c0923f097654aca51804089774e049c58b63000602949c086fd0e66122c2b1815d09b63e9c9e3942304a612ea5b1c00302ce1bf49c093b709160ec439944bb89b60b42052c0a5033e12ea5a0cf3106fd12ee25d8560944303740708f6a897712ec460d23f2cb112a6254904a91672a745488a93152a2a5ca038a9a89fb5c2c27e44bb800602940ed92f90976122c9c086168f074e044c08733022a1e0c0b480312722158a3c1c7330d9205a4ab0463d8ca21b6473544bb814a068c25d460980fe0ec225dc4bb014a000c0ed86fd0f0e190cb6094630906158c9c0816929461ccc9b3850702fa0694976818e89771bf400180a503b61e1c31b85a9068b1634199c6e1045b06943b2420fab623f04837420b841e09320f7c7ef0fe24d2499f94d7126a3daa052d23f2cb202920bbc1f302ee24d2052c5610dfa000cb6080a52c3a4e0411687471e9e06bc19981690e4e07bc3c1841b036a082a150ca212335082e06280bf037212ec1508213041649520f7c6fd0e8e07ba199c003045a15842c580a5018a1bf4b60961d035e16a419987830836031405f80031e9e15843a3834509760a84017802b04264e4a1a2d23f27020cd42b086fd00061ccc2838407046a4c62199c5610dfa000c9c0878703ca18dc320815d0ac6122c24193ed0e6661a428389e5294e063e11a8322814b000c1168b410ac21bf4b6085a9247e4e04252858f0e8e150419a8f4f1f4e0ccc2c58b630f0607840f180a50ace05a4393818f271a43047e791050ac6445c83c834d126a11ac24187bb0fa63ab41a281b712fa5a6c31e93c10c9a43047e79269213a2494a7b81452dd62a744e789e304d218221a2c1bb11820d12052c22d16c6078c0f085610dfa000cb60923f27020cd45a08fa7094a02940b18563222e11aca00848b1faa094c860913d1f9e4414ac089ce814b08b42c5833316c6106c0f087830ac21bf400196c1247e4e0419a8b410376101c28387331166029492e8b6e814b02942f748b3800648fc9c0833511652d8e0018b629167094c5b74333845a000c9c085610dfa5b0491f833516822d8c3c181e1116606ec19983ff271522ce3339291036e40c426643338cce48fc9c08335000622cc19982d72a3e2dba459c66700064e0491f83351e9e1d1c25c864b11662dbe7d382d096c72d042b086fd2d8248fc3c394630906158c0ae81e501ae00a42234b418ac21bf4a2094630f092ce635886c50d863baa564c0e51ec5294633382d8944345142eb918a93bf3dcc98249b187220e2c8d1499fa12a41f41c29086845b08b42b049598dc2525231ec733021a0dc2116c6fd045a000c3a385a92d82136c9c0923f066a3d3c31e81632522158c24581b50b1a1b849f69495021a543426d89251afe2a7231ec5a90006136c9c0923f0dfa5b0419a85e51e9e08b43a381bb0b1a58743708765292a18f40638ef50052009427e86c9274e44141a68f7309b6208ea7d90648e2f01c4020422d8ac206dc116470d84ce4c0a344c6e1080649ba308c6e101da2dbc0204609b0ce466a1cec685290508b637e80032d824e0491f8335247e4e0400184db0b521bf4b60858f073a078c06b87870052009cbac8e9d0b1a100c3708405045a4c942b391932b6a4584a3a8ac905ca2bc49b28aec873b18249c0800309b616a437e861103c216340dc84030dc23e9c9c6872f20421a248828fcf073a405a344c4db232518469c080030dfa07940ae85630916163420186e1271918262d485e59f3a16322e5cfe1073a3e121e9c0e900810b46882909d218245844db91ae83df55ac0f240a58c220292067c4872a7d0296a8f837c80070294af580a5033e02940da80cf2702260491f80a502c60224a009117252215843c7872d0e2e1ca4384965903de000c2a082d1066e3ad4044846b2f82106c0e582531f4e44f483c83d30b0e3f8c881965f21350f4e7d381b70b1a15b41e98fa7214243ac7c890db20e2040c15594f087a756041e942d1814a000c0d581e68017051c00540cfa47e02942b0871700061e3434281ab03d9029605282d103a6068c2b0872d247e029416881c1204259640f79381066e3e9c3c787170e521c2400197c103ae106c5288253059e44f40d280cf1eee12c40f987f5208a4eb46a08b4085a30b4405285610e2e48fcb2c93811302000c3c686370c82172c0ae808909065fd22e5d23f0006158438b878d0d0a5964168872d281e4e04129878f0b0e41ec4cf8ba9178e2e92168c561014a1e3c6f140a583de48fc9c083370ac21e3c38f87170e5a1ca4384965900060b442e5877d0bca0294a568f890b921714aa496232c563a1c128822f279a028c89e8e2b1e0a06e40a58ef32602387cb2240a583de000c2b087290e5a1c5c3c785cb0efa179405284c781365f72052c1ef00061584394872d0e2e1e3c16885cb0efa179405243338c7a26c2052d23f2cb24e0419b8fa720421d1c0f383332f8218245288027093a02941678b7504a644f483c81bb07ca101c1a684c71eea1334117864d208e4eb4a3a87551442244c469868b2242) (ReplayFast.packedGroup 6 0x12c003805710ba456c8b495cb04da44d2258c0c102ee149c0db81b907e35474832814b006e3e9c904919304d2513c8fc4177834a03040db855f0aba14340bb9075220a54fc2608f8b213e40bc47987dd267e0fc4258967a8983428c7c980e30ff23e4c81b910911e6050c13487dd0fc2514c499933f08ea43f4b3d929921ed05de06084c107e206dc2ae84c12a7e05da349c7ef0fe21f6c99f95050265130614080e5232505de28681771efe063c7c2417782ee14340c7814503e61fbc3ed88f3205905de8368d4102ee12c625284da8503441428690c1213a063e0a28103231103060d880c10e3e1cb43af855f0aba06dc0dc81a531b25efc260813d0a3e149c75b8dbb255e3e7c14092170b1a12947d387090962063c34990e521de0e1486846939fce1a4a140c0510836077407b828101111a4e0f984b10fe21fd499f8693126642fcb3d8fcc8d2742e4b3d8fc4898363642d580c1037206940db872d0ebe157428681e90a7e163425284c08a7f16ac38084f30d2614fa260cfa7098240cc85090711f2212d625a88f28d27106c2d592c1120e3d8c31d86492eba2b3c20344c1a0423e9c1a581f2896b4cc4b3d434b8fde1fc43ed933f069624d483488f320550d2e7c18f7d0427040cafc418fa27a084c867818e84273f9c0f991470fe646b4a9791a4818306c40d281b70e3e1cb43af855d07ca63642d597bf0e8e54fc26d84e30eb612942608587096a12f403680d903ce370c09e851f0a4e102420d877d08623adc6dd864b06724abc7cf828304263fc4018834b011603041a680a50d2656d4a3a93ad1c9a1b5441d8c088d273dd4564869322fe052c3d793010f761f5405a8ead1f013f8e04794f49fab1d6ca9f80ad09b53f0606e81f49f67072c8984255a89209527d8c7412f613dee0a68f7a89631c2425848f982a623e24e6c65513993ebe328976692ef011c4bb4f8984b253fa68cc3f51a313e1e0a19562879f18fc1e74f7784ce554a7b9c14b204d3d8e3579122874f09b41d34e098b5238226c2c5d51b092f2e32c8bca9e1319cca2b43d787ae3c227acc73f2eb500fe243803e824700dc0914ef58d9e4b7a2ecc6770bb1273e07089ce97231b445c84eed8e0e444a775c5071f5d3ad63338f589d3b148c29481e69c9732f463a85a1194906568328f4d235e3d4489d81953105378e2d592f49aff1c14be846b38e021acc39993131afd374607984e29b9b1ca4b484dc383ca14940f54bd599722f54c0346b38e021acc6bfd2130a7d34168cc954329b133f6267918a8bef07cc2fb87ef04ce4d247d994c91ffd2d8e8be9083070e45ba567d27d05ad1d6e075965886cb1d6c38f879a85030a041b29660925350cc4944ac99fca437c86c84cf22f52b0e3f79882816f02dc18d94c8925324a46404ac1812a4b222e5c267228d07be2e581ef03e522e67f494f71f25173e45c85ce95172b0c5608ad293bf4cbca6f98931b4500ae67e802a916708dc5f6469581ca42aa194c32b065202222f2c0dd01c23d9a214c2a705563e1a12ad51f04aa0d0c1bc422d98c617cc632418fa1f24394819910308e2062601b9282830f55d434840a58c9e195454e402b9a0a33fa001c561014a000c0158163030e4f1c11641878056000c05293c502c606240c3848b0ac506260da92910d29061e015819f000602949e2863f0e8e1bf40db81b511de18dc5408641030e5a6ca8689251165061e5b1873282233e2c86290d721aa4e94870402b8ac2000c05281870bca1bf49e2863f031e1b84562882328460b3c2a0802b065e0314b0e81888057000c05285e5158a061cb0e9423059e0574214813f005609547f886fd278a18fc0c787270e8e0444411906513be441489e80370296158c235930283131e2c0c48c5895031b843b248238986136a3c5cdc3240d179600180a5158a061cb0e8429014a061c0d181e6885306bc0c3434581c202d2191c3230f11061e0c3856086471e2c35d9496831331fc63b8c6f286e31c20c3c32302d2029400193c5030e59f434a418789b6000c0c380a5278e10a4197834d031244147d390652cd243049e2863702fe0d120c4c6fd014a000c9e2863f030e4f1c2148507031251a40c7834d2cba07047e790652182208c2b685e4904703f4047832f02e61fac3e98bfd023e017ca7894c7210110a60528003278a061c0c48323075a48fc6e84323814a000ca11818703121bf4283873306ee0b4624582790c2d094ea0484292e75062600180a5278e061c1ff832f0dfa4f1431f8507031e062434a84830646508c9c0923f2cb2158c7d381a502d2094c168478395162a041788ace831f1d1c0ae956a8313061c0d883ff000602949e3832f069a069426d8fa71045061e0c38003014a4f1434a8483031e4f1c0c44333ad7255ca0c7c0a500064f140c38695097a029400193c50c8618dc19982d9030e4d5434a84830f064e042b18169031d1e0e0528003083651a2199c003014a4f140c38695066648fc9e380d700525cea34ac6410c6e230426644bb95921a52199c4bb034a0cca25dc15d027e00b4b9d4333800602940c393c503ce0c8e3208637247e5104acc422daa56158a0c3c003014a061c9e3952b0313528c2b14187814a000c25d93c50c6e061c391822d1bc612ea0c3c4bb014a000c9e286370666029400184bb278a190c31b81a505b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5efc3cb8007062e0f9428681b1034a06e42c68f691b863a7427985a70a9e105c5009231223e3e5c0ae8527080e0bdc3c58329157e122c2ae87cd08aa36c20f7c1770962001c19783f907fe54aca51856b062e0f940d881a50b1a370c27985a70a9e10240f386411f2e149c09e841f1bc60d94a6a8b2d1db2340419c8b750d22115447288e318fe4aa441e810103de2ccc582843b163d07be5b48c15173a5be462841778962001c0bb82b92f7e1e5c0dc81a5000e06c40bb84b1057203a4027850d03de0b04292852300820c840b4834a864306e40d281b10ad6021cb8b83ff27d20d2a020c55f00810b06258817703de524400381a5036203a40278587062e0f940f4852902ba149c15c830105f217bc55f80410ad65cf4043971707f2132c5ea40418aba010419486b50a0e62a215cc0e9065e035c1648029093a5cecc3441ef800e03a40ee81e305fa5884a51952b01ae593c13d856b093a1accc3441778b0e12c4003831707ca06c40d281b70372370c7b4817706ca1e5ca38879b29aa1d1c3be877f2fc65efcbee969705820cbc028851f0a4e0a8c1ff82b91d6e36ec24c84b908ba080c5bc8ff11ee22e4c5ba81ef08aa31fa0f7cff1020211547f383210b2607bc6cb90150bf63faa190cff123ea41848d5915d08da2b347e5825d277d07be2c984cf06422dfa0bbc4b1000e06c40dc8f69034a06dc252850d0b9614940f781770f6e556c151832f05be034a2e5c4b1036206940dc84a503ce149c3c58fcf29ee405a17bc2ff05ee17ba2a7c4f3302113068b084c104be48221a5c4a5036e40841a544cba35e4774903845522c20e1439d8c04869744141a5894703e513068fc91051fce01344a3930289771c143c442f385e60bfc32544b1800e121c4b344558ca25ae44fb4007800e18e436186452a9211543af8797096212d42d298108963069400386c30d8a06dc25d8119096112ee00384551b921574a9f863f0ebe1e5c35b85250f1a014409e81dd1da912d6c34858c8963121c32384e31faa5eda22ac007036211540d2800f0a1a39b4746818f1ca9115600384551e9e06c4243953f013a00ecaa4850d0a9e06dc26d84a51dba3d847468e331e8203940fe8d3d029612c222ac1a5000e1714507848b312e4e8c31f84cb2a3206dc0dc8efd1d8a3aac7368e33313a20e2003c1b1000d0fc61aa911a874b04f4260431d9af20b941748ff481a741949ce8de5213902de8b7908320960e948be4007834a001c05b8dc8800f06e400380b72d22057406942819972177467341779a821f6c84e813311e6040c81640d3800e122c05b963b01a65a4207bc5ab2845034e0b4850d07e212949918280816f06e405b40c1a59e627c5bd40b7834a030405b80070e52136c88240c1816e05dc0db8051000e1cbc394855f0e12122c07b81dd04a60c747d380c104f20224069951f235e47748b083850b950c868d2905b06aa44ca18ec0b701ee094c00387292325094e075964c81ef02dc0bb81b700a2001c39787290abe122c26d80f6816f05dc2938525000e1ca42528253016e441c87e8f9306423fa205bc25302ee149c0db8525000e1cbc394855f091602da0cac42308da115a05bc4bb094a014407b84bd16de341405b831f063a17da05bcf7500ae07cc98187f1267e1a4c236900b016e3f0a07bc0f7011209e425d819484a712940bb813d036e147c00387230e5e1ca4380870904a6428c871903721d23e4c747808f01fa053413380e32cf61b243dd87b7106a1f9c1d58f7b02e20d3486583bd2cc1094e00381770a4e06dc28f855f0e021d6c394872f16de1294391848b1f4e50fc364919303e61fc43f9933f08aa12d41298f750d2601343d7846d23e11a4e85d967b1f8d1306a04966084a71c8ca1f82530d9112d613390e688ab4e8c10880d32675094e394872f1f4e11540ca86c104a6548222ac7290e5e09e40ca4177834a05da05bc7ef0fe24d2499f80b687e3408428683f121c63e4c07181ee87e30fc48418fad215a03840c743f181ca11541f881f288ab0394814906d1efe1fe4b3d43f18fde1f6c47981330d26040c7b641778372001c394850d02ee136c1404177800e1cbc0db902103721ca42f885410a1a1294ad5858b07e2163c2d582810eb612ec0f2817703de102422a81f513c63e6c3288d6b00b6366a22ac7ef0fe21f6c99f84552d461a4c7ed44559ef223cc7bf43f1800e06e4394850d03ce1d6c140cfa7213a44140c790c083df40dc7c990a3096a41d202dc5932769001e003988100b505de25d94d903de22e2060cfa70329016e0dc8177000e016c06081b703620fc48824177837203040d281b11f4e0a02060cdc9000f06c4060855d02ee14942938007220a136c882953f094a12f426090f11f26442488390fd21ee3fa426784551b7113063ad9104896301343d5806b10b621bc26040078962001c26d47cd9fa247f48f9901d1c1e02343e680cc800f1574258953f018212940bb85270a4a001c3ad8d04800f06dc25e8f750a4e157c0038fd120ce47f48f9814b009a11b4a1e8257063a0c7c8b48be9203920ee49a87f9a67e5192003c4bd036e12940d280068983108ca988456800f3dd4293800702962dbc8168e351ef2416482e8e5b126a108c10687bb207e2174ae5400784d2149c69e80e50abe513c69e90bb1f8e47a449a89cf0f76) (ReplayFast.packedGroup 6 0x3ca27a0c39f17510b061608c7c9e7f16bc8754463a6ea1cdcc4a84629dfb0a4c33288ef2062192a76cd1c90a2a423a74ed13f1fed01f603f807c9d1f0564ab54e8d829e408a736c1690ac5396e2d48ac5269e1e6a72ac21d0cb60ad2726d377257d39169838cc89c6b41342db4df7a552188c6fb4b698a862da2719c5f92f0a4aec7d74207914e081a6f2d1612dbe456a6e4c31b08a907e6276859103f137169f2891e9b7b56d46554db98a22145c84643f187e245ba2e7c64f0b9d36c627684eb190536be5a38c8f073e2e8a3dcc31b15e1167e3dc85a10b3e31c26d4c5bf0cf2271a6cdcb4b174e0e7c6564d978ce217e43454d938d9a5e126bcc65f254935ae0c8829e981b320c6068c9e9ad32e9c642816d19592bfe57f8afc9acf0c6c5794affab062bfa6a8c4950926307a6a2c40d1741350e2ff9486869716fc1a5430f8b7a616a14bc297061d35060ad956a91ef13a447b46f38de61bdc66748b39166364a5eec40d174d08de6b3823717b934f67ef8cd691ef1d0c19e86df11ed2f4e5e98d449a370e4c41f4d05a37a46ec2899088843f0cf410f4d01ab4a2382180c5bd06010e4e19d839299ef125495097d88943128424f8a530061339e2c7840918a30644aec90f2982b472c8488513239906ce36d81b288cb194c23245d988a217625ebc6d925292f5637d833f11e12f2640b8cb6973b0feca604917a62a245c4fb418d8d861adc0c6421184224cea0c6c6c5031a5eaa005c0df00151536688854d1a3d2e4e7b9907320692dfe12e826722892dee51080db1fd12de604e843327992dbe6ce8cc130f233425b5d24126560b4a5b4cd150a923442304d895264618242724085810a5b425add72331ae09f439b473b8e763242596cd1b22092c1635886b70e6d0a6e04780951ed502b614d80ac95d7194467b4027a2920b0c01396e682175dd408595da95cb0e1c7404acf941e54fa2acc51108de1562566c44b0892021cb0f4ac986a6527a55fc26b2a5d2aa655491291f7245d224dc14503e5024e24d84da8123024c04888da95532aa47d482ad22292aa615582a71f31295e36b86d50db22daa507c48108f610c2187c24b061d278e138820a92eb5d446e24947966a2b9457582371661241e6598c870876318245cc5bd0e860cf4ba0921c90bb2a5454e843b152121163a18a568f131e24641854d193d20e6a8b95508ff30aa486347cd9aa2352c2a485431ad11e262a48543191d1d8e3d293f28e772a541f58c0a85ef0ebc17b471793f61b06ae88ac08d670a440184693a9464f62344c0dd28cd1856968950e8c232d2c1f68a988bf7150c8ff45f7997630441f48b4c8bd7105c80d44b1896233422e5cba92dee30422a7ccd1175e0e7c5a9453f99b2303c5d382371959148e134826104b6443a265cbc90b422faa258d86d191912762ca84eb2855120e3cd8dbc88bb058c241856a874b027423a846d1e7d0b065d0839f1689029e1608589014d0bce6468cc10876319a053c2c10ebe029c31f8de30b160bca1b2c57b14e50b06053864506ca001c2a082c10b4a153a160c1050b0e0b021b2c007196e001c22e40a7800e029c65b42b989d64c82053c36507fa029a0f7c78f2705029e1b280a703de0fe41d241ef86ca0fe4053879706ca127420b855f0e0215740be93f70d6a0ae40f7449d865e029a0f7c1ef1b850d961b2849d014e10141d2449d814e0d941d2800707fe12c422ec3e508ba32321d2d7bf065d0d960038c8d074a162424e8365074a001c2018cab16a61b7c8a98bae893b001c60b43d1881a2eba1d2c007191a0f940038cd30dae0d9460b8aa9175d0d960038cd4814f029c0038cb6814f0e941fe83a5014e001c1b2849d19190d9638084f30b4a5fbc1b283d08983106ca4843a5874a001c64643a5874a1624053800707ca5efc60b8cab18f62bf45d797c3108a4dca1d2c007191a029c24e83a5097305fc7b143a589e6029c2d587470e021574203817f0a9e06e4bf392171f6e0d94394853f074a3622258d7bf15fa334c60b8b530b0e319c32e8975175d127600383e508bb334c65595cd07a75f0c63d43bb8eaa4de43a9434b8e7e1bc49f79306864348449734301a70a195c722891285ef0eb404442c9a5a21d4c48592eb24222402053d8d9014e001c2a082c90b120bce0038c8d000e33543708701000e32ac5ad8c67253e3302164ccd5058332346698cb718f6319c36b859b2819034e36b84eb292636ba053c5870b16001c1f28cd3191a32ac27580a718f65704a4440a7814e16542d08d30814f36a42c98d428083196c1dd400780821d7c00384b11e9d010600384b10c8a18e404e843330d201040d2980d0b1901063cb8f4e800f01043af80070082101405387010dc2157430a80d303df013c1e940d3800e010420280a70aba1c0430a858b0c221d14344832f05be12c428681ef0a4a034a0f7c00700821014053855d0e021b8415c858b065e06940f742b98c2a03c438b983c83df162420183fd0e8a07ac918851f0ec61b249ba82f3274e128a0bdc49d01ad05de2f58bd6814f1854a1d930f0ad501060bb84b1000e07bc02780e9014e0bf418082f92f7e1e5c00381b1034a06dc0dc858d0b4e4b049188f970a5205742938f7500825184b9e951d0981029e00380e9065e035c164802902f6029cbac92c1096907be0bb84b103de)) (q (ReplayFast.packedGroup 6 0xf6e4ee80eb1da907f604e803b1e2239847d48de11d323b2c75984730552012c8f040ff81fe0054afa809d1e9e1cac6f481b71e1a0b2c7a593a51d4504661658fc5013903fe0da8015823207f404e8e8908e63f2c70b80ff002a1c2435b86b116b606946928e8512c64ee471c411982321cac0fe80ff0346027421986470c72069416c8ff11d2507f607f80150346027436285c502321cac0fe82250ebe3fc4c6b837f1bb6162c7cc916706220bccb0494c52ada0f9c42e4311813a378474c89db1e3107f608c872b01fe005435b85c50b921ac40d281fd01ea09ec3cb8b5b066a3494af689630bea0c445188c971936534c4af85af1e790c4631f864703b2511a0fec01501fe04640d2872b0346191c31c82d91fe2068c6ed86470c720b6405186c50f2e0c4425281fd1eba44ac1ed84192a062742188c5c90b8e16347cc818283fb02747888e231bc23a6478c8505088503fe07f822503fa3fc400a858b037654fc04393230d8a49520fec0ff0b16171400a86b70d621d7c41c873081ff005407f81bb0986136c00a40ff802a36d404e84330d6e171435881b901fe3924c4698dd26d62d6c15184db094a34d40fe8fcb31a263946aa41fd8146027401d84331d063cec3d592450fa2631c6e780a11ba503fe0dc80ff002a36d404e81190e560f3c26d84a506223a2472b8fcb1d163754239967b03fa10f2188c4a50e56027421983110b46638c0fe83950b5e399c6f589cf1a6a3a0a1cac09d1c5e3d5c73483951bd90c46252872b0c8e1b142e285c906220f8c484834d06d257b49b58d35013a00ec7418f3b0f564cfc44d80bb139e396244dc09d0866375cc638dcf1bce27546f743cf814639d40718dd4872b141470240ff81fe06ec38483950ebe39721cac0ff0376005435b863f02320e541e780f504f61e5c3c6833707fe3f447e643cf8e121adc3cb839b079e24241ff97c117910f3e1fc947d17910e6e70e809c872b005407f81bb02321cac1cd80a31b6a027401d839501ea6234c6e925b26d6293c79d95b087371c247cf809c872b03fc0dd81190e12027431f86470d8a17142e4831107c624241ff95ed061a2f2470e43118efe1e5a08cc0150d6e1714358873113f24f9a07fc01509863fba00ac0ff013a10cc3228639023258647a7872b072a09ec0d184cd0622089419b806d00290e567a796190af60e54786809d0866191432386390346133416c8de91fe2376c155885c872b027421986450c723f1a08cc0ff013a10cc32286390346133448340ff81fe09ec2e4839503762b5408c86c506fe3c3432383e129ca0e6c1e7815b24a90f3e362837f0c8e0f8476b8fdc872b0e547a7961901fe09ec3af81b91bd2226c1e783ff11cd226ec46872b31ba4dac13d8f451b6a027401d800f1c7a1eac99f855b05460f3e3cb832f2e2e1dfc1e7455bac7e39921cac0ff04f61c2432386c50b923f9c1f0889b03762b541bf85f7023308944f340ff9e9e1cac04e84330c8e1b142e285c70ab6586480f83e1037603fc08c82771fe2089406192ed0f2e163401e85a511f9046639598dd2c363c345148f451b6a027401d86470c720b547ae858b29c63e0c9818e8681ff3d3c2ad901f03761b14361811901fe0e547f882252fba1e5a1cac55b0d861b1408c8f4f203e06ec07f8f0d0c8e0f84b0c85c50b923d743c781e52bda0e52791d2cf1e45407eb0c809d0866191431c875f0f2e16a425a455b9e9e1cac5148f4531ba293cb0d855a9fe31724a744fef920e02727f3c09d0866191431c9869120d28a60518e869213191c31c8c3f121127b604e89ed141210ec5144f3b9e7602727f2c1a3099a58227efc6470d8a0f847dcd4e51e193ea673f81531e213e7e7448e172c26395a7aec6c506fe191c31c82d529c93b5e4c5895d07d2278272ec09d319a3d7244dc09d1e22388cb098e608ab736d4384809d00764c04ad8889b1d123f2c2ad4e1d9dae397470e4e959f5262cc1308e949e433c847cf4e279f72389c7444fd58b9257a41ff94209e8b02742398f449fa301bc1d84db5a6b236d27e6c6b70d7a239cb108b389f97027421995549f8f1d7c25a4fc59cde39fc6ea93a51d1512ce26184b29f8738a45824fb982aa054c73d4fa9b1663b1a7cfce89029238e271ec04b009238f2748c26104b63a427ccc07300da1392161c2c32b4d3e5ec6a989d15390e5631f864703c60e52720ce411cf6051c71c4e41828a05447204f93aaca54d4aa54f8fb0e631f27c3d4b91f0d38ce3668e329f07012c0238ff2933f267c1c38f8296d314c4af5454d96d215325bfcb7f21cd3dce079925a936345544d890949e7711b42398f3a800f001c0014e9d9ee63a7238ac6e92b361c52499c25f12653e1606f90408583366c7a0859305813e0e1c8914a87e33d24af1431d863a45f48a282ef1ff502de05b83f120953e062f198be9eeb0e1c38796749e8332e47a08b4c9ee70b947ba4f3fa3823cfc8e14b939ee62e4a1d4c14707513dfea848cd08aab155429a43a9870e0ea27bec0eb24b52e4e8398b930292407a725ce4b240211d48f54221855208820bdd0ff0e1e440a040c5df02f61334040939e9ef700dc01c903882f705ec2664e4b88e611dc8f7455f8abe157404449299252392a7bcc04b008e3fba3fccf8f0ff243527bac2e91fdd3db637a962e9dfb089477e4f698522) (q (ReplayFast.packedGroup 6 0x28c1b98e3d2c7a048c394936b1c8200540da81190702191c362819f07c207f46ab84a529ca027478c8de11cc211d44e741fd802a0e047ef41838012060c0028d570b16028c004800502461ca400a81831aae130c89594d10596387c362837d0885060e0c1858b0306028c004801529a21b141be8647225623747dc418380121b1400a809d01465344168412380121db4051c0a3000a0054396872f2bea06d416580fe814700242e480150d8a028c1bf8ad50b8a57b431c86b1000a1cb413d872f02d2027421986b70c8a048caee84cd007e05a488b85c5311e272a091c0150c721ac4002872d0eca00242e486c501460dfc56a8183024639b20c1c01500e60e52051c0090146001207fc09d1e3a3d846f893a51d55028e0b493d8801303fc00a80050e12191c31c800909860f3c16c81fd03061ca4051834d2dfe586c69a83a51e0a08cc78283a52c360f3c04e803b0b8a12cc9408ec71df23774c5783da8967171473a8dd531ca0f6e1558a9e8467027401d8e7f25023b92051c00503061ca400a86470c7203fc00484c305b21b142e482331bb60c441ed819f07c2028a1edc0ff0b1603fc00484c3002a07f400281830e521724323863905b208cc70f8ddb062253944ae912a830700540fe86470c7203fc00484c305b21adc36285c90d621d94399942106f20f6c0cf818287b71b141bc86390c8e0b6470f8925150507f600a86470c7203fc00484c305b20014396872f03f9002607f8015013a10cc36283db096600241bd44b387b603fc5bc84b3018a3fc2259c015013a10cc362800906fd0f6e07f8b790b920f6c062823287b70f6c31c801501fe191c16a84b51c3e162c25944b5813a10cc00444b3800a3d3c394801501fe2de432386c503460f84221c5c516a653945a88f1887b7191c31c8015187e0b54002872d0d621d9407f8b790d8a068c0c1c3e129ca3c7207fc4db000a03fc00a872d0e521c2404e803b08661724514962b030608941b281b51d0e0e6c1ed823324d60d34b0d8ef3250226a44e1843b13350f6e6ed8ebb06210e6e42e809c86cb089404e86c50b920dec1198b768307001407f8729013a10ccb158a29002a1cb4384803b0d6e1b0c32386c50c7217243588183033e06d42c682d92f564dec1b2823324d608bc1a681292c363c14038944b1c824c0441b83ab1de50d9636286470c720b641f083791bb653941884183802a1b1400280ff0e5a0dec35b86c30b92171c358858d06ca08cc1189389248202f49c081831fba1494bd54365800a03fc00a872d013a1b14168c37b16ed048e2c68015072a0d940dd40ff82461adc35882d10e6657d40da80fe85a3048c00a86390d621d94002872f013a191c36286390b92067c1f081b505b250841bc94e51d323b2c6f082a910b9048e09180050d6e1ac43998f4f090e18e400a864718860b421cac5c90b8e16340c181ba85a30b640fecff101fd048e00a8005013a1b14397837b03fa2dda08fc00305e500560db81b9034a001400a80a7090e1d6c08f4015813a10cc3228639000a0054053800330d20bcc04e401582461adc358801531b21cca0fec5c505a1048e00287291e9d047e35b86bd0ac626040ae8b3881ff191c31c82d7013a10cc7cb4015800a005424380a71cd90056002872d1e9d001600a819f0009005600a80ff160a1b141bd95e91c3e171408f8e291c9212cc03888392256162c323863905aa3d74c5a8a82823f005407f8b050d8a0decaf48e1f000a027421986450c723f9207fc1a5000b005458286470d8a18e42e280ff07c200147148e49096609cc13c883905b207f41bc80a38b165392002c015160a047c0028a191d0e0a8c6f48e2701462a142ad411f8c8e03fc00a8e27160a18e42e48a291e1a001416c8de928423a1c7328ea3011e0ab4ad14005836a001207fc1b7000b005458280ff000a12cc0dd4005824600545828a19002a2c14362837b2bd2387c71387090546001470b8fcb1cf6409473740059e8a027401d80a31c56399475180fd023e1f543e88801000a098c7794005800a1eaa091cf45002a2c14362837b2bd2387c5148e95072a3a2470b8e571f96048a1caca291c5659a473240ff802a2c1435886b70e6a027432386c50c721d7c07f8e291c9212cc12b827926360b5c1e7839b072a3a2470b8e571f962974239812392c2048a1cacb050b8a20e425286470c7238a413c8e4905ae1b1498d86b10d6e1cd41ed83950c8e1b1420397e50f2d0f6e2dd85af1b9638b477b8ea5139237aa1cdc0150d621adc39a8b050d8a4c6c384839b080e1e5ca508bc881ff1ac435b80150e6a1d7c582809d0866191431c84b50ada06e47ea80ff14320a8c6f48e87014638ac9968e6481ff00546f48e871c5639947518ef32c623b4c3ea87bd262d005600a819f01fe0054afa809d007606d40db82cb07b61cacc6b81191bb60f3c79a85a3250a17d479086191d06110a2d1c01501fe06dc0da95f505960f6c39598d71bb6046479a83cf0b8a172409495ed11363c842d1489b8d6e1b0c02895eb1daa34d42aa45a3813a00ec2fa8e3d0c32110e79d930287b7005407f81b52bea06dc16586470d8a0f840b086b70c721ac439887651c9263741e78edd03fa3b14748844307b604a4a7244438096027401d805100aa3c8479d93031cae375421491e0887b304454d83eb1975) (ReplayFast.packedGroup 6 0xc6c78442c3938a26d44d58a651339040608090610a0a47fa076c0ed058525a60539844916b22d4af6873692cf1a143c3496380c607d247bc09501f61fbc3f893490fb61f9c3e889fb11e605c45fe95230df623da4b0d24b04124a1cbcc495f878248ca098c103072204c24abc2e91049233e1c888cf2ca52506245808904fe36da497cff507163f6a42ec26f10b9243eaa0848908f636ea3c1cf8711e51d9639e8d788c6301449ca43fb990e0fec3188c870bba32e437e878f0dc2162c2c785a90bba32e46528c61253e32ca318cc870bba32e43c7858b0dfa5b0437093c528d2508c26d8637081260fc3b283e5080a0cbc5e492270c62312c611843b230118c63c18631008232ca318cb83167a0bc456f43fb8bba32e43c7841b121d0f3e1fd86650526141c1a094792e0a18c41e78229243d24263329680920f1c0426a490581ba135a46ac4f3223e4b0230ecc5b18d20a042c48c5d0c3a164462f461d98ba0a0446a89050c3a318a47ec40d067e16f436d88f1123e4aca46ecc5d18b631842cc8c6691ab150c9c34639845218e245cd4cd26211c5633e87148c5318a445393c284671bac11948b38b7a17fc46a489baa565502435c6511cd52176a8f92f290734be40f09422906f398ca6447b38ce24b5a359c2950d651e1660783eb15311db61f68aa68ebf30247ac8c128e67141cb87471b8a8e332a208c6f50cfa1042364cbdd181d1b1637a8bee8d8735a460746bd8b7e52c43d946b7ae322e9a358d5b3174d1a5e1fa8e068cf3167471d464baf0a1b5c64246478ce63722322c5f3257118fe37a8b9e8c731c0479484b2882310449e846298b7e19e431a461997a234ec11f8b148beb34146dc8ed88bcf1bdc2ec45c98dae1b546ac45c79166311210dc5bf051a086a002c0051d1d17160028d408b77001499542bb800a0aea2d1c0052bb5042e002810a8abf0014ab542bf800a0afa15ec0050579027e002809e8ab7001479b4503800a4d7a15bc005056d13860028eb689ab00146c440a9800a02a2266c0052fe512d600292428967001470142f5800a0bd208ac0050229127e002969686c300141b04371800a0dc2231c005144d110e002956887c30014a9b43db800a1c6a1ebc0052a4d0f3e00283d6821b001408643a5800a49921cdc0050c950e5600286c887031684270937c86fb3e3c5d0437399225ffc63f436595c62e649708ae8864b4aacc3143158846115a188c6972f090bce57a8411174d0b4643596ac859700a4017849f1a450a5e48d8b2484bf0cbcb828692846716fc2fc821e844b14148f641fd9ace2a5a0c6c47f263d060e5cf8aed258a31920bbc6dd1171048e24884d4823f02bc5bd411981b625ca088c683052d041636d8bca81ff0b4c08840a38ca64f4a04ec15314190116bfe862925a9005632f8502801f1b6c993400981ea121c79740058012162c00784db000a17145b78f4a8013005400285c500110056002879a801f0014773400996de6122002c015001e01540298051000a1b142e281ab00121cb439481b106f64e2470f896912d6255c56b89f525390026002800f03561adc31f86470d8a18e4358804500121d940cc81af07c2262c04e837b0e664e241c08e491c3e4e6c4b4895712da24bc4a0833f08161b541f58b94813b191c00486c5000a06641f08015001e06ac037805300a201c403986b70c7e1b0c3c28105276e143450081cf27660ec4967834d1c4a3b3472340458012005432386c5000a06641f08045035e003c036804f00e20cd419b8df11c220b7c1518be8802b003c038809d1f8600140d8809d035e06ac0078073002a259c920409d801e027452c8b04813b003c02a8051000a0c940d78b7913da28c432381b10d8a06641f081ab00de014c038863f039e4ecc92a8ff1044a16342d48f2302090056362800f00e21724117806f24a9003e002801501e659640028015001207c4384809d0c7e1ac48958199035606bc7d9800f1a6a5adc9ee818d1e7604143c88f571e2a3c9c7178e690782141407e9687186a39346144015801244ac00280150d6e18fc36186470d8a171c0cc81ab035e2de40228cf501460dec1c08fb3001e60f4197808704de4e0418a81c502ed028e00280090c721ac43968765001e06342c64045800a06bc5bc81ab0c8e1b1431c82d9008a0dec786836529c90116323863905b21cb43978ff101fd005600486c5002a00140d5837b035e2de404e8b052bd22dda00ac0050d6206640d581af16f2005413d800f031a1634112983c802b001400a81af001244ac36186b10356066439586b70c8e1b1435e86390b8a0b647f88ddb06fe0c44a728f9d0b12041400780450146118c29a40a396e62a2c1f385e6808b02747af8ded274a3a9a00ac6b70d62001400486390eca1b0c3628199035606bc5bc858d2f56003e35b86bd039a072459c400983620016002800900da5964051800502461ca4004805303fa01541d2804500a23a1c04e803b001e39049814009800a060c0b180a300120054362819f036a04641bc8d4f04ea622c76a8e9b01d2157c08f41fd83fa09ac12f8eae83fb3be412e8ec2823f2de40028123044a027408f87968233060c0028015001206d432386c5033e0f840918729013a17141c081190b16355c7a58f0d03fa0bcc1cd83e72ad907f6b04809c8233060c00292850012)))) (q (q (ReplayFast.packedGroup 6 0x91c3ff824f02c20d34a6581b5124905860b080330761093e01993c8848f4d243f780b70482438a0d4c0b721c6382c9a487ef01ba06a4120d883209506a605b90e31c164d243f780dd03520db40e1d6f522dd06a60d49083071645bc0e0c161251906a605b90e302ae4a340ced16f02a207ca0cbd145016e438c70593490fde03740f980b721c6382c3e388091c1a446c019806502960544120904b22de080c1b6823081a30514a6d40b781a2420c05b9199038607340e790ad1ff645f404a819d228a0e440cb87c70f8a1f7c3f48b892096257c0d49178832f034484180b7233207340e190ad039e45f40cb819d228a07048cb8ffb05de27ec06c9659232507061c88ffb05de14340a485150262462c3f187e1101a1f244fd8061048e464c2ea96de833b014c01981ff032e034484181c1232e14548c5847b2325065e8c980d1210602dc8cc81c3215a040c0cb919700ee1f8443487c9039a3fec04a8049006606742358489090211ec8c2918b0076108c18a87a10baa0a84101824f05be5324518419d816e466407980d12106070c8568103032e465c03b87dd09ba129459c419781a2420c05b9199039e45f40e68ffb0066059c0e0919301e6065a05bc033016e465c0b3819d13f109b68b49192833b02dc8cb80d1210600cc0ce85172316015423e81fe833b02dc8cb819d0383121c8c9419d806607fc068908300aa462c267819d0fc223cca99419d8f9221a4b378e0f033a3eb20cbd53d0112451418582ef128502de0689083016e42b48c980f30a26040c03b87dd0fd22ce40d784a51f5a28a40e58ffb03562a2c26e40b781a2420c0df8ffb016e0184034819702be0594825916f16fe27041358eb92316466c104954e816f03448418513016e45bc0b28197832607048be81bf1ff6034484185130a82163c019904b01f6464c0798a8b011254f4318914506160bbc4a640b7838245f40689083070e0ea4a028193095100ce01980d1032d00ce4b9917d0f06412c139919704da42b4019839904ae26ec8cc81d5210602dc07d82791eea466a4ddc26d215a09cc8718033232e055412b807f0b5e26ec4f681d11ff603740fd87f5148246148c984df897a137a4f6c273232e438c2d7897300660e645b18ba892e71e0c825803304e6465c0aa826d215a07040e981db03ae438c84191991ff6144c2d780dd26864eea3c1c26d149d10961a6878284e709b4856827313d9065e841826d215a00cc1cc81c10326065c5b1904b12e645e2139c26d215a020c0438273210606640cf90e320962864c42426d806609b421290e301a2420c0d58a84884b2ba4252803302a22a7c2128fac953f09b40198a9f210606d4542c083010e412c2b593810a1a029c5428ecc953f09b4139ca9f0a4e4e02136cae9094a00cc8cb815504da420c13980d121c61096b6a893484db2ba42528033232e2b7c871826d267e24d4139c4251f5909b60198ae9094a2b7c87181030092055412b87dd11f22b94740919922fa0e2c0f191451ff609cc13680dd2336446c23b80390f552b7e081815516721f740998ae50a262b7a59cd33f0fd206bc7d696a31ff6072c5144adf95be45f2514d17d01a2420c0478a2895d301fc04384dd232528a64af8a2895bf073c8cc4a9fa326021c03f84e523262a7c87180871ba12a7e2128fad006a12948c5804d0066095c0a880e1232612f48c2846d139e42b40cf91372095109626191928067464c01980872a7d08160cd90ac833b464c7289184806745bc13f919b006611d42389193230a5b148c5403384ae45bc13f807f010e020c75f9145009609dc88d8039153e438c7d680e100664c0c8718067028a054c0a59083232e412c0f081d303ba041c8cc90ad2bd60dd47fd850d23160a8457484cf05f61162019ca9f21c63eb40708277223600e403f808701063afc8a28205009609fc8cd82571dc245f40198ffb033a420c0ef81d1233242b45929197084a2ce40a5904b12b6461457487bb0ffe2b7c9d8442588ea11c48c2918b084a149cb324b3981c245140259302964b054c23b85af2b61067612b807f010e020c75f827f04ee446c8a2820500722a7c8718fad22fa00cc7fd80e1233605141c8819d232e58343f0813702622c1628990ad03b246620cec14522fa3eb4070827f233601fc04380831d7e451413b8257033a412c50c81f2833b446c01c804b1dc2256c8c2847526021eac3f087fd02624ec4856819d12492ba67d6964115bf06dc492403381c24514025919b011a0bbcb2987c7101255c412183910baa0a848418033232e2b5e0a9971e953f06c4068908304ee446c03f808701063afc8a291790356412c43e81af12492a2e825846b090e120423d9197230a42c48c5814f0846133c28884532a0e219a542c35322f103460e381c51ff606ac825815922fa06f40e490ad233203f404a8201036245e41e081710fd61fb43e987c91c2a45bc06884cf2326496c8c540d1812a535c068805f05de5dfc8a2834d2ce129961798cb094bb147c1b84a5989124e8a527c19f215928c60d78fac945306c48bc4a27b1062866a2887ee941b03744fcd19322d23fea4fac1690e5e5a424f6c1a31f59279e13f8ebc93b74334aad49d5a35653b47fe49c98b5e46a24b6c3f912da05f4aaf497386a652ea1a4c34903024f8a4b6c0c507f20a4ca75496b850a) (q (ReplayFast.packedGroup 6 0x2ec7eb8bfd0faa200401b814500aa403c0298ff500de01c402b82591bfa4c047b5901708da5b2c80540bb869a01447ed814502c23ffc02a900f00a63fd4011807306da3fb40ce81b51ed60ab46fe86050ffe11b43dd900b2d2a02ea0cec1b5144105860298051125e25e209bc25b13ae00ca089c50513ea4062068c37b0d762174a0a911c8097012c9eb40b7897a136a059d56729ad02763f287db113a1fbc4b181ac806702dc87180b31ff6044c8418033232e04dc7d680e12326034485681d9233216bc289816112e212f48c284730139058601991970226420c0598ffb01a242b40ec91990a2602dc87185af026e3eb407081a9231503460598ffb232602dc87181371f5a0384068933f0066465c0899083028a040c49a84a512e2462c5439636826f208c8c940d18226420c05b90e30fba058406888f30426081482540d18fba06748be8113210603441c8914502c200cc8cb80b31ff63b8428a918b2c3a0c0c184919307ae25c2068c033232e02dc8718113210605140598ffb01a22c1409b419d8066465c089908301663fec05b90e303ae078c85688f92331058605b90e31f5a03843f881130936420a019d193016e438c089908301663fec019916902c605a4825916f01f605848be801b0fba1f6c3e887ef171662140ce917882c3412c0598ffb016e438c0eb81e3215a46640b08971094a130c41d8fac82c3044c84180b721c600cc8c5851711e63b343ee834d06a60d5499f91792236058411a419d83723eb2089c0b31ff600cc089904b02ae09b48cb9193033a02cc7fd81df233202dc87185af0226412c0ab804f006603ac044846b08f6462c0dbc5110139067605b90e30226412c07081b51f59044e0598ffb03be466405b90e3022606740db91970b5e07da0dbc0b721c600cc0ae8a0c833b044c05b988321c5044e05b90e30296046c0598ffb03be46640e890ad0fe21fcc3e888990142044c8cb90b10b5e50142ac918b2cfe129426496031f59044e0598ffb0066057413640b3822642b40d280b721c6044c85680b303a6420c0ce80dd033e412c07d9193090e06dc0b48a26836f45e405b90e301ba2b248b740b3822642b40cf8113215a06dc84181d5233245f40bf80b721c6037482581c30fde1fc49a4933f034a068c7d6808d299202ccb2982df124a45144948839207506de05b90e3028a03740f987ef0fb604bc0ce8113215a00cc0cf904b01f6527c5c4834d27162d8a0cec113215a02dc87180dd232e054c0ce919903aa420c0db850d033e412c54388f2836f044c85680b721c6068c7d6808d033a46640ed917d03aa420c2bd919702a603740cf81a5209645e407d88cf104a527c8a282df06ae16b488d92f92075067605b90e3232e054c2d78fc10fe622643f8933f0fde4d2408990ad01ba3b7c76d919303463eb404680b50166497cb378661050a19fc267923d231611cc23d81ad0a1a144c233908302fe20e43c84113836e420c05b90e3028a037412080b7036e420c871814501ba07cc08981b72106040c04a8171051a2b04105834d016e438c0a281e5081208f406e80470fde1fc43f987f526921f6c3fe8835019a084c068867f0df613b419f82030df619fc8b7883106da067401c911a840702dc871814505be00cc76f8edb136e4514953824d2a3e206c101911b1d7223c411186cf0755082e05b90e3036e420c0a280dd048200cc11e80b721c607940db908327f645bc08982470cfe040c204809501ba2b040b88495051a0b7c05b90e300663b7c76d87d7136e4514953820b2a3e206488d883d076a4dcc32682af07ca0d4416a8a82848f02dc87181b72106051434442418fd2599a0dbc23d016e438c7708107036e054c0a8919722de5a1452e95ba836f07940f09199047a041c77092850a0e06dc0da8fad048254341b195bb124a118c67e8118848308f40da8fad036e4a140f281e12332041c0ab80b721c63b848b796f50d121fc4267933f231604fcb20852d0a6616ec49241e5816e08f40b580c903d60794089917d05de451416f80332bd616ac126829d018108f605b90e301ba412c8c1904b016e438c0a58689016e438c82580dd3106044c33f904b016e438c050814b02d65dfc11e908301fa02540648edb0fde1fc43f3933f02e205cc2758241081207ac2c791932cae42c4728935d1f5a229449a8f552c81090605b8095209603f43f787e702e612540898171051a1fc499f867f047a420c8718edf1db645f40f09199099e464c8c58d1d1f5a24d4b2086612536562211ed04b01fa02dc871814b006e05ac089809501ba011c0648edb025e0794204823d0fde1fc43fa93490fb61f9c3e880cd042603440b8867f0df623dc19f819d051a3854418423da096070e05b90e301ba620a0cec50d047608f498087a108d6113c21084612315058615182cd2c823eb2089c0b721c6382c0899083028a4d243f7956e8227058405b90e31c164d243f78ee1038606740f09199048e45bc4c38113232e054c1204113820e1ab408996850729091e9a487ef016e5bd487142418b5e3f020cec1c302c202dc8718e0b26921fbc0b580dd019207ac0ce8b69020e3b844c395bb0a5627941ca41c3816e438c70593490fde037412041a988de02720cbc38b01a1058605b90e31c164d243f781c3016e438c06e8e0b032e45140d4911b0f8e) (ReplayFast.packedGroup 6 0x19c42c7806d00e2267432982eb080a16241908357062e0cd4c12979b11a606a44c74321892202bc0d181af095e5d34438840906410d5e3a28efd13150bae0368071066e19c4029804f06ae24c41fe85892f3624eca81892d01463fe4175914086af19c44c583fd0b125e6c4da950312920a1405143538f1e32e45b68a6f0b5216ac5238a33140623fc2c589f286a304042c78a750f2e2db453885a9149616ac5028a37092a1bdc2ec85f314d50d2e037806d00e201cc5088e3b147d0c3e5b689ca8203268c080830f00aa01441a5835306a2165c1b785bf06ae14dc5118a370b0e05fc7048a0918ba57644c686d70cba4ef420e890b2b4a25321abc3530b2e0e0c1d5435182020d2c187835306a20d5c1c1c0030d5e26d21abc05523ea013c8098051213214dc8ff81490a2a288c2a8817f21790d460378073148a1abc2b1835123fd0d4e51e8b6d14aa16fc530858702fe382464389f12bb2264436b865d277a107448595a5129d0d2e1a5859313790d2e0808b6d00de01544de834b23fe47d402d8dcd14260f5c902434b82020d2c02a80510a8214dc4d6434b80aa014484c850d0696000c55591f4869726f4276850d16da5f64451888f14da114437b83510a31040618789a302020d2c1a983570c2a26f21abc59d14c6143403780730ac617ec50f4353861e04041a589a306a6298c51c85930c62150450f86d72f3e29da1a9c30f02020d2c4d1835330ea28ba1a9c101061e268c1a585a100de015402980730c624b442b58dcd0e0217b450084e724361bd4378897e8697268c50e8a7b14c258bc37a898282030c3c1a58a4b134628740808a60869701bc039834b06a618c42118a0a86a70d2c64389a300de01540288073143e28242b1859b23fe426428a91f48697268c03780730dae0d5c0808a4d06a6166c1a58a230ac617ea1a5c06f00aa014c31887011b9a1cb450085ed240a139c521834b07ae25ec8ac8383234d0406037802300e6161c22281010c62108e539856a820304042cd859714710406039806f0ac601540278051020206ac0cf81e686af268cb318a63147a29cc51292bf123a1e949f9858713e10c3e187835687af014c2eb915c87ab1bfca7c43ab945e1abc522436f96da28ac3578a4286af013c02a806f00da014c0388073134627a45b6878f29ba272c4ec89d10bf236148fb84cf20290c3e18789a286a70154028806f00e615ac29b859b23fe0d4c50d854914110d4ea02854314650c3e02a8051061e150429b89bd1356150c4d64351945e150c50a430f8ece1e644de89ab0b36016c8ff89b514e62602184c59326b90c0e37e878f29350bb61978d0f00650b3e249862883af538c0e581d703750b365d88b9f17465f3c5d542af91ae1d4a150c5071e620e52139c66705220e6a0d9c5f3036509b6333839b052a3da212dc28707d6245c1e4424f8daa3222123c6fb03f109067bf823d865e00ca105c17d03d1080e5a48ba5073e327a0fbc3d52d05073e2fb858703ee080c64884db039e334c63f867118d6194c3a18e5b16020a341878cc4839f07dcc6482030ada31fc2cd817f0f2e430490383c123ba07840f181cf213a405c8828ac11fa6107c3f682df0f9227ea101cc1b03ef07dc1f48c17040607dc1f48c090ca2082cb8d81f70db20fa4a7283e5277a244c43a88d3246a5d9c5b380af062e0b4c477823d2ada1c0caf0423d8be20824bae956c846b19c4803420b83ee0fa4a7282a30db230242c392490bee081632e867b0e7a166c9de8913121621d443f9211246a401c973876b17d20bb434f98388407161c92441f796a62d5c0f28b4b168e2d142c38ec1249107965a28b570bee164c5a986511c762d1a0edc2cf2a721cc20ecc66d2dc214f20e9c595114a2484350856e83874844c3141a9914a248448040bf8d0a4bf420c946a815b02fc056416188fa249a08fd3130b75044e083813f2d0a297205dc0bb200606c40898f6b0176400c0b08fff00a23f6c03780711fd2047c0a281f30fe20ec49e487d1069a2ff47eb4113817606e480140bb81763fa40d78112833b4eb4019411381763fa40d58fd70226008c0398446822701447ed80531fea3dac0d480bb1fd201b4038819d069a044c15182ab066e00ca0cec0511fb6014c7fa81a90339044e02a900f201611b40288fdb02863dac0b08bfd0f9e1f543ec88650f7a217c44e89db0226406428a85051f26155c18a86ab1329044e02a900f00a23f6c0a180fb02265a84aac411380aa403c23681611ffe014c7fa81131302407428685d7062906a6156887c826f3e3409040bb817604dc0ced3891fd904de0288fdb00a63fd40378071026e402c0ce81b51fae21f41518d65202d06760298ff5017601447ed8f6b055a21f4abe8fd6826f014c7fa8259007201447ed814500aa403c02b846d026e3dac51082ad0f5621f499f8fd72c82067c7f04137826e06d47eb413780a63fd40288fdb00de01b4038807310fa0a8c1b784c3202d02ee0298ff500a23f6c037806d00e201cc05d8fd7026e28840728fd3006606747f6887d0546130c1b7419d803a130c8a44137869a01447ed80bb1fae2ff43ea87bd0fa200dc0a28055201e014c7fa8057126640740ce8fed03521eac0298ff504b600cc0108071045e2b541518f6b026e276a0d4c055201e008c2369655201506761a680511fb6))) (q (ReplayFast.packedGroup 6 0x10240c1831701da54ac951825f188609f4bcb854127020fc434383a5091e070c6df8b5f16ba16547cd41c38cde194cac641838baa183c0d18b9d035252643cc8349017a10149f18605015e17ec4b685890cca4b1c0c19521041a09e49c0979683071024aaf80310d8e1aec56681831e9237ea0c1c687074a123c0c18653095e24a40e18870830708b40c14615a8fe15cc2498c5a8c1f10142ea87451dfa0a4c33282db04ea5484bf546059df617522fdc5d512da06a42c48c93196231b466385d992524d922eac5d50bb215c42ec85d5192617642ea858b18da32f4663871319011766202853d0bb2323c20281a90a7a3c042ec8589190a162c62d8c0b0ca6124c3a083b719063224bdf8aff0ce60a3445945d9880a14f42ec8f010b1217ec6b4923706f917ee6079237181117662c584050a7a31a4202853d18321624202853d195a101429e8f01035219942fd85d90bee101429e8c7c8bf7124c3a184050a7a06a43298673051a330c2de843b265218d22fbc4930ce25f0c1cb88a48bdb19c42e7410d821a04540dd45ebaf86341cba445d996621c4c58a45d58bda16242ea85d90b1606a4151987b0133026462d8aed18c213ac20785ea813317ec04c85f68bf7321c57881d329de32222fbcba90b2a4af49b2840f15f117b62c485d50bb21014332858b035219bcc3d85ed173e0e5c0e98ba88bdb19bcb8c840d12420e5c62d8c610ee62d0a1cbc8d310ea194c2578691015e0c5ca424099867e1bd42069719123e20bc1cb891d11421d9c494856f0d4a13ac4d28c5b190e31bc32980988bd7165494b876e8b4316542d08cde8bb3162c62f85d9051e32142028665035219bc32986b7124221d44698551304a0c5ca4280af246a349a2ecc58b18be2b8c0d4866f0ece1cfc4948c7315ea618c248828d12424d8465345d58b12303c60585d50b1606a4275866f1aa215bc45388a10bb22294475887b0702135c34f8c070ca648a45b382e3138d176660f9365185517562ca8c108aaf2484469958b0aad15ee2c58c06835306a465b40c385a60b54a9480c3017a0a4423e806f018e283a08cd01102323f22036c06d21c915c62c48cb08aaf162c62d44f19746302cb7b8c8e89df237463641a98aae323204cd35309e213bc24985730e8219ec0d488db10ea21fc04c923505172fa4803409981320a3414597ec8aaf3304a59858b18ce1c4c63d4551887622f443a947b245e12b229ec78f12b114de321877d24e514660bf84888a2f141c1a080bb1a55144e7dd9824899b1e3c93c44c982ba0d5a254c33f07910a8608697b2803b0074150426d803a09b224cc01d12810f3e00e83ce8913007446a447d803a1aca223c01d0c710b2e00e82ca801300740044423803a50621ebc01d1ad50f5600e85ea87570074baf42f7803a0bda194c01d06510e0e00e8fd886df00745a04359803a0d621abc01d1d350d4e00e8cf4807f007401f4351803a27721a5c01d1b310cde00e911e83ff00740ff429f803a0a7a19ac01d20350cb600e900886430074775430f803a3e92185c01d1d690b6600e8f388587007479840ab803a02aa117c01d1ca5061e00e8f2c8203007479540c7803a3ca205dc01d1ddd022600e8ece80e700744764071803a1262018c01d006101be00e808880db27248d54055a3b216bc8eb40538ae215cc2498c5c80a3227c9e1404f8caa25aa011c66f030d00863c485b0803b01b400e807309c5007e16a81b91f6d007600f89e9020227440118073138a193c00e89e1004226d42c3899d088a47c421d89aa80434b4c4d1401d938a26f4036801d004201c40288337127208bc027895d0806162c063892480a310142c5895913562674be789d8809f24e410e913a803f268c080801f23ba274402780550f160144161805523f2013c05d806d00e216ac20e8003066a00cc9ab9202803f274400f840900a64c7416c95030065014e529860f0999007e5b6807100e60c2c00f87090c36014c4a9832112a1014e02780bb05de0b0a00fc9d10616252400f898b051a19cc32889d90812524437e96af135a26d418785bf13461cf467b401f80de007c4e8832d1409007e037830b16da007c00e8021004601c403987090c36252c4ff8b6d00a617e44fe40538812014c02782e080df01bc4e889e1065b10245b6807100e6276437e87870c6e2a040038617060501be4e88b6d00de01c403987090c360c82037c70914da29c4509858b0b1201bc91b9662864317e4904430b88121d1c0368053009e01c41858a530c1e1a145de839a85b301b4038931d06590146028909c8587014c8b0410185861d343cb81010b5204045b682c30b1e16ac4d1832114da291416c8a2e86431944338834b285a244c469868b0be6272a16cc4510cee1254bec9591114907e619d81f885870b644f081010b16477c2c48b6d0e12163c5b782c285d7613c37488b880df01bc036807100e628f451f8a0b2f9e27ba16cc35113a226f408083530f32268c2c5810100da01c433889e905d60b6419b899d0ca6124449c82870642540c4a498251da23402190c053009e0f5418589cb081219d216cc58f0b1216b44ce8589080a199439f86710ca61244190835705b223bca42828317ca0dbc0e9976d26c2299a1b7ca4315c619d21abc67100da01c418b8335304a0f5447088d3242206a49838a4285d7) (q (ReplayFast.packedGroup 6 0x1cfc37a849d18425c64490891f124622f447887a70ba613fca928cdc8153316c6798bbb19da1bd4b178ce0813303b420280790d2e06a433285890b160a8c054866f038607b41148c85013230da114c1a901da162c2c48665080a01e434b80a90cde070c0f682a304522e6c5f680998926074c1cb8098845306a42c480a90cde070c0f686f52596329a0f6cc8717ea362c37a83811a5d070e0d480a90cde03b4202807906ee08a410b86971a9e19942c480af190e3044a3d8b8d116e48443b89719099502be2de866f0ca602bc642849303a621d446989c72f0e609414194b6815f19bc32986db28f610ec99985cf116e22fc43185f3242221dc47284ad304a02bc18b80bd290a23bc1b28eed0d8a4aca054c021192606a420280ed0b12008403c83771962194c10b822c80f306a40768665307e00842c48079042e08a410680a903da070c1158c931962194c116d333198d08ae010866501da60fc1158798817b00a401280bd030d08ae0d4866f0cca03b4c1f8589080a1d142d184e7018e13d427b80bd030e0c5c112982511ca238c4708863114248449a98c85181e51ecb8c8bec844b321c60882250dea2fac5fa84cb30a508965c692b3124222f4469947b16ce34ba0e1c1a901da1994c1f802100f202a40f6820d0452085c202806d0b12162c283874518b6070c39f822509ce031c27a84f7017a061c1158bb9184633cc37a88fc845718fc39f8c5b04562edc61088fd19d908ae05e859525ee247445086150ade05ac24781bb2d6207fc17a952a844b316c1cc83950b461b9c78082251a262efc6128fab19fd08962e38dd919dd07b614993e1030a111c3cc41c38b160084636417bac664ccc00785431ae9049e2de8c87189e2fe46bd8d6d28f61b6c3a186fb067e5d0208ccc852786352a061cc8701a2329424998530185034646e8cfa8187368cc1d8d7681531994076983f1c6e01e410680210b12162c283834d080a0a8c3a6874509b61e442d69061238602a48ff814f0186594409340c38b5a1e44a0285430a0a47b4b2183950b461b9c2a687cd070235c2054cc871e021cb42d191ff2c86089203cc0210cca03b4c1f85890b160d340d4840505460dfc03c807500fe1cb439583af01520a3c16a82db065202f40d781a30586030c09f85ad2461030e16f86c70d76143422d941524e214ecaca81e10aaa136c06180d120a2418c81583c12ad903460bd80d1214a432408c8fea82f743448538ff302330374b3440d1a9961fec40087d501a25dfc756814f21fd034685f87c12171030e802905723ae43bc85a8095029e2092054c0ed00fe0ebc332840506fe0d0c03a807900da00842c5834d05465c2412680c101a202a444d80c281531d348d99151015244ba068c02100fe03b403a840506fe03041a1806d049a5c241d780790b160a8c09f81192a565504068411981da10141bf807900fe0ebc09f802100ea03041a1806d049a5c2433286c705460b4c16a952908fa2b3c068d057212646cc8a8887d225d01fe0768021058901b6010866501da60fc202822b00da0ddc1d6879880db01fc076858b0cca021c115840500421624c1f8507036a06ac09482db2eae0b4c984828f08fa09f41bc95852e121e6439b86c7089610c42908a5b03d900860768665080a14f4010806d02f63c042c587050ac260fc3ba87790d76184c068828f29060c34213832b241a070c1bd98ef09ca04620e1c12b0652136c24640d1880a03b403686bb0cca1c14c1f87770ef203441bd819f035657ac0f440d18cca03b4202853d1e020f3c0d4858b059a0084309817b299e63bc27280d080db008407684050a7a1994036817b84aa492c14782d521f65654399411996de1e24900406d8cca10140d480ed0a7a008408c858b0b120f3cc1f874504925d5c818822b03865884af7861309b63c0420e82cd294654acb6c856b03fe4e7c036817b049608b48ae417ba1a240f40bd86188497184c2d78d9d045a458a0e1d7570c82136c78085070f1a16ac9d081c306c241ec166424981da101429e8f01079e06a42c58021073a0b3430984db01a30344116caff047e1c6a0e1c0052bd634fa08cc1b5034606bc202853d004206a430980ed0b160d34151874d1b3a136c8319103238a42fc0a58d5c81a336748af40a9a9961ffc4234021880a14f407687030d020084bae85ef08fe5c0cb7298232f750086340870301da101429e8665004202a4a149715049a0b4c13897b88153528cb9e885c8043070ca0786810cca03b4202853d0b12162c0d482a30e8a0a3c9fe8249049608b47b7825f05b600842518025015203440ff81f1121e0c5c2c78f01280216ac30e86531c6a19c42a6811881a31c0c0dd85bb2f7e5c82010c58b062e0924a07858f0e061d14217842b0b760d8406885f12f7e3c0430e934b11d61e9c010425f817a06d4b6d836f06ee10acc7793fe845b070ca07858f0cca03b4202853d0b120f3c2c581a9290a02bc2d5861d0ca61b0c6d8922883871c0c33280ed080a14f4c1f95ef2f821a0438184050a7a19940768745038608b4bae85ef08fe5c0cb7297ba845b08b41bc837710ba1b1c0da8b6a845b5b644f182d4838703b4202853d0d021c0cb8a418391a6187a076c5d52f8a183c05e80af0c0a17ec2ea896d069216240d484050cca068c0da93e32abe52645ce86bb0f32) (ReplayFast.packedGroup 6 0x874327833d116e2044413875724da50c4158835f14f21804301811d018104662c580c2820b1e5c17640ed8042336c5ac8c93171e195c1f4875112164bac65e97c31901030e64980c301da008466d40edaafe31b2060c28707ce0cf410e865b09d61b743d787bb01da02d415a8813102220a4422923906b656243858389031102d606080b481db0a1c1f3833d043a196c36e8df524b205bc05a40c187ce023c24b80c08187030c63640d1843a2adc70c88bf02d621dc44481048187324c32c80c3154e087499940c396c22dc45c3871316c903062758287067a0f3442188a70ae901e603c8c8c815f031c1b040798042322403c8c8681330cbc019807f8f722a5203cc079190a2a546498099117a234c0578c8f30aa01fc4e697130b0902be40a864f0b7a1e3c0f78af10ce60a1418d89c718b6198c9aa95cf07ca4e5c5a340999206229454a864f0e8231bc3388593092a026464798550d9e4adc4598c83050a5efc2c240998f1e13046d8856e80f33214643859500f224840574079990e321403c8099152a17cc64586ff0cde193c2de874511a6030462d866301862bc41428df318dd030e14c818b082e1a0cac380710735030646988750c9e16f424989c7304a0a9425740afa5ca2e8a04cc5950c9e026447288e110c6484497b9863304e1b9c204807f065a320a04cd76718dd01fe54a9431168d01e63378c8f25b217fc2ab406da46e302a015c5f1060500a627485bf0dee2232010c665080a03b403c81b50152067cb828129004260fc2c4858b03521d14014828f290a0b6c18b82170f3200ac329806d00fe19bc04c947b10c65ef204ccc87015e07b203fc217051e046c03f8c851aa6345c24986710b260e5c06188a50e024da427385ba80ff51ec2a888bf110e21dc67c96ed1a5901b620281a90b161624332802100f200a40da9485005601b46d18d951ab617dc69c406d81da199403c81b5080a00a414782db0352162c2c4983f0042067cb829485042e1e640158653062e1d1433781270d221c0447188e10b76228490884e700fe5c640368c0a80ff2fd49a98bec80db06a420280ed0b161624332802100f2067cb828029036a521401597190ebe303a015cc5b00562eec6768d0319c23db4679402b862e193c4948c6d173e1bd401140298cca10140768079036a02a40cf9705025201b401085890b1606a4126811906da00a40c38317005601fc06097092a565504631864f234245444948b9f071a008a03fc0ed0232085c0158099035219bc03c8129080a19940da8029030e0c5c054819f2e0a162403f8f01015e60942e388d30926074a03fc0ed0232085c015809900f204a42028665036a00a40c383170152162c224836d00da09340cf9705035604ac0108589069a06a438480c12e1254acaa09557275201fc7df900521de46848a891d1006a011c12e9501250101fe0578224805703b403c8129080a19940da8029030e162c224819f2e0a008406097092a5655048e88cc731a6324a014c0ed0232085c03c819f2e0a00842c4858b080a00ac03f802901825c2414189092a5655040688c27051a2c1a068c625216a46cc1e28c3b18924ccc6294029805600a407681190cca101403c81b50152067cb82811b004216242c581a90e8a034406097090b76136c0638ac681a31c0437f80d0805701e4076811906ce085c3328405036a02a40cf9705025200842c4858b0a0e06a43a2866f013213d41ca86e70e0e1c04780802b0ca602bc11489470b8e0c5c24992cb1212074c6aa82831b5100ae62d802b038650141758d4302f5070e5df8cff184a0cfc0e14229842e194c057802302f716542e341198cca10140768079036a02a40cf81ab004216243a282db05a6005c14a84b50232031caf585ad03cd0466076807902521d142028665307e04ac0da82d302320dc40d5858b0152005c25a82db08fa0a54bab819f2e0a00842c4879901825c24a9582291dda112c283817b086108a626d8ac682f7119c9b18dc33089046635d86b92b0a168cb9e40a985225d2a04cc0a90131034608c8c8701a2363c0bd8da2823308a462d9633023108a61148c41187631249b28c528453194cac98743045608a45ef817b17e508ae6ca8d811b660b3c59a4229867e1d0c1148c851aea1b6c21d86f30a1508a63a18653092605ec6b08b210cda17cc10d417baeee221c67c411998b62f046818cf1184e342458386db067e1d042f986f88187194cc1288e3114204640bd8d9513be494a054c0ed0cca01e40cf9705004216242c581a9080a23741148126813301e4af580ed0356067c01085890b1606a406197090b1e07a203cc0210cca03b42c4858b0352101403c869706ee085c04c80a911ba049c1148a69018508a632981ed0b3251ec99988b717c230f4908971883db19bc6428493248e074c61994ef072e2c62093c8dd0cde277c0618127190a36446a441278cde16646b794bf17c502a604c80210b12162c27780a91b2a356c6d18d8113be34dc9e140a9835203b42c585890042101403c8377042e026427786530d2e049c0bd8c92813303b4202807906ee085c1bd8697035200842c4858b0132316c0548d0319e233ec67486db19ca19c402d85cf0a824dc2054c58b01323184076858b0132316c2c48405035201e434b837b06ee02a419c8217173e070e36d864f0b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x390c2df847308ea11b47878f0b1e2e3c1c0b380f314b2108c059cab901433ac47718f891d2d017e42a87d90026390c02f95231c41017e42c803b008f004c72180490b8617040d381931bbe397c04781030f39004e0098e210356017a009c05f037a397c0ac82011e0600ec2e185c101fa07147008047012a1e7442c81a51e1e08a41008f030b8200ec02f81bd1cbe03f40e28e01008e170c04a879d10b20694787801310de16fc2868527032a3c1a02fc2011e0600ec2e185c11cfa017c71080a11e26077c0ea8e011cbe011c06e809501fa1e7456140a18166028473e8dc70b5e3c2c7878f1b090e05742b4849f027d02ce02f8e21014239f41008f030b8216fc2de850d027a04ec0598f130b5e3c2c7878f1b06ea3c1c026846d062a219c432885b087e12946ab8dcd1d923c5c1348ee88167017c71082011e0601642de852503aa14bc7878e5f1e0e141407e813680bf39f41008f031b8e16fc08395eb0a1a017c789852503be07840ea8b690a5614bc7878e011dfe397c783847301ba025418a88570f8e27ec915965305be3b24758928506e2217202fd5eb0a1a055c08380a11cfa0804781803b00b2371c2df85af1e163c3c78d848706ea5a1428f8f0706e24a146e681b5009a11b418a8ee30b76377c432805f1eee03843d140a18142397c0928e212bd602cc28682251e0d04960508e5f03a238041008f0304463c3c2398e7d00b2049442d87f11f8102861008f0304463c3c2398e7d0386388428281252a6a02820e1c2011e06088c787847300b216fcaf5850d01663c1c0e18314816757ac73e81fb01ca3b24785847b016507eeaf5852d0a6639f402c8dc70b8616f4942834d0a0e16ec2318e9706c63b8c13196cd03f5088e0ae8223045325bc78542239cfa080478185c10b7e16f428685271e0e11b418a886710ca216c3f78223087d08961008f0308da16fc18a88571cfa01640e883131c01088e252805903ea0364b268f0a840302dc78541c390ca22540d6405f81ea057426480ab221a095c13a8f171d62017c74b41a984f606a2059c50d01ea01640ab83ab015601bc8868ee31e2e095c13a8eb11d2e017c787870f08ee0b440a3405f807216fc2de805f0166091443641a9890203d401e41a588e604920c4c5c30b7a0d5411141478b7e16f4387826b08ee1832092c5c10b7a141422040b38a4e3c1c026805900be11c4b4c406781ca3c2c764806584de0d5a02fc5c10b7e14342938f0708e2115a02cc0591cfa0514721814b1c42054477181531e1e05046e3811280b301640de8e430286064c710405980be019c2e08e5f00b23b8c0aa814d028e3c3c7108e43039257ac78981c50a1a149c7008f0700bb133c05940599cbe06ac71081431c86053c78780fd00be017402c806700ca05042e185c10b7e16f40c4834d039207141008f131c02126404a8f170f3e1e743d087c5119a1f3c3f694d70c1a04940b985930bb9062672f81ab1c42050c721814f1e1e03f402e80590b8617040c488cb0f3a02540e28e008313545478b806700ca16fc2de82dd0c1903262e185bd069a0db41118e9680a7136c01081a900a61e5c0648c670042334c63d81c3122621fc43a865d05be0a8c248923517d2335433d859b09ad032601083170192062448988d318d61944ba48c58831303240108c6b2526316a064cefb044a238c4708879031230243d288730ca60b7c15180c9202e2fa491a40c99df6008406482350b36315c9f9835d186d062611288e304523d347a88653031247741158491076a0efc1e391c7034a4302115cd45190108a633786711901089618b822883133d4c16f82a3062e0bf417f901703122fa415d848f044a238c114cb67304a19bc64042258ca621cc25741ed8cde19c46a340538352008415183172f7e396c0298c6b18fe0b7c18b8cd30ca619c4ba488e311c221cc43c81ed0b260a2cbc341ed8ce2194c2488d730dca50ba029c0211cb65efc16f82a303da194411282292e92238c47088eb114221cc43c87a7246a2fa411a80530b2e3252114cc7118e61644a1c8c6e844b5efc62e8c591afa316a0f6cc6718f60a8c0f681c383864ef20f6c65d05be244c485891510ea21fc97587a7246a2fa465580538cba5aec91a8491189a23a42c980532ed2135c2db84d32c8219dc17d831483871b5466041a9862e06a40108cba835332dc6308c7516ce321c3b188e283133f3c5f49016830f0a34410417b9226248418892f682df194cc3893f282571244338865310ea21fc46988db095e401c171974882534ac4673876a824f19b4acf411d89f600c208cc5ff043a173a061d7490182238205ac021154d006600c80b5018625b460e40198032046408240ed8e8214e200cc119016a3074061896d19b6195c5ac8c93023a05ac00c80ed156900660b5865707da006424a8c80823b32045ac8c9319b604745c786570eda1d4448592eb2f2a3364c5d85f127ee5e7435a83391c7e0e644b48ca2823b2e3c32b876d0ea2242c9758ab52f862b4a076c4950eda006205ac0b516b103063a084950f6502d666a80ed077a324c5c780c3094a0464c5b8aa7067a13ac2de8741018248e43da9589016a204c40a882912262554a548389180902d606092392b1213ac2de833d0e821ed4143821d0c9e39544d382b1016a1efc4298415071238fc66d40c1850e) (ReplayFast.packedGroup 6 0x1c348e3917901564c0c13591ce80d311cc033c0b7236d018e2d7846f036d014e07280dd22f2400c03194e300a65872031c4c3238d017e8cf8f1f04ba099c135914f22f2473c15b802d2ca901660e581bf236a42cc1c8813110162662023c1ab20a900965fd843304ea3c7c07883532396011c82a97f7004a467c0b289e7237e178422190910a2a10941d8404782be02ac8e3402587320094016820904ea0e0c118402782aa11dc13594fd028d004e13a80888017004c721800b1c4203ec0238f0f019e01dc3ee85c10b86004c721800b1c4203ec02f80490f3e009c7818f0b090239446ef808d1c0212f4a8840479e16011c70080271e0612f412940478b82170c0098e430016388407d805f0092011c6ef808d0f3e1f743e2879d00ce3c1c785805900c623cc5c494c90a1a113c16f897704763ac4a8f8e970386098c76480091dc5018e0098e430016388407d805f0092011c0318dde80cf009c78196c51e15018e06d808d00d1011e78580271ca23c0a005c0271e063c2c240800b1c26377a005c0271e06011c0b18f0b0902004c72180590b7a02cc0058ec9001203d40558357221a09d40508ee31e2e3ac474b8807101a11c41c587fd0fc63c1ca2a96d7069a143409680f90269002e05980271e063c2c0058f1708e25b14783400b81ce011c0b180271e063c2c24085c30b7a018c3e5800b00de019c13c88071d2e1ff411040638166018c07380271e06011c78584810026390c406806701e639f406487ef0935002e02380e71e16002c78380eb1c02009c78181630902371cb3794c9099e0b7c1738f131d624a4422e80611b9a14741ed87230421032678580271e0612040738047101a019c0758e01011a200c02f80131c8601242e185c126921e74a6480f905be0b9cb998eb101924892059c0e7008e017c0138f031e16004c721804900b217042df80ef10ca20140508ec901c61eb445580b31e2e002c78384570a1a4a42059c0e7008e058c78585bf0b7a02ca050c04702c6009c7818f0b0902004c72185bf001203d41ab910d04ea0282077c0e7008e017c0138f030026390c02480590b7e16f446587a301c2038c73e8ec906a6117478b87090c19039e02381631e16095c1ab8ec904ce0984771897d1d2d011e78580271e06004c7218f0f019e5b14783846f008e06ac4378e7d0fca084c07340cf8a1a009c78180131c86145423c8f0680bf00dc01a805f1c4101a62e185c118a9011e2e085bf0a2a115a013cf0b008e3c3c01381a51c42004c72185bf033e397c08180cf00d23c1a067d6372a9a069a034c027008e3c3c0d28e210b8216f4239843f094a06ac73e80131c86067c72f81030076012402c85c312e211ec68e8e0109ba377c2f2809501ea1e7c3ce8ec90f8a1eac3db81a106325322023c0270b8216f4785848700d239f4023843f094a24aa023cf0b090e01a473e816701e601bc12b80471c4211d423681251e2e3c1c403842315721ff477181891d2d01a6785848700d23b8c0b4856b0e5a3c6a034c5c10b7a009c0678ddf00d2129421f846d1e0e3c2c0238e210026390c07d98850fe25a3c7be8e0080d3038478580131c86011c71080fb007601a42368f0712e23804b479464819f033c78540698026390c02480590e1a355c76440478076058c0238f1708ea06ac73e80691dc63c2c0098e43009201642df85bd00123b2413480e500d62344059c60d0e121ea2034c1ab1cfa17042de8027008e3c5c23a843f094a00ec0348ec91aae3c2a030c5630e0215aa023c163004e00ec2e085bd0916011c21f84a51e1602ac76480611dc601a44958e7c80d3099c0098e4301ca597a030cf0b0e5e20ca023c06908da3c2c783800b8016380407584848017058c0558ec90916004c721804706964e8c771800b1d61011e2e185bf01de377c0238eb105ce20dc12140478bc623143948f1a804f218442c885b101a4d243f880471cfa009c235806900c611cc23a846d1e1e3c2c78b8f0700c23b24c418e2100ce03ac0778e011bbe532416f82e71d62581c0178f8080cf004c72185c30b7e058c1a593a31dc661747584061804e11d478b89d71e15009e0238e7d10b21f6c0098e4301663c3c0138e2102c60184072806703363b247858eb11cbe00240cb8ee280c3009c710803b10aa02cc78780131c86012402c806b04ae0184764826704d209847718f171d2e1cbc1b6928e80c3004c721804900b2215401d806b04ae02cc78780271c42058c1ab8f0a804f00ec42a80b31e1e21643ed80131c86012402c88f30a1a009c03581c31d92018477180091e1501860098e4304c6097400d8e971d6249ec77f4027808e39f442a87d910c2200c0098e4300c203940708ec91bbe3c2c0048bfd1dc60d340c484c3004e3a5a0e1c26704d23b8c2b38f168167011c73e88550fb2004c72180b31c4203ec28296e8834f14540ca419b81c2066c6ef40b38076216442a80471cfa02cc073c19f1cbd02ce3ed80131c86012402c85c30b82084c08188f90a1a14543ce8f131e0e022c04a808f1c02377c07380d703c63bfc0988eb105f249747648f1701ca09a4035405f836a377a023c8590076017c0598f0f0a0a011c71040b39e16059c430880d024a216443288ab0026390c2df85bd01e6121c037856b276e095c384850d0c1a065478b8f0708464e8c05941258026)) (q (ReplayFast.packedGroup 6 0x68cc428fbc802312f4495400d835643b40cf90b3000a42440da8fbd01c2063c01290ed001a163c008819f216606d47de80132396471c034800521220514024850d0a2a46fc23d8461005a00d407a83ab13ae13748cf91cf094a09ac4e740359f7a038401a80052122051402480330e1a467ca86892505a62aea012d0ed0022067c85981b51f7a472c8e3806901c200d40029091028a012478f80250a1a14548df96df08f61bfc230802d085a0dc48cf87390e1a275c8bc402581c200140c790908027023c0708035000a424408191cb028a012464396032dd60c9caf381f50a1e151400987ef2b6246dc3f384a7086a05cc0b8879d0ade0a1c19f82390432081a009d1cb000a424428a9213237d00460b18005212243b4008819f036a42cc7de83270a1a0092008c163004a43b40029091033e42cc081800d02c605848df85410b1e051428682130fba1f840da933f0fd221a47de808f126a5904a7a8171094a198414397d5236e383c0ca8fb11161003687680052122473400685af238e472c243819f02c6158c859850d29ce084c0da90030fba3ef499f8935094a094a006d0ed239a00340029091033e42cc0da8fbd01c20c9c392850d237e058cb6b91c6801b001460a91cb21da00148488145013a084c0cf90b2800b0034af5805320aa001487680392396054c01d80130022015c8018fc10f863c9202bc00521da004c01d905500a6360c0e890b280a70014023c05321d900ee00290ed007647342d791cb0073471c243800d008d004e006800521da00ec8e6805d001a004c02b40258ac6121c8e34013800a43b40a98541001a004401d91cd0bba57acbfb9213237e11bc2888559112a219422984210049003600290ed0076473478f8013239616bc00691bf0a6614b401c805f0bba5fdc9428cb9020e141c1b8873480bf00ec8e6800521da004c8e585af190d00e6044800d2cfe46fa006c00521da004c8e58153007647342d7850d002211bc0d68895112e219499f8e0f08a646dc210800d238e120422290ed094a12fc1a28fbc8027149c8df851f0a520574286800521da00e400991c7090e15ac029805f08da019a02fc04d02ba0014876805f239e1cbc055919f0e1a00ca02fc487009a057400290ed1e3e017c8cf8113001241540198269226d014e07080531f79017e135804d00220014876806b0e1a21bc8bc845901ea44342eb914e807f54fc0dd40399e3e00dc01c80b320a9004e0ae800521da3c7c0a8814b233e044c82a40118022415400290ed00be00fc85981bb01fa471c82a80131ca254fc79284872fed00fe01f810f238e021409f405f807e0014876803b239a01762d78057a38e472c243804782ba158a01fc011000a43b401d91cd007e16bc8e391cb090e54fc02f8793200500fe008803b190e177465c803f00be400c3ad91c6807f1c04bfb92130a6a13d4012d2fb238d004e78f80e501c203748bc8fbd2006136cb0e84b7098a0bd2008c01102ae041c00290ed0076473478f92850a0e004c8e595eb1e021c0439a873106e214b48df8063238e03641a8401380223c7c8e381b5250a141c0ab8487106625bc030803f0a3e2dac2dd8925153500460ab800521da00ec8e68f1f0b5e164c8e391cb033e27940da8487106601844b79285007e147c24485bb16d6249454c4005a38e00148e580f3037a42cc0d590550026053c07e8c8702421f4c01e803b239a071400890028027137cbfb4011812a1f1c3f5966f0b2605ca002d1c7090e3ccc0de90b3000a14a4293850d02b200ec8e681c5038e400c8da805f008e400c04a80f3090e46fc08d801300660ba406f80cb00221f1c23887d3239e108c13c919f2c6244b2009d1bf04f60d4c8c3910d0026578c8cf91cf229e4dfc1c28b3e802300dc801809504ae0134066805d0f8e00443d7814d233e09fc13d8271239e3a74407914e800b056409f81bd216606bc7de810720aa056478f81c500ae400c06d805f29ae1f1c012919f03ee1c9c38e800480bf00ec8e684cf0191009601b8399029a00943d7846b0ac500968cf825d04ce09ac131805f229e45e48e7912d004a46da01dc1c9007500f60d78fbc807743b4050807700ca472c8e38069016e07540f090b3236a077c0ad815300ae400c04a895722f209ec0d480f5015600f48db91cf08f600ec06789fb0f8e012c56b914f04ca44b44b083b8819f0b7c17796dd229d02de87680652396054c8e380a1233e075485981e103be46d402b9003012a07cc4ab87f322f2275c8e7981b0e72274cb3c406583be075485990ed2006025405b9055029601940f091b512ae45e400491c680cb0754859900302ba01940f091b48193296c8df40b780ee57aa032c09521da467c0a8882512ae0bbc8bc91c700ca453a02fd19f04c6017c8964089897a471a03bc0b70112415401b90ed014204ec03b40b7816e14c48e393f52a7d02de0ad808920aa14948e5852f237e11bc02690ed02a6143405081d503c2077c85991b520060a6c07e8957238e45e40d480ab236e5fdc8e781370f62181cb434089836a14ac2988f1f21da028429291cb016e02240ab815303aa07840ef90b3236a400c8e3829b12ae27948bc8395015603d41d583630e62583a05bcf1f007202ce89685bb2509028606e81df200502260ab8077a33e14948e5852f237e11bc02690ed02a6) (q (ReplayFast.packedGroup 6 0x7bc03c80d115f21b7c2758bab050a330433986bc8033304c04e8c0a80230fec006c00d0ae20034010811300220114006c019002200840068a9b152a1b7c04b400d8ada24a400c8011001a32cc6448287198231dc32a866f0155003614385bd0cb600342c58c6118b6319c62c866f01d90036050800d18dd00661a6801880230d340088589003232c2008c011196600440368595021d01b60368023804216241fe817d2f3a162c6558ba705e636f462f866f0dea144a008c021002202042c48a9900462e9a040c589125100462b68929024e0874008808118210046093801118160874c29857a8023049c10e856d0dba046403c833b0dea0042093c56d00422a342c5807915224d9455040238dea196c03680210b120ff40be979d195636f401141198ada2e5c2c5807930a62e7a087cc130b120ff40be979d0b16329c5d5807915f210446314097a2a62a2201bc589194d003610e865b0dba16f41f38287067a1cfc33d936d0c163d54248800d110220ac34e961125ae13444aa835f01be27ec45b8037029a1f1c55f9430810316242c5808100f1013e0108112808b0f9ca598589283a2e9a00dc01b197216246568029191e162c6349253114a006c6478c6900422a8c45e8ab7198500a62c98c7c80370d34022801b0e1200a4027806d8b12303a027cc0900da3042014c0211c120ff4754979b07663c043c485610b160cbc26d918d235242142a7401b8e123c040228097009e00a432a801b021e000c19e87430da615240938119026231e42df85f92fae31ba098c5a90a924fc4738858718c9049e04b804f0052195400d810f0a921d0c27683b70466162c632411998e64fc4654410f992e326c4428c828037025c014804f0da6006c63886710232326200dc045012e00a4087870900363c02087c7030d0219541f38287067a16a4c2b940f08120f24420883f12d60e4c570401b80361c241a6810e8037152437680450e061a0404b8655067a1d0c369859109da006c77a862f0c4e049ca70844d1b7617c4adc92b6824f2244445887f11f61c442f885e9089a134463b4029809e011419e87430da631ec64e8cb7005216a465580fb1992006c2de8cc0803713b42a486ed067a1d0c36988d9112653842268dbb0be2006a07dc4ed0dda16fca01893e805332dc022809718f6013c64e85970a920f9c143833d0e861b4c07d8cc90052323207dc33d281e10245d78d1b0791013e022809705460f9c1a687091e02013c1cf854f0e123c042c48ba32f7e0cbc384940501f6557491b8dbc81f716ac07d82c1232903ee2d58007058245da027c045012e013cbdf80fb15fa2bec32a888515e103ee0228097009e0f9c1de86d3024e0a8c5d78bad0caa4d0407d412782da386c645404faf7e1c141f38287067a1a04b7184090792210441f839315c2013c5d74097812e04960108a94812f05b40108a88808b049404b85890e12172c29f8595008a13c2092c0970b121b4c384834d07fa01e4780979b280a04942ca8044824b1c2457a8a651b361c5208dca8d06362b9a07dc6eb01f5044e2c48a98808b1ba43698d13280a00441a780450c560ae2087c10f194e08746568d9b174e1bbc6ec8caa821f008454c40618ce20304030410780422a5a00cc019198d040e1978dbd006503ee2fc812681eb1c1c259862100dd02b606a80ac81e70cc48c740f18ca21d3c48a87a71226234c2cb97492ece5e7c2db826908ee152ca1e40178d0a51cc00b40ef8062031ca8d40eb86fa31ba073c03f00650386380848881b7365c2a340d9990631c471d8c94819f190c1d38d0b05ad03261fa81930191033634292ac81930d0496d40bd80fe3232059d405016502deba4953b2ecd02ce36886e90b2a00442758d130672507c1cc837b11065dca022c6d30dd21cfc2ca84eb25b2371435286a7008902ae1c0869f01d902862de843b0926196414384eb0e862adc10e8177116e614c3b492d6813b087401a40898aca0812042cb0315c21bd4958867b15dd02066598c6130a6329203bc0df28d901be1a0850706f2502c10a8185018d01260248037275501ae2c8922c80d3099c1d4406782ca4a3202ac05521dd01966638cb119264ce46364063812a054c412406191c21a3a02fc32f0339017660b83d119a9016602c80df2d4901667fb80e31ecd015e8a6917305ce4002029c74317a9011e3a19346807f07f464e401f8c76007a01ec58b0c39004e424801280770ffc05e40398d7e09b201ac659266500b61a48d18804b0c2c4b6401b8e86087a009d61d010100463a0849c801b0a3420786a28013267c4d840058026011c0048005001a305400881cd2005004600980db0079003600480052122003482a92772fee471c24080108027471c0029091001a415407d81430036004cb3590ec8027004c7b991be802700248e5800521221454009801b8012472c00690552fee141425e926080270014848800d24ee4152004d1c7001a121c009800903e200fa004c487000a4244006905501f6050c8768167035e3ef42b582c70a1a04cc3ee933f001246d40e590032d425a8a004c709090e03cc0b3806f000a424400690550286006c0048ebf05ee4a34019914f225a3e1402c90028037095c0029091001a41540a1919f00360e1cb3940138332230428680052122003482a80fb028604cc3ed87ef21da) (ReplayFast.packedGroup 6 0x168a033c00d013a1e5c13b871911ce019c0d784c6813b00343cb82770e9215e42bb877b0b46504c15f806780ce07040dd4079801a38243cb407580ea42340a1905280eb0524746406f801a1e5a036c00d197501ae0068cae80bf003466b405d892a086a027c4952446244c48598350ec900d6bc2891311a621fc32885932b8648ec3528df28057003439d4029801a3282011c02300523e8c1538f9480530ab41559110804744948b882a91f690086006879700bd003e0898d290b22347a006c021001a003c550400d801a008c00780d0804700a4011802b0e0a145cbdf8021006a1e3c780858b001e013c62d8aad14fe01fc54785930ce20a34051404f804600acbdf8021006a1e3c780858b001e013c329805d15623dfc2f5405d804600d43c78f01001e008491b8a92809f003c0108a90806b008c050802b801e00ac0834029801e013a011c00f024a008c00780210b122a6c54c85950b162a44550802126ca2a72011c0b5001f008c007802b1906324c2c58c5b18de321c6468589190a01e460582870042164c33880a32f7e02f2011c00f191a003c011866f0caa1cfc2c4858b190a316c24981d310ea234cbc39825054a03b2011cc87001f162c0118029001e1624361400f805600a40119663006a162464a8c5f195a1984a02800f0e0e32a44428caa801f162462f83410806141c259810109ce329c0cf800f042e01d201ac589001a2d2a011c0290b1232ac01480230b12317c6078743050e00d46398da5194d00d62c4867118e5008e0148023004207bc2c4878f0205008e0148589004632c2016c32f01cd00a6035866100da00b4058805d006a01bc014871b110a12c2037c035016200ac6064035813a0174058802d00da01ac330802b01661c140378217006a330c6608885197d02ce3308c9f1936221464e405d816201ac036809d00ba3362037c50707ee0d0425980bb00de0402058c02d00d601b404e805d092602c46678cd50366331a058c09d0a0e01ac015878f0dfa60fc31b93c50b1e4a7c64c878f014360fc31b8de2805b00ac035806d013a00b4050805d19aa331c2c485d881431bfc283878f2846163c94f80f7193100b6035806d013a0174015802d19b2303401494052f9a0df2014c0212f7e16ac014832f1efe136c8c7402d99b2141c1a0925707ee4f5438185890142040401684fc814302841fb834127aa141c92b8681004216240c083d901ea13f2050c3f706824f5428392572e16517caef94770eba06042ad405d8056028402e84030166334202ec0a109d64d4c45389230b2a4af472286ff00b902862759353114e248c2ca936525ca2eaa02ecc9d08121d9c196805c813b01b4035800d169e1c4c5a2406d814201ac0158c9707f62ea47808cb7092632f43378065182201b4a4789212e3101b62de8cb280d731840358c0718b261ec2c9937d18ce229c6318671289901ae0068b4300563174035806d18da01ac14083fd016631a2036c3410a0e0ff414080210e0a5f84270822f020202ec19792c3019206140cf806f018e381c113968307724c8c019877f21e901ae0158c5d001a2d0c032c17d061d018626b84d1016e045a01ec0fd25120482015c589005632942c58c61092632dc01e983b197900f61fd802b8b161624006802b169616445a3854316864ce45a7402b8056162c2868061007a1e3c27793c3114e248c0288c8d304e324a028d3c325d622b4035403d80561644286878900a2162c286803c80c300ac2c5850d00c21e24032806d007b00f4633406d8b224ce41db8cc280cb323c1db8c5a80c300ac3a0858b004216240308c8d00f22a546448c5b18164f0c2498287114a4d843388c6e80c300ac2c8858b0a1a16242a1806109de019499c8599198101862a1983f0c9a100c01584ed0b22162c283850d004201b40308a9d137e270c6608c6300064f0c2499229114a228c97580b1175621d444788ad0df612ac28d85b3086e051498184cd063e136c04e40618dfa141c28680210b7a4a7c6338a9100060c0c2f8841b099a301c62c92c3050e0182015c58b0a1a16246428c5f0a8613a465585991962000c65397c717b200ac65641138b2e164c6b8410f883650d2076d361191103460108a82814300345a6409d865e463204bc4e9190d02062be833680db1e3c37e941a808b05742af4041981200de577840b1741006e3ca8705301d00668ec9005099e474a008c6c91961003600680370b1600842c48a9918be32145c08c72801b0064008801b001a1e3c2c5802100822a746448c63050e19842668c7715f2164c9be88a5115236a498a8cbf12325622020c019067a1d0c008801b0dc200343c7858b0dfa00842de987b00da0a1c1f3865b043a010492884092b7a4b5a00cc0110b1600840228019153a01b65488a950e262a4a022c01b001a16243c780450066008460781ef1b7901160108589181e07bc1974019803600343c7858b00420114036942325f2163c2048019191233046318c1324a619540f788a515f251d440e88d30ce61a3c21c88de8033006c006878f0b16011403692f90032106c6034019801a006c3c786e10b16011403694230b1e15b437e8019253e01e2036cc651916027465f40458e82006c006858b008a316c6318c070dbe13ac0f78aed18ce19145cf40458e8215b400d800d1f3a1984249801907fa)))) (q (q (ReplayFast.packedGroup 6 0x166403640ff826200ca05cc19f1f1643541b690c5055a0b4c1a6909f011e2a6c07f80a3094a02e4a8987bf10960e6473b8e7302422a5454c83ef0dae13ac1e183c1151220b437a86fb154e2a5c2d590df0b262a4a07fd0d506da0b4c7c590c5055a2a6c1b18e79152a064c54b854321ba03fc2b041938a0e241c281980b2af103fe4ad872f01fd063e3249830831301bc9034185826200b42a482408303066490b409585265c140d1819f0146294470380250cce54ac17b8641261a577201ec095007905de1929292823f141c08f8736807313dc038803882e722843d2948d061105860b08b4a82e3194cbd340c1a5d6125418485930ae61a941e280c082d30a8c07d4159881625942544149a4461b6437d81f8825f085c910411d91421e941dd4017802e23ba02dc103005a0204aae86510cf202f2024c1f310a61fda004c11d0e061bf437380091972012436697cb1e8232d463a805b196d0126036800980125f1435d8e09025e05f4a508049022d04be08e8e09178d002600486fd083605f4098832281f704c412040098eee1e042c780fb023a1c0c37e87050dce1aec2b0946f1c1205f4be583dd07c60ecc49e83e51eb61d4c0048911121604bc44792eb25ba36bc64291b12fb2153207dc17d02921e0435d83dd0dfa03ec02f41498dfa106c98e8131017e020207dc70301ea045c08e83f501621b4c19d8e0900d603243a080fa823b1c0c37e87050d76047464d8c9f0d9a052454b815915e64f541f293cb122222ec1fa82032ef632720acc70502921bf416f802c82931aec1fc810e823b1c14014402d826200b206ac73700361cc2045d249023102060a1823c80b719c4adb404b824202d406480e700d603d432a828703b101265708ba1174e1a64544403f819201b400fc54300b5006e03785a90036012c00f83ad0e921c64390806f01020ffc28c85c5007e1b1c2bf81e90efa0124045836d057e06ea045c3ff303a0dfa024d62103cd00fe38c801f01025bf200dc169003e00fc1b581b906d2012c39087190e9205fc16c84d50b8a1cb408e801b059602042c383ad069a1cac0f481e72986035420f877d09b63e9c87a8f71172611240458e4b0736278cbae85232a16425c3d787bb20ee0124831906120be2c94819403f803e05fc08e801b0e421c643a482d909aa1714165858700960eb439681e903ce530c0eb836d01aa136c79f90f5005600fc0a192c30a8639c4a1b8148823b0fd414f401b8e421c6400f874902fe0b6426a85c50b0e012c00d94e303cd006e00f81590e421c643a4817f05b213542e282cb0b0e012c1d681e903ce530c00d81bb06da03545e484db22e50356182830701aa085408e401b803e0dac1b48f7100961c8438c874902fe0b6426a85c50e5a2e4c0f483ad03ce530c165858701020d34395806f02ae1df426d8bc91f4e022c224839b1c96278cbae950b20f2006c7b293012b621f54817977f213d04763a4811d0039012e02581698b5201ba025c0790e32007c040804b2df901e62c384da80971cac00f81b10d8e06ac1bf857f0e5a01bc0ab951f2eba3a7c025848d0b0e6082025c3ad03fd006e025801a803f01e400f404b841e148c13282592285006e10781f50a461fcc885804b22310036006801a82cf0034c144165801a07b2082c00d0209058e00681ce82c300340f240bf801a02fa0afc00d17a50576006837282b3003421e4157801a396a0aac00d046d05460068d3c829f00344ba414d801a120a0a5c00d28e105260068aae828f00349054143801a4eb209bc00d273104d60068d208267003499b4131801a1e6a093c00d1b4104960068cc4824300345524119801a31aa08bc00d176504560068b268227003459b4109801a2c02083c00d186104060068da681fb003462340f7801a2c7a07ac00d199903b60068c0281cf003460d40d7801a34ca068c00d165d03260068c7e8177003458b40b7801a336a05ac00d19a502ce0068ad8816300345ab40a3801a1632050c00d1595027e0068ab2813b0034568408b801a19a203ac00d1665019e0068c9080b3003455e4055801a30e200fc01f0e9201542d1800d080e1e5c2d48e5b0d26604431d86490372083416b40558e32161c39087490e5a0a84395806f00b201546439895284a136c65b89eb17fd01666dd9895263d0156006801f0aee161c03784db0e32101c2be8067037206c427d84f30e421d2439682a1054605fc3958e9f00ea0154add877d00fa6254a2486931726079c83c82bd01ae50947d390f51ee2148c0458e4b00b2136c9818f9080eb1d240bf84090b8a07a2039c00d15de2bcc5808afd1afa2bc2033c00d30ae1e5a02cc0e326a1007e03785a9001a1c8438c8749054201bc0338079039e1cb4051801f09e615fc2e2807500b206ec04d81e680b300343a485c50b0e1824c4a856d035e01cc04e8e5b05a600fc855907f1fc63e8200fc00d0e421c6403c80a301421cb4395806f0b0e1824725989500fa073c033874905423decc1b801f02ca06640d780732ce20ec42c18e5b1f6e035cbae8f7904ae190402c939f27ba478c0e3809d00ea00fc98090ab20fe1f84084401f8e920a84006807d0b0e1d2472d817f2dfa1a4c0dd86490c82007c04f40a38e9213e49ba40a18b0e6254225409db12a171423085f480cf1c643a4872100ce045403c857f2cc2) (q (ReplayFast.packedGroup 6 0x10470480130ca219ccbe597c500963aa41f28a570665012e0258c97169a31d454d8ca50b3a013a025c04b18e22e845498c7302922d12025c6512e92238c3d281731532488c5a5404180263824be280c900d604841428655018616f40924017802e007e20d801e802f5f1402080130982000c16f80fb002e00cc18d8bc90a1206141d995c51511010626082df007a004c0168017010200cc5e4955d1afa02f201ec34107e6043a017d70712d9008e0b1816080331064066401780120532009cc8d002602d465b8cab18f65f0c453891530be3302009c01719aa004c65b80b50dae161c63d808918cd005e00b8013016a055c57e817f0b0e12e490b8c6716a61024c014017816a32dc36b8c9d0a8631ec2cb940d0b0e319a009c0b5196e1b5c00b83e5182e006466a802319560f5c2d38c7b193a57fc0094023816a006466a80d3196d006605a8cb7182e382463d8cab0b2638ec32f97c51541005e00b8023003202d436b81571c122b9c3a9891310fe21d47048c2d0cfe16a43b0856d016a1cf40ba85870fda301c26d87bd0cba401c24884af1e8e4a949784023816a1b5c3a9890b00464bac65b83d31955008e00c816b0ec2305c3a480b5196e1b5c3a989150f4e242c908806f000a008c14c93f7082e062c1ea8347094200bc9168d86805f02d465b86d70ea6242c908930719921a0c1cd864d005e1bd452f8c7a805f06645f34023805e169c97180930311006605a86d7002e1d8400c802300de1d4c002890b2422305c0c890c30af24b04017ccb7005e00f433e8501193900f659192bf162500be1fc81048047005c2d4876102fe161c26d90bc8033005c05a86d70ea6242c9088c1702ae0f5466a8c9d257e31ea00bccab09d602d465b86d70ea6242c975830918f5004e2c38196801b006400b87050f1a1a1425d8013281e008c8e1859323663cfc286800d065e052c384871f22e646746de8069120e422c0e88527255e015c01e4023802e1c143c68685065e2f248b940198e0a1e343428017065e31ecaae9172802f1c143c680170c861a1425d800d0046157402087290296503c31b935b30fa00bc00c89d4808354b426d953f14a10066382878d002e0064a0786850c6e190cc3e8041007b2b841c2803c808300f41778385202a5a9c806403da2ae45742678ff2805f1c143c68685281e2e8463c8aef263a08fc020915080471c143c6940f00261a140d188ef2a5654b401185df261a14d2011c1a328c605fc05140178136005a009c03d005e485c09b8d7f0cd607acbdf961d281e004c00b8bc9009632dc5d48cb518ea304457b8ca511ea27ac02e4013805e485c0f597bf2c3a07a403a80a3027a04ec09684bb0e0a35fc01e940f0e8e00340098017802e03a44774013810e587419786370026025c29a85bb0eb6008c52480410b262df4035878522e5025e28386c70a3e025c4be811f0e6e518ca8b8484812f0de45548a490b5e02e421487f8810f2a340908a9d14fa2a642e68a9280eb00bc0f597bf2c3a06ea017c1eb03d201d437e809b005d01d60988ac52c3a00ba01ec00927bd00beaf581ba803f007c0d08c9d003e0684a34858f0b5200a432880d8803f033c04b8075003e068437e896728d24be4750802f010e08fc8b291550a96150c28a840b20fa57ac0ea81df208642a401e8ff4810f025c0178451174100be06786fd12ce4be47508087012e01d400f81a128d202ec017915b23f608fc2a18bc2805f1bf44b3801f034200ba05dc58f017617cc5d5823f1bc9021e06786fd12ce4be4750809700ea007c0d0802f18f611448fd915b0a8608fc5ed402fa5f2542c2348467005e021ca9582510639033e37e96af0342000c2a0809718f605e4655409780ea4be407a8cc918f235f46454075a5f232d400f86fd0f0e19aca34858f12ce4be403a810101ae114404b91d501a217c448d88c92552220447289cd013a033c346862309b20bbc85b915a819f18dc17282e922b6403cb0e80ce81a347f42f98126812f068408080030dfa259c97c950b08d254e401787392e5e049c2f982e080eb025c03a8c86812f03dc57581a10dfa51a42c785f101a2114404b80030be61cc467986cb2616100204bc0d10be251a408a8097022504562a081790b52363207bcc8709d201d42f880d101ee044c2a081790b0e3632089c6f70dfa1cc46cf85071bfe2e1419d8bf681ef321c03a80d10dae13a4a34858f0ca217ccae185871b15034669885f31a5d01d663a86d71236230c3d2942d2f0a367a00fc6fd12ce4be40d2801f01a22cac586865100ea246c46187a527f2321a03ac5f31651007e0d286fd28d2163c4b392f9003e03dc05d85f300ea35f458d40f7822635f458e40bb8bce37dc48d401f8dfa259c00f8ae70342069400192f90e8e2c4405d8add0a0e076c39a80410b8a4f3c8ea40bb8dee16fc05d865117ae13a4584401f834e06840d280030dfa1e1c335864328d2163c4b392f9003e194407b8b0b1622045434588e30f4a04744c983e524e62b7208ac5f3161d03de6be80f70be21cc4365886b190903de3288faf11ca238c9548173052d007e05d8115003e03da0d3c5a928d1069637e896715f906862d59468833b0134237927f260616da0cdc0b1024208740924199a57e2f3a076ccb9193e03b45f88a3b17a1065e6338119145a31b20c9c0670052) (ReplayFast.packedGroup 6 0x1165a191b9023101063a3868507c1009633786f50251003e00780010d85003e007802500823c042a6804902da2f146c989150f4e0112024cd93122a1e9c68880458b2216c2020c00f0d9a194401284950ce2010416f8f0110d6010c2c9802d246e05cc5038d930096570c2a9887b11c6242c07286a925d648e4060806128b1010678086cd10d600d491b8b18804b009400781472f7e3c0402080450d9a48dc7198035163901166c98913118e176c0b68b91179901060008150804b003c642816d174d003e656800f00be009463e8651008238ec2c98cb8808719440b9859327d50106bdf8b751972357c24a850d0ca205cc2c9887b115e238c02584d1120a16c4bb3804d08de054c2fe8a172939009602f8c7d193e194433c8c8e801f017c3818681028e00940208cb9193e003c0218ce300a23452021c4ed0ca219e418488a508ca316a020c147193e017c6948041197100960a38c9f00be32e40128d29008335f46424025828e32e40078025193e1c0c02f865109da010449e95c31562010c0b44041802a059a012c147193e017c32880c51972003c65684ed004a0ffc02095c31a2a60b42da97c9002d009602f8147197232b464f84ed001e1944000893d16aa0094ae18c2f07d20cf412380ec808704c4b60402387d2008a020c6cd0b91009649e874e803f102498e40198746049200ac019002a007c012804300de0102021c06f00120cbc328840905da00cc18d8a892baa24743d293f901310106197811b0065009600f80150032102420b8c1d172e1b8c605401f802a007c20b80e6803f006401040158032102400a801f016e19bc0128a892baa248446980a50d21009633786550d22238490895d5022d007e00c806f002a102400f80250ada05fc26d90c10082538c0ee81cb03c63f3c84e91050312023c0a294f50a1a04d405b4041803201bc00f801500421024012817f09b643042b682df0082071c80b909d01be1c5a020c01f00320054010806f081200940bf84db0ada0b7c02081e1220a405c84e90c10d82382a020c01f003200541de806f081200940bf84db0e92141c16c81e700820384231814f0f16057a020c01900de102400a801f004a05fc0f382cb249a008426d8749062e141c1a695eb00821ae4b7e9837031e010c09f80f9220a527c8324043810604e40ad911d022200c2020c3bd0abe01149c78b2d029e598c0aa402580da02dc033806b257a046200fc019002a161c00f80b3013a0164544809f1eda028200fc1650caa0a1c03680b700ce0324055806a802b006400a8aa700320054204825b067e2ed200ac66f0812005432884091512575448e87a527f22a5200cc41d0032007c04081430efe1df403680250092010402140498972000a021c41d065e01e48c64041883a050c37e80010a820c84020802b0a8600a2020c41d065e161c26d9173036243d2012c0010dfa01b409081430caa009408380fd0bd60152012c14300820424012811680831954015806b0bd60322012c2870caa0bc40ac80f4803f102420e80190002007c0128c8718ea19c440b86512d724fe2012c025005a30245d08a93137231ba016c6512e92238c3d281730c950096328955d00fe38c4ada401f8b521bf420e832f0a0e05fc25c858705b2000cbd580d5031a17c400f802518b231bc9f981831225009626d865101e65de40e588e321ea1e9464393f318c1007eaae807f02de343200cc32f01f604c401980812aba02643668019303e61fca0297f90059006607d813101021944000832f0066557402d81471b26244c46980da802f1b5c94994112979002600497af0012005c57a8335009d005e0008b030026042456d817d0012486453e83ed0cde2b8437a920f15ed002600080130812021448e87a5021219449fc8af0800338240518049003e1a14012829908325f840be94a10d6a0a74b9583590c9a004c02b80070d8e0f94a228131017e005c00487670e960ef402085f12f2e4f6c03e98950216006402184e31d7e17440e688b5028236ec9098e4b00ba498c0dc8fa70002104c877400190a2213c3d787e90001017602e81b91f4d01760f987ef0fea1f9c426800108264c0c03d82692221012600f868502fa52841ac864d0026106402b80072fc200941f29445026202fc00b8767077a01042f8979727b601f4c4a80190086138c75f81cd216a42840a084130d2a0122020c04113ee244c4699767168a2a4cc5d8c76808302c40cd81250192019c36f85ec803f161c00f403d8ca2164c486401f802e042400f813100821c2400b80130ca2251457b8af514fa2bbc33884950b2605cc71d887b115e238c26884d70b6216dcba480dd02a60c7c0ce401f803e00f2020c00907f201044b6403d80ba00f44b6405d80260cbc0818081048203fc3668bc92f0a24543d39877098200b202bc01702fa5d1c1ef86431afe013e0398af6808302542594017af8a005c0f8801300820c6c16f8bc9028619447048a991526012e2c9817325d1005e20d804b18a20024025878d0026010418d801705be5f145e4814315322a4c32880350d361b64ac7850907ca14da025c04f0082004c18d82df1c1216ac0ea804b07ca5f140098bc902862a6454b8a351525012e00994c128b6012a027c20b0026010418d82df1c1216acbe597c500972f240a18a99152e2a4c31e8a828083))) (q (ReplayFast.packedGroup 6 0xe438f8ba709c2043440f973706ce0e3a005c587000500260018dc1000b00340058c11001a3c040068c87002e05f400d801914ae1c04002800d00061cf4275929330ea24444859211003a163c5d495b325c21024004829d05125e6c0c580ad018e00c419c80a70a6a517422f8c78803b509c37a8ba88037005c032800d1e01005e00c8005001a325cbfd8c86800b0004002400d803200340008050801b00340058c08801b006400586510ce212542c98043009605cc028815310f6238c00084d1120a3ebcba48985131211bca52400b8032194400d800d0eaa244c485887f25d6002c33884950612164c01e804309ae1a6c2b9803500c5002e00d80190ca200343aa800b003e2d1419e801d006e005a00ec6d92f7e31c41238ba0802f002c5a2833d00360064328800d0eaa242c91c92eb003e510c1e48aef0c665efc024400d98ea007c00c856d001e1bf40058a570036194464387511b56242c2c792392f820032005c00b002e2a6c00c801f0036002c00b8c750ca20a1c00a8c8713ee36ac489858f1f62503c65a40178042002c00d801913ee244c469801d15260a1c63789150f4e205400f856d001e1bf41a686512f825efc2c78c7125160acc00b96690b690086005801b003227dc48988d3003a2a4c3238aee8017007c00c856d001e1bf400d80030ca2002c4fb89131216234c975801d00422bbc00d801913ee244c469801d121648e4027402180825efc026401d803201147d7400b98ea321c6598dab0602163c005401b8032194400d8c890daa0074489874e803b0ef400c801b000600ac64483e518de1254338856d0e7a4d8414192ed062e00b4643401b8032194427593f912164bac00e8671092a0c2400d8cb2803b242c975801f003215b400786fd0ca231dc2de801d091e011c90a8aef0b1e5f0200ec01907d62a4c1f283bd0046000c33380c501521b5c001856d003e31d40208aef18ee199c48988c70032003c37e874717420cfc12396f918e231e434096f3073600e422f82950039007e00c805118ea0064c3a800480371cf4489890b26c24bac1e29726800b001400c400d95ee4dcc5d4400baf822bda002c0511979000e0518021004a000c0008c80800700940108c81004a31bc01280eb004a00140b180191812136c32893f907ca000c7a6981f0065000e0128c7509b6006432893f9001631c400180330a863d0a005c01b003e3d8c0cf8c77025e0dda002c00b026200140038131004a136c63e94052405002e0128c0909b6009400f80190ca21d6448988752f02234c006862f0c4e3d3400584af08aa1a2c00d800701c63bc47a189a1004d0036012801f00321d640148409006613cc2d29217030200342c098108053009400f80190eb2242c91c8033005205ac1e58ba08067244400c86d718e213a40298ba0805300643ac890b2472244c46988750ca23d8cc068b45091e2cec727948b2b1212bc31684550d1609a460040258042007c26d80290032358c0128001198d009601480191ac632cc00c816f0ca24fe448988d316ce09a443a8d4d092212bc0b8887f1ac635f40198025182500ce07182690ce216fc7a681310e12183446588cd10ca4d2499f81950246023492780770c8e032a014c6710032194464980010052093c966402998160064019891311a600a45b3403386ba3222014c2690922006432888751a9a12bc23a80250b7a16fc2e08f4d088204c443087092f45009624886710ca21cf4a478df90122061a010c01f00321cf43b3806f0042136c7a68025190e166c095817a804b124400c866f0ca21b5c9f98d63122621d44698df9095e2d9c152820519650086637801f00324fcc485921100422e84b8c8c08804300945d04019805202dc0c9806d003200a405b85950041006601480b7003200cc035803f00d9006600c8021806601aa00cc029016e19bc00c876b0dea045a00cc91f0812015401480b70e7e008403384eb022e04cc37a94af003202c202ac029016e0154204931d02650156036803300d600a405b803f8ede229c0ae4033805202dc2c385a700da03242cd80548053015c0148067006600fc035405780ce00cc035800101ce1d0c03697bf02120324339828d092a5f0c4529361024900ce3b380010b0e00ca02ac4db031101462b6892900a231bc640959d0dea2e82028c65125a638ec649404fa6e62e82026c48f009323a4638404593ee242c975891311a621fc3288671007a12542c997492f86010c482815304d226944d48936806702dc03680a30066000c2d480450052007c73880c8808b00a42a1806680675efc00f80e7019204243a18671051a019c6d28124803f046400f8033132e266c6308b430db2004c62c80452f7e03c462e4045803e004c32880330002022c5a186d90ea2242c91c8c0715da4dcc5cf4033803e00cc62e84b9014500ce0098c5b18c235f462c401f98da004c02481190cde194402a817d003e0144204921918a25fc419a858f008a36b462e401f809e046433780490ece01bc0268033003e317ca5a8c5a809b0124bcd83e5009900ce197803280ab1b5c62d405180a2316a019cd0d00650146028858f02321b5c024805518be0f5c1f296ef173d015608c86d70b2a56cc5dc405182ee0462027c5a119d6166c66e404d8232317c1648c5880932e7c603840d0232316c36b95b30025) (q (ReplayFast.packedGroup 3 0x19bc5d386f50c222d2c36c92232b92505c489840914ca22f414e80ad031601c4653934d243a32a421980ef0b3d002e00a97ae8013001c0178002800f000c2c38007000a004400280071962006464286d70d61001e0058007000a3214639800500325efc6528d7d1929001e00c80050016001cada8ca5005a31ca003c00500162bd400c8c850dae26bc4d987470012000c6528c73001e4a4c078802d0dfa244c4858915192a0c5c46992390f4e3ebc2f88007001a008c1578ba6801b199c062850707fe00ec1d080a9015e6112003c6fd001600140048ca5000603143a38541000e16e4477903105a629440f88de304e6) (ReplayFast.packedGroup 0 0x130006161c0038009001605f40008005000600643288cb11532)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37856 : (runProg 6 (evenMask 217) (s37856,get4 s37856 0) p37856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h79 h91 h96 h103 h106 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37856 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z6995 u40 40),(R u1 Z8 1)⟩,⟨(R u79 (R u78 Z786 78) 79),(R (R Z4540 u103 103) u120 120),(R Z7835 u40 40),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1544,(R (R Z5503 u91 91) u120 120),Z1544,Z1544⟩,⟨Z2678,Z6061,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z170 68),Z3686,(R Z7232 u40 40),(R u68 Z170 68)⟩,⟨Z1018,(R Z5066 u112 112),Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),Z6314,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R Z7476 u40 40),(R u1 Z396 1)⟩,⟨Z1165,(R (R Z5245 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2140,(R Z5696 u114 114),Z2140,Z2140⟩,⟨(R u121 Z3028 121),Z6534,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4354 u91 91) u120 120),(R Z7661 u40 40),(R u78 Z631 78)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨(R u110 Z2330 110),(R Z5806 u114 114),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3256,Z6767,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,Z7042,(R u65 Z26 65)⟩,⟨Z887,Z4590,Z887,Z887⟩,⟨Z1659,Z5524,Z1659,Z1659⟩,⟨(R u53 Z2722 53),Z6129,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R Z7301 u40 40),(R u65 Z208 65)⟩,⟨Z1070,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1070,Z1070⟩,⟨(R u117 Z1917 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2921 57),(R Z6377 u40 40),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z462 u14 14),Z3884,(R Z7516 u40 40),(R Z462 u14 14)⟩,⟨Z1198,(R Z5276 u106 106),Z1198,Z1198⟩,⟨Z2220,(R Z5723 u103 103),Z2220,Z2220⟩,⟨Z3091,Z6570,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4427 u32 32) u96 96) u103 103),(R Z7699 u40 40),(R u78 Z686 78)⟩,⟨Z1404,(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),Z1404,Z1404⟩,⟨Z2415,(R (R Z5841 u112 112) u114 114),Z2415,Z2415⟩,⟨Z3323,Z6819,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,(R Z7101 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R Z4628 u114 114),Z938,Z938⟩,⟨Z1736,Z5558,Z1736,Z1736⟩,⟨(R u117 Z2744 117),Z6190,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z264,Z3784,(R (R Z7387 u40 40) u64 64),Z264⟩,⟨Z1113,Z5157,Z1113,Z1113⟩,⟨(R u110 Z1964 110),(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u121 Z2941 121),Z6438,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,Z4192,(R Z7572 u40 40),Z546⟩,⟨(R u121 Z1268 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R (R Z5748 u103 103) u120 120),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6650 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z7754 u40 40),(R u79 Z734 79)⟩,⟨Z1450,(R Z5453 u91 91),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5869 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,(R Z6857 u40 40),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R Z7160 u40 40),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4668 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1813 u103 103),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2763 53),Z6254,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3826,Z7432,(R u4 Z345 4)⟩,⟨Z1130,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1130,Z1130⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5657 u103 103) u114 114),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2973 121),(R Z6492 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4275 u106 106),(R (R Z7622 u40 40) u64 64),(R u68 Z586 68)⟩,⟨Z1316,Z5362,Z1316,Z1316⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5782 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u110 Z3203 110),(R Z6710 u64 64),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4464 u32 32) u96 96),(R Z7790 u64 64),(R u79 Z750 79)⟩,⟨Z1498,(R Z5473 u91 91),Z1498,Z1498⟩,⟨Z2648,Z5990,Z2648,Z2648⟩,⟨Z3427,(R Z6931 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z7010 u40 40),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4556 u106 106),(R (R Z7842 u40 40) u64 64),(R u65 Z840 65)⟩,⟨Z1553,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1553,Z1553⟩,⟨Z2683,(R Z6077 u40 40),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z174 68),Z3713,Z7250,(R u68 Z174 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1863 68),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2872,Z6330,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R Z7488 u64 64),(R u65 Z418 65)⟩,⟨Z1174,(R (R Z5258 u103 103) u106 106),Z1174,Z1174⟩,⟨(R Z2159 u46 46),Z5701,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3052,Z6542,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4371 u32 32) u96 96),Z7671,(R u78 Z635 78)⟩,⟨Z1348,(R Z5403 u114 114),Z1348,Z1348⟩,⟨(R u110 (R u78 Z2384 78) 110),Z5815,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3260,Z6780,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7052 u64 64),(R u65 Z30 65)⟩,⟨Z895,(R Z4600 u114 114),Z895,Z895⟩,⟨(R u65 Z1694 65),(R (R Z5532 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2727 53),Z6142,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R Z7331 u64 64),(R u65 Z218 65)⟩,⟨Z1088,(R Z5132 u114 114),Z1088,Z1088⟩,⟨Z1943,(R (R Z5627 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u57 Z2928 57),Z6394,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z3935 u106 106),Z7526,(R u78 Z472 78)⟩,⟨Z1209,(R (R Z5292 u112 112) u114 114),Z1209,Z1209⟩,⟨Z2225,(R Z5729 u103 103),Z2225,Z2225⟩,⟨Z3095,Z6594,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7718 u40 40),(R u78 Z690 78)⟩,⟨(R Z1419 u32 32),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u79 Z2443 79),(R (R Z5849 u112 112) u120 120),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3341,Z6824,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3602,Z7115,(R u4 (R u1 Z90 1) 4)⟩,⟨Z950,Z4642,Z950,Z950⟩,⟨(R (R Z1763 u106 106) u114 114),Z5565,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2751 117),Z6202,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3791,(R Z7405 u40 40),Z281⟩,⟨Z1117,(R Z5165 u112 112),Z1117,Z1117⟩,⟨(R u110 Z1968 110),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2945 121),Z6453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4204 u32 32) u96 96),Z7586,(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R (R Z5755 u106 106) u114 114),Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6662 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4450 u32 32) u96 96),Z7760,(R u79 Z738 79)⟩,⟨Z1469,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,(R Z6869 u40 40),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,(R Z7182 u40 40),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z4683 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u103 103),(R (R Z5595 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6282,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,(R Z7443 u64 64),(R u68 Z366 68)⟩,⟨Z1137,Z5227,Z1137,Z1137⟩,⟨(R u57 Z2086 57),(R Z5671 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),Z6498,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4292 u114 114),Z7635,(R u68 Z592 68)⟩,⟨Z1325,(R (R Z5375 u106 106) u112 112),Z1325,Z1325⟩,⟨(R Z2293 u112 112),(R Z5787 u106 106),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3228,(R Z6725 u40 40),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4468 u32 32) u96 96),(R Z7802 u64 64),(R u79 Z754 79)⟩,⟨Z1507,(R Z5478 u91 91),Z1507,Z1507⟩,⟨Z2660,(R Z6006 u40 40),Z2660,Z2660⟩,⟨Z3443,(R Z6945 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7022 u40 40),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z4568 u106 106) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1571,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨Z2701,(R Z6098 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z181 1),Z3721,(R Z7256 u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1056 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6350,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,Z7503,(R u65 Z427 65)⟩,⟨Z1179,(R Z5263 u103 103),Z1179,Z1179⟩,⟨Z2194,(R (R Z5708 u103 103) u106 106),Z2194,Z2194⟩,⟨(R Z3073 u64 64),Z6550,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4396 u112 112),(R Z7676 u40 40),(R u79 Z641 79)⟩,⟨Z1358,(R Z5408 u120 120),Z1358,Z1358⟩,⟨Z2402,(R Z5823 u114 114),Z2402,Z2402⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6787 u40 40),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,Z7071,(R u65 Z34 65)⟩,⟨(R Z914 u114 114),Z4611,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1706,(R Z5540 u103 103),Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6162,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z244,Z3761,(R Z7352 u64 64),Z244⟩,⟨Z1098,(R Z5145 u103 103),Z1098,Z1098⟩,⟨(R Z1949 u46 46),(R (R Z5631 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),Z6409,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4136,(R Z7540 u40 40),(R Z514 u15 15)⟩,⟨(R Z1231 u120 120),(R Z5300 u114 114),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2234,(R (R (R Z5734 u103 103) u112 112) u120 120),Z2234,Z2234⟩,⟨Z3099,Z6610,Z3099,Z3099⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4438 u32 32) u96 96),(R Z7726 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5855 u114 114),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3355,(R Z6833 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3609,(R Z7131 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4652 u112 112) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R Z5575 u114 114),Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z6222,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3799,(R Z7417 u40 40),(R Z307 u15 15)⟩,⟨Z1121,(R Z5176 u112 112),Z1121,Z1121⟩,⟨(R Z1998 u40 40),(R (R (R Z5647 u32 32) u96 96) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2949 57),(R Z6469 u40 40),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4236,(R Z7599 u40 40),(R u4 Z563 4)⟩,⟨Z1299,(R (R Z5347 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2258,(R (R Z5772 u106 106) u112 112),Z2258,Z2258⟩,⟨(R Z3180 u64 64),(R (R Z6671 u40 40) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7770 u40 40),(R u79 Z742 79)⟩,⟨Z1474,(R (R Z5461 u91 91) u103 103),Z1474,Z1474⟩,⟨Z2583,Z5962,Z2583,Z2583⟩,⟨Z3413,(R Z6883 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3671,(R Z7196 u40 40),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),Z4704,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z6298,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,Z7461,(R u68 Z377 68)⟩,⟨Z1151,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨(R u57 Z2102 57),Z5686,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R Z6509 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4310,Z7643,(R (R Z620 u14 14) u15 15)⟩,⟨Z1330,(R Z5381 u106 106),Z1330,Z1330⟩,⟨(R Z2318 u46 46),Z5793,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),Z6734,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z758,(R Z4488 u112 112),(R (R Z7807 u40 40) u64 64),Z758⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5485 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2666,(R Z6026 u64 64),Z2666,Z2666⟩,⟨Z3470,Z6964,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R Z7030 u64 64),(R u65 Z22 65)⟩,⟨Z865,(R Z4579 u106 106),Z865,Z865⟩,⟨Z1594,(R (R Z5518 u32 32) u96 96),Z1594,Z1594⟩,⟨(R Z2716 u114 114),Z6114,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u1 Z192 1),Z3727,(R Z7280 u40 40),(R u1 Z192 1)⟩,⟨(R u117 Z1064 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2916 57),Z6362,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,Z3880,Z7510,Z436⟩,⟨Z1183,(R Z5268 u106 106),Z1183,Z1183⟩,⟨Z2210,(R Z5717 u103 103),Z2210,Z2210⟩,⟨Z3085,Z6562,Z3085,Z3085⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4422 u32 32) u96 96),(R Z7686 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1394,(R Z5423 u91 91),Z1394,Z1394⟩,⟨Z2407,(R Z5833 u120 120),Z2407,Z2407⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z6801,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,Z7085,(R u4 (R u1 Z38 1) 4)⟩,⟨Z919,Z4620,Z919,Z919⟩,⟨Z1726,(R Z5549 u106 106),Z1726,Z1726⟩,⟨(R u117 Z2738 117),Z6174,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3776,(R Z7377 u40 40),(R Z253 u14 14)⟩,⟨Z1104,(R (R Z5153 u106 106) u120 120),Z1104,Z1104⟩,⟨(R u110 Z1955 110),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2937 121),Z6422,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4140 u32 32) u96 96),(R Z7555 u40 40),(R u79 Z520 79)⟩,⟨Z1235,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1235,Z1235⟩,⟨Z2238,(R (R Z5742 u103 103) u114 114),Z2238,Z2238⟩,⟨Z3103,(R Z6630 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7748 u40 40),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5447 u91 91) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5860 u114 114),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3373,Z6843,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,(R Z7151 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z973 4),(R (R Z4659 u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1790,Z1790⟩,⟨(R u53 Z2759 53),Z6238,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3805,Z7427,Z334⟩,⟨Z1126,Z5192,Z1126,Z1126⟩,⟨Z2003,(R (R Z5651 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u57 Z2953 57),Z6486,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4261 u32 32) u96 96),Z7615,(R u68 Z577 68)⟩,⟨Z1308,(R (R Z5351 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2267,(R (R Z5776 u106 106) u114 114),Z2267,Z2267⟩,⟨(R (R Z3184 u46 46) u64 64),Z6682,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4460 u32 32) u96 96),(R Z7784 u40 40),(R u79 Z746 79)⟩,⟨Z1487,(R (R Z5468 u91 91) u106 106),Z1487,Z1487⟩,⟨Z2634,Z5978,Z2634,Z2634⟩,⟨Z3420,Z6910,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3680,Z7220,(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),Z4731,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),Z6304,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z3854,(R Z7468 u40 40),Z387⟩,⟨Z1161,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z5690 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z6526,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7651 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1336,Z5388,Z1336,Z1336⟩,⟨(R u110 Z2323 110),(R Z5800 u112 112),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3244,(R Z6747 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4528 u103 103) u112 112),(R (R Z7822 u40 40) u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1534 78),(R (R Z5493 u91 91) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2671,Z6046,Z2671,Z2671⟩,⟨Z3485,(R Z6976 u40 40),Z3485,Z3485⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7000 u64 64),(R u1 Z9 1)⟩,⟨Z811,(R Z4544 u103 103),(R (R Z7836 u40 40) u64 64),Z811⟩,⟨(R u78 Z1545 78),(R Z5506 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2679,Z6062,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z171 68),Z3707,(R Z7237 u64 64),(R u68 Z171 68)⟩,⟨Z1023,(R (R Z5075 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),Z6318,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R Z7477 u40 40),(R u1 Z398 1)⟩,⟨Z1167,(R (R Z5246 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2145,(R Z5697 u114 114),Z2145,Z2145⟩,⟨(R u121 Z3036 121),Z6537,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4364 u91 91),Z7665,(R u78 Z632 78)⟩,⟨Z1343,(R Z5398 u112 112),Z1343,Z1343⟩,⟨Z2347,Z5808,Z2347,Z2347⟩,⟨Z3257,(R Z6773 u40 40),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,Z7043,(R u65 Z27 65)⟩,⟨Z888,Z4592,Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5525 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),Z6130,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R Z7306 u64 64),(R u65 Z212 65)⟩,⟨Z1076,(R (R Z5124 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1919 u103 103),(R (R Z5624 u32 32) u96 96),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2922 57),(R Z6378 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z464,Z3885,(R Z7521 u64 64),Z464⟩,⟨(R Z1203 u32 32),(R Z5281 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,(R Z5724 u103 103),Z2221,Z2221⟩,⟨Z3092,(R Z6578 u40 40),Z3092,Z3092⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z7704 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1410,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1410,Z1410⟩,⟨Z2418,(R (R Z5842 u112 112) u114 114),Z2418,Z2418⟩,⟨Z3327,Z6820,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,(R Z7106 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4632,Z940,Z940⟩,⟨Z1738,(R Z5559 u112 112),Z1738,Z1738⟩,⟨(R u117 Z2745 117),Z6193,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3786,(R Z7396 u64 64),(R u78 Z268 78)⟩,⟨Z1114,(R Z5158 u112 112),Z1114,Z1114⟩,⟨(R u110 Z1965 110),(R (R (R Z5640 u32 32) u96 96) u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2942 121),Z6442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4196 u91 91),Z7576,(R u4 Z548 4)⟩,⟨(R u121 Z1270 121),(R (R Z5340 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R (R Z5749 u103 103) u120 120),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6653 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R (R Z4447 u32 32) u96 96) u114 114),(R Z7756 u40 40),(R u79 Z735 79)⟩,⟨Z1453,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1453,Z1453⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z6862 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7161 u40 40),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z4672 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1814 u103 103),(R (R (R Z5592 u32 32) u96 96) u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2787 117),Z6262,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3827,(R Z7433 u64 64),(R u4 Z346 4)⟩,⟨Z1132,(R Z5214 u91 91),Z1132,Z1132⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5660 u103 103),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2976 121),Z6493,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4276 u106 106),Z7625,(R u68 Z587 68)⟩,⟨Z1317,(R Z5371 u103 103),Z1317,Z1317⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5783 u106 106) u120 120),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u110 Z3204 110),Z6716,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4465 u32 32) u96 96),Z7794,(R u79 Z751 79)⟩,⟨Z1499,(R (R Z5475 u91 91) u114 114),Z1499,Z1499⟩,⟨Z2649,Z5994,Z2649,Z2649⟩,⟨Z3428,Z6933,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R Z7015 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4560 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1564,Z1564⟩,⟨Z2684,(R Z6078 u40 40),Z2684,Z2684⟩⟩,⟨⟨Z175,Z3716,(R Z7251 u40 40),Z175⟩,⟨(R u53 Z1036 53),(R (R Z5095 u91 91) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6342,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,Z7489,(R u65 Z421 65)⟩,⟨Z1176,(R Z5260 u103 103),Z1176,Z1176⟩,⟨(R Z2161 u46 46),(R Z5702 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3061,(R Z6545 u40 40),Z3061,Z3061⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4372 u32 32) u96 96),(R Z7672 u64 64),(R u79 Z637 79)⟩,⟨Z1349,(R (R Z5404 u114 114) u120 120),Z1349,Z1349⟩,⟨(R u110 (R u78 Z2394 78) 110),(R (R Z5817 u112 112) u114 114),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3261,Z6781,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R Z7062 u40 40),(R u65 Z31 65)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨(R u65 Z1698 65),(R (R Z5536 u103 103) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R Z6146 u40 40),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R Z7337 u40 40),(R u65 Z219 65)⟩,⟨Z1090,Z5137,Z1090,Z1090⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5628 u32 32) u96 96) u120 120),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2929 57),(R Z6398 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z478 78),Z3963,Z7528,(R u78 Z478 78)⟩,⟨Z1211,(R Z5293 u112 112),Z1211,Z1211⟩,⟨Z2228,(R Z5730 u103 103),Z2228,Z2228⟩,⟨Z3096,(R Z6597 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7720 u40 40),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2446 79),(R Z5850 u112 112),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3351,Z6826,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3603,(R Z7117 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z956,Z4644,Z956,Z956⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5566 u112 112) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2752 117),Z6206,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3793,(R Z7410 u64 64),(R Z302 u15 15)⟩,⟨Z1118,Z5170,Z1118,Z1118⟩,⟨(R u110 Z1970 110),(R (R Z5644 u32 32) u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2946,Z6454,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R Z4212 u103 103),(R Z7587 u64 64),(R u4 Z557 4)⟩,⟨(R Z1282 u91 91),(R (R Z5344 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2249,(R Z5760 u106 106),Z2249,Z2249⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6666 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4452 u32 32) u96 96),(R Z7762 u64 64),(R u79 Z739 79)⟩,⟨Z1470,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1470,Z1470⟩,⟨Z2576,Z5935,Z2576,Z2576⟩,⟨Z3388,(R Z6871 u40 40),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,Z7186,(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4688 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R (R Z5596 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2806,Z6286,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z3831,(R Z7447 u40 40),(R u68 Z367 68)⟩,⟨Z1141,(R Z5229 u114 114),Z1141,Z1141⟩,⟨(R u57 Z2089 57),(R Z5680 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3001 57),Z6501,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,Z4296,(R Z7637 u40 40),Z599⟩,⟨Z1326,(R (R Z5376 u106 106) u114 114),Z1326,Z1326⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5788 u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),(R Z6730 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4472 u103 103),(R Z7803 u40 40),(R u79 Z755 79)⟩,⟨Z1509,(R (R Z5481 u91 91) u112 112),Z1509,Z1509⟩,⟨Z2661,Z6010,Z2661,Z2661⟩,⟨Z3445,(R Z6953 u40 40),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7024 u40 40),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4572 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5515 u32 32) u96 96) u114 114),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6100 u64 64),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z182 1),Z3722,(R Z7259 u40 40),(R u1 Z182 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6354,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R Z7506 u40 40),(R u65 Z428 65)⟩,⟨Z1180,(R (R Z5264 u103 103) u120 120),Z1180,Z1180⟩,⟨Z2196,(R (R Z5712 u103 103) u106 106),Z2196,Z2196⟩,⟨(R Z3074 u64 64),Z6557,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4398 u114 114),(R (R Z7677 u40 40) u64 64),(R u78 Z679 78)⟩,⟨Z1363,Z5410,Z1363,Z1363⟩,⟨Z2403,(R Z5825 u114 114),Z2403,Z2403⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6792 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7076 u40 40),Z35⟩,⟨(R Z915 u114 114),Z4612,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1712,(R Z5542 u106 106),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z6166 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3762,(R Z7361 u64 64),(R Z249 u14 14)⟩,⟨Z1100,(R Z5146 u103 103),Z1100,Z1100⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2933 121),Z6410,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4137 u32 32) u96 96),(R Z7546 u40 40),(R Z515 u15 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5301 u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2235,(R (R Z5736 u103 103) u112 112),Z2235,Z2235⟩,⟨Z3100,Z6618,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4439 u32 32) u96 96),(R Z7735 u40 40),(R u78 Z695 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z5856 u114 114),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3357,(R Z6838 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3611,Z7132,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z968 u91 91),(R Z4655 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R Z5576 u114 114),Z1787,Z1787⟩,⟨(R u53 Z2756 53),Z6226,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3800,Z7421,(R u79 Z315 79)⟩,⟨Z1123,(R Z5177 u112 112),Z1123,Z1123⟩,⟨(R Z1999 u40 40),(R (R (R Z5648 u32 32) u96 96) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u57 Z2950 57),(R Z6470 u40 40),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4240 u120 120),Z7602,(R u4 Z564 4)⟩,⟨Z1300,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1300,Z1300⟩,⟨Z2261,(R (R Z5773 u106 106) u112 112),Z2261,Z2261⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6672 u40 40) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4457 u32 32) u96 96),(R Z7776 u40 40),(R u79 Z743 79)⟩,⟨Z1476,(R (R Z5462 u91 91) u103 103),Z1476,Z1476⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3672,Z7197,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R Z4714 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2810 53),Z6301,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3839,(R Z7462 u40 40),(R u68 Z378 68)⟩,⟨Z1157,(R (R Z5238 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u121 Z2121 121),(R (R Z5687 u112 112) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z6510 u40 40),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4312,(R Z7646 u40 40),(R (R Z621 u14 14) u15 15)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨(R Z2319 u46 46),Z5794,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3237,Z6736,Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4504,(R Z7817 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1531,(R Z5487 u91 91),Z1531,Z1531⟩,⟨Z2667,Z6030,Z2667,Z2667⟩,⟨Z3471,(R Z6965 u40 40),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R Z7035 u64 64),(R u65 Z23 65)⟩,⟨Z869,(R Z4580 u106 106),Z869,Z869⟩,⟨(R u79 Z1595 79),(R (R Z5519 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2717 u120 120),Z6118,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R Z7281 u40 40),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2917 57),Z6366,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,Z3881,(R Z7511 u64 64),Z440⟩,⟨Z1186,(R (R Z5271 u106 106) u114 114),Z1186,Z1186⟩,⟨Z2212,(R (R Z5718 u103 103) u112 112),Z2212,Z2212⟩,⟨Z3086,(R Z6565 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4423 u32 32) u96 96),(R Z7687 u64 64),(R u78 Z683 78)⟩,⟨Z1396,(R (R Z5425 u91 91) u114 114),Z1396,Z1396⟩,⟨Z2409,Z5837,Z2409,Z2409⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6803,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,Z7087,(R u4 (R u1 Z39 1) 4)⟩,⟨Z922,(R Z4622 u112 112),Z922,Z922⟩,⟨Z1729,(R Z5550 u106 106),Z1729,Z1729⟩,⟨(R u117 Z2740 117),Z6178,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3778,(R Z7382 u64 64),(R Z254 u14 14)⟩,⟨Z1105,(R Z5154 u106 106),Z1105,Z1105⟩,⟨(R u110 Z1959 110),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2938 121),(R Z6425 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4160,(R (R Z7556 u40 40) u64 64),(R u79 Z526 79)⟩,⟨(R u57 Z1239 57),(R (R Z5317 u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z5744 u103 103),Z2239,Z2239⟩,⟨Z3104,Z6634,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4443 u32 32) u96 96) u112 112),Z7749,(R u78 Z699 78)⟩,⟨(R Z1446 u96 96),(R (R Z5448 u91 91) u114 114),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2507,(R Z5862 u114 114),Z2507,Z2507⟩,⟨Z3375,Z6845,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3633,(R Z7152 u40 40),(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R (R Z4660 u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1793,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1793,Z1793⟩,⟨(R u53 Z2760 53),Z6242,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R Z7428 u40 40),(R u4 Z335 4)⟩,⟨Z1127,(R (R Z5195 u32 32) u96 96),Z1127,Z1127⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5652 u32 32) u96 96),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2954 57),(R Z6489 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4262 u32 32) u96 96),(R Z7617 u64 64),(R u68 Z580 68)⟩,⟨Z1310,(R Z5353 u106 106),Z1310,Z1310⟩,⟨Z2268,(R (R Z5778 u106 106) u114 114),Z2268,Z2268⟩,⟨Z3197,(R Z6685 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4461 u32 32) u96 96),(R Z7785 u40 40),(R u79 Z747 79)⟩,⟨Z1495,(R (R (R Z5469 u91 91) u106 106) u120 120),Z1495,Z1495⟩,⟨Z2635,Z5982,Z2635,Z2635⟩,⟨Z3422,(R Z6916 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3682,(R Z7221 u40 40),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),Z4732,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),Z6306,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3858,Z7472,(R u1 Z389 1)⟩,⟨Z1162,(R (R Z5242 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u121 Z2128 121),(R Z5692 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z6529 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4340 u91 91),(R Z7654 u40 40),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨(R u110 Z2325 110),(R Z5801 u112 112),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3245,Z6749,Z3245,Z3245⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4532 u103 103) u114 114),(R Z7826 u64 64),(R (R Z783 u15 15) u32 32)⟩,⟨Z1535,(R (R Z5494 u91 91) u114 114),Z1535,Z1535⟩,⟨Z2672,Z6050,Z2672,Z2672⟩,⟨Z3488,(R Z6981 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R Z7003 u40 40),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z4548 u103 103),(R Z7840 u40 40),(R u1 Z814 1)⟩,⟨(R u78 Z1546 78),(R Z5508 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2680,Z6070,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z172 68),Z3710,(R Z7242 u40 40),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R Z5082 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2847 117),Z6322,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3863,(R (R Z7478 u40 40) u64 64),(R u1 Z405 1)⟩,⟨Z1169,Z5256,Z1169,Z1169⟩,⟨Z2151,(R Z5698 u120 120),Z2151,Z2151⟩,⟨(R u121 Z3037 121),Z6538,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4369 u32 32) u96 96),(R Z7666 u64 64),(R u78 Z633 78)⟩,⟨Z1346,(R (R Z5399 u112 112) u120 120),Z1346,Z1346⟩,⟨(R u110 Z2382 110),(R Z5812 u120 120),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3258,(R Z6778 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7047 u40 40),(R u65 Z28 65)⟩,⟨Z890,(R Z4596 u112 112),Z890,Z890⟩,⟨(R u65 Z1689 65),Z5529,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),Z6134,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3738,(R Z7314 u40 40),(R u65 Z213 65)⟩,⟨Z1079,(R (R Z5125 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1924,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1924,Z1924⟩,⟨(R u57 Z2926 57),Z6382,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z465 u14 14),Z3886,Z7522,(R Z465 u14 14)⟩,⟨(R Z1207 u32 32),Z5287,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,(R (R Z5725 u103 103) u112 112),Z2222,Z2222⟩,⟨Z3093,Z6582,Z3093,Z3093⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7712 u40 40),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1415 u32 32),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2439,(R (R Z5847 u112 112) u120 120),Z2439,Z2439⟩,⟨Z3331,Z6821,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z7111,Z88⟩,⟨Z941,(R Z4636 u120 120),Z941,Z941⟩,⟨(R Z1760 u106 106),(R Z5560 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2747 117),Z6194,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3787,Z7399,(R u78 Z274 78)⟩,⟨Z1115,Z5162,Z1115,Z1115⟩,⟨Z1966,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1966,Z1966⟩,⟨(R u121 Z2943 121),(R Z6446 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4201 u32 32) u96 96),(R Z7577 u64 64),(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,(R Z5750 u103 103),Z2244,Z2244⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6654 u40 40),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z7757 u40 40),(R u79 Z736 79)⟩,⟨Z1455,(R (R Z5455 u91 91) u103 103),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5872,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R Z6863 u40 40),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R (R Z7162 u40 40) u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),(R Z4674 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R (R Z5593 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2788 117),(R Z6270 u40 40),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3828,(R Z7438 u40 40),(R u4 Z351 4)⟩,⟨Z1134,(R (R Z5216 u91 91) u114 114),Z1134,Z1134⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5662 u103 103),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2979 121),Z6494,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4290 u114 114),(R Z7626 u64 64),(R u68 Z589 68)⟩,⟨Z1319,(R Z5372 u103 103),Z1319,Z1319⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z5785 u106 106) u120 120),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3206,Z6719,Z3206,Z3206⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4466 u32 32) u96 96),(R Z7796 u64 64),(R u79 Z752 79)⟩,⟨Z1500,(R Z5476 u91 91),Z1500,Z1500⟩,⟨Z2658,Z5998,Z2658,Z2658⟩,⟨Z3430,Z6934,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7016 u40 40),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4566 u106 106) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,(R (R Z5512 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2690,Z6082,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z176 1),Z3718,Z7252,(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1865,Z1865⟩,⟨(R Z2881 u64 64),(R Z6346 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R Z7495 u40 40),(R u65 Z422 65)⟩,⟨Z1177,(R (R Z5261 u103 103) u112 112),Z1177,Z1177⟩,⟨Z2189,(R Z5704 u120 120),Z2189,Z2189⟩,⟨Z3067,(R Z6546 u40 40),Z3067,Z3067⟩⟩,⟨⟨(R u79 Z638 79),Z4388,(R Z7673 u40 40),(R u79 Z638 79)⟩,⟨Z1350,(R Z5405 u114 114),Z1350,Z1350⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R Z5819 u112 112) u120 120),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3263,Z6782,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7067 u64 64),(R u65 Z32 65)⟩,⟨Z911,(R Z4606 u120 120),Z911,Z911⟩,⟨(R u65 Z1700 65),(R (R Z5538 u103 103) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),Z6150,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3758,(R Z7342 u64 64),Z225⟩,⟨Z1093,(R (R Z5138 u103 103) u106 106),Z1093,Z1093⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5629 u32 32) u96 96),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2930 121),Z6402,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4124,(R Z7530 u64 64),(R Z490 u106 106)⟩,⟨(R Z1229 u96 96),(R (R Z5294 u112 112) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,(R Z5731 u103 103),Z2230,Z2230⟩,⟨Z3097,Z6602,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4436 u32 32) u96 96),(R Z7721 u40 40),(R u78 Z692 78)⟩,⟨Z1435,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1435,Z1435⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z5851 u112 112),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3352,(R Z6828 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3606,(R Z7122 u40 40),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z964 u91 91),Z4648,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R (R Z5568 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2753,(R Z6210 u40 40),Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),Z3794,Z7412,(R Z303 u15 15)⟩,⟨Z1119,Z5171,Z1119,Z1119⟩,⟨Z1973,(R (R Z5645 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z6462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4220,(R Z7591 u40 40),(R u4 Z560 4)⟩,⟨Z1288,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨Z2254,(R (R Z5762 u106 106) u114 114),Z2254,Z2254⟩,⟨Z3158,(R (R Z6669 u40 40) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7767 u64 64),(R u79 Z740 79)⟩,⟨Z1472,(R (R Z5459 u91 91) u103 103),Z1472,Z1472⟩,⟨Z2581,Z5954,Z2581,Z2581⟩,⟨Z3390,(R Z6872 u40 40),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,(R Z7187 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z4696 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2807 53),(R Z6290 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R Z7452 u64 64),(R u68 Z372 68)⟩,⟨Z1143,(R (R Z5235 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u57 Z2095 57),(R Z5681 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z6502,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z618,Z4308,Z7641,Z618⟩,⟨Z1328,(R (R Z5378 u106 106) u120 120),Z1328,Z1328⟩,⟨Z2295,(R Z5789 u112 112),Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z6732,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),Z4480,(R Z7805 u40 40),(R u79 Z756 79)⟩,⟨Z1518,(R (R Z5482 u91 91) u114 114),Z1518,Z1518⟩,⟨Z2663,Z6018,Z2663,Z2663⟩,⟨Z3446,(R Z6958 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7025 u40 40),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4576 u106 106) u120 120),Z859,Z859⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5516 u32 32) u96 96),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2714 u114 114) u120 120),Z6102,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R Z7264 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6358,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,Z7507,(R u65 Z430 65)⟩,⟨Z1181,(R Z5265 u103 103),Z1181,Z1181⟩,⟨Z2198,(R (R Z5714 u103 103) u106 106),Z2198,Z2198⟩,⟨(R Z3075 u64 64),Z6558,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4406 u120 120),Z7679,(R u78 Z680 78)⟩,⟨Z1364,Z5411,Z1364,Z1364⟩,⟨Z2404,(R Z5827 u114 114),Z2404,Z2404⟩,⟨(R (R Z3313 u96 96) u112 112),Z6797,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,Z7077,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z916 u114 114),Z4614,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1717,(R (R Z5544 u106 106) u112 112),Z1717,Z1717⟩,⟨(R u53 Z2736 53),(R Z6168 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z7364 u40 40),(R Z250 u14 14)⟩,⟨Z1101,(R Z5147 u103 103),Z1101,Z1101⟩,⟨(R u110 Z1952 110),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2934 121),Z6414,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z517,(R (R Z4138 u32 32) u96 96),(R Z7551 u64 64),Z517⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5302 u114 114),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2236,(R (R Z5737 u103 103) u112 112),Z2236,Z2236⟩,⟨Z3101,Z6622,Z3101,Z3101⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4440 u32 32) u96 96),(R Z7740 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5857 u114 114) u120 120),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3359,Z6839,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R Z7136 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z969 u91 91),(R Z4656 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,(R Z5583 u120 120),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z6230 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3801,Z7424,(R u79 Z321 79)⟩,⟨Z1124,(R (R Z5179 u114 114) u120 120),Z1124,Z1124⟩,⟨(R Z2000 u40 40),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2951 57),(R Z6471 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4254 u91 91),(R Z7604 u64 64),(R u4 Z566 4)⟩,⟨Z1302,(R (R Z5349 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2264,(R (R Z5774 u106 106) u114 114),Z2264,Z2264⟩,⟨(R (R Z3182 u46 46) u64 64),Z6677,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4458 u32 32) u96 96),(R Z7781 u64 64),(R u79 Z744 79)⟩,⟨Z1479,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1479,Z1479⟩,⟨Z2613,Z5970,Z2613,Z2613⟩,⟨Z3417,(R Z6895 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3675,(R Z7201 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R Z4716 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),Z6302,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3840,Z7466,(R u68 Z379 68)⟩,⟨Z1158,(R (R Z5239 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z5688 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z6513,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4314 u91 91),Z7647,(R (R Z622 u14 14) u15 15)⟩,⟨Z1334,(R Z5383 u112 112),Z1334,Z1334⟩,⟨(R Z2320 u46 46),Z5795,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3242,Z6740,Z3242,Z3242⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4518 u103 103),(R Z7820 u40 40),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2668,Z6034,Z2668,Z2668⟩,⟨Z3472,(R Z6970 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7036 u64 64),(R u65 Z24 65)⟩,⟨Z882,(R Z4584 u106 106),Z882,Z882⟩,⟨(R u79 Z1599 79),(R (R Z5520 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6122,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R (R Z7282 u40 40) u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2918 57),Z6370,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z456,Z3882,Z7513,Z456⟩,⟨Z1189,(R Z5272 u106 106),Z1189,Z1189⟩,⟨Z2216,(R (R Z5719 u103 103) u114 114),Z2216,Z2216⟩,⟨Z3088,(R Z6566 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4424 u32 32) u96 96),(R Z7691 u40 40),(R u78 Z684 78)⟩,⟨Z1397,(R Z5429 u91 91),Z1397,Z1397⟩,⟨Z2412,(R (R Z5838 u112 112) u114 114),Z2412,Z2412⟩,⟨Z3317,(R Z6805 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R Z7089 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨Z928,(R Z4624 u112 112),Z928,Z928⟩,⟨Z1734,Z5551,Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z6182,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3780,(R Z7385 u40 40),(R u78 Z262 78)⟩,⟨Z1107,(R Z5155 u106 106),Z1107,Z1107⟩,⟨(R u110 Z1961 110),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2939 121),(R Z6426 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4174 u120 120),Z7567,(R u79 Z532 79)⟩,⟨(R u57 Z1242 57),(R (R Z5320 u91 91) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,(R Z5746 u103 103),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6642,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4444 u32 32) u96 96) u112 112),Z7751,(R u79 Z732 79)⟩,⟨Z1447,(R Z5449 u91 91),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5864 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z6847 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3635,(R Z7157 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z978 4),(R Z4663 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R (R Z5589 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2761 53),Z6246,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3808,Z7429,(R u4 Z339 4)⟩,⟨Z1128,(R Z5197 u103 103),Z1128,Z1128⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5655 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2955 57),(R Z6490 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4264 u32 32) u96 96),(R Z7620 u40 40),(R u68 Z581 68)⟩,⟨Z1311,Z5355,Z1311,Z1311⟩,⟨Z2276,(R (R Z5779 u106 106) u120 120),Z2276,Z2276⟩,⟨(R u110 Z3198 110),(R Z6686 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4462 u32 32) u96 96),(R (R Z7786 u40 40) u64 64),(R u79 Z748 79)⟩,⟨Z1496,(R (R Z5471 u91 91) u106 106),Z1496,Z1496⟩,⟨Z2639,Z5986,Z2639,Z2639⟩,⟨Z3424,Z6917,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3683,(R Z7226 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),Z6309,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R Z7473 u64 64),(R u1 Z392 1)⟩,⟨Z1163,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1163,Z1163⟩,⟨(R Z2131 u106 106),(R Z5693 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3026 121),(R Z6530 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4346 u91 91) u114 114),(R Z7659 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1338,(R Z5390 u112 112),Z1338,Z1338⟩,⟨(R u110 Z2326 110),(R Z5802 u114 114),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3246,(R Z6758 u40 40),Z3246,Z3246⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4536 u103 103),(R Z7832 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1536 78),(R (R Z5497 u91 91) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2673,Z6054,Z2673,Z2673⟩,⟨Z3489,(R Z6986 u40 40),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R Z7008 u64 64),(R u1 Z11 1)⟩,⟨Z833,(R Z4553 u106 106),(R (R Z7841 u40 40) u64 64),Z833⟩,⟨(R Z1548 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2681,Z6074,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z173 68),Z3712,(R Z7247 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),Z5083,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6326 u40 40),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R Z7487 u64 64),(R u65 Z415 65)⟩,⟨Z1172,Z5257,Z1172,Z1172⟩,⟨(R Z2157 u46 46),Z5699,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3039 121),Z6541,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4370 u32 32) u96 96),(R Z7667 u40 40),(R u78 Z634 78)⟩,⟨Z1347,(R Z5402 u112 112),Z1347,Z1347⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z5813 u120 120),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3259,Z6779,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z7048,(R u65 Z29 65)⟩,⟨Z892,(R Z4599 u114 114),Z892,Z892⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),Z6138,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R Z7326 u40 40),(R u65 Z214 65)⟩,⟨Z1087,(R (R Z5126 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1931,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1931,Z1931⟩,⟨(R u57 Z2927 57),Z6390,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z3915 u91 91),(R Z7525 u40 40),(R Z466 u14 14)⟩,⟨(R Z1208 u32 32),Z5290,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,(R (R Z5726 u103 103) u114 114),Z2224,Z2224⟩,⟨Z3094,Z6590,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4430 u32 32) u96 96) u106 106),Z7715,(R u78 Z689 78)⟩,⟨Z1418,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1418,Z1418⟩,⟨(R u79 Z2440 79),(R (R Z5848 u112 112) u120 120),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3337,(R Z6823 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3601,(R Z7112 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,Z4640,Z942,Z942⟩,⟨(R (R Z1762 u106 106) u114 114),Z5564,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2748 117),Z6198,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z277,Z3789,Z7401,Z277⟩,⟨Z1116,Z5164,Z1116,Z1116⟩,⟨(R u110 Z1967 110),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u121 Z2944 121),Z6450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4202 u32 32) u96 96),(R Z7582 u40 40),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5752 u103 103),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6661 u40 40),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4449 u32 32) u96 96),(R (R Z7758 u40 40) u64 64),(R u79 Z737 79)⟩,⟨Z1461,(R (R Z5456 u91 91) u103 103),Z1461,Z1461⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5914,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,(R Z6868 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R Z7172 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z4676 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1816 u103 103),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2789 117),Z6274,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3829,Z7442,(R u68 Z361 68)⟩,⟨Z1135,(R (R Z5222 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2083,(R (R Z5665 u106 106) u112 112),Z2083,Z2083⟩,⟨Z2999,Z6497,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),(R Z4291 u114 114),(R Z7632 u64 64),(R u68 Z590 68)⟩,⟨Z1322,(R Z5374 u106 106),Z1322,Z1322⟩,⟨(R Z2292 u106 106),(R Z5786 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3211,Z6721,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4467 u32 32) u96 96),(R Z7797 u40 40),(R u79 Z753 79)⟩,⟨Z1505,(R (R Z5477 u91 91) u120 120),Z1505,Z1505⟩,⟨Z2659,Z6002,Z2659,Z2659⟩,⟨Z3441,(R Z6940 u40 40),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R Z7021 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4567 u106 106) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R (R Z5513 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2700,Z6094,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z180 1),Z3719,Z7254,(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z5105 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1871,Z1871⟩,⟨(R Z2882 u40 40),(R Z6348 u64 64),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,Z7499,(R u65 Z424 65)⟩,⟨Z1178,(R (R Z5262 u103 103) u114 114),Z1178,Z1178⟩,⟨Z2193,Z5706,Z2193,Z2193⟩,⟨Z3072,Z6549,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z640 79),Z4392,(R Z7675 u40 40),(R u79 Z640 79)⟩,⟨Z1353,(R Z5407 u114 114),Z1353,Z1353⟩,⟨Z2401,(R Z5822 u112 112),Z2401,Z2401⟩,⟨Z3291,Z6783,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,Z7070,(R u65 Z33 65)⟩,⟨(R Z913 u114 114),(R Z4608 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5539 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),Z6158,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3759,(R Z7347 u40 40),Z228⟩,⟨Z1094,(R (R Z5142 u103 103) u114 114),Z1094,Z1094⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5630 u32 32) u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2931 121),Z6406,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,Z4128,(R Z7533 u40 40),Z493⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5296 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2233,(R (R (R Z5732 u103 103) u112 112) u114 114),Z2233,Z2233⟩,⟨Z3098,(R Z6606 u40 40),Z3098,Z3098⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4437 u32 32) u96 96),(R (R Z7722 u40 40) u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1436,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1436,Z1436⟩,⟨Z2461,(R Z5854 u114 114),Z2461,Z2461⟩,⟨Z3353,Z6831,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3608,(R Z7127 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,(R (R Z4651 u112 112) u114 114),Z966,Z966⟩,⟨Z1770,(R Z5571 u112 112),Z1770,Z1770⟩,⟨(R u53 Z2754 53),Z6214,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z304,Z3797,Z7416,Z304⟩,⟨Z1120,(R Z5173 u112 112),Z1120,Z1120⟩,⟨Z1995,(R (R Z5646 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u57 Z2948 57),Z6466,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4228 u112 112),(R Z7596 u64 64),(R u4 Z561 4)⟩,⟨Z1291,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1291,Z1291⟩,⟨Z2256,(R (R (R Z5770 u106 106) u112 112) u120 120),Z2256,Z2256⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6670 u40 40) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z741 79),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7768 u64 64),(R u79 Z741 79)⟩,⟨Z1473,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1473,Z1473⟩,⟨Z2582,Z5958,Z2582,Z2582⟩,⟨Z3412,(R (R Z6873 u40 40) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,Z7191,(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4700,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),Z6294,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R Z7455 u40 40),(R u68 Z373 68)⟩,⟨Z1146,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1146,Z1146⟩,⟨(R u57 Z2100 57),Z5684,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3003 57),Z6506,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z619,Z4309,(R Z7642 u64 64),Z619⟩,⟨Z1329,(R Z5379 u106 106),Z1329,Z1329⟩,⟨(R Z2316 u46 46),(R Z5790 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),Z6733,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4484,(R Z7806 u40 40),(R u79 Z757 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5483 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2665,Z6022,Z2665,Z2665⟩,⟨Z3469,Z6961,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R (R Z7026 u40 40) u64 64),(R u65 Z21 65)⟩,⟨Z864,(R Z4577 u106 106),Z864,Z864⟩,⟨(R u79 Z1593 79),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6110,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z187 1),Z3726,(R Z7272 u40 40),(R u1 Z187 1)⟩,⟨(R u117 Z1062 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2914 57),Z6361,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,Z7509,(R u65 Z431 65)⟩,⟨Z1182,(R Z5266 u103 103),Z1182,Z1182⟩,⟨Z2207,(R (R Z5716 u103 103) u106 106),Z2207,Z2207⟩,⟨Z3084,Z6561,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4421 u32 32) u96 96),(R Z7681 u64 64),(R u78 Z681 78)⟩,⟨Z1367,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1367,Z1367⟩,⟨Z2406,Z5830,Z2406,Z2406⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6800 u40 40),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,(R Z7081 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4616,Z917,Z917⟩,⟨Z1723,(R (R Z5545 u106 106) u114 114),Z1723,Z1723⟩,⟨(R u117 Z2737 117),Z6170,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z3775,(R Z7369 u64 64),Z251⟩,⟨Z1103,(R Z5148 u106 106),Z1103,Z1103⟩,⟨Z1954,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2936 121),Z6418,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4139 u32 32) u96 96),(R Z7554 u40 40),(R Z518 u15 15)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5305,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2237,(R (R Z5741 u103 103) u114 114),Z2237,Z2237⟩,⟨Z3102,(R Z6626 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z7747 u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1444 u91 91),(R Z5446 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z5859 u114 114) u120 120),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3372,(R Z6842 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,(R Z7139 u40 40),(R u4 Z144 4)⟩,⟨Z970,(R (R Z4658 u112 112) u120 120),Z970,Z970⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z6234,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3803,Z7426,(R Z330 u103 103)⟩,⟨Z1125,(R Z5182 u114 114),Z1125,Z1125⟩,⟨(R Z2001 u40 40),(R (R Z5650 u32 32) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2952 57),Z6474,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4256 u91 91),(R Z7612 u40 40),(R u68 Z574 68)⟩,⟨Z1305,(R (R Z5350 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2266,(R (R (R Z5775 u106 106) u114 114) u120 120),Z2266,Z2266⟩,⟨(R Z3183 u46 46),Z6678,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4459 u32 32) u96 96),(R Z7782 u40 40),(R u79 Z745 79)⟩,⟨Z1485,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1485,Z1485⟩,⟨Z2623,Z5974,Z2623,Z2623⟩,⟨Z3418,(R Z6900 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3677,(R Z7209 u40 40),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R Z4720 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),Z6303,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,Z3841,(R Z7467 u64 64),Z384⟩,⟨Z1160,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R (R Z5689 u112 112) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z6514,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7649,(R (R Z623 u14 14) u15 15)⟩,⟨Z1335,(R Z5384 u114 114),Z1335,Z1335⟩,⟨(R u110 Z2322 110),(R (R Z5796 u112 112) u114 114),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3243,(R Z6742 u40 40),Z3243,Z3243⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4526 u103 103) u112 112),(R Z7821 u40 40),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1533,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1533,Z1533⟩,⟨Z2669,Z6042,Z2669,Z2669⟩,⟨Z3473,Z6972,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7038,(R u65 Z25 65)⟩,⟨Z885,(R Z4588 u106 106),Z885,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5521 u103 103),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),Z6126,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3733,Z7295,(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2920 57),Z6374,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z461 u14 14),Z3883,Z7514,(R Z461 u14 14)⟩,⟨Z1195,(R Z5275 u106 106),Z1195,Z1195⟩,⟨Z2219,(R Z5722 u103 103),Z2219,Z2219⟩,⟨Z3090,(R Z6568 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7696 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1398,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1398,Z1398⟩,⟨Z2413,(R (R (R Z5839 u112 112) u114 114) u120 120),Z2413,Z2413⟩,⟨Z3319,(R Z6812 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R Z7094 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,(R Z4626 u114 114),Z935,Z935⟩,⟨Z1735,(R Z5552 u112 112),Z1735,Z1735⟩,⟨(R u117 Z2742 117),Z6186,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3782,(R Z7386 u40 40),(R u78 Z263 78)⟩,⟨Z1108,(R Z5156 u106 106),Z1108,Z1108⟩,⟨Z1963,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1963,Z1963⟩,⟨(R u121 Z2940 121),Z6430,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4182,Z7568,(R Z543 u91 91)⟩,⟨(R u57 Z1248 57),(R Z5322 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,(R (R Z5747 u103 103) u120 120),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6646,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4445 u32 32) u96 96) u114 114),(R Z7753 u64 64),(R u79 Z733 79)⟩,⟨Z1449,(R Z5451 u91 91),Z1449,Z1449⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5866,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R Z6850 u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R Z7158 u40 40),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R Z4666 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,(R (R Z5590 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2762 53),Z6253,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,Z7431,(R u4 Z340 4)⟩,⟨Z1129,(R Z5201 u112 112),Z1129,Z1129⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5656 u103 103) u112 112),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2956 57),(R Z6491 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4268,(R Z7621 u40 40),(R u68 Z583 68)⟩,⟨Z1313,(R Z5356 u112 112),Z1313,Z1313⟩,⟨Z2278,(R Z5780 u106 106),Z2278,Z2278⟩,⟨(R u110 Z3200 110),Z6702,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4463 u32 32) u96 96),Z7788,(R u79 Z749 79)⟩,⟨Z1497,(R (R Z5472 u91 91) u106 106),Z1497,Z1497⟩,⟨Z2646,Z5989,Z2646,Z2646⟩,⟨Z3425,(R Z6926 u40 40),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,Z7228,(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z5063 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),Z6310,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R Z7474 u40 40),(R u1 Z395 1)⟩,⟨Z1164,(R (R Z5244 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2138,(R Z5695 u114 114),Z2138,Z2138⟩,⟨(R u121 Z3027 121),Z6533,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4352 u91 91),Z7660,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1339,Z5395,Z1339,Z1339⟩,⟨(R u110 Z2328 110),(R Z5804 u114 114),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3247,(R Z6763 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z4538 u103 103) u120 120),(R Z7834 u40 40),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u78 Z1543 78),(R Z5500 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2677,Z6058,Z2677,Z2677⟩,⟨Z3491,(R Z6991 u64 64),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37856 ok37856)
