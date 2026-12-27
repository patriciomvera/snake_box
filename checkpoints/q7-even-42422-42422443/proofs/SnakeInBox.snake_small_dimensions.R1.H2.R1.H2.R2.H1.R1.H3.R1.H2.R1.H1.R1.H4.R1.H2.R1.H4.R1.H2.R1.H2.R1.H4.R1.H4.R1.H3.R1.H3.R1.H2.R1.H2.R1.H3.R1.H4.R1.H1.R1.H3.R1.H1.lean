import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s33401 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 1153018272770555942) (lf 90117)) (node (lf 3959791659) (lf 7600842279266732589100) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 136347495825494) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 8560117990604973473806) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 1135001673158066220) (lf 7674692312553558081592) (lf 11476770955)) (node (lf 131404458745999) (lf 98967724146734) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 1022407286104293408) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147479) (lf 855780690384781332) (lf 8121147479) (lf 8121147479))) (node (node (lf 712729) (lf 119855693643830) (lf 1153049060707205182) (lf 712729)) (node (lf 94905178124558541550665754) (lf 1035940076561678412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 8190993956846249820172) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 8191147086930162090010) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2886000675) (lf 119855827861590) (lf 2886000675) (lf 2886000675)) (node (lf 4228325409) (lf 136347495727158) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 1153030365653811212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 7674692299359418548256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3473785) (lf 8560262118987189125158) (lf 1335435)) (node (lf 33538124849165) (lf 1144013272942362668) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688525) (lf 1144052852273938532) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718415) (lf 8191246159524894654478) (lf 17114718415) (lf 17114718415))) (node (node (lf 11611021453) (lf 95666572132398) (lf 8191246182614638837816) (lf 11611021453)) (node (lf 97318524526761) (lf 927837186521940014) (lf 97318524526761) (lf 97318524526761)) (node (lf 941365585509941392) (lf 1022418281623388198) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956300009) (lf 936852081955274772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416458905) (lf 102263641784378) (lf 1153040265150922822) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 136351522422870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604059) (lf 6493947545257412608012) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 8191246166121964421146) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499043) (lf 119855693725786) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 981886979388653626) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 936826793187508238) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 7969885240535582031904) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3506559) (lf 8560136023695180660784) (lf 1630343)) (node (lf 130304812916909) (lf 8486421102795223040044) (lf 130304812916909) (lf 130304812916909)) (node (lf 936861435992506508) (lf 124804099375118) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 1153049057485979662) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 112162266718284) (lf 8191210156016643063868) (lf 1140973581)) (node (lf 103916265447603) (lf 1116988373153382446) (lf 103916265447603) (lf 103916265447603)) (node (lf 16376283332) (lf 1022431476971077688) (lf 16376283332) (lf 16376283332)) (node (lf 1024123) (lf 999917870841004052) (lf 1024123) (lf 1024123))) (node (node (lf 12684894349) (lf 112159112216652) (lf 1153049062452035672) (lf 12684894349)) (node (lf 1135011022429913260) (lf 136351522422896) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248755921) (lf 8560036924712169029644) (lf 17248755921) (lf 17248755921)) (node (lf 3227925) (lf 7231862355198526914592) (lf 3227925) (lf 3227925))) (node (node (lf 127005338443943) (lf 138546787418117) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504854519879) (lf 112157703045196) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 909355) (lf 6936696425724523053070) (lf 909355) (lf 909355)) (node (lf 3211609) (lf 1153043561135718432) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 837764097751072812) (lf 8191246178216592326704) (lf 1384581)) (node (lf 34637904994319) (lf 8486484153190006341676) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945543) (lf 124805575901204) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859763) (lf 972865486348091412) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 12080513029) (lf 1153040264479834172) (lf 14026940557)) (node (lf 3825655849) (lf 136351522422838) (lf 3825655849) (lf 3825655849)) (node (lf 12691900403601495359512) (lf 1044943973456347206) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513900345131196) (lf 720660608948895770) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221199) (lf 981897977524863054) (lf 221199) (lf 221199)) (node (lf 69823216705583) (lf 112157702848566) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 8191183108030599725068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 7969786161343779700768) (lf 3457325) (lf 3457325))) (node (node (lf 7046832169) (lf 138547391594608) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1135020364117442638) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 7674593210272011567118) (lf 2056363) (lf 2056363)) (node (lf 3391845) (lf 7674701308757696561188) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 1153022670817132582) (lf 286731)) (node (lf 11611234467) (lf 9297942734051098345516) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1144050653250650198) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 8560136005003482988558) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 98967724548142) (lf 7305766438277950718008) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 927837185984872494) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 1022420480244023328) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 972874282441244692) (lf 8523800631) (lf 8523800631))) (node (node (lf 1252047979033067538) (lf 126452897726518) (lf 1153035866970128452) (lf 1252047979033067538)) (node (lf 105016045559987) (lf 1144026467618766924) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126021967331803290) (lf 738667307118788620) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099733975230) (lf 7674674281662374150170) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013838499) (lf 7516897285) (lf 12013838499) (lf 12013838499)) (node (lf 4094042145) (lf 1135033558256894006) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755045) (lf 1153035863212032012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 7305766425083811184672) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3375485) (lf 140748629180454) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 94564711317548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 9298276032309361573990) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695729) (lf 936826793993306126) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 95666572230702) (lf 8191291218610912624696) (lf 1171471)) (node (lf 97318457409680) (lf 9150512897748741242926) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 1022418282294476848) (lf 6107586579) (lf 6107586579)) (node (lf 141303956283625) (lf 1044939574134423572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 102263507681338) (lf 1153049061244076102) (lf 1269787)) (node (lf 68723570860077) (lf 119858847940698) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604047) (lf 6493974566855176880140) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 8560226083593100328986) (lf 3260681) (lf 3260681))) (node (node (lf 810740302977712260) (lf 1117012563415990362) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953940559313576148996) (lf 1135009369000951866) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093864) (lf 140747017977870) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457357) (lf 7969930276531855818784) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 9060515845) (lf 7674701315354766327856) (lf 335889)) (node (lf 130303739076749) (lf 927836087010312236) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1022408384407977998) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 999883785980035092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 12080300037) (lf 8191237177614407335996) (lf 2214731789)) (node (lf 846777897163571364) (lf 1135002771931398190) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232775721031) (lf 1022421581634715708) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072827) (lf 17180622868) (lf 2072827) (lf 2072827))) (node (node (lf 103364831690892) (lf 112159112331340) (lf 103364831690892) (lf 103364831690892)) (node (lf 516155) (lf 1144050656874578040) (lf 516155) (lf 516155)) (node (lf 140752388292816) (lf 7231916387398939181068) (lf 140752388292816) (lf 140752388292816)) (node (lf 3162391) (lf 6494001599448057430048) (lf 3162391) (lf 3162391))) (node (node (lf 1035920284480454790) (lf 139646903238756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 1035941170838683726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 6936768495413189017636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646737) (lf 94567060389932) (lf 936845485690978352) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 9371927868729675431980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 124807186710548) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 140748226035732) (lf 8389599349) (lf 8389599349))) (node (node (lf 7674638256168252850316) (lf 136351522529400) (lf 1153043563014766652) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 927843789899939898) (lf 8120639513) (lf 8120639513)) (node (lf 1777817) (lf 124809468690524) (lf 1777817) (lf 1777817)) (node (lf 2089087) (lf 6493992588950267789338) (lf 2089087) (lf 2089087))) (node (node (lf 516111) (lf 1035941173053407310) (lf 516111) (lf 516111)) (node (lf 8523341879) (lf 981897974504865846) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 8560136003903971360780) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 1153018272367902752) (lf 3408175) (lf 3408175))) (node (node (lf 12416524455) (lf 1135043453861691397) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 119854284357718) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 7010555459613533536270) (lf 7584194661) (lf 7584194661)) (node (lf 3539301) (lf 7969930278730879074340) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 7674701309857208188966) (lf 1138821)) (node (lf 12550791339) (lf 918833291573428268) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1144034160576168026) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 7969849201842958352398) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 837765197262700590) (lf 8560145035292481929272) (lf 1155085)) (node (lf 3288719405) (lf 1116988373153005614) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 1022435873407041568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 140749299908628) (lf 17114800375) (lf 17114800375))) (node (node (lf 466969) (lf 136348502523958) (lf 1153049061109858372) (lf 466969)) (node (lf 103916399583387) (lf 113261778174030) (lf 103916399583387) (lf 103916399583387)) (node (lf 191321265094732) (lf 846753699786293260) (lf 191321265094732) (lf 191321265094732)) (node (lf 17249067261) (lf 1153022670011826202) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 136348502523990) (lf 1351717) (lf 1351717)) (node (lf 1441185969645944864) (lf 1135043453861691446) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243881) (lf 8560289126291302236172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3473789) (lf 7674674293757002055728) (lf 172037)) (node (lf 97318390292621) (lf 7600896322462261133356) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 124803965157388) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 8191327224318187470862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593105863934074890) (lf 1135002772669693998) (lf 1153040264211398712) (lf 9961593105863934074890)) (node (lf 3959873587) (lf 95665028513838) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1022431476434206768) (lf 14698569923) (lf 14698569923)) (node (lf 141303956054201) (lf 972886377069330452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111123) (lf 102263641997370) (lf 999913472794525776) (lf 14698111123)) (node (lf 139100906021045) (lf 126455917625444) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612367) (lf 7969714092754625363980) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 999883785980575770) (lf 3244301) (lf 3244301))) (node (node (lf 56628003282983) (lf 1144034161046044762) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758963909) (lf 1116994970223149114) (lf 13758963909) (lf 13758963909)) (node (lf 136355079848104) (lf 7231817309306648477710) (lf 136355079848104) (lf 136355079848104)) (node (lf 3490127) (lf 1153035864554209312) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598057) (lf 783720902088310828) (lf 8560145030894435418160) (lf 598057)) (node (lf 8707655931444491223180) (lf 9150512896649229615148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 891790799799894030) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 747685501624123412) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 119858848112730) (lf 8560181066288524214332) (lf 5436088337)) (node (lf 1098981675319574692) (lf 102266661453878) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376054855) (lf 1044959920737026108) (lf 6376054855) (lf 6376054855)) (node (lf 2072701) (lf 6493974574551758274586) (lf 2072701) (lf 2072701))) (node (node (lf 2214813711) (lf 1117004866700378188) (lf 2214813711) (lf 2214813711)) (node (lf 8523341879) (lf 981886979388424246) (lf 8523341879) (lf 8523341879)) (node (lf 140751985574048) (lf 792710506405560332) (lf 140751985574048) (lf 140751985574048)) (node (lf 3195173) (lf 8560036935707285307424) (lf 3195173) (lf 3195173))) (node (node (lf 2751782949) (lf 1117019159478976517) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1144027563506188366) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 8560009904213916385294) (lf 1941675) (lf 1941675)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7379454317793767374980) (lf 94564711235589) (lf 8191327243009885143088) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 9150620983040286703660) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 15234465812) (lf 131405532684431) (lf 131405532684431)) (node (lf 2040053) (lf 936838887815544852) (lf 2040053) (lf 2040053))) (node (node (lf 221203) (lf 139650057429118) (lf 7969930293024530235454) (lf 221203)) (node (lf 101716906541208) (lf 102266661896250) (lf 101716906541208) (lf 101716906541208)) (node (lf 16711884953) (lf 140753059471464) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544365527102) (lf 8560036932408750424090) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613844508686) (lf 1117005966346223694) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 139650796044462) (lf 7516897334) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 8560145011103226118156) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408183) (lf 7674674284960909033504) (lf 3408183) (lf 3408183))) (node (node (lf 15637749925) (lf 1144050653854679160) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 126450683117654) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 8191147080333092323342) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 140748494962724) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1153030367398641702) (lf 1138823)) (node (lf 1417261) (lf 98967590043692) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1135033558256894052) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 8560172033800502018062) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797121270329483268) (lf 95666572017710) (lf 8560172056890246201400) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 9297996778346138517550) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 140752723378208) (lf 14027448521) (lf 14027448521)) (node (lf 66527500640313) (lf 999900278654697492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 139646903238710) (lf 8560226107782356140102) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 119858847760470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 972854491231715340) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 8191210137324945391642) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923200854310916) (lf 139646433148933) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97322144410151951708749891) (lf 927843783591706682) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454227529) (lf 720654007852498958) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260741) (lf 882793494069411872) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1153022671488221232) (lf 1351813)) (node (lf 103915728511141) (lf 9297996777246626889772) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1022418279878557708) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 1044913185855602702) (lf 958563) (lf 958563))) (node (node (lf 7600842263877932630150) (lf 12080685110) (lf 8560289150480558047288) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 9150566940944269787182) (lf 12148170899) (lf 12148170899)) (node (lf 134154915823812) (lf 140749300523056) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445854497302812229816) (lf 972891874627551252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983751221386) (lf 1135009369739460666) (lf 1153043564356943952) (lf 981886983751221386)) (node (lf 12685058221) (lf 139650057355364) (lf 12685058221) (lf 12685058221)) (node (lf 14967054497) (lf 1153009474932572172) (lf 14967054497) (lf 14967054497)) (node (lf 3162383) (lf 1153049058291286042) (lf 3162383) (lf 3162383))) (node (node (lf 10846928735012546469922) (lf 9060614244) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 56630687899719) (lf 112157702930508) (lf 56630687899719) (lf 56630687899719)) (node (lf 893003) (lf 8559982882616152113166) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 999887084515459104) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 94561624227845) (lf 8191237171017337569328) (lf 1384583)) (node (lf 1433647) (lf 94565516886060) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 140752723230734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023603) (lf 855771894291628052) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 12080701540) (lf 8560226102284798001212) (lf 11879456911)) (node (lf 4228309043) (lf 119858847760438) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882073) (lf 1022431477910601798) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050138345532) (lf 7231844337501482516506) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 778273) (lf 1144026464598868044) (lf 778273) (lf 778273)) (node (lf 34638576148527) (lf 1116994970222805046) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 6936804511016068513804) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 7010555469509138186272) (lf 3227943) (lf 3227943))) (node (node (lf 3288670245) (lf 1135033558995271782) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1135020364117344334) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 8560027918612425900046) (lf 1958059) (lf 1958059)) (node (lf 3342685) (lf 8191183121224739258404) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2885787659) (lf 94566926385196) (lf 140749300269104) (lf 2885787659)) (node (lf 131404458762415) (lf 9372062976718496792620) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297806) (lf 1022405086678351898) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007221) (lf 1044926379994693652) (lf 2007221) (lf 2007221))) (node (node (lf 1243006692703223812) (lf 113258623778870) (lf 8560262132181328658494) (lf 1243006692703223812)) (node (lf 136351858360472) (lf 927853685504589900) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825608357357961242) (lf 6493893502061884063756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358953151) (lf 7231916395095520575514) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319065) (lf 1144027563506122757) (lf 1319065) (lf 1319065)) (node (lf 4228358201) (lf 1135026961187029046) (lf 4228358201) (lf 4228358201)) (node (lf 135805189808295) (lf 7674737324360576057356) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309881) (lf 8560118000500578123808) (lf 3309881) (lf 3309881))) (node (node (lf 8560118009301034123428) (lf 810743601981407276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 139646433263702) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 7305739393590442262542) (lf 8389500973) (lf 8389500973)) (node (lf 3391851) (lf 6936768496512700645414) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 7010591501604692099110) (lf 286725)) (node (lf 3020251147) (lf 783720898934194220) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 138546787516502) (lf 13893214411) (lf 13893214411)) (node (lf 138554371571884) (lf 1153022669206519822) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 13624254603) (lf 1144008871808172037) (lf 8191201146618365050936) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1035926882019491886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1022408385615937568) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147447) (lf 882802288551657492) (lf 8121147447) (lf 8121147447))) (node (node (lf 450579) (lf 119855827861558) (lf 8560181070686570725444) (lf 450579)) (node (lf 94905178124558541550600218) (lf 112162266546252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 8559928838321111941132) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203773386943) (lf 8560081968405024210970) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3422871587) (lf 8926298198) (lf 3422871587) (lf 3422871587)) (node (lf 4228259873) (lf 139646433263670) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 7969930265536739541004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 8191201133424225517600) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1153040263003439142) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 918828887084285996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140421) (lf 1117019159479058534) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718383) (lf 8560181040999756775438) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 1035923580733145134) (lf 1153030368606601272) (lf 13758505101)) (node (lf 97318524526737) (lf 927837187461464110) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1022431475763118118) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 1044938474622779412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942553) (lf 981886979388424197) (lf 999907975236386886) (lf 14563942553)) (node (lf 1548349) (lf 138550545711190) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 8191048000041778364428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 1153030366593335322) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 119855693824090) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1035930175722405946) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915977) (lf 972855590743343118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375437) (lf 8191246169420499304480) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335877) (lf 3539327) (lf 1153024870511509552) (lf 335877)) (node (lf 130304007577741) (lf 918828889500385324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 1022401787338113038) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 720660604922314772) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 112162266734668) (lf 8560145037491505184828) (lf 2214731791)) (node (lf 101716973740197) (lf 1035923579323858990) (lf 101716973740197) (lf 101716973740197)) (node (lf 16376332484) (lf 1130517868027969592) (lf 16376332484) (lf 16376332484)) (node (lf 1040507) (lf 1044953867785797652) (lf 1040507) (lf 1040507))) (node (node (lf 103364831690892) (lf 981896877879017548) (lf 140752387293276) (lf 103364831690892)) (node (lf 1564735) (lf 138550545711216) (lf 1564735) (lf 1564735)) (node (lf 14564335777) (lf 6789194529629104635916) (lf 14564335777) (lf 14564335777)) (node (lf 3277077) (lf 7674584212968361459744) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427555) (lf 138547391594596) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007083520195) (lf 1117004865827799116) (lf 127007083520195) (lf 127007083520195)) (node (lf 811051) (lf 7010483402019495477262) (lf 811051) (lf 811051)) (node (lf 3227993) (lf 1153049058693939232) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646725) (lf 918828887084204037) (lf 8560181059691454447664) (lf 1646725)) (node (lf 34637770711055) (lf 981879284283686956) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 124805710135316) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 87967104499732) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 12080685168) (lf 999902477678247996) (lf 11879587985)) (node (lf 3825655833) (lf 138550545711158) (lf 3825655833) (lf 3825655833)) (node (lf 1549304248486395928) (lf 140752723689542) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1153060609606975676) (lf 8191075029336124031002) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 516123) (lf 113256409186309) (lf 516123) (lf 516123)) (node (lf 8523341883) (lf 1135019264605519926) (lf 8523341883) (lf 8523341883)) (node (lf 107598382910851810972958756) (lf 8560117989505461846028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506477) (lf 792721501521838112) (lf 3506477) (lf 3506477))) (node (node (lf 7046897705) (lf 138547525812336) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 1144027563506401358) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 8191102044336818536462) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 8560145024297365651492) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3506545) (lf 8560136018197622521894) (lf 548875)) (node (lf 12550774955) (lf 9371729710346070769708) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 1144052852273938518) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 1153024868229808142) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 95666437537838) (lf 7674701319752812838968) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 95663283421230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 1022421579755667488) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 96763197653012) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 7516635141) (lf 8560262135479863541828) (lf 1253401)) (node (lf 105016045559979) (lf 981897980544761934) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020317460381850) (lf 747674506507747340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099197104318) (lf 828747000005984282) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11476983971) (lf 8926396502) (lf 11476983971) (lf 11476983971)) (node (lf 3825606689) (lf 136347495825462) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498665) (lf 8560262104693537964044) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 7674701306558673305632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 94565516623916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 1135043453861691504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 8191291195521168441358) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301739535) (lf 1116988374025961518) (lf 8560226100085774745656) (lf 5301739535)) (node (lf 97318457376912) (lf 9298086850338686091310) (lf 97318457376912) (lf 97318457376912)) (node (lf 1794259) (lf 846773493613166640) (lf 1794259) (lf 1794259)) (node (lf 141303956283577) (lf 140750239547412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107127819) (lf 1035930177802911802) (lf 8191327260602071187536) (lf 6107127819)) (node (lf 8389107757) (lf 1117012566435889242) (lf 8389107757) (lf 8389107757)) (node (lf 14967070927) (lf 6789122472035066576908) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 1153035864151556122) (lf 3326217) (lf 3326217))) (node (node (lf 810742502000967812) (lf 1135026961187028997) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940561512800755716) (lf 981886980865081402) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541313192) (lf 5903651735997144842254) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490125) (lf 936836689597956128) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 126452897726469) (lf 7969849220534656024624) (lf 598033)) (node (lf 130304812884109) (lf 927836087949836332) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139599) (lf 792711606386950158) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023669) (lf 1044919782924828692) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 12080685142) (lf 1153029269363392572) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 1144009971320356910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376071255) (lf 1022425979681292348) (lf 6376071255) (lf 6376071255)) (node (lf 2089211) (lf 1044957166320730132) (lf 2089211) (lf 2089211))) (node (node (lf 12617728140) (lf 112157702848517) (lf 12617728140) (lf 12617728140)) (node (lf 8523341883) (lf 1144052855897833596) (lf 8523341883) (lf 8523341883)) (node (lf 122060287901856) (lf 7305703363693911605260) (lf 122060287901856) (lf 122060287901856)) (node (lf 3211543) (lf 6789149504627947126816) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583082487942) (lf 139647037456484) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035937878814244998) (lf 113257214558286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 7969714093854136991758) (lf 1941731) (lf 1941731)) (node (lf 3391835) (lf 7010555471708161441828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384601) (lf 981879282806915077) (lf 8191291214212866113584) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1035922479141126188) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 124807320944660) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 792723697592205332) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 138550545784956) (lf 1153049060572987452) (lf 1204243)) (node (lf 11511308765289750265880) (lf 102266661683258) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885001) (lf 1044959923018727518) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529118) (lf 8560027925209495666714) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 778255) (lf 113258624057422) (lf 778255) (lf 778255)) (node (lf 8523341871) (lf 113257214492726) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798918) (lf 1153024868095590412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440943) (lf 7010591498306157215776) (lf 3440943) (lf 3440943))) (node (node (lf 15637749927) (lf 1135043454465704056) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 1117012562409111638) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 7674638246268285353998) (lf 8389533805) (lf 8389533805)) (node (lf 3359079) (lf 8191291207615796346916) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 8560145025396877279270) (lf 1204357)) (node (lf 11745452171) (lf 927840490828185644) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 9372063002007264231514) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 8191210130727875624974) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 918829990555516974) (lf 1153025970560024632) (lf 9887652990688889487364)) (node (lf 7583703087) (lf 1135002771930923054) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226540187664) (lf 124805307924512) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 855785088431357972) (lf 16712130791) (lf 16712130791))) (node (node (lf 729113) (lf 138546787041285) (lf 7969930297422576746566) (lf 729113)) (node (lf 105015911276715) (lf 1117005969366122574) (lf 105015911276715) (lf 105015911276715)) (node (lf 191323345494092) (lf 855760899175251980) (lf 191323345494092) (lf 191323345494092)) (node (lf 17249067257) (lf 8560136011600552755226) (lf 17249067257) (lf 17249067257))) (node (node (lf 10773096719422698307588) (lf 138546787303429) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1441185969377509408) (lf 1144050653250650166) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66527500755017) (lf 1153043559793541132) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490115) (lf 1153025968949411872) (lf 3490115) (lf 3490115)))) (node (node (node (lf 303109) (lf 3506557) (lf 7969822198936891752496) (lf 303109)) (node (lf 103915460059301) (lf 8043618180232095678508) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1022405085738827788) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488242360368) (lf 8560262105793049591822) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113811198697611) (lf 1144009971790233646) (lf 999900278654992440) (lf 113811198697611)) (node (lf 3959840803) (lf 1116988373153267758) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1044959919931719728) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 999907975236206612) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627467) (lf 1116994970222804997) (lf 1044949469739319376) (lf 12550627467)) (node (lf 12685107373) (lf 12080513124) (lf 12685107373) (lf 12685107373)) (node (lf 139652943790286) (lf 720652912367501324) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260685) (lf 140747823874074) (lf 3260685) (lf 3260685))) (node (node (lf 56628540153895) (lf 126450683117573) (lf 56628540153895) (lf 56628540153895)) (node (lf 918844288368394372) (lf 1135009369001164858) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909421) (lf 7305604285601620901902) (lf 909421) (lf 909421)) (node (lf 3211601) (lf 8191327234213792120864) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205152083657228292) (lf 783720902222528556) (lf 1153025970023153712) (lf 9740205152083657228292)) (node (lf 8707709976289488486540) (lf 9298086849239174463532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1022431474152505358) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 792721498568917012) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 119858848129114) (lf 1153030368875036732) (lf 5436219409)) (node (lf 1098981675520925860) (lf 112162266251318) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151174) (lf 140750105632828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 6789122479731647971354) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375612443) (lf 1135019265344110668) (lf 6375612443) (lf 6375612443)) (node (lf 516143) (lf 102261292744758) (lf 516143) (lf 516143)) (node (lf 827491) (lf 8191147079233580695564) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 1153012774809681952) (lf 3260709) (lf 3260709))) (node (node (lf 3288670247) (lf 1117019160351539302) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 9150566958536455831630) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1153009475066789902) (lf 1958115) (lf 1958115)) (node (lf 3539291) (lf 1153018272636338212) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138699) (lf 94566926286892) (lf 1153040263674527792) (lf 1138699)) (node (lf 97318524477583) (lf 1135001672419770412) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 124809468690452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114357) (lf 1044925280483049492) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 102263507337270) (lf 8191291221909447508030) (lf 12013756563)) (node (lf 136351858458792) (lf 1116994974249844794) (lf 136351858458792) (lf 136351858458792)) (node (lf 1794139) (lf 140754334580840) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 1153012774407028762) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1318945) (lf 1135020364117164037) (lf 1318945) (lf 1318945)) (node (lf 17047216314) (lf 136347495612470) (lf 17047216314) (lf 17047216314)) (node (lf 131407277777063) (lf 1153025967607234572) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 7969822190140798730272) (lf 3424567) (lf 3424567))) (node (node (lf 12416589993) (lf 1144052852273938437) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 7517012054) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 8560081961807954444302) (lf 7315693645) (lf 7315693645)) (node (lf 3506535) (lf 1153043561404153892) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 8191291208715307974694) (lf 1204359)) (node (lf 33538393350181) (lf 98967590141996) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 138546787516516) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 1153029266276384782) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988683) (lf 981880385204600878) (lf 1153029269094957112) (lf 11610988683)) (node (lf 62125695672337) (lf 9371783754641110941742) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448465) (lf 1022408385884373028) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466164312) (lf 1044936275599491092) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825475609) (lf 139647037456438) (lf 1153035867104346182) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 12080414806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 999876089398591500) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 8560145018799807512602) (lf 3416479) (lf 3416479))) (node (node (lf 10773348923201055662084) (lf 139646903238742) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 13356277955) (lf 8043708259921224646714) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 792711602964168718) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 8560172043696106668064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 3408255) (lf 7231970450385677025328) (lf 1613957)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1022425976460066828) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 140747018567694) (lf 958547) (lf 958547))) (node (node (lf 927837190414786694) (lf 12080701494) (lf 1153043562746331192) (lf 927837190414786694)) (node (lf 12550824099) (lf 9298140893534214635566) (lf 12550824099) (lf 12550824099)) (node (lf 14497235140) (lf 140754334122032) (lf 14497235140) (lf 14497235140)) (node (lf 9187586568371679461560) (lf 999913472794427412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797005) (lf 1144016568860000314) (lf 1153049061915164752) (lf 10805797005)) (node (lf 139100905971885) (lf 126455917707366) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248805073) (lf 7231862344203410636812) (lf 17248805073) (lf 17248805073)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 10847144907794660253730) (lf 136347495727109) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 56630687948871) (lf 981896875664425036) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 1153006176531857422) (lf 892971) (lf 892971)) (node (lf 3408215) (lf 1044923081460252704) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646727) (lf 94566925910060) (lf 8560172052492199690288) (lf 1646727)) (node (lf 26941189349415) (lf 1116987273641639980) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 140754333843470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056403) (lf 882793492458504212) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 126455917625349) (lf 1153035866433257532) (lf 14026940559)) (node (lf 4228309031) (lf 12080414774) (lf 4228309031) (lf 4228309031)) (node (lf 1549304248486510664) (lf 1022435875957178438) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 114852565098911132447113276) (lf 7305631313796454940698) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228128783) (lf 113258623844430) (lf 4228128783) (lf 4228128783)) (node (lf 4228341815) (lf 1135009369000722486) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 7010591487311040937996) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 7231916398394055458848) (lf 3326247) (lf 3326247))) (node (node (lf 3825541157) (lf 1144040757645852677) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1035941171509903438) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 1153011674090078222) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 8560118002699601379364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 94567060602924) (lf 8560289146082511536176) (lf 5033271307)) (node (lf 131403519221903) (lf 98967723884590) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 1022420479841370138) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 140748628738068) (lf 2023543) (lf 2023543))) (node (node (lf 151734014066692) (lf 113258757996598) (lf 999903577189875774) (lf 151734014066692)) (node (lf 1116994424494424216) (lf 112162266333260) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357895706) (lf 7305550241306580729868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358887647) (lf 7674638252865355120666) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1319057) (lf 1144027563976278094) (lf 1319057) (lf 1319057)) (node (lf 4228358193) (lf 1144034160575987766) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394310) (lf 7969885229540465754124) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 1153022670414479392) (lf 3359035) (lf 3359035))) (node (node (lf 1400875) (lf 783720896786710572) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 126451354222678) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7674674275065304383502) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 7674638259462424887334) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 7674674288259443916838) (lf 548869)) (node (lf 3959808043) (lf 8043564137036567134252) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 139646433362006) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 7010609502809062080526) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 1144008872412823596) (lf 8560136028093227171896) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 1135006073821823022) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 1022413883174158368) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800679) (lf 891809487940616212) (lf 8523800679) (lf 8523800679))) (node (node (lf 712723) (lf 6711328773) (lf 7969930296323065118788) (lf 712723)) (node (lf 94905178115550791936065562) (lf 1117004869854494796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331868874) (lf 1152999579327774732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106334) (lf 1153018271965249562) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11208532131) (lf 9060515926) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 126451354222646) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 8191291194421656813580) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 8560136014899087638560) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3187075) (lf 999890383050342438) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 94563771793452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1135033558256975974) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 1153030365788028942) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758734477) (lf 1035923580867362862) (lf 7969930289725995352120) (lf 13758734477)) (node (lf 797232803100295312) (lf 8486430111093989425198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 1022435873809694758) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 140750105313300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139161) (lf 981886982274367546) (lf 8560289158177139441734) (lf 14564139161)) (node (lf 4094124077) (lf 139650057355350) (lf 4094124077) (lf 4094124077)) (node (lf 6376054863) (lf 1153006176397639692) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 7969930273233320935450) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 119855828041818) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 102262098280506) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 999877188910219278) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391821) (lf 8560181050895361425440) (lf 3391821) (lf 3391821)))) (node (node (node (lf 598021) (lf 9060139013) (lf 7231979457584931782704) (lf 598021)) (node (lf 103915460010125) (lf 9150503889449974857772) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1022405085873045518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 792718200033984532) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 113261778346062) (lf 1153025970828460092) (lf 3288473615)) (node (lf 103915996995749) (lf 9150620984139798331438) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587207) (lf 1044959920468590648) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007707) (lf 140751984590868) (lf 1007707) (lf 1007707))) (node (node (lf 10738679948) (lf 981896878013235276) (lf 140753058463836) (lf 10738679948)) (node (lf 4228341815) (lf 139650057355376) (lf 4228341815) (lf 4228341815)) (node (lf 17248755873) (lf 6936768482219049484300) (lf 17248755873) (lf 17248755873)) (node (lf 3293461) (lf 8560027928508030550048) (lf 3293461) (lf 3293461))) (node (node (lf 783718705347707014) (lf 138547525812324) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486173379) (lf 9150621000632472748108) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 7231844330904412749838) (lf 614443) (lf 614443)) (node (lf 3277145) (lf 8560036937906308562980) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253521) (lf 927836086473162757) (lf 1153030368069730352) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 9150566939844758159404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 124806381305876) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 999887084514967572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 12080701552) (lf 140750105575484) (lf 14027071633)) (node (lf 8120639543) (lf 139650057355318) (lf 8120639543) (lf 8120639543)) (node (lf 1777865) (lf 1022439175163199568) (lf 1777865) (lf 1777865)) (node (lf 1153060609606910140) (lf 8560009910810986151962) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 778267) (lf 113258623959118) (lf 778267) (lf 778267)) (node (lf 4228309039) (lf 1144026463994478646) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076771388835266596) (lf 1153022669072302092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 8191147090228696973344) (lf 3522861) (lf 3522861))) (node (node (lf 11342766245) (lf 139646903238768) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 9372062995410194464846) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 1153012773601722382) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 1153025969217847332) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 1153024869840420902) (lf 286739)) (node (lf 11611234443) (lf 98967589666860) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 119854284439642) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 7305766415188206534670) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 95666571755566) (lf 7969849224932702535736) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1035923578652377134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220488) (lf 1022425977802244128) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986798647) (lf 999895880608120852) (lf 7986798647) (lf 7986798647))) (node (node (lf 204821) (lf 8926396470) (lf 140750642446404) (lf 204821)) (node (lf 105016045559963) (lf 113261778075726) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 792710503452540940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9408965512754617893054) (lf 8191183115727181119514) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013854883) (lf 9060614230) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 138546787516470) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66528037642343) (lf 1153040261258608652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 7969849211738563002400) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7010591507102250238000) (lf 1089541)) (node (lf 97318390292645) (lf 1135001672419295276) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 1144052852273938544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992464) (lf 8560226076996030562318) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301723147) (lf 1135002771930857477) (lf 1153035866164822072) (lf 5301723147)) (node (lf 97318323159184) (lf 9371873826633658515502) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728707) (lf 1022420481317765168) (lf 1728707) (lf 1728707)) (node (lf 141303956185305) (lf 140750642249748) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6107389979) (lf 102262098051077) (lf 8560262142076933308496) (lf 6107389979)) (node (lf 103916399665325) (lf 1135026964945403994) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114587355) (lf 7231844329804901122060) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 8560262112390119358490) (lf 3178765) (lf 3178765))) (node (node (lf 810742502202318980) (lf 1135026961791287386) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13490495683) (lf 9298140900131284402234) (lf 13490495683) (lf 13490495683)) (node (lf 1117020816129196200) (lf 6493947546356924235790) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440975) (lf 8191291205416773091360) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335897) (lf 9060614149) (lf 855780692398161968) (lf 335897)) (node (lf 6936768500368374268044) (lf 8486430109994477797420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 1022420479036063758) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056437) (lf 140747823333396) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 12080701526) (lf 7969885255928744820796) (lf 5435957261)) (node (lf 1098981675520925874) (lf 9298276001523035996206) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5973401671) (lf 1022431477239513148) (lf 5973401671) (lf 5973401671)) (node (lf 2056411) (lf 140752387293204) (lf 2056411) (lf 2056411))) (node (node (lf 12617777292) (lf 112159112429644) (lf 12617777292) (lf 12617777292)) (node (lf 4228309039) (lf 927843783054671926) (lf 4228309039) (lf 4228309039)) (node (lf 140752388292768) (lf 7674638245168773726220) (lf 140752388292768) (lf 140752388292768)) (node (lf 3522847) (lf 7231871362397781671968) (lf 3522847) (lf 3522847))) (node (node (lf 1035923583015338118) (lf 126451354222597) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 1117005965339312206) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056429) (lf 720654011879129102) (lf 2056429) (lf 2056429)) (node (lf 3440987) (lf 7674638258362913259556) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646745) (lf 981879285692973100) (lf 8560226095687728234544) (lf 1646745)) (node (lf 105015240155307) (lf 94565517000748) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439694991) (lf 124807857881108) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566565) (lf 828752495148040212) (lf 8389566565) (lf 8389566565))) (node (node (lf 172051) (lf 138550545801340) (lf 8191246185913173721150) (lf 172051)) (node (lf 136901614280873) (lf 981886985428484154) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711884953) (lf 140752723886174) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529086) (lf 1153011674895384602) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 778303) (lf 113258758275150) (lf 778303) (lf 778303)) (node (lf 140200551866543) (lf 1135020364117164086) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 7231979437793722482700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 7231952427191074488352) (lf 3457327) (lf 3457327))) (node (node (lf 11879653541) (lf 1135043454599921784) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1135026961187029078) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 7969786151448175050766) (lf 7584194637) (lf 7584194637)) (node (lf 3408231) (lf 8560226089090658467876) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1153025969352065062) (lf 1335429)) (node (lf 12550758563) (lf 98967589929004) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 9372081016405773746266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 1153025967741452302) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 927837185984806917) (lf 7674728341350577111096) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 1144009971319881774) (lf 3288703017) (lf 3288703017)) (node (lf 12396716465226405969936) (lf 1022439171941974048) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114783975) (lf 882806686598234132) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 138547391594550) (lf 936857580318883910) (lf 2214797333)) (node (lf 105015911276699) (lf 1135020367875637326) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 891789696731086860) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 1153024869035114522) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274378863047984037892) (lf 138547391594582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 1144052852273938486) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 1153049057351761932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195205) (lf 7305793446681575456800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 565253) (lf 3539325) (lf 8191183127821809025072) (lf 565253)) (node (lf 95119232770189) (lf 837764096207568940) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1022408384273760268) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312604388730732592) (lf 1153040261392826382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 1044936275599786040) (lf 783705509597364358)) (node (lf 12550840499) (lf 1135002771931185198) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 140749300326448) (lf 14564352197) (lf 14564352197)) (node (lf 9445854497302812360920) (lf 1044943972181000212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111115) (lf 1116994971095728186) (lf 140751447752784) (lf 14698111115)) (node (lf 139100906021037) (lf 136351522422884) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967054545) (lf 8191075021639542636556) (lf 14967054545) (lf 14967054545)) (node (lf 3293453) (lf 8560289133987883630618) (lf 3293453) (lf 3293453))) (node (node (lf 56628540137507) (lf 7517011973) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 1144016568390123578) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 7674539167076483022862) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 8560262115688654241824) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 98967590314028) (lf 7674728336952530599984) (lf 1187975)) (node (lf 8707709974640019669132) (lf 94564711579692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 124804099964942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 828750296124751892) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 12080414725) (lf 7969930291925018607676) (lf 9731956877)) (node (lf 4228325431) (lf 113261777895478) (lf 4228325431) (lf 4228325431)) (node (lf 1777753) (lf 140754334220348) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 6936696432321592819738) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 270351) (lf 1144026463994478597) (lf 270351) (lf 270351)) (node (lf 8523341871) (lf 1035930175722176566) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 8560081960708442816524) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 6789194540624220913696) (lf 3309861) (lf 3309861))) (node (node (lf 3825541159) (lf 1135033558256893957) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9371927887421373104206) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 6493992582353198022670) (lf 2056431) (lf 2056431)) (node (lf 3195229) (lf 7010591500505180471332) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1006739467) (lf 1035922479140667397) (lf 999895880608481328) (lf 1006739467)) (node (lf 131403519221927) (lf 1144008871808729132) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 127558583386132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072821) (lf 140748494503956) (lf 2072821) (lf 2072821))) (node (node (lf 14161240211) (lf 102263641554998) (lf 1153035866567475262) (lf 14161240211)) (node (lf 136351858458776) (lf 1135009372759359546) (lf 136351858458776) (lf 136351858458776)) (node (lf 52233044189211) (lf 639588114242846732) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358953199) (lf 6789194537325686030362) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 270361) (lf 1135020364721520718) (lf 270361) (lf 270361)) (node (lf 139650796044462) (lf 138546787303478) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 7674728317161321299980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 828750298540867616) (lf 3473719) (lf 3473719))) (node (node (lf 15637815465) (lf 1144052852743716988) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 136347495727190) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 1153018271159943182) (lf 7315693613) (lf 7315693613)) (node (lf 3539303) (lf 1153049058962374692) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 8560226090190170095654) (lf 1335431)) (node (lf 26941055082509) (lf 1116991675178090540) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 139646433362020) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 7674737325460087685134) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758472331) (lf 981880385338818606) (lf 7674737348549831868472) (lf 13758472331)) (node (lf 7583703081) (lf 918829989012013102) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1044959919126413348) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543863466164280) (lf 140749836845076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972959257) (lf 927843786745823290) (lf 8191327255104513048646) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 126455917625430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 1044912086343385100) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 1153025968546758682) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552483) (lf 139647037456470) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624713411) (lf 927843784531230778) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 855761998686879758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 1153029267484344352) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171591) (lf 3441023) (lf 7674692308155511570480) (lf 1171591)) (node (lf 130304007577765) (lf 7600977387255553949740) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1022431474018287628) (lf 130305886822541) (lf 130305886822541)) (node (lf 958515) (lf 8560289127390813863950) (lf 958515) (lf 958515))) (node (node (lf 927837190347636870) (lf 102266662068282) (lf 1153049060304551992) (lf 927837190347636870)) (node (lf 12550824083) (lf 1035923578652753966) (lf 12550824083) (lf 12550824083)) (node (lf 16376332498) (lf 1022420481854636088) (lf 16376332498) (lf 16376332498)) (node (lf 9445854497302006923448) (lf 1044949469739221012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684894363) (lf 927853682350473292) (lf 999917870841036888) (lf 12684894363)) (node (lf 16980091061) (lf 1117019163505655910) (lf 16980091061) (lf 16980091061)) (node (lf 14966988961) (lf 8560027917512914272268) (lf 14966988961) (lf 14966988961)) (node (lf 3178773) (lf 6493992592248802672672) (lf 3178773) (lf 3178773))) (node (node (lf 10847144912192706764834) (lf 136348368306276) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12027664488512367419458) (lf 9371927886321861476428) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 909411) (lf 6493974567954688507918) (lf 909411) (lf 909411)) (node (lf 3424599) (lf 140748226527264) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187973) (lf 94567060127788) (lf 1153029268558086192) (lf 1187973)) (node (lf 34637904994343) (lf 1135001672419557420) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 124804904730644) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 891800691847462932) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 126455917879398) (lf 8191327249606954909756) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 126455917625398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549287205854838808) (lf 1022439174492110918) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304224653501) (lf 7674566195271317061658) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6375612431) (lf 113258758062158) (lf 6375612431) (lf 6375612431)) (node (lf 69823216705591) (lf 1144016568389681206) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 7231952416195958210572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 7305703374689027883040) (lf 3375405) (lf 3375405))) (node (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 9298194954321929224270) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 6789149494732342476814) (lf 1859755) (lf 1859755)) (node (lf 3514795) (lf 1153022670682914852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 1116987273641295877) (lf 1153043562209460272) (lf 9597722763)) (node (lf 105015105904783) (lf 837768498414829614) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 1022425977399590938) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 828759092217905172) (lf 8523817079) (lf 8523817079))) (node (node (lf 151734215417860) (lf 8926183478) (lf 8560289153779092930622) (lf 151734215417860)) (node (lf 1531963) (lf 981896881033134156) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 7674485122781442850828) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887615) (lf 7969786158045244817434) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1335331) (lf 1144027564110495822) (lf 1335331) (lf 1335331)) (node (lf 4228358177) (lf 126450683117622) (lf 4228358177) (lf 4228358177)) (node (lf 9076870068535266394278) (lf 8191246158425383026700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 7010609512704666730528) (lf 3391803) (lf 3391803))) (node (node (lf 3154485291) (lf 6862972516317008347180) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1117019159478976598) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 828740402936217614) (lf 16980484301) (lf 16980484301)) (node (lf 3539307) (lf 792724800056721446) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 8560118003799113007142) (lf 155659)) (node (lf 11745468587) (lf 9150368781461153497132) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1135043453861691478) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 8191201123528620867598) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 98967724531758) (lf 1153024871048380472) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 837765192095285294) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 1022418281220735008) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800663) (lf 936845484885409812) (lf 8523800663) (lf 8523800663))) (node (node (lf 712759) (lf 8926298166) (lf 8560226106682844512324) (lf 712759)) (node (lf 94905178124557991190806554) (lf 1135019268364009548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331868826) (lf 720652908340871180) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099734106302) (lf 7010591495007622332442) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476967587) (lf 126452897726550) (lf 11476967587) (lf 11476967587)) (node (lf 4094107681) (lf 1117019159478976566) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243941) (lf 8560226075896518934540) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 1153024869437767712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1044926379995136038) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 981879282806997036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 1144040757645934694) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856716849) (lf 7969930266636251168782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 95666438012974) (lf 936849883737489464) (lf 7527046280383705464964)) (node (lf 97318457409704) (lf 927837188266770478) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107586627) (lf 1044959919260631078) (lf 6107586627) (lf 6107586627)) (node (lf 136905775325369) (lf 999903577189629972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118759605141657) (lf 102261292744709) (lf 1153043563685855302) (lf 118759605141657)) (node (lf 8389107771) (lf 119858847842394) (lf 8389107771) (lf 8389107771)) (node (lf 8523604055) (lf 6051252709085342334988) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 8191291202118238208026) (lf 3227913) (lf 3227913))) (node (node (lf 774711505958748292) (lf 1117012563281772634) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11953832472922519257092) (lf 1116994970223034426) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093896) (lf 1044913185855012878) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440973) (lf 1153030366995988512) (lf 3440973) (lf 3440973)))) (node (node (node (lf 204817) (lf 119855827861509) (lf 7305766433879904206896) (lf 204817)) (node (lf 130304812884133) (lf 9371864818334892130348) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027648652) (lf 1022407284896333838) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 936833390257324052) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 113261778362446) (lf 882808887232200764) (lf 5435957263)) (node (lf 103916265447589) (lf 9298194936729743179822) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401683) (lf 140752723574840) (lf 5973401683) (lf 5973401683)) (node (lf 1007675) (lf 127550328897556) (lf 1007675) (lf 1007675))) (node (node (lf 12617777306) (lf 112156897542149) (lf 1153049062854688862) (lf 12617777306)) (node (lf 4228341807) (lf 1135043457619820664) (lf 4228341807) (lf 4228341807)) (node (lf 17248690337) (lf 7010555458514021908492) (lf 17248690337) (lf 17248690337)) (node (lf 3326229) (lf 1153011675298037792) (lf 3326229) (lf 3326229))) (node (node (lf 8486285992611741450374) (lf 139646433263621) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 927851487757353094) (lf 981897974504931406) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133264657432618) (lf 7305631307199385174030) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342681) (lf 6789194542823244169252) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384593) (lf 927836090298646572) (lf 7969930285327948841008) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 9298140892434703007788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 124806918242324) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007157) (lf 1044923081459761172) (lf 2007157) (lf 2007157))) (node (node (lf 14027202705) (lf 136351522422789) (lf 8560289152679581302844) (lf 14027202705)) (node (lf 8120639529) (lf 918836590645182522) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 1044959922079203408) (lf 2040025) (lf 2040025)) (node (lf 1139548161054703804) (lf 1153009475872096282) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375563279) (lf 113258758176846) (lf 6375563279) (lf 6375563279)) (node (lf 69823216672815) (lf 113255469662262) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 7010609501709550452748) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8560081971703559094304) (lf 3359023) (lf 3359023))) (node (node (lf 11879653543) (lf 139647037456496) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9372081009808703979598) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 6789194530728616263694) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 882795693092667428) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 9518817198302440800260) (lf 3391859) (lf 7305766428382346068006) (lf 9518817198302440800260)) (node (lf 11745452195) (lf 837768498280611884) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 1135026961187209306) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 7674701296663068655630) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 837765197128482862) (lf 855785090444673080) (lf 7453250302387237781643)) (node (lf 1450033) (lf 95665028251694) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1022431475360464928) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 1044931877552914452) (lf 7986667575) (lf 7986667575))) (node (node (lf 270361) (lf 9060614198) (lf 1153043563551637572) (lf 270361)) (node (lf 103916399648923) (lf 1035941176073306190) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 828739301008375820) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304359002361) (lf 8560117997202043240474) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8338730055520019054755) (lf 136348368306262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010400) (lf 139646433361974) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 62129454243913) (lf 140746884349964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522881) (lf 8191210140623480274976) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106501) (lf 3441021) (lf 7231952435987167510576) (lf 106501)) (node (lf 103915728511147) (lf 1144008871808253996) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939107644646129676) (lf 1022395190134030348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 1153035863346249742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5301985295) (lf 1135002772535476270) (lf 8191327247407931654200) (lf 5301985295)) (node (lf 1466419) (lf 1035923578652639278) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1022425978875985968) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 936857579513495572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 102263507779642) (lf 1153040265822011472) (lf 12550627475)) (node (lf 12685107381) (lf 1144034164200161370) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 7674566187574735667212) (lf 17114587343) (lf 17114587343)) (node (lf 3195149) (lf 1153040262198132762) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1135026961925505114) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 102262098395194) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129196200) (lf 7010456380421731205134) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457359) (lf 8560226086891635212320) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598041) (lf 136348502523909) (lf 8191210149419573297200) (lf 598041)) (node (lf 8707709976289488486564) (lf 927836088755142700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1022425976594284558) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 738678302235164692) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 119858847760389) (lf 8191246184813662093372) (lf 3288604689)) (node (lf 1098979476296319140) (lf 9372080992216517935150) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376054867) (lf 124807186972732) (lf 6376054867) (lf 6376054867)) (node (lf 2056379) (lf 140753058463764) (lf 2056379) (lf 2056379))) (node (node (lf 270363) (lf 112159246647372) (lf 270363) (lf 270363)) (node (lf 516151) (lf 102260353220662) (lf 516151) (lf 516151)) (node (lf 140752388227232) (lf 7969786150348663422988) (lf 140752388227232) (lf 140752388227232)) (node (lf 3178789) (lf 7674593220167616217120) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 126452897808486) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 1135020364117229646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941707) (lf 8191075022739054264334) (lf 1941707) (lf 1941707)) (node (lf 3473755) (lf 792723700545093668) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646761) (lf 981879285827190828) (lf 1153035865627951152) (lf 1646761)) (node (lf 97318524510351) (lf 1144008871808630828) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 124808529051668) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980582645) (lf 882795691481792532) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 139650057412734) (lf 1153030369009254462) (lf 1812111379)) (node (lf 136901614280857) (lf 102266661797946) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711885001) (lf 140753058463843) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902398014) (lf 6494001596149522546714) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858191) (lf 1117005966212005966) (lf 6375858191) (lf 6375858191)) (node (lf 12819316910) (lf 126450683002934) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563297027211302) (lf 7969849200743446724620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 7305739403486046912544) (lf 3522863) (lf 3522863))) (node (node (lf 12416524453) (lf 1144050653720461432) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1144034160575987798) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 792711605917188110) (lf 7584194605) (lf 7584194605)) (node (lf 3424615) (lf 1153035864822644772) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8191246172719034187814) (lf 1597573)) (node (lf 12550758539) (lf 981883686356729900) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1117019159478976612) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 7674728318260832927758) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 927837189810274350) (lf 8191237175415384080440) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 837765193974366254) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448525) (lf 1044959918857977888) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 936849882931986452) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 138547525812278) (lf 8191291226307494019142) (lf 3825410069)) (node (lf 105015911211163) (lf 1144027567130394702) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 936825693675880460) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885304) (lf 7969849208440028119066) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10773348921001831055364) (lf 138547525812310) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294659) (lf 918836586081779770) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 693632409685622798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 7674728328156437577760) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 3359103) (lf 8560118009296671146032) (lf 1155205)) (node (lf 103915460059277) (lf 9150422824656682041388) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 1022413881831981068) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 999877188910809102) (lf 974965) (lf 974965))) (node (node (lf 927820697673220230) (lf 12080037893) (lf 140749837140024) (lf 927820697673220230)) (node (lf 12148170915) (lf 981880383795314734) (lf 12148170915) (lf 12148170915)) (node (lf 16443449541) (lf 140752723509296) (lf 16443449541) (lf 16443449541)) (node (lf 9445854497302812360888) (lf 140750776483860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 1135009369605242938) (lf 8560289163674697580624) (lf 14698373275)) (node (lf 16980091067) (lf 138550545711204) (lf 16980091067) (lf 16980091067)) (node (lf 17248805081) (lf 8560009903114404757516) (lf 17248805081) (lf 17248805081)) (node (lf 3326221) (lf 1153043560733065242) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 8926396516) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 8043708269816829296716) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007725) (lf 8191048001141289992206) (lf 1007725) (lf 1007725)) (node (lf 3260753) (lf 1153040262600785952) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 98967590330412) (lf 882802290162434096) (lf 1253511)) (node (lf 8707709976289488437388) (lf 1035922479141011500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 1044959917650018318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023635) (lf 846764694902669332) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 12080685156) (lf 8191291220809935880252) (lf 10805715087)) (node (lf 3825655847) (lf 12080300086) (lf 3825655847) (lf 3825655847)) (node (lf 66526426882121) (lf 1022431477373730878) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675216444) (lf 7010483408616565243930) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 516129) (lf 1144026464464650316) (lf 516129) (lf 516129)) (node (lf 1040447) (lf 102262098051126) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 1153018271025725452) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 6936768493214165762080) (lf 3162407) (lf 3162407))) (node (node (lf 7046766631) (lf 1135033558861054054) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 113257214672974) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7010501416418004992014) (lf 1958091) (lf 1958091)) (node (lf 3277149) (lf 7674674287159932289060) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1812045835) (lf 94565516541957) (lf 1044931877553274928) (lf 1812045835)) (node (lf 105015240155279) (lf 9298276000423524368428) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 17181728788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980549813) (lf 792724797103849492) (lf 16980549813) (lf 16980549813))) (node (node (lf 115460667555987) (lf 112159112134710) (lf 8191327250706466537534) (lf 115460667555987)) (node (lf 1116994424494424216) (lf 1144016572014116922) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961290) (lf 5903597691702104670220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953183) (lf 7010555466210603302938) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 270353) (lf 1135020364855738446) (lf 270353) (lf 270353)) (node (lf 17047216302) (lf 119854284357686) (lf 17047216302) (lf 17047216302)) (node (lf 131407143297191) (lf 1153029266142167052) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 8191183119025716002848) (lf 3277113) (lf 3277113))) (node (node (lf 15637881001) (lf 1144052852877934716) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 138546787418198) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 7010591488410552565774) (lf 8389501005) (lf 8389501005)) (node (lf 3359083) (lf 6789194543922755797030) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1153035864956862502) (lf 1597575)) (node (lf 33538393350157) (lf 1135006073687605292) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 1135043453861691492) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 891790797719519246) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 95666437914670) (lf 7969885253729721565240) (lf 112711552835723)) (node (lf 7583703057) (lf 9298077843139431333934) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 1022413883576811558) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466033208) (lf 882808885621522452) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5973155865) (lf 102263507566650) (lf 8560262136579375169606) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 12080513110) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087631) (lf 140746883760140) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8191237158922709663770) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063587) (lf 119853479051269) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 927843785336537146) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 882783596853755918) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 7674737335355692335136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3473791) (lf 8191201142220318539824) (lf 1368199)) (node (lf 103915728511117) (lf 918828887755554860) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697860) (lf 1044959917515800588) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 1153043559927758862) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 102266662084666) (lf 7674701321951836094524) (lf 1187857)) (node (lf 837768498751226002) (lf 95665028628526) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134154915823812) (lf 1022421581366280248) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445854496202495295672) (lf 140751447654420) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12684845197) (lf 927853682484691020) (lf 1153043564893814872) (lf 12684845197)) (node (lf 16980091053) (lf 1135033562015170662) (lf 16980091053) (lf 16980091053)) (node (lf 17248805025) (lf 1153011673955860492) (lf 17248805025) (lf 17248805025)) (node (lf 3195157) (lf 6789140497428692369440) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912193109426215) (lf 136348502524004) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12027736550504451858498) (lf 1035940071327170636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 909387) (lf 6789122473134578204686) (lf 909387) (lf 909387)) (node (lf 3490135) (lf 8560289137286418513952) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253509) (lf 837764097616855084) (lf 7674737344151785357360) (lf 1253509)) (node (lf 26941189316623) (lf 1144008871808516140) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 124805307432980) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 936836688792256532) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 126455917895782) (lf 8560262131081817030716) (lf 11879456909)) (node (lf 1515577) (lf 12080513078) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510616) (lf 1044959921408114758) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153060609606975724) (lf 7969714100451206758426) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6375858209) (lf 981897977390645326) (lf 6375858209) (lf 6375858209)) (node (lf 4228341807) (lf 981896874993221686) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 7674674273965792755724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 7674638256163890004000) (lf 3440941) (lf 3440941))) (node (node (lf 3825606697) (lf 138546787516421) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9371981930616901648462) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 7010510423617259749390) (lf 2056395) (lf 2056395)) (node (lf 3375461) (lf 1153024869706203172) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10403029131) (lf 1116987274514333740) (lf 1153049059767681072) (lf 10403029131)) (node (lf 105015105872015) (lf 927840490962403374) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1044959918455324698) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 846773490995822612) (lf 8121147495) (lf 8121147495))) (node (node (lf 450585) (lf 9060401206) (lf 1153043563148984382) (lf 450585)) (node (lf 94905178124558541550665770) (lf 112162266447948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 7969633027961332547596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 792718202986954778) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2617548835) (lf 119855693643862) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 7517012022) (lf 4228325425) (lf 4228325425)) (node (lf 8781695141208057757862) (lf 8560181039900245147660) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 7231970441589584003104) (lf 3440955) (lf 3440955))) (node (node (lf 3020251171) (lf 7527055302971760164908) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 1135033558256894038) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 8191183109130111352846) (lf 16980484269) (lf 16980484269)) (node (lf 3285391) (lf 8560081975002093977638) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p33401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c3e14739904a1ce294ec37305094a6e342860f08f211dc28a83b50de648142b55299a4e21e02567c347159d4a5e3d9872f904e1cba94ac1232527038c038529186522152947c053032a4a363a887248c9b196c32684bc8e531ca407c87ff0e854a2e27191d380a6474c3e25287a50e1c9a944c7c3250f205c3da49cb9392272c038528581b601c28add15b07194a0e0928070a50308041948302a2ab1b248aa478586061e1427f44c383b2064a25dc4bb0ca2130a93fc3a1073612e28b1c33322c54856365862324291e163c287910fa549f636586950c361c1a93dc6c706ba48928f1c6cd23c549e636491e2a497492c38347bd903e1ef293bc4ab0a091ec63ee87b0a4eb443c2ae8ff28fef182428c86870fed49ce3c887848eeb1dd4938c8090fe1479e363835d23cd49be14882668ef720dc3bd86ed8d861bb432182fea43f11fc90f526d8956173c2e68504a4d7462c41452698d8e0d148f344fd8d8e0d2409692670602171427e5267869245728f6c55523d94996342860f0dd5498e06c80b6a4c30eec2b5525f875e00aa92ec5870c5d496e19b91538d9e454a92cc1f305f5495e36886e90e2d49561f98070a29f101c8a7520f8d9e453418f915105760af49075253a3a6014a8a6c6cf0bc6085410b914ca4a307c42d7524f86ae43fa3bcc7db0ef14936367836d0e15492e32c8318a493182437552478ff6171a922c3bb224d490e36086870ddd4836367866305760af4906850c90571b3c4158506a4831b3c09b85090a0e178c415c66306411c6e38d882aa47f120c31851f98d8a0ffc2fb91f8a47b08442f2523b8d9e08441b686230e1a196419052398ca6198c25e52378d9e08441b686230632196438652318c0248c291ac6d10e2d48ce10583332463029412947c990721f22378c6c30de148be19b86cf245b19d4371522b8c2a1bc28bdc6cf22f548a61c89227905620b43c552258d121bba911c67509790aa625684af00550a9e1548067054d488609b86cf0a11487e147863086cf185c361868906ce1bb290ec40f081600aa90dc6c30da61dbc90cc6c30d0a183c376456f8aaa15ba90bc403237d48561b687068ff3155c2ad81c68fef1fe437547218e421fdc2e347d18b8e20a441c87f68e3b1c743e851778bee143c28e86c324261b4c41487210f9220dc8bb52138a3a100430a86c30c6e18ec375918709ed484641687caa41f104c906c4110055482e20484050055461e8c387caa41317bc41b87211002481e14c862ea40b47bc41e52038ab2156c01552018d0e148c37547a990121ea28ffc82b105a200a8fec1e303ba3f528fdd159100146fe30091be8dcf1b3c19b86e6a3f320ec38d87cb106e1c84414850f0da618ec27b51f78c1247d636186eca3e70a6431851f184220a223b7d1db106d1c7e38f876e8ed715b43b591ef903e1fba17ac2f50b8d47b61dd856ea3d7037c15551e9814a09528f3c2b105fd2b8657081071641479610282b1060d2d062c38b408dd71b0c37551e38cea1b7a8f0c12505f53bde7ac814f1ded477e102829304c947763e491db907220a23b6c8090ed947663b68809107d475e0e2861f0391475601f81c50c3e46728e9c7ff0e5147461cd83c885a700e40f2818503510b26164865305a5472e15a83189f43472c7d083d51f51473e8e78f5503c63d9a8e7c1df03c23de28e6d1cd1f6a0f8c7d451cd87ca0f847d751cb87ae0f847cf45778aae15dc2f251c9830a069a8e3c67905994716020839f08060f1a8e0d1c11f360f6c7d751c3991a0f5464751c187c60f7c7cb51bf8d9e082c2f251b1840e46c2000c00b00020e9a79dcf3b1ea207447a24f3b83ae077479d51bd83a607847a851bb83c2077479e51b9807e07a403851b786de188c1b94e57827e395a8dac5030bc946ce1038601080e17928d8c61f050d46be02083ed00e146b67e191ab8c563ec28d4c23f0559469e7df86ff1f8546962ab86cb0d2a19928d1c13d05a14686300824ea33f05041684751904e1d428cec1e5007e06140e4519b83ca07ac7ed479d904a1e728ccc54d0a9205e40bd9197893a01c28cac6c1232a13ec18087c90c7a1c8441486daa32b1b043bd87830e421c7441487d109f213ec31d85b90db513f632384fca3270fdc038519190521c843bd880d05fe170c32445b58b6a16ec32482ff231f204440f877ea2d712ac366852b22d54636312847ca31720e43bd51898d860ac4344830722de1bb28c3c71b1075452e8a5850ca30b1b0c1b08617040a1bc48b78302a3070ad416851818bfe45fe36486e6a2fb1b2419f86e6a2f70c6c18e86530ba21b9a8bcc6cd080e142a8bbc6c30c2a1004375864109ed45d642183910f1f1c7c3c75173825a0c1a8b8c6d90b760bfa8b5c40d0a091df6361916b0e4220a48b4877d0e3620ec37786f10c6e16cc36a5169860218f48b4516f907645b6416877ca2d71b0c3bd88370602190c3775169860616ec36a516787e616ba8b2c6c30f921f2c390871b105220ec36985b30dd5458e105831ca2c31b0c30b81fd0dda1fe62e3883b05eb20b43fc42f385ea01ac179515f8cd217dc36a515d8d8a04b4181515b8f12456641c8836a2af17e419586d8a2ab19d43735153826e45462858663063d453e255850aa29b142c8a5c4b1096600aa8a4c39f079d16a6032806b0559169e2d3806f0b51) (ReplayFast.packedGroup 6 0x1041e343cd80820f325d6c04122911c2636587088e0f1b2c383470b8d961c2a382c6cb0e091c36365870c839700fc0e541a78072069a284c6cd0a11141e366850686431b3c190450d8d9a1432282c6cd0a09142e366850a97131b3493b46e38d921b8a0c7c55b031d0e8e2ac83a2817300f405c40bd807a02f22c1c5570b0502ee01e80ba816b00f405a40b7807a02da053c037014d16062ab85808aff155c2bf457d8aae15f22bdc5570af5069601c81a4835b00e40d641a9807206a20d5c03903550ece01d83b286331b3c18c431b8d9e0c6a18ec6cf06390c7e367831e8dcb1b2437246e18d921b8236fc6c90dbd29ce01e9302906f1b045d647f98d9a453a313c03925e5124e01f87f883632e3431381b1092616148ed930e892706c441b84932642173c2e487f08927019c24985af20fd20de2e685c90d22476c382852f26421fee03385aa8fe314bc9868b8908e5124e0338a7283632e145b881b104b74c6498f41b1951e2e3c1b5931b170a1a2c54786130d822e3c679883f10121fc42aa856b06d64c140d885cf0b9249845b5929b0ff620dc41c88290fbe179c12d85c709264c72992c21f043634fa98ec6c1016a01f45bf866d0abe1b4c1d2841d08822d82313cb8516e22e34313931d04ba4c645478b8f06d64c9c98d531d970a2dc43458a8f0c2615545c5866904ba2e3c1b59219106e20fc41c880910321fc49879324952b45ac5bb425d951e2dc45c28621079a2dac99085250776019c832912703961c0c80c825d21dd189e5c28a8f171a4c743138a95171e0dac98d8b71264f2a3c5c7836b0aaa1a2c90c883f10121fc4982861304b64c9c5bf4493817e2a3c5c7836b12160ddc87a810109254c9e90c883f10121fec41b88390fbe155436085f10cda157c90d85c7074a10741fd843f16c12a5636586910e0a14bc5478b71170a0f345b580af077638946718a95017933ce1b5852725f5189e98e8b8516e22a3c5c6890d1716189c33480670b4e33ca992c69b099a15aa679c68b0c2615546798cf120fe2df4720825f205615b40e687eb005220e41e5881922524c8e266869aa6432a3c5b88b85079a2dac05d80af0e330eec712400f8e32003a98fccef17154c7698c930ea6370ddc82953198b0a4c5e27386bca3b71a448ed530fa61e2e2a5c4c0b500460f2a566c0cf01a63dc2313c5af159a189c0388b89180241fc0e59319261d2e266008a7317124c3e5c28cef8b122dfa5c4c1cb19de2e240db810717f533be172900894e729cc600cb8b020e3002539c1cb0b5e29cc54790bd2056097c72080d707163f0a249c3d5092529ce2d78a729713041c5584b819ed23c140a88df48c4f189c0e58b8915222e1c149907f0b0e2e025c4cb89262e4c3a5c4d315262e0b5c85e4b7d816a2a560438a8981121792313c1cb2636189c83f858d0b2e2df2313d31b0c4e163454446278c4e2a261498a8c8c4f0a4c33f913b0c4e33bc3348a8b1712135434d88211032202441c87f1106e49842b58a8909a2451c924852f15292e265458b89228205a40b584cd2202451c89483cd0a5e0dda98dca73262f4c5c98cd00105ae40e298bd3150c560b5c8565315a05618ac80f5313836e16348154acd8b5e2b32987cfff05ae40da5c4d1411c82132c2669147225211bc1e64acd959a4c3c989907f207216341728b88a61f301c0838b90959b2b349879313971a4c460838c02a61f0a4c5638a930b1a29ce17290bc941329cc1498299141129ce564829114e52b36566829318554c3623d8479073e0f2a985c3cb0ab20e8433253099f0e421c1c59042a60f05340a3807f014d4c16307856ca607036c22f930088bb11741cf83c8a603022405b52ff807a00fc1434bad8d8a1b1c5d652fd8a52149c5e752fb8c261a1437952f9a1760e2c7e052a38046103c95146bf84160ccc09d8252897f19c425f46bd8d7a192c35f52f78aa24ab627792aca5eb19c42558664a5e7016400e81a8a5e33aec6d2844f1d653e267c48dc3089e3e2a76ccdc502c23b62275c67109d61ad2976c5550c261a3497652ef840a4bae1b092eaa5db06dc2b652eb8c2e1dee360877aa5d319b42f886d58d821b52973c69124291d864048760a5cb00ec971c4e709754b8616f82c8a5bf0cbc339c0390ce6460a801c1b720054b7601b8144a5b7081493446d78d821b5a96cc22f0bc9476e33886b689f3129428c84f88ef71b548ed877a8f5f20243d752d78a321baa96ac03702994b4e41a878f07194b4615f8664a59f198c26052cd80720ad419782d0a59700ec25d52c984020c94934518f87c24a923b5d18f0c9109a6309868d036e1dac134476790721d9a963c1d1194d4a969528052a58b09bc13b8320a587014c9528098a583017403082a4a57f462c3c452bd8956130295dc4e70d691fbe3f7881f0f591f9640487e4897f139c25f52b98d961b3c13b8374a56f183c2b54727902e1c9c029449389264a1e9438052a51b014c9468192a56b19b42f88553059e0b340c883230ac21b54959c7e3103e20ba958c271038d4abe94a92930d711d264128748a55b13c4038529382424a4a407c82d101e1922955c44f099a2572394c72900a54aa63e0873f904e1cfa953c3dd09c54a963978724a5470f2c23e4acf86962b3a950c93906ba245a94fc2b115c51dce40f87729023207c40886488f87)) (q (ReplayFast.packedGroup 6 0x45cc34c84d2a63f05a40b1837f1c4a3c8c832931d810a48b298dce251e464c6604280b6a61f125c2018472a61b188c982c6910e094c06345883f107a49c43de930110394c0e5b88b6b07761844345851516ee14cc252840125ce2d5c09684ff0f9e1f3493887bd0ad64c06269858509aa1af297dc4070a094bd62068b88a48b2dac5c28b71079a4912979c6230e154b162f8855ea58717dc36952b78bfa49e20d8c1b106d62dac22cc4590e3309745c744598a2a498432b8b710a364a8c5bb436b8a4a2dc20d8c1b1151e2e1422c8719092e2d841b592b597162e145bf85a70b12451a958c669104f17dc287929323ba1b4a1b5c6130aaa14bc2958b8f16ee1b0c1b58827107e47e45c683ff24f2179c2ff87fd03fa28aa951c40d0a091c660d88a8f170a2dac05791e916e20f3438c51e981b602ea8b0c7af0f9d1eb62fe86e488b306c423f8a8f170a15543d68b8f06d61a14413845916d647a424b8b610a562ddc8fc83ff16fe2e342f9927922c217fc515529b8bfa1b7a949c4a50a1e492e1ff84f688b30dac413883f0f5e184c057845907762dc23d6c1b1151e2e1434887ad16d6476e310852f0e091eb65b8868b08fe184c05783bb08b21eb48f791db0ad546160ab8dd298a307b40d647f183ea16aa20cc40109ed0976290852904b906c60d887f1230a2e3420c8c5124ee4c3c925441983621fc48c28b8d170a2dc45478613171e1b0c1b58827107e20f493887db25362e2c20c86df0cce4a4a94dc66f0dbe17fc15347f196e2243c28a85270a4a146c5c78b6b16ee1884986840d01b21fc28c2c1b1230a49dc5c58b85253633bc925cb71170a451c95183bb24954a8e894852f07994a6e3348b8516e22a3c3098b8f06d6209c41f883d24e21f6c949ccef25031a2c991856aa4ef07d42d7526f8a4e14945c78b6b24c71a44930c6210e09492e2978b6aa3b716148ed52258f7a134a8f2c0d9017546160d8890f121a461403881f5262d461607184e70aa133860fe87fc88eb175c23a41b196e206c420ec5250a36097654a8b6a8363243c0d8841d18a22e2c5c28a8f0c2609742f385fd0bfe169c5bf8b61145616240fe8ce10a5e451a670cb71170a15541e68b6b077645cc1fe8ce12309097648781b1083a31445c58b8519de0972811d0230ad244828f1d0bb0d3244fa676c39b0795097648781b1170a2a3c309825d16d602bc8f1425d921e06c420e825d18a21b242979147261a33b42d7806716f90976487825ca3c72e145b883bb0aaa45cc3f987b108b610048f18b7698a319bc34886b70b0a2dc45c28a8f0c26155493c85c90bce17f42ff87050b562d84515806703fa14bc1e68b6b01760eec057917307fa31448c2c2f50fd9107648781b1170a2dc45478b8f0d86149c1b58827107e461493c841997161f945c286130aaa179c2fe85ff0b4e2dfc5b08a2b0cd616240fe855f0ffa107420c9132a30b48945478b8f06d62dc42938b85121e06c434585550cde1b7c2e785e70bfa17fc5b08a2b22c20ffc1fe8b7716d647942c286b70cae1b8c285832302524614923c33716ad47960fe836b0a4e209c41f876d0c2615548f280a924dd04060808105001f003c3915225921e06c42e49278a3d30ddc87f51e58d864a6a8d4c02f2585462636092b48f0b1b1c3c247f78d861fda8b8c6c122e12df601e8b7ca297006495145b78d9a452a2dac5b70b6945a6360916884d3155413451738d1649828abc6cb2495454636791509caf1b1c8b9483986ba4622416c5552609209e36192fa904b1b3497a481f8d9e4b1240ec555256d205e01f92b0902b07cc94944f98d8613e2409c6c72501130e01984c2901b1b048ab48098c0247a2403c35923c91ffe36192248fd704ec72b47e181be46a2181c6c70605157e2a9855e8ad715542b54199806606620cac0330329065e0198196832700cc0c943a7806a0e9a1d4c0350751025e0178096812700bc0494095805e025204cc02f013103f601880fc875700d41d5419b8066066a07dc03101f503e601880f88ddf1b0c377456d8aaa15b23d2c82d0f491f7641687e08e5720e439547b790721faa3ccc7ff0f311d4e3ff87528e671ffc39947978ffe1eda3c8c8170f2d1d6640b87588e83205c3a047658f221d923a6c7910e990e663ee83988f7f1f743df47ab8fba1eaa3fec809248d1f8e40488068fb7207c40e47d9903e1f8a3c3c7870fb11e6e3c3879a8f8f1e1c3e347b98f0e1ee23d0c7870f411d563ed87548fab209c3ea4795904e1e52007c825001d1d5e41287568c932054324479390261922395c80d0c91171e3fe85c687331e4c1cc40538e56014a392c72500a51c8e3918052a49b14841b1812d0602191c36183030b8a190c2e086f30f9720ec41687cb09fd48ae361922a85ff1b1c17f43078d8e0c1a180c6c706010c1636383048da71b0436946db8d821b6a36cc6c10db1457e360915e8de71b0c37944fb8d8a13ea27fc6c509fd13de36284f68ac3154c2b045638aa6158a2b2c5530ac91176020845ca46700f4980522d807a498a900c6012465458e3679162a3af188c92651d583ca47528e8c03f23ad472e364922ca39301048e8519b8c2a48028a7c6cf239545260f291c899e707a48cd41c5807e07120e3c03f038d072601f81c8839b00fc0e643cb80820f2a1e7c041079d0f2602083c8878f) (ReplayFast.packedGroup 6 0x16fc369876f0dd54c8e28a87bb0a5e2e3c2958b7716e21a1c05686932502139c35c932326954b165c692c5269b1c74420934b86ae1bba9a4c7e50abd4d1e2c283b50af51eee89087baa68b1334851533b815e385292dd32922bd1eee5b5933b171e185436187bb16e2466c41f9345171a4a6c5b086df16fe0ff42f985cf0ba217fc2a987fd1456080492d8b56a68b2dac99d8b8f0f762dc48cd883b0e362dfc2f8866d26521b529a1c4ab09714d063b786d4a67f187c2bd533d8312069299dc52d0f754cde1cd83c6a4bf0adc92f84c0a4ff1b5493583008f771eec890c67915bd1e4e97383b5078e0e8493f91a509aa0abc26987bf0f251eee89080ad0a66186c34a8b770f764cdc99d857b07ce12ea99dc3f309754cde30d869507d60fe42bd47bb96e2129436287bb25ce4cce93f83c68f772dc45c586810a2a13545bf85530cd64b9c1da83c709a60e843dd91a5055e203a973c61b0d2a160c2bd91e383d616c2890c0ad0a6649f41a1869516ee2dc42528b6b080214545bf84e70d6a16148908b8d24f2179c8f186e2a24302b434a84e70d6a16942c2928116fe186c5b884a516d6100489084ff025a2d5c97384bd151e12b405783c70b06071401080bd1c4a133471a51218cda17c43e787e522414ad60bd8550a50313bc2d186b4a3c7478c27f812d248d478e19187cf0fa61f9493991210c7a2b7c1988b57025a0c02890c55f074a12ea677cfb11f4e113c6e9436b83d607120d8c3b3097102b6677916b16d60dac5b580ad03622e145b883bb224e0fac8904cef96ee33bc8f18b6b16ee02b45c28b7125024ad2981c79107554a069318b8f24ca20ec99992112605478e5bb8b850a3e478c5c5839916e1478e5bb851f015a06c45c284ef16e20eec893912187d2152287cd21109ed33be28d8b7092170e9c3cd8052815b2e1428a80ad171a2dc4485852f0a562e3c5bb860f24ca20fc41e883b24e21f6c90892c50cde4a02485cb710a2a2e145b5861119de242c5c54cef970a2dac3088b71015a2e3428a81b10aaa13bc87c866f171e4a6c9328b61107e1b7c93885c90ba2179c2ff91730b0a478c35e456f8cd6157a056c515170a2dc40568cef16d614bc5c7860f0add33be5c58515170a1844485c39916ee14b45c7856fa4ca20fc41e92710fb64a021ccc3bb0c22155467787b122e502b65b8851503622e1427790f9171e4994056852b16ee47e45b08101876212ea056c515170a2dc487c8b8f24ca20fc93887af1082183c0d884ef0d161b041e8855512162dac29983bb22e615bc0eb84ab0ce24cdc25c8b61074a0fbc1f385f707fa448488d87fd08b612142638181015a0e6408053398f6e206299bc4ab076212e299acfb7099a3e9a990c2df059549be04280b4836306c420ec41d16e1491638d881a952b07bc17c41b1952a06c495a4a9583622e149378b71248a4c845c792651076484499a8b8d0cde4b1454a5335970a49949228a952667139c8fc8b612663125c2a4526f836249bc5b8532196e206c45c29263261a2dac1e68a8f077602bc71080bb01ae11647d1814f1e4143be337929a836306c416f8b850a2a43bc5c5867f26422e3c932883d0fb64cac5bf5321970a2e2c5b893210a5e2dac1e683bb19de44a2877c51503622e145b890f9171e49949918b770a562dac1e683bb21de2e34337929b0dbe2d842e485d10bce17fc8f150ef971e0d5c99490ef21a60dcc997c32f15bd4c8e41d9211171e2dc428a84f30a664c0c421878f0a2a0b7c487890d23f2139c5b084970aa205cc40a8357071e0cac1939322a1f31454296852f16ee43e45b5532d83ee16aa995c66b0b121a72994c32306560c9c56f8a2b16ae04dc15a932784160c7a991ca2b24022d5a990c1f70b5d4c7e197831ea6371b4c97cc5f116fd478e5158b8f0a2a2dc4345860f06ae1bcc41f92710f5e1b0c2aa8b6b07760ff42b7845b0ffa1b8c0d780a9015e08045478b57050e0cc42d4913f83e60bc287cc6910c2215541dd87b122e6161427386710d691ec620084a50fda1fcc90887b109fe058422d47cd85120a2c10781c88f7b084418c44f19f6a055c87c4459810a02f20d8c7cd08b21ef40d8806500d613c45c585af228e478c0918fc1029e05540ab8f371c7e43fc04280b504ee4be483e44f1970a06c43de8b710d161f3427892630d7a44fc5c785850c1e499441f9271099a15aa980d1e3228d4a8e2eb85048f7b2e1428a87cd0a5e2e3c5b8860f24ca20fc41e92710fb61ef494047cd836201940358b8516d61ef45c585af16e20f341dd90a322521a6489081231f4e05540a7931a8db7477436d47bd836213c403585ab0d79096e19b836e83632e140d8825b0f7a2e3c5b88527248a4ad454a9265094a4c0426684e7227d1ef6311930d0e0a2dc432b92b50a3614945bb92a316d5096e5c285550a2a1ef4296852b16e22e3c5b5860f24ca20fc938825b22e51ef628a8b8516ee1ef45c7860f24ca20fc41e92710fb62dc43e6928197162e145bf866b0b124a023e6c51524ca20ec90887cd26072e3433792c5a58a04b45ab83370dc54b1625284ff07fe4a6c5b047cd907e1f9427386bd0b0a19c435c865709720e945bf866d25891ef65bb851503622e142aa852f16d60f345b893030c220eec200868b094a2e2c851931f21de0db45ab812d09fe1f3c3e692710f7a))) (q (q (ReplayFast.packedGroup 6 0x45bc17f53bb83da06a29dcc679276f0b3416893b583de069a92ac03b24a91b2636786e70d9e1b249d9caf5064a287a9d8c07d014d4ebe2019350a75b1f6c34e51658a3245929d5d2b30abd4ea632182fea74f03140618f5ea74b03440638dbc9cdf00c401a80331cdd4ae606c827725722df290cc6852432481440e53a381ee00aa9d0c20504cd4e7e03682f899db0f9c676539d8d0a4864995939b8fb620f29ccc17f03254e5e11d81a68dcf0cac1938a0e86370c7c373831aa72b035c05d474b81f21cfc3a553938c3a17929c8c1611b854e3e2e8831ea71b084497c538b83ba494a9c4c36d0422485432c8320a70f1ccc3a15385820e2e929c1c06505554e061088320a6fb494c9be537f8cfa1bba080c36d02014df63e284e0a6f717dc36c537984160ccc18c5377825a0d248b4c32722d14dd61b78706a6e70fe42d8436986d21ffa9b8c55310211b8633b86e0a6df19bc35c536d8cfe204272bc35f040a395a9b4c20704a54d7610385e4a65f032404c53298be217e453652bb8d224aea98dc62306da1c323c9c32f056a1e4c87d52f9865e453a87dc32f21f549b60f682aaa4cf100430c845aa4370b9434f51bf815e0ff413585c78e3e171a611c68d0d06308a134c0af04d1455e34985828db717dc36d4265836e09923bac68d036e4bb43ba82dca1f70ad418d4ce18c323382871c5850af940963ed869e99d302bc30c82669717178c1294b77880202bc30c845696d70ac4180471983d2072a20ec64b0ca61c1c12ec5d906310406311821122ad02b6056825d02021c4438c410184ba0404056841d09562e2428385cf081a04a48aa8b6b026e0cfc5ab8a2b06924d54939884324561c445c7441d84ba19d4056890d16ee33a45c783570e2a2e2c33e86ef107645b420e91550bfa17fc5158adf204a2d5c192924ca04b0ad416882cd03de0be49b58065260d33a612e871101591076191926c84bb107412e480d8cf212f21ccc3b3097509760568101171a097436684ab0a0a141c97d93290bb604a45b085f7026e2d5c1a4877d171e1c4c5c5866922be49fc41482af23162b7c9aa86791456199419c86f9218109765c68101015a2ddc12e850f16c20e645c78357101a20ec8b68ce916ae0c9c9264ce9a65e02b40808b8d16ee09742878b6107322e3c1ab871709ce203441d871b0ce24d74487890d06562b7c51582b5059a029490084bb029a0ec440a43998e262e2c334839916ae04b4193834919d216ec2dc8785094a2dc2674c349064e04b436a927f1052191c8c587c924ce2a3e2e284fe87334cbc1cc448d85220e321ccd237151e0e6451582a706560a4481f4399814a4804105880903da0aac0bd814c84bb2ddc0568b8d04ba2d848fc83990e262e3c1ab880c87332e2c9588b70852b477427d425d815a04045c68ce916ee105c87184e70e2644f45c7835721f60e641bb837316d609642018625092e11e497c825d237e44c413b827f243628ac1f0848d20ea40943da82950eb206fa871cb8b0cd24c6c414918b0f922b7c9b490e3064e0cac5ab8a2b056a0294900820b101205340f691c726d7048417c536986460cbc27e8b56a6cf0ebc25c5365856a0b329b1c52906ae48aa993c333264d4d860aa8e30848f091c2f251218e7e1c92080c0ad020214dc890935f895612f2907c137241d4d769748b7ea6b7101c9a85359826e45e29abc5ff22f94d56192820106054d3631285e4a6971f6c3bf5281861a0dca923c20b06312e1615a8664820344840804793863e1b9e108837689234a1c248410196ee145405685370a7e04045c786e70f262d841ff850f171a1c545c5867d06ae1bbc41d9211097a128c27f8129025a491c0a34793815a2ddc0808b8f0a7614545c2840316e21a1c3c99235171a17f48bf835706461bbc41d916d24db493492347938e2a2e341ab924326a220ec515871b04ba4d3a373c0ad16ee04045c785150f262e2c33e86e716c20ffc5b884a5269a13da373c0ad16ee04045c78793171619f428a8b71094a45945c686e7269a13e2909c71d10821bba8b2c67d0cd245925c2c0ad16ee040429947938a76145438a8b8d06ae1e4c5b091f9101b490c5b8479386ae14541cc8b6b08062dc4921883b0e3620349a88a2a8733484c915876f2635040629b86c50a2a1c4c388852f17162e345b88b6b0cd2129434092b107322d845c28b7f0aa604043c9525b8be219b436946e78bfa04b43738b56a2f70cdc8bd524f810e02f28ccc20b229d1eee10b82a884bb19b45bf40ada24202b43dd92c5171e09743dd919916ee493c9368b8ca49f46645bb80ad0f764b145c79281171619f48b584ab16d64bec30a8b610dd620ec38d925aa3331eec05692c5171e46645c686e3066e0dcc9275199815a1eec9628b8f25022e2c33e866923322dac9a58b70a33302b43dd92c5171e243c486861522ee1bac5b0883f10761ebc38d935502f605e41ab934f21fe28ac1b9837724020a8403884e523314d562008fc10a9e11fc0aa8456a50302b43dd86932502243c48684e70d6a1ae42a685490b4a03949a9c12100e149b693686dea647101c5c452c58d2a186c38247bba2421eec28a852f0a562e3c5bb8b710d0e4c8c962934b97161a1c9588b61092e100c9a88a2b269619a441d871b269d4d4630080a508854d3e2fc832b0da945968b284f70b72) (ReplayFast.packedGroup 6 0x17448bf4e319c62133471054ff81ae4c62895c66928a520e61028838a23b38c4895844f223953f608680fca9f71cbca6d54b38872029a1e0c0b7016a112412c83c0a7b30f1ca5983ca81eb03d49ec54f9884e53de03a80c1012908d611a85e4a9eb00d41ed9252a9e70fac03854f1882e536aa77c69909c553b623793c2a9d709fc93754e981b6119405b425787f24f32126c24d0ba2095aa73c173028d4f3609184688ae715cc2d747c189c24f343e054e5899a137217bc12505ed538e2ba81c888c30fa423054e1824a0be2a6fc10d0e8203e2a6ec0cd084e536e03b8094a9b307dc03854d78956142aa6ac06f05f1534e09291b8a9a3112424754cf87d60f1a1d3c423074d53360f891aea99712ac28354c98c421c2aa63c013003601c2a62c189057d530e008801900e153061ea844d091d52fe2148094a97b0e741d954bb87ea11829e5c7b50f661d0439793cb01f152e61cb890a8e6b014410e800d0e6a0652a5bc2c3035152d61cd8ced078e52ce30e857ca96304549e754af8102020c2f2546183ca5182a56c0310e5152ae018811907c21ca23cfc241054d11a601b80dd00e1117e22f84690bc91e561e98397077a0e9c3ca879ea9531884386549188ea100c23993f30c4a52429f2c6690da91bb61a582010dd911c619d93e488d711ac23885e4a94f09bc13d85e4845701ac03685750b5d088e11185bb045552961f985b0a94700cc08983e527155286077949f823203e495484dc88db11b4919549d88de0f1aa4dc46f26314b1e1f3846f266d464e07391929acf00d41ee92529ab335641c383811acd35666ac837d1ab5332665f8381199132b69638cad071632f2963c387071232a265fc38706fa32fa668d2c719a1526601e8055051a0aaaa4bc62b191d45f62ff864f22f9525621280cd01314b1e1c38cc4978b161c5e24b358aae2cc459a858d166532761c38c669937326c9638c9ca9270354a48c07d0169523e01c803704a9523603b809298a7156c9dd4b4181a603146294b3d96822cf264dc1dd03ae326aa45c03303ba0f8ca41c17f25194f4e39387250e621cfc9e94c738ba6176c239948318e5522603e80b8994f521c65981d3194d521e0f081d7193d52161f59474a907155c63a8c6f18ca318c3158c6d089a15a45ed548180ce019417d547f80da01bc17d53938bd24e4aa3ecb330b122ceaa3dc0c124a5331e2ad8cc6a8f307c40d454778aae4cb43f88cb6a8eb155c2ac83caa8e70fbc1d95471907645b4180546f998a0e2c659546d85a60a12663c1ef035132de64c8cc7071632daa35c1f705e151a6036806b0b55519e09a813100555196304867d23e9474e8e984dc831b063415f546383d20722a30c1850349517e0d482d303e215f2a2ec2bb042a0c621b5c58306d615eaa2dc60104a95076335941ca8b3035c9375457880e1422906c663241916de2f18215042e16da812c4a509fd1ffe1a887ff05ca409441e54558d1247d236dd2930a1e1b6aa29d3410dd545ce2aa9172a3bb198c280914d0641106636991dd083151463f19206a89f4d3c8ff92068e9f07743a7544d9ebe3e2c1bf8f70a48b491434f544b8f6e20a2a24c8310fc618b2906c50d0826483296bc68725ad511e2cb869aa88b49cc42191f4a887161c3039206a883506c34d543fa3ea170417f543d8d3a50ee3ed8804844b0a6411252078bde481aa1cc52f258950de2968704a86b07c40d654338cae12b435a943187e60ecaa17c60906961912a16c3bb2336148c41f942b8f5e1152a14c2e5068a4b2495fd2bf0719509e14c838ca84b1c4493c5423830a0712a10c1f705f14e4e304867d0b2e4e4c8fa47bb8cc6502c3dd831ea83f101c20883b2a64320fc41e87e50fb6158434e81912641504ea09883e8fbb1f7440153ada75a20f2a0ec5970abd506e3ee881aa6934d24410541985720b32a0bc25704a60684106802aa82b12ac40654138fc618baa08c6570d75503e8fd86eaa72747ec31651c587960f1c8e29392a807500c39144478b56455c2d84441888e173c220540d856e0bc2a05c2bb042a0c7aa04c3d3072e03e49f883a6a80f15a40dd540580520eca9ffc0d10f6a123c22493c28f430324017811527fd0f062b481bb07821d6e3d0875aa8071d5c0dc82590169500621b83b2a7ff03b439453fd8ba2178c22153fb8242035c92a447b872e0e9a23ac47508f54a3e30d870c8e9f00cc0bf928f03761d5c3a787230b320652811d02322814e0e0359382a7f30aac0f981f50d794fde86d838521594fd6325865709794fce2e485d708854d76300935ca7e31e6c3a3528f8066163c2c3928ea7df1acc2d753ed83da09529f5c3d90e4d4fa603782aaa7cf173c2f1824ea7cb17fc9f1c67722fd4f86219843b0bc94f7e0ed80330222494a9eec1f707f21acc2d853db896a12dc33253b181aa4ec29ecc0f30cc94f5e35185b0a7ab01cc0494755831206a20c9c04f009601440c987358eaa1d1439a93d381f2001c049400d809e012c004800d27a50bde35982f6a7a7024c9e8d38701f14f3e07780f888c311841e353cd8e7e03e29e5c00701294f1e0278051032e4f1c07e41bd837a4f263ab874ea78f1d543a253c580ea02c29e1c07d01aa02da376d15923161bb29e0c78b0f1245b48ac86ec8c8b1b1c31f87fd0f0220fc376463f8c7e19149dfd1f5277b)) (q (ReplayFast.packedGroup 6 0x63aafdc32f241d509e9a79227284d57e62c6867f0d3957de2418a12a84f0caca1355f58c1618baa73c12929cd57ce206852b0a114b46013802925a10c0e1a38205060557c619c80a527fa48c2af7c34516d5579e30595e6abdb189420685e4abd717f49f155e9870a0e2c7c255e7890618b2af2c7dd0c5957760f48282a1c706bc87155db814a5774aed52bf840a0a4c95f82feaac70adcab155e38c361a542be55e18c4256926fed0b302ce37f2aefd56f0f011ec61dd87b122e5577619c81792b61576e30085d927e6516ca4781a3232d576629794a8abaf3efc0b58dd0aac70824ab155d58b9e178c12a55a588065692a14c2992851574e10781c3031d574601c80370499106e20d8630ab9f125cae6c4030885572e0138138ab9303d409c4a9986920d4c54c55c781be029aae2cf6502ca3b42ae1c1f3054957060d08254ab7f05ac6e555bd9b8205ac7c155bb871256d2adcc39d08292e365c68293152537366e6816b1f7156de1c395b582b2055470355b3aa763ddc0b58dbeab6302940a655af9da605947bb55ad9cca05ac6cc4d359a6a05ac67b5199865a466291fc60b247d560617281b72b0156ae033806505f156a62c6862eab4f2d1c1728ae2ab4b125c23c55a382aa37c2ad0c15920690c76108831ca41b16dc906831e9857141c28486630bc60c7a60dcc2b183616246124c298b2e30a2286c6570a19567e21a843d0bc94e061b69380ab3b17a42cb941d0fba18baacdc72b0fbd56660f982f8aa03540418f55978c1a18baacac6930af9564e0a680df260d564602995878f72123a565cacb2b0e29d2ac4d5891691563e0f69576ab1b1edc40050639be6114c831558b83ea0ab2565c29905222b2a819d03306fe0e047b0509fa15e134484f5033a0660e0c7b9558985ca2b92609c0e7055920ae41585e30a112f966098be50a2e3022ac3c29314155616142922d0519560e01180b6aaff0d3cabf55818cfe181c2c6856d26721a72abfc353152555f62f78226a877481ca1d9536aaf70e04729557985f20b3aabbc0d90559490e1ab8527248551561a89454aaeb0d5c29086eeaae70d5c29086f0a1f34b5c252851921f220eaab8d2070e422002ab7c5970bd21f943b087e3283a089c2128634aadb0a4ca0945c78c320a440fe85c68ed70ac409684a50ed62daa93fc68922b2462c8fa85c124d1190e97488292316456433685f124fe0c0c32185c123e955ae2f8866d0ac155a62cb9536a85b1834a1644b38962519c28385090966104c01544b1896210442825567880e0294ab2c601088954de3419536852b0ffc287829524b554fe01483a12a7d558e0d0818eaac30ad49935197893e465aaafc5e90b2e1f943f1941d084618b2674d4130cfa0e14aae45c78802171c674424f8416093aaaec597275b4eb4a32555b83ee16c2a09c6090bd251942cb9412aab30c9c10292e924d649a2aabc7130d221c1aaaac58925d9554e19386d51052462c1a5868924d217049a045bf8a4204b437886ef0b8216fc3208784aaa30fb41e3525d852649729d7c497275d4eee300945b2776094aa1ed43d0c5d553e9cd9464a6834d048fa553d8b0e4bb28dfc619237d54e62ef953caa0717aca9c47c182321f02a5cc3d32971526602c94988fff19f43ff5433896a50ca9ebc3f127ad1ec628f87b0a617010498554458d125112a16c5eb2a051bb619286eca25719f4895463f8c2a50b22dec5bd0c7d55061589540aa7f186ca9f54558c125152a77c3e529dd553608b80fcaa230fbca88457383d615caa5ac3e72969332616f8cc8aa97045407c53fb83ee4fea23dc3d708f5552608980fca80f075ca0353ef83ee4fba995c67f26554aee38992ba89bf037c26f540187ee50021e4c3ed0791551e1f79400a7c70cf49f1514f8662453aa5bc1ef296d52960f894a485ef07dc17b54e383d6538a9ccc1d1273150762f4941ca2e718448b953c581824f129cbc1ed272d4e9e06393a6a74b034c9d253298bd64ca2416c68510592076342881c902f079c40b48078d8e201a3f0c1f30fc154b606a952caa8b1c54877542383ca508aa44c0d529114a3e34a928eaa8717f48aa533787ce4cda22ec3e908b947560c291d4a3930f9c8e4514980724522a22c35d288a479aaa0c20106ba0bfaa9fc69506d554f607a808d027154ee0aa81591bfd543615c950caa734d04a2a553785ca1a725bbc51f16ed54d619f86e48dc30cec37053bf8b6616ec9df528383e64a0aa99c61f0afd54c61d98023014d137e0f6823b0559136e0fa85b0809f136c02784de8e470f840698722aa5f17f48bf552d80fa4f0c31280b4aa570084053552982261c9a0cac1d70aba05fc0ca552781b6119c98c55258b9e11e2a91c62508ed54860f9938305f1547e08f8726a9df047ca77551d806a1c9aa8dc0d924dd54662ec85e308f9545e0068192aa2b4b9c2d355138b9217641274735809e012c39a55118076038421c80712a1f007c1d954b381c252ca8c9c1f52325118e046808b0bc90f262b884630791543615b802aaa1708740c955098052069a215c5f707fe143c2154b858d9e2e12a14c3252851541e099812f240554168ff8630aa070a4c3174bd58ca2195c35c4bd197aa2f4428f8bee97ab149428d8bd485171b2c31187050caa1792141c28b0bb20a0a133c60d04cd453e8a786772a03) (q (ReplayFast.packedGroup 6 0x1a0c19c8cd3101e30742f586d5105e20442638bf8901f0c9c9a58669035e0ac4363868325d220bc3ed88112ad2131c6024649901e1924b1681af28522882407c6490d2e0bf4b0f8717068a299a324cc210c9206bc53794291839192632484a30cd619e40d786832aaa208c19e8c2c8c9319ac2a981af05621b1c341880f0c92206c9399569259229d2411c66b0cf206bc341955510460c9453a4c218cf206bc15886c70d06587c6168c210aa619acab4881b101e128caaa54e78d2e1b4438b82f305ca0bf41a2837321254d2e334921b103649a68b6871b24d216ee2dd86d4904719e425e84d52696539c41145bf86c616faaf6c6cd2bd955b61aa956ca96f1a1cb3153fb807a4fea9f7c3f927dd4aee33892baa6e31c449b8516f831252da8a8c337026e0c7c329916f22a14c863359320a4bf194c92f43c183ae0f02b16c1af168929ae2c48a6b2655299e1b98a66ac3f0cfcacdc5ff22a9555640684c109aa5972a9ac1152959512e26a880ca8370ac4b2a92daa6e314b49b886df2c5a192c2eb9436a6e314b42e485cf286e195c28252e18bfe54d23b4c6952c3d09ae3b4826aa4f71c148db870897ef01b45fb523f8b1a16245994677867a19da909c0610072017c17c82c8a2df173c8bf4bf780ca1282529c6070c591c7e92d944b2aa916f638f826a899f154cacd435d840a0bfa183c5ed247d06be18381af24f6294c8aa85ff0a422fdc1ae81af24f6519434182b1181a298c33583250b7a133c5f44bf7860e06bc93d851514a629b65c485cf22a928661f291d2860f484c0d7835d0d0647d4a32830724260d740d794651432303a535d41b22dd0c1e30a85c1060e2f8250cd673035f20ec8b692c926e206bc335810714a906beb3e8bf714a645fc2f385c9107a1dcc1ae82b10d060b9416e81af107645b496493710fb61b1ca9b921b0b0a135450c92e127ea29b42be95f914d5286650d9569143159f633a8bf6a6e32fdc2ff8a5322a92fde5fb9213864e484a5fbc83d2cf2041c9b8866b17ed4dc63ed868305621b1c90d84d5101a2fdc2519370acf70e6c1d95679820e2c8a533c69714cd59de304862ca3671b342ab861f23654b8633c8553107e20f43f287db1022128c40684c109aa0e942b2869f03224b82b3ac4bd098213941d956738a4249eab38c0f5057d59be1d984c0acdb45ac58a56658bae1112aa0c6c70c2e08143fe46778cee1b8aa23d41d288a0e9426a84b8a88b19aca23524d87e213028f3c10717d945be33585f30ac11b862ff86e094cf0bcc172909294a70c8c1ae921323ce294c8b5944514ce16fe926916f0b7d299e5338b2ca88b294c8b5832306ba484c8f3954124e6210c93d85bf24ff149c5f64a678672299a529c32306ba1a0c90991e72cda599493f833914a549fe172927f0c2a1e248fa9445071d59b6aa0927310864bf493d566b8bc60a1a909c6830cd2484a8f3c33d23cd599e2c69172a3cf0c8c1ae86832cca0b9493f8789071e479c2e091f5288b20ec8b6814f16d5479e8f3944524e61824421966724f55996191835d0d06599441d884322da1e3c5b5966985ca053c1c75667860e2ca428c8b1e860f12ac2068306accb51948fa861516211bce30a851d0de5598e30a85230de5484e158835d242559861038286845b08b411e85e49073185c41c4409813a1024221565f8b1a2072b2ec3a52881499e0579266acb3082c152562dacb21b7a286c531081a1434b1650e3a1c60b72a81c6092a05596e10494788da717ac36951bf86ca15548df56598ca21412183c35d05621414285851502520c1c377565784025112b2ac1b70efe1dcc16e534787fa18b49a38454a53307ac1414807900e4a6497651bf836e46faa20c59728825072183d16f060d594e2c6856aaca319f49245187a30e4b5ab27c60925ad18662008618a44b489441e564d8bb2094a975c329040217e4975564b8bd21ff2b24c147029a01fc09c564781ae02dab22c137264d1df61a5877cac8743848758699210d5906376875ca44f0804913563fa0664232162c2c50cc909960fe829104c958f633e943eac7700e416852278c2a0ff4322448da44e1232a1fc355287d58e67ac81551bd158de19096358cb21c329dfc833258516f636185bca4274efcaa951f38bde47ca27cc519242613e2a1fc61723e9170e30485eb268116f62de8649102249cc41e943e8b7b170c2de535da6ba0d02b19c5f906564d0204bc0750182025ab18c1e7054948f6365862324794fa603493e8ac5f1b2c31191b2ac5b14c4930562b826e4532b14d0e902d6382ab13c2b5065e1ef2246c32b091958961039230ac47100409683490a3e1e12411c2e5068a486c411878f071d4d2eaf7934b24355886aea84448f7b0db43de561f8c3615eaacbc2932b2d5876149860d0c61586e06b8b7ca4371a0c90d561985ca2b42b0bd5b3069e1bfc7b581551bed58562aa861108021ff29b6c55526d912361a6848ca3231d043da45b5864e1b041a282b10d1e16d48c886d4ac27182c58b5611aa1a1992b07d603012950463289410a63f0ad498f560d87c61c9ab05c6930af5582632986590d75581e935934e8c3318643fe5605807e01042c153a18bc60942181c2930c1a0c0c9d08151072156a630395a8956f298c1488ab6ac074a5c24756018666483aaffc6070b1a19fc2b655fd841e) (ReplayFast.packedGroup 6 0x16b62ed85d3015211fc23b803b0b96156c2ac864f027e45fc2d6897728ce05ac0b48c951916326437f85328b5b317c2ed85d3015211fc23b80c70ab6156464c85ad28ce2e6c2878c89a9fa464424745ad8bb6174c05484770aae016c02c803f255625a4b8686ad0b592e6e09f8c8912c2541c5cd57318aae33b2b97c5592dff0fbcb7f4ce599ca113c66e572d8d5a169a955cc8f192202a42e985db008211dc9558c8cae5711442298cd8ae535c645eb449383ce09cc249572780ee032c0495725850e0dbab91c07501255c8613b926eae3f086c9cc571d884e0262b61c1f70d665b0ab78c1d70e49314e0048092859b198432796f1059a314ab8dc221273133260ea82d7037132fe1a88a86997b32fc6648cbcae3316242c38c00988705546215717807a00fc14651ff8c5e47fc9d457158aae156c0f381c8a9ab01b4a6a571380da01bc178570fae1e3362b86d70d19195c4610e91a8ae1f339c2b48ca2ae1b320c2b48c96ae17049427382f8ae13049435882f8a8c7155c2ad9462ae0f10a48d452a9a552138ab82c1f318255be62ee86612df14e7e0fb939f0b595bbe2ad96eeae070c9c57b51678aae07dc8b357019866321410e8c80a747197c2ee86610b96156c2ac8251013604fc9d156c988025b22b7fc43907655bf632f864f09815bee32f864f09794b4e96992e8adf3541c18f56f787f2111a5efc6070c162f7ab7ac5cb0c9e05048bf56f383d6124a3fdc0690ff55bc62ad82392ddf07b40d35497992e525c64256ed8cbe193cb75c3f109795ba6003954aad870fdcb6155c381c6570a942c3f525095b9e2fc93e4adcb0d541499052adc741bc7f7821d1b1154962e49524adc30c9c36c56df8d221c4ca1b5165894a4592898d1311c6e113c89156cf8892120c2509117203644e42b487132d9d5b6e89c9127089e38fab67c5af226d103620696cead4f0ff431f56938c361a54b0253ad9242041c47a437b8cd217ac304867d2d4e4eb41bc837b28794eb6b5386690bd6182433e9465275a5a4c41f56a78bd619a4b5393e485eb17e417a54cd807253325f1c96d12d600aa246c48d2db604dc5f195f30a4e14a45e54be3980a14948b58be2adbb125c22052218a4e2e92246d6db2d9a12322dbc1372be51236b6e85b7091a14949b88c02891b5b7409b848ca41b1c4c382448d8b6e1494056836d0a2a2ac44c5898d241a123460087132441123633482e5091a0ccc52c52218d221c142eb92208b6f14544b6896b0b6e04dc98f8b10adbb5b6c28a9240adb72e94292916b173d5b662eb8b88adaf0e241c190c4a9e70104a7956d58c2e1dea961c50f25855b4e1978146ada314b425956cf8c4211f28f6c68b23d9584633c86cd0bb6104cb0856cd881a14c45c456cb8cae1404382541b8d1a506ab64c51f09f5592e2a9964aad8f17bcab847d18aa617c43e892e8ad8b15943ec882f25d15b0e2ab85acaaa719b4aa953bd84020ca41a5877b8ef65b0c31e93bcad8747d431b877aa75317ac36a43058c7a0c12420c71d10821f4c93993a8ad83160c2be839f2aa15afe0f881a6ad7b0aec10a8320ad7719e416882cd03de4daab5cd5b70dfe5ade0aa8e0aa3db18448f656b5894613fa801c36520055ace33c8039059d55e633c80610072017cabc56b1a2925abe2c196970af94686105832d234159a61729668ad5b380c0aa8f7aacd317a42cb96ac837b05fc0de93988c331b1c30c45c786a6171a9a5c32726955886af783492cd149ae30096209caf129409684fe90270ca4409926b25d1186628f812d080218643c087cf2d56395ab56c2930c1a50f2b55c64709fd16de18b85b68beb154c2fa56a9a0ba15747e9563181b209ccb18554f8cfa553ca2256a78c1219f4418882f10521f8c3ed91590c5e1a741bf9464ad271f8cb494b9b864e2e6aaafd55f0a82150c7e0555fa27215147d64ce1aabe43e22fac5f519c15a963049208a73719f4b28939b28894ea61a593a88edf1dbc37842f583fa0bd29d4c6f10dde17049d44619840a18623a5c0ed021a1d2a321c34b0c855a8e3b792e8ad431824378569f8b0e45cab4ed3e92d37039c25056998a364a4a529c58714a51236246934ea2bf0c9c8af569787da5a560f885b0a6ef1f4c38e927310664ddab49c3850c5d5a46328864b0a5a4a8ca1b46eb8c2a14743754aad8c1618345564c1f8b1a161c60f568f89ce5a3633886b8ad17188423956898c12149c34386eaad0f11ccb42c3eb07955a0e1498306ad0310342988504acff11fc9ad5567875e559aae4c4632b9159f607182acace74e1ca7e5663810a04e2b2ec52924552e8e336934e96ab2e8c0838b54a9b30fdca6c565582aa38fab16d1fb2c570a6418348278a32209ab03c3f726594a6e388929aa84b1c4438285c92849520e0e89482ab37055470955558cde1b7a9a4c3f1007600f406c9282a6574cac2c49348866b0cd4acd54e78706424a394c11901de1ca2a14c0df05594546b159150a77f19e4168536585be334a9a6c51b104d49a606694aa99a70cbc616c67926c93086108934c97f31c749df4a6f897612b41d94a6781da52b2411c33905e520461939268901f581c96446498c92539c34b86490da21c5c33481af068a0b94193934b09aa203ca0a8823284e297c4088a68904730146088811894a16d2407c327269619a40d782b10d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc6179349059a0b3c2738558892312443988741000e045407e4493adfa172c63c85db0ab6162c22144918b965bf463c85db0ab6110c2ab8c35092629342488c3a949b30d424980072dfa172c63c85db0ab6110c20b8c4329ee0564b7d96fd0aae31145268c3918f93116a428c4e9873155c526952719b930d6b7e96fb07e2172c63c85db0ab6110c64a8417000e30fc62194f718fe315ca93815919d5124e1ec82a50b965bf4b7d8c790bb6156c22180e707e200ec0f181dd03ae124c61c94d31869124eb7e96fb07e231e464a8417000e53dc99782192dde326c2498c4698870324a5887f1a70e536a2adc55b027e5bf401d865f0cc21fc401e807d01ee480a3f8c55b027e001c0a78c428ab7037c2ad93972dfa5bec1f8803b188a1fc49a49283007e001cb7e8c79082e53f43a1874702aa1d4c3c38c55188e3124626939918b30cac2894a4b87aa494a40bc3d924a51fc6b7e80072e5e1fc40688a4a8fe35bf4b7d8c45000e04542ad939701fa1cfcb9783f10aae292c3f88816949733041c38ccc902f001c6688a4b07c6205a622c00718d2327400396fd2df64d240aa8c40987b156c6539397193530de06c9720986753ec3924bddadd202525ecc1f724a92e761f0848f251213725cdc0cf019230da5a0c4cd23a52cee37f95d927852cd6335932a902f155c2ad8725193632f440b8cac949700c40198c608e7732c41c58cc08b5b01f4042814a8ab3155c59a8a4b2e32165c59d40078e76001c2a296fa800f1cec00396fd0cbe193c62285ad07e6325459e8559168212f259ec6af22cd1566b7e873b000e31142d68c87190a077c64780d318be045c018855907e60ecc01e803b0bb6172c2ad844300fa00ac07580f90e86494ca3a91c28b5b16b432f864f0a8212f22d6cc8f0b5a30cc0668c5f192e0f8c5cd8c8103ba0a922d6cc5f007a00ec2ad855900fa00ac07585ad022e04646438c9107e24d241d98c85292e2cf22d6c03d0ab2156c01d807d005603ac62f8c8f192e2e6c6408b9d01a632142498c8302fe524c12c80f90e7a1d5ca0385ac973b325c5cd8c8103ba323c1f1803d0ab2156c01d807d005603aca568c5e9737325c01e803b0bb6172c2ad85591736323c1f18b9d190e078c62f82cd18f2045c642844301a601f401580eb29592e7664b8b9b0ab607bc0d385db26a231e25cdc03d0076197c1f780db173607bc6638071024a20325cdc557149a32341ec972f186600bc6438b9b04325bbc8a48c851906032c62f811701fa1cfcb784b9b990e078c2ab8a4d191a0f642ac83ef0766105cb978c3318be0b3408b8c85019646a239dc0070e7632625a0d72f07de32545a08c33190a032c2ac83b3082e5b0c62f8c87022e0264398874101f92d062ad82192d7e5c0259ec417191e325c1f180d3092a537c3da473badfa5bec2a1873a949b11948e4473b98f2174c2ed85cb0aae110c29c8ced08e61cea525c557167a2cd239dd3c318b109862ab85a6800f5bf400382612dfa1cec32f864f097a155c22491c92e5614e467242618aae11248e48c8d089e31ea003d6fd000e09842d6d73119190986b7e855904c20fbcb9783b3082e16b461d94f70e621d04a7e8c6c8b5b15641f783b30b17155c248c4972391098632f864f04c25bf424880a90bb6174c23b855907e60ecc2ee86610ab6193c9a88b9b2d7e04ec0a096f5233e332c18f8a12892316b405485d30bb61774330855714ce11dc66f8c6d173631e420b813b014a0504b7a8c7d19960c7c2c5849117ba2d541948a4c8b172f6452583291739124601883e3018e161c2c584910232336c0b3853919b92a8e399809294cf197c32782608b5b197c3278cd904c3521425e4007adfa16b463d80070e76339c1ec85db076a174c05484770bba155c5338cd704c25c54b878ca3051a098c552426199ae339c05485d30bba155c658828904c22a8c5528587154d299e63785db0ba602a423b86610aae156c3278a67102e5c3c5a082cd059e2c3a5a0c55712d200ecb76881494cf339c0548cb116820784152473b8cbe193c2a184bc854b04345334007876a0fcc00380c1018a0a94b978c95186d001e2ac83f30766105c1da80070e6253dc64f82a58ab20fcc1d980a91879001e3a083b501520a94003807519265cbc07d8c30854b02a41da82a50ab20fcc1d9841701621cec39780951926327e32a85570c9e151c2a185a7265a1ae2649c55907e60ecc61ec5d30bb611dc61e85db0bba19842ad864f26a204ecb7a81412d7e0c7c1688a1319990a962ac83f307660964b798c931946097c65881f50bb6172c22180dd26a20a92649c2592de60fccb978c95192600bc61a825f186d32562ab87f09927324c12c96f307e6327c6678ca103be32542a18ca4999f155c9964c938e82097c6494c9587ae547a649c3f30aae4cb43f88ca92a9a319263dc559191e0fbcb9783b31866105c03a80c1012a1cc43a094fd18bd16b663d85ad192531ee2d696fd0bb60ed42e980a908fe11dc5cd85db0bba19842ad864f02765bd40a0831f199e31e49a893b7142516b62ed83b50ba602a423f847707aa5bf42ee86610ab605842d68b9b02765bd40a0831f18f631e49a893b914272ba458a83291425322e0ee94ac98f3197c2ac864f2dd60eca5cdc5db0b96156422196ed076516b663c85ad018e30cc03a84272c1d) (ReplayFast.packedGroup 6 0x1fde19a8a4d0be60b643fb8519256224540d78937188e23aa3fbc5f311fa311c4654013866a17cc16c8a4d0dd2018403180130e2e16c43fb88f70a1e459448047f7806e00ec8888d9508524512166c8d70b2e238a009c3350be60b6452686e90026004400a801700c2018c3fb87170b62249449e916b12ca2f8c1668974927b30d44d1837b1359249633e841700ba018c22484a1189230d447b886d1203260c2cb898a91ef270c2cb89e090db148c61f8667007612ec2558615006e00e42fb945306465754282853925a91fde4368c3f0cf2215239dc66b0cfa4e6ca22851910361c6c9618994866b1fdc01d84bb09aa31142f98a4d0e7626844d1886d066a2494aa7473b8fee00ec25d84d50cea130433185f311ee1cec43947f7807612ec26a86750982198c0308c45149a17cc16c805d006e08642fd82ad0fee0ffc47b89b71306266c3049651053243e441f87e3240e18c42cf85a1084e122c1528d0c91ef293433588f7131614643ff890c91ef29349cd85192af2232a3fbca4d134230d44d1866b0c1250ec48045f3937a263c16c8a4d006e00ec2a985f311ee27ac33a8c45098230044d384a30c120ffc3fb851925ae20ec90884ff0e7604a443f814b04020cdc49a48f7931e30c416c8a4d002e01840318c010b6218243ac89a722d625bc1e383fd090618fc99f89d28eb30ffc28790f885b3293401b80390076018403182d912a21d644de42d9949a0b6440cc9490dd2017c02e8037005a005c01d806100c612ec220847f0a8214d424b85b1136e260c1e389611b26557c8a38ecd221e449c08a80c90b4252e216cca4d006e00e401d806100c60b643acc4bb0882150429a84970b624c8c3959275228d1cae374875912b50b663358553149a19f496584d505b22064a22894c85b3250452686c322b2466c49e916b128625ec25286ef0e560b6447b4c49806e00ec6ca9111084a44ea623c2b52af124961a58924923b19e433a88ea91fb293448f81af11f923e648e81af11f130d64d18597134126c601b803b097611042a08535092e4c8c4d88759228d29369728c35149a23ba622c4ab0076310e33a84c0988317c42f589b6987f00ec95e4c3b8bd61b6261cc1651b9d30d661d80131862188c382803b097630d402e80110a8a30fc05b916b187130fe01d80370976188c6188c3b0e0a150422085450e22018402f92e505f230f4009870d186a017400880170072018cad98145029a04e41a084ab17125a0410385cf078e231412892e704e230fc4c789511802274c29296ce987f0b9445c4c3d807619e496796b29877004c01d84bb0a7230d4008852d187304e496e4c35807612ec61892150a6e4c6a618c03b185f192c5eec65709812e6e1ff9194967b4e4476b4a9b83ba299e1ef87a08ce70cc43394a4d93de2464abc8649056a24ea4cdc9830a3226824bdc9410a32250a4b0c9cb0a4625924afc2070559256e4bf852312bd1d663ac85190a2e25ea3acc99b0a3a256a39dc33f040e17fca47464f807e00f42f185d705191776293852912b9174e290852912c1172ea7b844f2c050fa606d83e88b1707ac1f685750b55156e1f3967a87d30fa423284a08aaf00bca3d449386ae0d2454d4491828a051c12580a6859b165c1bd40078922001c39f94fc800f001c24881152dfa5bec249972f059a2e6c53385570b0a00c42ad9463194e1c941ec854119c5156e24996fb000e05cc1668541196d155e00396fb059a05cc2ab855b0b165cb465b458b8ab6001c166946e8ab75bec24996c30a8233c22acc72f0e7e2f72249c2cd0926156c2e5855919ce32cc2c581df198915662e582cd0ab2174c0f181e1195115662e583e30ab1162e39d83d50b15172e2ee864f07aa5bec09285cb0ab6124cb7e8c790bb6110c24883f10076028c8dc8c3d0549193e2ee96fb024a172c166855b09265bf463c85db0886001c2488115082e0fc401d85570e76028c8dc94870c9e33b4657473badfa5bec1f8947519bd193e01883e30c564a1c24a45dd859a156cb7e85571962339c0f085d307b233b466c45d38926162e15284908ab75bf4b7d800707e205cc2ab85a70d5a51da2acc007059a1cea249c2cd000e03440678cb089235bf42ab8ced2dfa5bec63c8417000e31c4636849118de0b3463280cf07aa124c24a87b30faa144c36885cb0bb6110c1f8803b07160e0c6338c6b18ee049459e86b10e2e028c37f91b918e5124e16696fb18ca155c3158c772e5a31d2248c007059a5bec632849118ea5b0c1c58c6689235bf463c849318ce127c2484493859a31941c5800689230f6416696fd2df631940f0972f1862001c0678c79082e00ec0928491188200f494281ef18c2087408791a889235bf4b7d83f1024a00ec8dc8c630ad230c41668c6518f2105c2e985dd0aae02a4a7b825f050e1cc4452875900e2501c0f7817f18c10b36b7e96fb18f20fc401d85db0b96156c22180e7192a0b3463a849318da12440f181d718ce534c6314491800e0b34b7e96fb0922319c08d855b1862032401783f10b9631e42ed8443192a31d4073841727d61cc41c094f729b631ac620972118b91246003855b2dfa5bec1668c31019200bc1f885cb18f2176c2218c9518ea039c20b803b26924a0c620804129ee31b4398810f27d50b36b7e96fb07e2156c64a80070cc2193c24880c90186)) (q (ReplayFast.packedGroup 6 0x222c0308015038a00dc447803b1022206ca9b4011802e00b40088293121a55644db4011868e005c19382050022310416686d50c7a0d748c5878900be0e32016c01300ba0184155802d006e004416c885e805b00dc0168347069a23ca016c013002e00b401b801500c2018c494866d038a24bc306944f0b0a578c113406383fa0a4400b832b00c60b3497489b6859b0044414883523161e3c17f838d055e0b7cb59406383fa005c19585f90022018ca1386d505be20a4b59918b055e0bfa031c0170656004431e92bf00bf0b7c61e402d805a017c02e806100c60b344e542d986725742166c017006e00b449d80131166556448c4037924a004200bc03713c200dc00988af052600dc4e1801300ba018403180170b620aac16640178026017403082ab006e00b44fa86911386004c00a806100c60b342d5861b06d600dc01689f5038e005c03183c6859b00dc48a8061002600540e288af005a27d4af189d70b0e06dc7ff42639c824404131902a844f24ac2c38928838f1a4438991da8023238c00988870526017403082ab005a23bc00880b5044e071c46280af1bea1bfc6f885251195071e008801300ba02d401688ef0c4214bcad288c1059a071c93042cd919600dc475802d11de1c4c474916b11a2146c95842278026221c1a9801100ba02d4471829300c20aac01688ef1bd202bc462816b0a5e413a0e3c8e30026221c01688ef002a018403186950d22071c46e88e90b5e4c4c45c403b805a004c45985850b12578c4514039a086355c1108fd2806f4b94016801300ba00dc030806300721c4445989c913de279415585b10c1a0a4c2cb959d136241dc6aa842912ad00e60098677110e004c97092c10cee018403188e910aa0a442d882cd20fd00b6009805d00c20aac01685f5044e0bf439587f705260d54009805d00c20aac30b86e9007200ec1b88fcb208a0b64400833b10e61084483433b8bd21574acb42d9844e1cac30b91590dda17ca113c72b0fee0a4c1aa82270026017403082ab005a185c374803900760b64339833b1252217c1b888f31f9641141b3855d24110b66009805d00c20aac01685f505b22152428c323083f19bc20f42d9805a089c33782d90646107e38a86e285b31fdc2f7872b03fa0a4c009805d00c20aac01686170d8600dc01c803b05b23f246a2903b1956235c2ae957107f6107c46085fd08890b6616c802c8fef089c01687f7125e19cc47147f791c600b43958617067621e44868421864a595a113c02d044e238c19e9212844f089c016872b2ada1fdc494842111ad1fde39582272ada06bc48342278e56089ca1f8687131d089e0168227126a23a4210c3312425089e600872b052600b44de801300ba01841558039007617a441f87e32b2e5aa43b08553040a5504474833b242621fc19186dd0842089a016c7f7005a2144475801300ba0184155872b005a2784b7286e925be0dc2428c02d13d600b44f0872b2ada270a40cc42720a91fde37492e50e2d1cee33c918288430fec01b803b088a1cec210841f0fed1cee19e88c08e571cac40c8013005a22bc45386090676214442d83310e75216e009802d115e1cac19d8851114e182440c86790072460c39dc88b2cae223a19dc01300ba018419d873a903319e4009805d007201841919183111e0c94428873b85565742395c013110d1b6697288aa8beb0cfcae845f38026216c4284361864e0d8449b402d806e00b400b80390076018403186d90be630fc25d92e50e5617d422085b108fe125c2a085352abe0f1c8a38ff31b263b348878115224e077406494b88beb00ec25d84d50db217cc61f872b25ca17d44a8939b129117ce2f986710cf21b642fa803b0976135439588e90ce24e6c40c472b806e00ec4bd96dd0e5517ce33885f5007645ac25d84d50e7620a42f9915911351cee33c8667123a4ea236cc5f50e761b6433386790ce24ea4961886d123b0c8c009805d006e01840a582ab026e5744373486d8da224f44d346d98e7617d42f58609007630fc36c875910da4ea419184c10cc658ec468486d8cd24b944d346d9987e00ec4bf850f25861b643348323131e232c4a0963a8e7720a48ac803b25ca1cec436916b097613542f9889b931e466c4b745f39052456441787db0bea1ba402f805d00c2018c33e9651288a17ca39dd2e50bea18243ac86d1007612ec26a898f0e76260a436c82922b2004c44d963d134d17d64c58013114e185c48e86c30d0e1d644d1916b12d626dc43683fd233621e42fa883e9283198c25f485b86ce216a48ec91d11c524de10296d4923b2474009805d00c2253443c82ab007226dc3368c410026229c01b824d23420c8c977892e923b004c01c88e30cf2229c4db866d25d624bc8c182b506465acc14883551239249633c92cc923f1f8cb3b491d85be4b4a480c3510532456ca2a48fda2b61bc247cc47f2ced22f6304862e8fef00ec82b47d18c12481a2f9c96113050cd6304920723f65152009d2e500250b6619b88bc80270cd448e801305b217ec19a86670cf217cc47e88f9105245643fb87d122d6234247cc6d5065222f23e8ca4d04321b0c47c861507fa466c48f898304024a443e848f991f2293247ec3350cf21fdc4688037007612ec09b81450a72532a19acc3f00260cd42f98a4d0fee25fc4d68669269e20a447bd1592485) (q (ReplayFast.packedGroup 6 0x10141d14003845209a400186d6885f17c42b243bd82f201c2001c003136a17c44e187d9105e19b442689cb269e0c9c43b892d065a2382022c3510159000e425842f0bd6139c00187df0eba270c424894711aa2034022832b064e21c444d8926808b00bc01886d310e20ce40528d108007212c01a803100061c4c95d8043265a0fcc75640038f6e4564303842f008a000c96b89c72d3e244c4bc93af1105000e4cc915928aa000c2c38904808b25544a385870007456430394550005010e33884e70e26001634886b880071edc8ac80050006011402186850dd64b5ca1f882d103a0ef43ad81b88da700bc0198299044510be3b286070bee10bc3d1850f0f5220c436983ff0f9218ec27b85210a2a1eac40587a713321c4c0e392bb261a1614acb862d090622523d3c5f7085e1e8c3e496988ecb17dc21787a70fb2270c4da475f87de128236bc26904521d7c36b476383de0bc23afc4e7095615c236bc8cf108e267c2f8866d13861f6441792e9269e0c9c435832d124519ce193834b23ea20ec8b6871b0dae18f48b8442d89622682134c22904d219b44dd4269845209a443e832b005e00cc60093a90532274c41842698452213c134832712660cb44734269939626ea114c84b04d208a4b0f887d1802244c4dd422984521c54aa292790bfe19cc438886310ea1f7c3f391590f5610b443281c71106515442c422990a2252c2fd84e70e2a19bc01780330ebe26d48e587630fd21d941148201066e24b23b1c033006a158c2c293f50d691d7e01780330532088c3af875d0ec61f643d58875085a45644b181c7138e5154482494baa8a00bc019894b10a20a64111875f128e1f6443a426984d227a2489c8750fba510a134c99304d2071c4f9884b13be45ac4d5860f25ae20fc3f289c110eb17a443a4269909609a44e0858713bd10b6017803507fa17b4241842c84d3277c1348912915b45cc902919a84d325cc425834f04d222b44e689f324320eec4c949cd8e264c344c9852d0f6226aa134c34f052609a24d9d6d92dbd236eb359522885f00bc01a83ff0a1e10ba43ac033006a161c2b1484b9096275401a867511b645fc8e589b30bfe21d44e68711083e276c4e886090532567246dc84b13aa0cf446d49d38ec2088a425c84b10ea0cac4e9484b9096275c5aa832d11b5275e19389d39366272e2f892e92566270a4e4c52d2645270e01980350acb19b42b249bd8052061cacf83b2936f0c9c57349b1a54a5c9a4d6d3990ea61d0ca7e401180224a124d3c0112745268e00896d093430044b08499b802253ca4cac01122a1263e008960093170044afd49838022564a4bfc011232d12ce00884b292f700449074975802254324b7c011250525ae008919292cb00448ee49618022505a3ddc0110f75256e008925e92af0044983495180224bda4a6c0112559252600892ae9287004494a4815802220524a0c011229924f6008921c9277004490542a980220aa249bc011237124d600891ae805700440154071802201c2497c11316812066497881920d2109482b481988522062497cd511a9a108c6a4492b935e265c4bb87b113b11a9e10e891c882b35ac10e8fde811b023420a432d80220cb4b7c82b50d9e19e444d8cd30e7612f433286a703de53823b7c76f275124a60b49184924b044c266844f17390c162fc83048ab303242ac42f58d820bd248ec033290523762f488dc92331b3c61049158be2554a486c6f71675241e2eb96c0837b07440de47b18c221ec21acc359283522e633588b891e719e48d142d9856a0b62030c40f00c114c619596e6881b14c420648ef8c122ab2475c679170923a633c9418859719e4165430386be0c0a3b5c6c70ed5238e33c932087830f641e045c78d8a171a46ec60724b9235e33c918891a319e48cf48cb8cd65102112c5ef0449231619c95da918319ac67448b98cfa5572459c66b2ad1176e2ed9538915f00d4a5c48ab807e5262453c6512865228e00883f903ea4a52016c4252a3a1cc404a800b0059227e0688a4a82bf057c7c98fc102de374a0afc15f21fe056c71f415f82be057470a489b8022558419686790266460c0d082a8911f38ec0aa8fbc9117058471d48878b92173c23b487f927227b40d7891690f303b4439c10d281121b66998fab084a3e6222bc11d02361a7a055c3fd090a02ac22b485f808200f47d68dcf089e3e8a194c497261e11d4a9693f2860b080419483050da900de0088041078e487401b42cf8cf20b3a42dc85b1b060f5c6bc485b87aa0f846bd4855843e5c9a3fbc01129b11fbe06c926f016e100ca53478987b2089a395c02f18651b666b28d950d3236321d4c39707a60ea21d3c397074d19ce4ef85ff10ed185e03480670b5d1156340860b077616342b587ef08a917d600886570d6a2f540fb93528be73a9c0b58d9c8ae319c425e44fd87b60f8c8814421806200bc683436b8a464e6a1b3c60b0fc61ebc241934686bb128419dc3ef09750b6633c832d05950b461668f9306fe3dea166c38b29cd027e300820d013e0942113c0332715018e33c82b905a1018610980b3011d017e1268253030e06a202ec7c9231613f201dcf711b7e113c7b74037878e4f641e5857108f100b601a8425002f0f6c48540158b92176412a40138a5e0f1a008c0130022227c00880130db2005c33680130022) (ReplayFast.packedGroup 6 0x1fce0f082a50532166440547c5867204fc76e84f50a22105c9d881671b911efe3158779870a3e02345c11f022e03f43a387c7001a53bc3a18733071618ac3458779101a12ec69884ad07de0ecc0658417053202623bcc11701fa1d0c39981e10a8234e40658299012601cc03a87a71ba60f64a748fa68d1703f43a3878703c219e426b833d067204fc345865b0cae12b43a28fbd1f6e3b9c29a84b501de557c7ce84f507be144420b93b11ba60314a56474581c2001c2a084bb0d7610e4aa387170ebe1884202468b8cf2203426085410a6a10e47e08ee72762059c6e944d78cf2471c16481470cc601fc40684c1296613a40d1951089a757acb0f9530877b0ae433c84c1000e10dc231895a823f0e2c006862b0cf20ef49fa880d0d76198c8e38339078a0a7c08f43c5877a398476285471d71047e0f0811f07ca1a64a7787c5053221f492943bd877a150c2a28ebe877b397c2a08e68877309fca1141839a3e345c2a08d1880ef055c6ce400d80ee060c0068f791d36033c08a80fd0e861ccc14c81bf029e3c3a0dfc13f216a358c0ac89d3265e42e403a84271c02549c855400d830601dc14c8293053e0e2c733837f1f22077c51e8cd31f760034772838b06fe3e441b98165234d0036a7e87430e661cf43ab813f1a6e024c04c800d00e601d42138cc91ba23ebc7a8827f01b602d20c1c07703063de41c49084830701dcaf4418182720dbc042808b050d01de0c0803f037e3a6c0c18141027a358c78790b5019603bc03b80fb0e861ccca4694db297e0874213909919e642ac07283ef0779060e74d803f238e0b2484286590cc647540f2919d030615ec6b1821f0196274c039807500ee25d47008f0f078a53fa0dfc1df030206fc0a0813d077253f43a1873305320a7c15283d109a6135cb938a4b1e71135e0a08a4b1b29134e01f86630cae12b416791d5030a4674a1182a90af601841e343b99c963b3c17fc1650a7e3b2a0dfc181007e471c47482c90cb2198c15b91d503ca4674a11857b030606fc13f82ff29fa1d0c3998299053e0e146b497231c110bfe1c28ea2837f0a3c17f83b929fa1d0c399829906fe06fa0c1c6790f56060a1dcc37f1d510bfe33c896309820e6c01541bf9ae25c9c78d4183a79a20320c0c1811d3653f43a187330532060c0a0813d1ac65c9c7874183a38e198c52590bc83030a3c4fa8cd302222904a7e80ed0e7a1d143a487570ef20a64149829f06fe0e141528a4d14aa0b5c664810905d606fc0be818103061a2c1dc84d70c0e15ac3f687f324e245b43df882105fe1a6c31d84d30a360b5c1b988f513462d4252ad00b028204f46a08ef100ee274a526d4fd0e7a1d5c80990c3199205040068d70949715144064a4199a60dfc1c28ea91d463b3c09e8e4b06e6059437f8eca947f537c3984a3d854a399a514cf771eca0e147c14a278476571a4fac9f5144e07840e99006944f27d47fb81d7206d27d60ea81e303be3ffa4f9d00903a640e24f7c1d703c63d2a4f5cf5103aa3de2281c5e50a0657224f4c1e32c19279681a90a90c5642e24f0ced702aa36ba4efc163029e2cf24edc14f13af275c0b08c3893af36ac0b58ee293ab043c0868e5293a759cc04949cd822e52b24e5c9cb139a363c2118d7693a31c3c33786910dbe172438285390d721ad40fb81210cee0bc24e6c425084e44324e5d1091b1210a489a49c7adb611442268e24938734142278d8093830f6c016441587b60a9201cc039264a10524ddd3f720dd26d61c290da935736a40b08e4c8c8b081432249a1875e00aa1d1c3a30055267e29794c8933304b43e4918b151e45724c9c54d0a921fde09080e50fed0b1633c82c4802300f4008497983da08e41564199a9fa1d0c3998753033606640248c528f230f940f1869926f9000621183db019a123c3da87b30f221cbc00094be92e7194c33184b892c70214045828892ab0f9408e91d29297252c1ec83df07c6411c8229049073652ec0ac904e92971e84740494780624f4a499d509286124b606b949d08de560a493c0e707ee12823e0c4cd01da1f022fac6710bea15c2491cdad02aa3b4248fcf97085234ba489c3e109c5241606c807091cf239c68b80cb1d0d239e06680d31a192386a18800725a111de201861d08ed235601f81eb00e1226e0c481aa912b161448f48838c1a182c3038aa490ef126c24c807088fb173c2e4803d008211f243ac2210aba202a438cf051e5618ac79c486b8ba21724b8b4865806a00cc0178d3a90c728f45209173147d21662e98bd090a3009c01482be86b329845028359144d213e08b811f1d8121360aa8db6909709f453985e4866319e415a83312a01212605e80bb0042019c0e24847829e3da2416c2590ace06dc38c8de508b202ec77980d7029e3d4a40ec5852575202e52a810714511fa600386648f6f1edc40647e7a8561f3a390c06505e1131634091ef0fb64db42b584c50d351916306872088371824100829906960c9437686d70c8a200420d47df90525b823ddc1f103ee0b3a3dbc32f0f751eae92684bc8f5307cc0f7824c8f4f00bc06592528f4717b43f1841b0ff91d9606694da8ebb0ffc30492d719c220fa3adc29905222a72375c96f2bb913ae34985a309d5191e32383008daf080430482992c8255f22b2c5c90e091016a5780a684d30294aea93508453)))) (q (q (ReplayFast.packedGroup 6 0x1c2a8854b277e0cf419c832f027e056c034806f07ce0ec430180a7078a101401091d1146d056e4068663277e04fc197802714aa12ec2a8854b27ea056ca5a8a370789295606780d31f5d28dea7e87430ea62a3c14c83830d4e404c9cc8fe28d4f1bfc1b943c5970a399a0adc00d004e4fd42a58551101a198c9df833d027e056c25684bb126e06ee05183b282b70a3c33c806b05de1c5c297890d0df61bfc999857b0f9a1c6435381d902b6012c0678a5482b7056c5474027804e150c0dd8027101a4fd425d80e5001a04841f78937296a04f40a0817305820b1c19c847f0cf2151c35a83c5146e53f43a18733053e07841f78937296a16042568a41173a2f5410e880b0b2e161c5384bd59bb605847764a41988a360251bc3ef126e53f43a18753146e032c14d8d3d2732350251bc3ef29fa1d0c3998031126e52d42568a41007a01c40e78a37173b2e7424b83b2973b1284618841700e6025251bcd8b1afe28dc4974a41a9fa29045cdc417076529063a187330d4e29040ec8c3c9483087404c4a379b160f5c6bf46a79bb2058477543c58e9e2a541e28e751a3e39ec08980cb0d4d1d3e7618d1d1ce639e475a8113019608741eb891c893b16644a3449b82b22f520c1cd3701963082013c49d001a06ec163832f06720cf4191847f0cf2126c8b584970932311c26a8541024a139c29a8937173a05140c18027189e119414f8c408c5303140658cf6804f00c4094811501fa0a6414e83830e8618a40428139004e12bcb3a4629819e2cec92986290b3e291452d8a65146e29dc287851b1735060e23f8e690306033c2328a411a3e36a473a8e7b021e087412f874e973b126424d8125126e14d42a08497058e0ce423f813f27622e746248c4faabe31360b58dd29893033c08a89db05320a4c7768f390e9e3bca623c49d0932125c537880c948305546d3410981da04223f9c5990e691276006849d0fe62902610cf451a6e076410e95170549290624e880d097612b4a3947f387ea139cad584a0893b00340dd82c7067211fc33c8417093e12746108a4109aa15040928937186a060c3f98c41019634e2620cf3b18823e9c622c3d90549310679d8a3d1e8a34dc7a8817f2a151fce06781150fe603f414c87431b2a1ccc9974183830639a261ad337078e0e861d084c08307033c7678eb71cea060c73d83d9021e1a9a520c00d093a30840a284170cf2001c0dd82c7065e0ce419e941527ea203425d93330cb612bc21b8a41053e1fcc6208f451f4a3ed40ec8c349883045407e8299053a1d0c399932f187b362c6bf8c3587ae0a92520ca41019e032c6834a4198662a540f0849f08fe19e461a8c3d14823adc68f8ec5187f00bc4974a4194821c5a61ec49d093e0bb41778c39a98604e2520d319148130d621083c5125e3972520ca4102aa0e0c6ce4c339cce3b0c68e8eb51ce6033c087802f07ae13340ec91d29843127424f800d03760b041638679013a10e425d84c10a82049429a8657126e3084618c03d017257f41544c21865e057c93d837297ab276c79a4b9d9cd2053c7264b85829e392a5a0c29910152cee0aa8e40955b0f941524aa580ea274a54ec975005606149df47a7821a03f43a192530f4e031467b4a9587ca0f647584a8fa37a3ed47d283d714792986ab1809b055129566e880c51479056e4ef89e102b636e20ddc00d0376151c09086790a864fd440686b50cc6293654a93be936b0a641498852823f150c08f42cda98652ca0ddc00d03760544092814d01c20fd449b8535059a15e40f08299053e26d47a989ad054a3d1c1ec81ef13363e9a4dac38902b243a22bccfc3071243aa166c1bb1cd20e2475241bb8a8205460a6811f901a12ec25696fe801b001c08f800d0c560a3c16690a7215a0544525853f0cc627948e3813d02ca3c220a8c00d0c56047c74b8cc3215a07841478f71159a045407e873d0e861d5c399875305320a4c1c4908102a2357c9978093128e10a400483e507b2163c84a84c30376429484e84b51fae401467685790589054619e8679027e3c240a881531bf6279448685370e2e4fd435d42cd823e003416685470a8614f474e90b121760f94474c0ed0996527a166c11f001a07844748145136a29347bd8e9d1aca045407e873d0e861d5c399829905260b340498947001201d42c781bb1c06402406d94ea949b047c00688e9136a051426b8339067a19e400381e119a6150429d941527ea203425d86bb0cb612b438b95470532293452a8a611ee604641f2894694c304544a383e50b3e42bc52d851b14c9295672a838314823a4a526cd2b0706356c520c6fd2b9126d606780cb1a5523a626b8339027e1d147bd8f1102a2380c9d8849727851d1619c833d0cf215049fa880d0cb612b43a244d789ae0532345c62b051e362486d885510e1047e345811f022e03f43a18733001a18ac1478a41149a29546c480cb136a04f44748870936b18ac4da4a55822e03f43a387c729de1d0c399862b149615143318d83238e032c09e88e91e492936006811f0d1629043158141238e198c52589b49483045c07e87470f8e53bc3a187330a8e150c4068663238e050409e8d8d1e5e032c474c299291921f61ef82a48f7f16640cd468b823e045c07e87470f0e1f1c1c5800d0c5653bc3458fa923563eac29b955f0f7e0ce43e28d2f0196) (ReplayFast.packedGroup 6 0x4840a080dd05fe18ac0f08ebf006203bc07d87430ea604341d684dd03de266c24d911a89bb436c33c93bf09ba3fba1d6c2ff0c560a5c0138ebf006207840cc828f10e244bc1f2829f0e510bfe0ad80dd0282009c0cc828f052e21c400681211d9e03bc07d87430ea61e6417f913b01a645142bc81ef133644a41ea83a7054a44440e983f1075915e68758679277e3fd426ec66304364e643d583ad926e4c5217fc027052e3b3c0cc828f10e203bc07d87470f8e056c06e8141001a048440684bb0cc64efc0f7849d22764504894811907c2539214bc2ff052e056c0068199004e052c163854503c218ac1d686a707ca16646c187351fd10eb60f0828f11ce391c68b8eb91ce200bc1f28113043a26c217fc15b0a8a056c00680dd02820a5c0f0862b03320484013880d0976198c9df81ef093a0bfc018810d29fa1d0c1d6911309370a7c40b43ada9fa1d1c3e3810d07ca14fc26e84cd0996445a17fce470a7e059475d429785fe0eb40ad800d0332052c163854501a6126ca7e87430e6615e415281d9052e3bacb938d3c8af30f842448d8b0eca3cb224dc0d31a3a3b1c7398ec3084e076410e811307c246a217fc15b0a8a00340ad8199075a0bfc06e814101a6048440684bb0cc612b425793bf03de12742bc805103a61e9c24d90208f4f03b429f949f099a132c892457981da0a94a5584c387aa447a24ec04107ce01c217fc2ff1c950eb60cc8027001a3ca475e80ef01f61d0c39983ad1b0e032c42a948d21b208741638fec875b0a7c013800d02b6050406e81210a8a3af440693f5097644b433184ad095e4efc1d682a503a6407424dc3c5030a026c9dc43ad87a20f5c49b94b522310666006815b0242009c09e813b03320eb431581e11d7e362486d80cb043e0a944e983d107b2166403a911b0e6a38bc0208fef01ae07bc03843ad9b2a3b3c065913b228a43ac213821f033759cc04c419982b615140cd81990c56056c09d813d004e20349fa84bb095a12bc14f81e1075a53f4152874307ca0f643998d832226024c02094b500e62a721d6c1e1054a0f9486a821f1b05066e0cc81e10c56056c09d813d004e0a3c7508d17043e151409d8d17005e239c09e880d27ea12ec75c84ad095e0f94a948731012601cc1e294b50f9906660ad8545001a009c0ad819b01a6066409d813d101a53f425684af0e861ccc07683ad0936362c14e94aa8937034c4e9809900e6109c24483c5054a074c81343ad81a60a5ca558d8b043e437a0cdc199027604f409086791b0e436489980cb043e53f44e9874300e6002403a87330ea6130c71680991fda00f406b842903de01c488383d10f560eb415284af153a074c80e4199827604f414788e71a3a3b1c7518ebd043e109c04c87310e6e1f0c3dc854509763b0c08983e109ba123c2668449266e3ad20adc02702b606641478871029e46b20ccc02702b646b4067800d051e15e40cc862b03c23afc6c4811501fa1d0c3a9814d058e3fbcb71849d033506668d68199058e126a2bcc02702b604fc0cc449b819e3654767811505320a744a395171fe906662bc91ac82b706640a2819902b6009c24d87a70c56397ca7e87470f0e14dc0a3955f0f8a3eaa3d3c49b0332056c772853702ca3efa24dc0cf0332056c00686b1024a009c33c8147067a0ce4160871709ca14dc24d862b03c21e9c018811501fa0a643a1880b0b32494a3d3c14f1c8d126e365849b01aa01f49d88937016e0ca4af1930b19da2f720ccc027001a29540cc814d058e1e9c31581e11a5e397c7a180cb0fe60a920ccc00d004e056c52a8b8503c218ac067814d058e14dc5ce8299054a05642cc8d8503323faa5cec62b02b23aea5c2c0cf14aa056c0138537151e2ab408a80fd05320a743a18733054a0564244932f1b212ab60ac8eca951f056489b4a55801a009c0ad8a55151e18ac09f812509ca14dcaaf816b1b9200f406a93c300e24bd40f780630e765922547ce6729fa1d0c3a9813f1f0a049427285371f7e05ac6e8803d01aa01c449b81ef1ea25c7c7a24a7183de4efa52ac13f02b6009c52a862b0a6e0e240ac90d694ab04fc0ad8537071205648734a3787ca1e823d3ca551842399a3a7c21f01311c6602083e700e2598c07445798af218ac1c490da8d4f0a7c152415ba82a009c006828f27ea152c2a8880d097612b4257815b0c5607843a78719029a0cf419782c72cc603a451b857b296a1f3401886a7239a1e9a3e6ca950f9928de0f0828f07a20f9c3e680310d4e1e9a3e6c8e71a2e3ae461f8eae8e9f12ec2a8854b028e5b4c16381e10e9e1a9c8e68fa91dba0a94a5080c5099a37249638f9e8d4f033c08a838301fa1a9c3a18fe1294643c23a7ce47029e397a38cc13f00fe0f14a5a874f0e3207840678389155a43523a7ce5f07123a8238ccf9f239a3ea407684cd293d056e40684af0976009c2a8854b27ea5054006828f14aa056c0a68145067a0cbc163966301d21c642bd94b5146e1d3a38cc3d107ce30cc14e82a48af724dc0f4867900ca0bbc38b852f0df61bfc99993190af61f3438c415b804e295440684af095a12ec9fa800d02b60b1c0a3807f078a52d45478a71006253f408a8743053a0e2486c889f21a129c61c48ea289a7196c003805700ca0bbc15484d30e2e1bec4de43c5807e2a720adc02714aa2034331865b0976)) (q (ReplayFast.packedGroup 6 0x1c36d832f052d04768398f691d220474a7e80610e8e00f43e38bd91226036c83742978aa25c14166829700c100de01384e7101a12ec33183f30f760b3cb5f801d030e00da2efcef51dfa3bbc7228efb1a4207540769268830f05e40bd8070806f203433182cf09765afc0c38021003a0fcc3dd85ab095a50c4257865b282a334c0038037054e049c038897f014603a414bd663028900de30f959f02720512013c02706720a5c0cc8036804f009c9ee868a8b6718d42d98632804f009c33187bb059e52949b984ba8ae700341acc5390a8a0602013c027006e0a9c669800d0bbe0d6409e836f20a6058c78243598bbe19e426094a5059e0d640338659004e0a9c669800d0ae6476c05d80608bbf20340138037067a1c5c29b85df0b4d197e82781591eb118b654c85f50c5a0d341a38b588c5b2aa45598ab90f622b122fac5eb0cd247fa2efccd306de4a3a2b9c37109bb40e47b4838120a50d6633c87ab0b61087601e80619bea05547b44027804e0fe43d38027033219e426094a5004e0034164821d0032018452588a3027a07ae29c81819e0a059483e40618cf21304a5282cf05920874669802707f2018403581eb03ea15cc8db86590cba0cf400386a70302180a030d373004d00de33c91c70592198c3e24027901a12ec33183f3006d0036147800d00c207dc26e86a50d66009c047c339101a12ec25684af07e650c42d580a5246218042ec960512c1009e1ac8061001a1374359802709760fcc04789b502f617d22e6c29905262812047c06109ba0034359880d05de0d6425d93fb0d4a07dc013828f114e12ec1f9880d095e198c2d5861f13f617d423480e527fa0a1c8a481c311e624ec04782a8885734e44e98e6886b31734030800d09ba1acc01384bb11ae018400684dd0d6612ec2ef85cd095a197c32d94150d4a0bbc0fb82df004e19dc33c875906460cbc4d88a0913fe26d41d285850aa211fc499897f0c0a186c2f5862d100a200c8f787a50532218c2158359146526c63ac832f00c2003426e86b30976177c2e684ad0cbe196ca0a86a505de07dc01386790c461544499c3f328020b34ae481448eb3018400684dd0d6612ec2e6865f0cc6196c17781f70db61d644da8bd891af0ce40a680a5114d1d660a693bf014624ca36dc3f3029a4efc99693b90c3e26f22efc00d00c2137435985cd09760fcc257941505de07dc013854d0aa2054419c832f059a05142998877003204e2166c0e105991736030800d09ba1acc40644dd8b9a12ec00684dd00c11736006806103330494a1040618332139c0308663001a1eec9b9819880c30664273806086f717342ef8442826b4ba433693aa80c326c40138677067201845048679026a130400694a5059e19640cc8cd30b0a14e493d88d684270a641498a0680c326c409a8141027a003433c84c1043a018410994a5059e19640cc812306720fe466980270cee1614147817b0a72150c46a94cb24f60dcc142860527e60c8c3ac8299145a17ac1bd8bd10db51d6614c8a7914ca29dc522875914b527fe31093748f9b0a641498a00826b04d43e64963852627fa3e6c02719a60dbc16841358332139c09a46619cbe05546d041818572291c51c81450032084c04283bd050e03a446a4135936200340cc83f9004e0a3c3e682b90cc2197419c8cd30cee19e4260821d004615cc8db81350c06118c5348144826b02742d8814503d604d40c045738ae605142d8807d253115ce04289630ae60a0a3e6c00d03321f341674a399472256a10ed4a5043a0b3a534c405295e01544ba4a47875a28e602c89fb0b5508762d3861f043928b651c864914591b6e8958669148e29a436d8a5e94a329142418a5095130eb49d84a558cf2007cb0285d9246259ba4fece9d1aca2a947014855851e21524fdc61f2c0926c600681990f9a0b2246bcacb05320a4c1bd8a0690ab4c241c487f3870a3dea3e6c67909ce1f16a5284c08333003401381988f7342b41c58fb0843b19641f9960512ea0e6c8f18582833319e49fa880d09761ae433194a5059d009e006802703ee5c2400680270d5e1a2a0adc5450299009e0cc8339067a0a3c006821d07f21ab42a0853702b615140a280271412135466982990526281c4fe934b13f5009e01387a78cc600de3dd85b0804f0cf438b86230cf2001c365833919a6009c26082cf0cb20ae415b80370c0657242598b890bc64bfa01bd323075e16c4a8a813903d6021401b421d801a08743d38043294a12ea3d3c2cf0e6b198c40647299b2e055472146a784262a24143421d83320ce419e8cd3001a1614147880d0976198c1f982cf0f7645240d385ab030e087430f929c82b700340ad86af03ee5c24345c4bb09bb0fccaad40c5818a372214bc80d0976198ca5293be82b700340ad833d06720a5c1fc86ad0e2e13a4b4a800d059e13742bcc0670b61137633c86630982003417f849b80b254c41d6c2b90cc602744ad42ff8b5e5a4c0384297800e003440684bb0cb6198c3dd82cf0b0a0fcc0d385ab137a187c10eca0911ae2d020ccc00d02b7471c1648663004f19e440684c10d5a5292006c28f001a009c0cc829710e2056c10e862b1d7e362407780cb01f61d0c399868b291a0b1cb71421d9b2a3b3c06580ef01f61d0c399948d10aa08747fa82c721d5056e0138199051e0a5c438800d02b6) (q (ReplayFast.packedGroup 6 0x3d723e2c6cb029a051421686f90cbe5c241c095a0885b021401e832f0cf2001c07a8139095610b428247bb9ca61e9e0ac8e8c8f4b112461a463389d2139431987a501d201c410e80b10e8905767298d9b02ba3a323d2c2ad017e1d143b58791058e1e947e18fb11e8e043407683e319151e9608a80fd16761d0c399878907c6089c69f8ddb29f23fc23c8c7911f863ec47bd8795821a03b40f183e329591e46018811501fa5ab459d874303c6494c1f1878982aa38ba3b5cda902aa39a23a2c5372e121a9438c87411a6a56cc6e6811701fa1d0c39994f902d6557a3a0c0311b7e37246e8811729fa078c1f191208e3356cc0aa86db02b2340471e81e307c61e8236dc1591c551a96ad6868b82aa05646d246338a8214d460985579ed237d40ae907c80cb00dcb8580648a0713443ca4065806e1394274830528520034032813f1702134e29b8152860b00f406a8070837739146cd81671d19049e0618e2e81634e9c9d28dea811700f454440658592471c15b81a6806f009c006803727ea19e435d82ed05de0194163832f101a12bc35a86970976505495d808b01620514b3181270a961c6435185330272176ca9180210c66071402481bb1e75049e29d83ef024e04e400c94c310ee02fc99b81bb1ec23d9c7ae83e50f8106ee08a855702aa03f40288df31baa089c3a1412793aa1b6a058c4bb027e02c401e80d527620ec403840b186e606ea045c2c7065e20342579415054e304c15680d90fc209642a580bf028a14cc09c8373089201cc0458127239a043407e873d0e8e1ce43e380b109c6372a093c11501fa1cf43a187470e721f1c058812702ae375ca518e10824f38b448984f0811701dc72c81691b3101de0aa8076806f2034331803702a2023c25d800d011615442a68127028a549c0304127827e049a045c80d0cc600dc047832f067a12bca0a8027001a1c5c28181452cc600340138037101a198c047833d0e2e140c0a28151065e0c8c0e784af095a196c25d9415000e04e404587410a960c140f484d30dfa5c92269c00d004e2034331803702a2023c19e87170a0612bc003941509764fd432d84ad06460cbc0a28139039e1d042a58305058e07a4a5a84d300ce01bcaec84a1021a1a92269c4d31d1d0c1623f81290e2e05440e7954708c6181437e8623060a1a2c2ab8a991eb11d0629d852f266e18cc351ce8b1d0e343421386a28c67155c8e68dbd274e0a922abc1551be637b451b8cf88a0712ec281890d00fa52cc2a54503901a198c047813f02a20cbc03393f5097618cc2a594b308721d14040875f03d252a4310972482a307b40f982ce811f29c48e34065901a198c25d808f029900de0328037101a12bc25d9415001a15440a882cd065e0514609850280cb00dc40684af282a0034032814d028a0cbc2d48503acc60182269ce771cd63a246868e531d0a2a540e88033019224ba032c4bb001a019409f85a9024f1544a59807d17010196032880d0cc6009c0068151277e255c26f84171ed241cc748907f20de01841f294fd0e824ffa01bc80d095e12eca0a8027001a00dc19e832f0e2e049c2ab84d3028a598c0068027097620342578037067a1c5c093855709a6051419784ad0cb64fd4a0a8679000e04e4045876b0a9603a437d850329860ec4301476b8e2e14ec1f794c3017e0be433c95472b921bf4345857b00623d847b38f551eca0434265879089a704fc26982cd87de0b322abc32f101a12bc32d93f5282a19e400382a718260ab406c86230a9601a406f86ff0a5e051499995c902721da42e8802103920a32276c0fd0f121d0a093c027006e0cf438b832f101a12bc9fa9415001a01b4032810b0b5213b40a28127058e04e404285570eb315ec353cdbd02d63d922bdc1592b45155e29d857b0dfe1a9c07e87430aae05540ab8de88db73a3c7358e8d1d123434729803303ba0f9426580c923a51a960a281290e2e2034257865b27ea12eca0a80270cf2001c0068417027201cc04286a50a9611fc21b95c90c0a1bf431186a701fa1d1c3c383052afe144c82643058bd618c4401916d0e364ba49d4880b0cd20c145d846a79ca605546cd46a58a7615eca5a86a301fa1d0c399855702ee02546a68d4f19f224946a54557a39a36f46948f3b0aad1a8e7448e8711ce366c4928e848d1f03240618cf88d1739f4abd8e8089db16a419e8717001a04fc27693b10c66054e4eb892302a6568a319c6ff037513b62d487170976003421c84d38a961bfc48681bb93be248a01bc80d0cc612ec0a68037011f047404780690762255a08ec01d2771023e25681bb00e100de0a3814d00fe203433193bf238e054425d806d09a6152a013c00d004e00dc10c8339023a053404786b307f21ab427686a30592471c0f886630b5618cc4518071017e035c31ace911aae274c03a8df48c670ce402a8a5513f60aaa047c339023a053433c880d09764fd433183f30f76471c996808f0d5e252407189fb27f1047619c8679014a028408e86b307f213b416491c703e2198c03884c1003e50c208ec80d097612b4a184037804e003401b86af03ee0bbc359811d2cfa1a5c8398e9129fa04643a387c702f6138c49a83d720c90a5e347876a823b009c01b82ef0d6612ec3578697001a04741538027006e07dc00686af05de1acc25d880d095e0fcc331865b282a) (ReplayFast.packedGroup 6 0x35c01e8027001a05e429f8037011601c424e83d1009a16b48e393b9016a02dc1e2817d04b2112417c869702a2057c7448e8f1cee3a1426683c082bf53f439e87430e8e1d5c3e381e502be41b482f94071ff5057e3cb848f084e057c83b81d71ff9079602380cd09c6419a0a8cd0d1a9e1f046a5404d827a1444352815129fa1d0c39982b9058e0794a6d827b02be109c0269077044e3f3a15cc2cf229227d4152408b901a4fd425686630976009c00681cf011e04f428886a529fa1d0c399808b03d207bca5a815103ca057ca6d41e59dd23c0ca518efc811753f43a1873300de0b3c0f285df07660544a78403781f6203433184bb0022046406b8141276200dc1d8808a84f741b47e694a320cd054606681511df503ee008811901ae00f409180fb09ca01c207dc0b3023200f4008800d006e151429c8d5701f616b40a5808f12ea0ae415a84b1027103ee006802701663a44008813d10e203bc07d87430e6604720afc031021a0a94244893282a303340b2906a823b41bca6e90788167004408c80d702e6009c33c82a7055a09dc139827b039e00dc1de8151067a04f432c8663073a15f440684c1016647242a28539023a057c0dd82a51d56058c72641bb837644ec1ec911a83770f8c1ea912882bf033479581652abd04766b981631a490466008815f2cfa046407280270cf2150ca0a880d09764fd425783ef02f2151c29e94c30d6a4dac0068cd30272060208cc01102be59f408e8027001a19e40dd84650e6a1d04a7e87430e8e1ccc3e3811906b214fc2bd435986b205ac83547418e6a12ec7448e871d16366c35183e1084e53e41f393330e6e1124ac341199bda37ac6f983e102320a942d0891288cb34346aa8d4d1a9e1194a7e83e30232168495441bb823a06ec008815f2cfa00340ad8e910aae355a39ac0c1019a37aa2abd6730af50d66a7c816b20e906ee008815f2cfa0474006813d02f205ec1ac84bb093a1a8ca7e87430e6614440dd8dad1bd637bc2138556837706ec0b08efa8a23355c29f851083771d0c39994f902c23bfa0afc01103761cd40af808e8e6b00440dd84f5001a04f42a3853d03011a9672281651d19144669081651aa513d60af815083770474008800d0376023c32c8663056a20340ad853924f60dcc1de905320fa05bc6fa43bd83da07cc16441bb839e04740088027001a04f41de880d0976198c256815108ca06ec4388e9101de03ec3a187330af506ee0e7815108ca01bc29f81bb09ea03bc07d87430e662e6c2ab44658a2234321dec011027a0474013800d0a8a14e41de84648af737d483794f920f10ef60e78679054e07b40f981e702a2096432c8663098252d44d58573077a03bc07d873d0e7215ec0b28e3e8af74f140b396da8ae736246828d95018e2902232c8711d2241bc6fa8d5720f203bc51f94f8877b3bb47888f231e720ef42324557a9ee1d946f5451199f235546a680c711ad13d66d68f031df6348406088d689db03046d04465822e13b21dec0c1019a36d21d6d1c702bf150c39a411d806e004406e814102f2057c40684bb0cc604720afc0112cfa04ec2b9411d81160ec4a9593b8811704740384037802203740a0867900de01641d6808e8023009c0068679006e004403781cf011605340a2833d02be02141ce83bd2a4e150427a84650f4e00c408a80fd0e861444064815920f6205c830451182b2354a232c465186913d60068f68877b009c008808b029a0cf40af8145010a0e7401b81cf001a10b41de85111d210ef621684e7029a051419e85370e2e1eec1de86f91246055c32f442d885a03240688d4c885b34a40668f5e877b1b2c216439d80b219e400382a702a2197433182b912b625d4260839d0c06529a0afc037001a13d42a0815f0a6a155a15bc57b1ece3d2479e82a502fe16649e3415f806e004404584f50a820514033805900de009c33c82a703ce054432e86590cc60ae415b84c10a6a52d435284a1077a09e40af46a5927a4632347c68f1b7a030469443bd8cc60ef227ac08b029a0044013800d0d4a1dac26981cf09ea14463e2892289eb134c0f9879089a7134c28884f48d4b00440e78037004e003429b86a503e602c43f087ba8d4b00dc29b87410d491f862bd89228e83022c01b8537004e1d0426985112abe05ac6e445e18fc23722288c0cd018e33da27acd2f01823722269c0c901a2030c67e449ba0620e04824419f9ec63b447b284f50a21022e008849b01164ec403e893b027e019c02c8679000e134c0cf82cf03d2063c2e885e10bb2083c5be44d38552130407b89a08937126c00680610936004449d813f006e003426943ad875a198ca9884c092973b9c0b08dd2893700440a886630cf2019c037849b098125266cc8e6502ce390a394c9db0e5124ee0338059011e0eb44ab4933a0da205c82f49239ebe3d9c46bc3e305491d0638c87411a6a3734ad9811701fa1d0c39994f910c705ac7d647e182d23e2a3d2d4f907c604440f192a48c67078c1c0894b1a8d019681b838120a10046032814d006e009c00684e509d218cc01e801100e202fc06c87a51d223da43e2c11501fa1d0c08a906f20fe355c1f187a1044e078c7e982c720711e9627284e9007a01c406c80bf0022139c0a6833d0cf214dc38b87bb0f8a3d8c6948f5f1ece3d9421383e313aa4f2ca60848f0f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ea0cfc4b707e2139c006819f09d21504388826f1ca63d7c15283d50ab63d72137c0df09be09bc1e0925912ae08643ca87bb0f7f07d417f47bb81be255c10c83c12bc633b43c883e30f4f1e941528e548f4b04441528e4f123a39420cfc541096e0fc400684e90a6e1c443d28e531ec602c47af94fd09161d1c3c3819f0a2604fc7ab89b7246e524a3d2c0bf000e1b2c00684df04de0f044ab82190462090ca5e85e50c421e54245848715f11e6e2458b048f2b397c7a189ad1e9d1d060f081d903be1d047ed47278c56358a01ac62b2131002e01a87270e6210a4a5f800b121508f608d88190f2a00d4a8e890b0e62002c11e80951a9908f608d802d047a34823cacd490e563be239ccd291eb647040af8f5e808f11fc39c82a5008d17ce3a0872c837f177c31585f32ce606fa3c8ca3d07aa3e923b5c47f019a248a3a0c2d313e91ce61ed83e320b51cb60ed81e31fa11a961c28f7e8d470e1474f465b9ca618ac73345f39cfa18ac74d45df9eaa18ac7bc45ad870e0e2c81e459b87163a1a2c8cf5f239e397c7d78f432a9a1d0c14f82990ea61efc9ef457babd20e1c820455da10242ac84a8fd71abe429c087822107be077406497068aaf3a5c85590951fae2a6c6af4511873e0f1a27ac851076509be137827489db470415244d78ab60e6c8e244659f363d347ca82d70ad22b72215c3db01a254741ed842327fd10863a88196859f076c0f18f44858f11fc8e08f751a563de41678f3f1eda109c398855d2605014e432847f09a6470402987270f361cc41638465085610840168d2688cb34cc0168f9888431084215cd2d29f23712210c55d08460eaa1e0c03f03ce01c2137c0070d9604fc11f82a727620d04311826f2702567c96743ad875a3a6c0ee8e6c875b076c0f18e72873b0e7473184211b32341c72a87a51ccd0e7606380d11b3105be0ed81e302dd0d6623f84d329fa1d0c39982c70f2a0b3e7ba8d2b29f236fa163cfbb1ba253e469b42b9ab6e54ea15bc1571bed09ee37f830d2a760d040ed81e3047205be0aa8dd8809f073c027816e84eb08fc15394290682188c0f3821106da0a3211ec14f1a51089e4948e1502aa3e4a10ec3f30ab6111a0f2c0cd018238ba0d1c1571e2d066e7298f491ece075c491412781a2049a0b7c9ef13d5012e743906d20aa012c818415f822200b20a8c5a10b36164460b411f9b125c8c717411d9cd23d1c4d68f528127525404980751c3504666e98d3900ea10aa07dce7d070e39fa059c11b01fa1d0c39980b3012601d47168e1703c6299a059cd87009635d2039c03d1209018ea6180a6808f3a1c7478d0d1cfa011c741404f807e01c2026c6232b91012e0f1887c808f046c0f183df0059009e4ef815713c1004668783811a2500360138011067219e4031800d023e0eb43d485470a864fd4027400d80c6009c008833904320034026880d097602cc33184ad011e4efc8e381a1024205ec24e804b008e119435195f10e6a53f41d9874300b61ccc9ea82a8808f004419c804d101a198c9df81a10096023c03191c7004e4fd433c8047009f1ad49b5404b807a16b4154404780c60044013804d097602cc40684ad0672198c04793bf238e048429f93f502f61274155933f04b208f40d0814b095e196ca0a961f043219e4003804b00b60f4419682a92b9201cc13a82790c461c5c34b8003008e17cc07d811901261cc439687c30e7204746d18da50996013a08ed3c502de4bc208cc0cd09d903ee68c8d171a16347468a8cf5018e075c4974047808e03ec4e9848b018238743e08e2681f7043407d80fd0e8e1f1c27181691add012e24e847504320ecca618071082e4d4409c864f06da1c5c34b804710b23aec7598ec11b4a346c0668924808f011c0cd885b021a03f43a387c701f6138c0258d8281f733fc3e08cfa809703f43a187470f2e1f1c24784e308a24472023c04b008e03f43a187470e661f1c27180fb012e033471340fb9b06031c67f404d80c60044006812302f613942a28539009a3a4407d8187007a155c6ab813b030103ee19c81a3059224dc07d404d80c6139c272817b0246004419c83bd009a250ca6394c30296007cacc83390cf2334c8e381390cc64d6cb3a404d8672029411d804c80c7004419c800d029a029405080b300c60fd42a084a109d2135c49b80fb10ee013411d821c81f70ce410c800d03460ef47e99001135a3a42059c09b014a0ce440684bb095a12bc1e283b300b62982031c0110672051c0a680b3007a0cb427484e5060a068c031966322d64f0a059c0110672053405080a5001a02cc07d804d0476018207dc011067200341de80608167139427480110672053405080a5004e003433c8537016601c400f96750cc65c248e340b38432073c0d183bd059202c40f482b71d0e3a3c73b8e6b13aa522a045cf6920860e1c81c404d8cf24efc1648663024a00de26087ab2a1e01c2008c0370022046401e800d009a203425d866307de151c29e818709ea023c09e8180809b00dc2a18010806f004408c80d7007a009c003800d016603eca0a880d097612bc026867702f2152401b846d1aae047403883b10c06022ca2c94ff1232598a045ce9129fa1d0c399808b1aad047600680271d2253f43a18733101a198c047813d01170474438404d81f6203425784ad0cc612ec05980110232) (ReplayFast.packedGroup 6 0x1a8a059c711001a01240ad8145061a0d0410c80070df21bf4272854109ce1b2c61b8241045e134c2f284db0ef21dac16792e7073e0f1c22495b304f602cc3da81551c7238640008d028167134c05986608f6b043c1f182a502aa367c0168cf4859f136c61b84d3087a2eb43da8a8f059e055413d82a51b4d1ed6269815105360a9434547458a82134c15087448ed70c3437c86fd0ed51de63bc87a789a61ce41ac8faf1ee2078c276479589a6169c04084ed0e711de60a280070ed71b2c25a84b70a0a572239cc39d1cbd1bd60188033005e34220c1cf670306399a373c0232b951b6e7c08f971a5e21d47a146a7a39e10b439c8f548d47578c0c691a48cbf053c0ac8f348c5b11d41f5843c8a0b507c282459f88d6167c14f859a8b3f11ac0ab84648b370a741c1819e88d711ac32f459986b203ca2c7c8830c5911ae23584fd0c56056487944fd82b243f2235cf910c563e2a232d1cf0cb63d7c3b58d288857056483544158b363a5a182cdd102d23e42167c3d509f90a6e2cc859f0b1e305a13acf9f1cbe21cc7cb4027804e1bd2122c653259d03f6012813881f703cc0aa86da81e7218c6e440818b4e0b3c0a88f78809314dc273800d05e60124273800d01020294051809d264603cc09f8c2f2a8613a42a084e501fa4f0c18294a9039e30dc937827f246e04e401281ab01f604fc00687c3048a0a6c37382751f010a6e14c8a1e84eb04fc3f584151efd0916069829b0f2903f609f82b901f9054ea7e8e830d463a5207ec13f014a105c00695b31b9a56f4ad6810d01fa1d1c3c385130dce48dc15386a681e7012407984e909ca054c18281cf0a8209143d24153809203cc2a08081001a139c20b80a509ca1c4427483052786054c13a846b0892073cad795c50d4a1f141ed848f0f6a0444a8e4275814a0d0491d949282a70a9c91d82772b5e0d043bc8f7d02c63b52079c00d13ae1c440a982750571020602480810a8213a42728305039e03cc232813f185e4f0ca548c3701f703ec0ac906b21ae0e1485440fb821e056407d9097085642ca07dc0d10f4e0f6c152838b01f51e9e82c838521911196079854108ca1e960a787a688cb020407984e509d20c140e78049048b043c0a781591e3e10ac7984035806a40ba079c08109ce4ec427284e9060a073c10c80d50a8201240068465048a04fc079823f11aa07c43ca87e10f4a0f6c72d8f41135a3d323f0cf6d082a3952079c0f301a6122c7aa8503960a0b94569424588ca02042738541009209149e144919ec618ac7dd446b81e6034cae24245889213949d880d500fa00f436581470922091411b89a708d61f142819515047d140e069848b1eb63d942818f5c88cb02049d884e509d20c14150949281031394232813f0572119409f80812b6656f4353c3850d4d1f0e7ab8f550ef31b9cad3423f847e196a2bcc1551b611196040815313ad08fe8e784ec81e73d7c3bc8f708103012427380df09be1504079928f24ee020410c823f09d20f0415c800d251e10f41e691c1009e1e54ad995ad0f4a043423280ed018e122ca048dc6887b188423c847508160f2a040d429054e571c0f3862301020a32079c00d01e615e421e47a782b23c9a3cdc453213915e611f82b8887b037c273800d009203cc27483c104321be42a084df009e1e5421e91eb03ea578c8e087a7018e122c3cd8dd10b1a2c0221ec3c1054201c44cd82ff13f656cc6e684650846230a079d5c700fe1c4413a82b913ad012629b80488163033c058404989ce00341798049264603cc21c80a3096e12d4006843d251e33b42bc82bf027e0ae22bcd4912785054e2bc815281e714dc07946f5967a277c0b48daa8cb7196c72f40f3809210e405180a5096e0fc425a84e7001a4c8c2748711087a4a3c67685a705e6013ca4893c30dea56f407987c18dce4eca079d28f246e517415381cd01e51bd6006813f04ea2524062819f124510f621e80a5000e1b2c37e86f90f82567c3328147062657220cdc10d2959031606280b081e703cc14f80b081e7067c0cd404987e2012427485410a6e03cc9478ced021e055c0aa815921da3a9c8798e1307aa03b40688305039e52b215fc14f02ae056478c40f3896a0fc425b80490a6e03cc00386cb001a1bf437c86650dea051c07a8315280a0afa37ac3f10d961f0a079c0f3276205640ab959a81e7003400386cb0df21f04332814701e60c5403f8139283e2e222bcc38b2b65012625b83f1096a139c00680490a8214dc2bc86f50fc24a3c2d347e1800e12dc25a86cb0df219943f08147062a23823f0c3f1066613d23e2d55f02ca3b7237ac4e7001a0bcc27384b507e212dc02484e90a8214dc2bc80a1009e1f149478ced0dea067c069877915991bd600386cb001a0ccc3e186f525a20eca3e2c3f109ce12d425b80490a8214dc2bc9405000e1b2c00686fd0df219943e18147062a59c23e1c007049608dca5e85e48af3003417987c30af24ec4053807f13ad1f0e9d880c5051e473c3e1928f19da067a3e1c0070d96003437c86650f82051c18a84f48f831c441a087bb8d961be41848664833f067c7cf8e5f188a3eba3c8c6f527b509be0ec81df1e7d067e3158790818b034c062404987e2139c006819f039e13a42a082fb009e028406f80491eaa52940ed8f3c809f073c17f804e809301247b3819b28c2)) (q (ReplayFast.packedGroup 6 0x13f2288d13520f218ac8a245059db2053c2bc44fd9296053c0aa8dba84cf0a4c13344f5908e3c1208cc63502320e2c4fe44ed8b4a01c224dd1ad1ed112460a78f3088d7100c2fe8442882b055420a446582b23c8221ec07f014d059e8738f1302ce3822216d33725cd0bae3bb82ea885725d48e3427184e20aaa20ac1591c790faeae9836e875b12c437343a382b2053c780439d84824b621c1cced185d0226201956480ef01dc044437f895612c4991966e86b3109486343118b9e2e2a187c5c92c990b3e2cb858d177d013e087804e858f0fac1e642478466091a15cd59f185d0a6e103924e851b1b2caf187690a2215da13dc125162508fe11f837f07163e3a11fd04f07023d9211ec1f52aed08d6afb8a10834b18245ef40118a8a00420cfd4c71871066e311828683070a6450e82e5141905be14c829313f1057e07e862b02b50576124823482b738040b08f0e82a3173c9d04125a47e165c59840fda06a3bd40b38de680ef01dc845837d210103cea26849b07160e0c84540e9a0c641ea024c597160900b660f8c291831004600684e7002200b409281ef05f500b629b802c808f008407e402d801a03a400884e701e64a3c07d82d300921504272815b185e1c34a548623079a05444fa846b010200b42cd80470095054611c82a681f70fe492840f381d2004402484e70a821394388815b2d2a00340a2830d068208e4040823f05a627d410c81bf00960e2c0ac89e481d3012400884e7294a00340a680e901e64a3c67685410b3d03ce0248145029a001c25b84b500221b2c00686f90f764f6c07a94c481d3001c3658979047207b406c9461034a0a9c99e820f0c464f6c37c828c81670034179408182be067a008c537002101de1c08387217d01960ab81551c1d013e08681111ca900d6032838307164242008c00d09ce0bcc008402d833e13b432d4011809e00b4024854100ee0044273928f0b4e02040af803504f630bc23294a908b2057201ac04909ce4a3c00680350f4a169c087815f01f603a2016c0490a8201dc00884e7009e4a3c2d3800d01e602cc0878035005a16b42ae40358b4e08f2016c15f005a15ec01a89c11ac500b60af83e30c5618cc01640f380ee0044273804f251e169c2a080490102057c23280490a820044273804f251e01dc388800d06820864040815f0b4e30bc216870d039e27d431181ca8103169c0c140778022139c027928f0b4e15040248ced0b3d0046027928f0e2213942a084e90092003400880f300ee04bc099827b2a360a9c21e833304164de41e6945d002a57544558663074501de273804909d215042728711009e0044040928f02a201dc03982b880ef0a3c94785a7064630bc38694a90bae188c5c491e509a601dcad9816f05360a920a8c00d00921c441a0815a81e74a3c0a4819b068201cc01340818092150400884e7009e4a3c2d3808102a2066c13d951b00a603ca13dcc2f2635066e8b1923b054d02267c58f7106f23e02039c0d900e60a8405a80bb004602241e5968a82a30044027928f0e2213942a084e90092139c006815b028a1e546178341010a036403994a9054202e2008c4e7009e4a3c2d38541009233b40ad814503360044097833306220c3c09982a70c4622ac16387190d1500460cd84b509ca01240ad850506460514003804f251e139c38885410d9600341a08241045e09ec20b84092b9e04e407587ef0a82134c10c810f051e169c3a2829b00220544167429b8b4e0a6c167c58f09f90046a5691a90021066e024814502b6013c9478ced09ce169c2a0819b025e0ccc188830f02660a9c31188ab058e166439c42c7ac6248b40c7893d08e5066e273804f251e020425a84e50092056c28281450b4e1c442a0800d06820904117827b0812573c09c80eb245a0b1c26987391f5e0a6c0cd42c786b20e7213dc0070d9652f427a87910bc908f63a08151047a40da016d02f005a350a11ec7410be503ee14d865e81d303a401a802d0e4e350a074c38b02be08f2059c24d033e1a9c8e080b30db63eba059d1cf0bbe124431581110d4a002c69b4053858e0444029404f8df21c4427285410092139c006815b000e05141868341043202cc027810f02be03a42d885a72a2a162c03381cf04f60b3c07d931922d6598c075841501f210ac3a1838b0e66429c84a8d5f08524cba167c10f04320b3c98c844922d6598c07583ad0aae0e2c74a89c11a1d155e74189c11a190eb607c87430e660eb41c594ad07b6122404c8d5c875b1ccc3cb88190132123c1ed8d4884f70c3427286cb096a12dc282827b073f03d4b3140e982be043c0a2830d09ca13a41cf8465085a073c02889f5075a00fc03880e9010a09fc05e844922d6598c07580f90e861e5c247829d10311196025838b0aad10b60a281bf808e0e2c0df439f828a0c3400386cb096a12dc28280f52cc603ec0aec71902ba18ac556415f819e10b2027c219028a1394006804f010a060c2d885a72a2a162c03381cf0ace4c648b593af0272156c075819f02be3dc47a18f4f05ae06f20afc39f1cb6341c72a83db02bd0e7e08680f90e861ccc15283db09120264696419f885a034c0658d2e830711940c1862b0b223dc2027c4e509d203a4027819f0b4e54542c582cfa3620dba13dd3372bc2156a0cfc4d3000e1b2c23287a7033e12d425b8ced01ea) (q (ReplayFast.packedGroup 6 0x4adc991810101d6153c27284e9044e127c0a2814d001a0c341a0819f05420dba080c011002e139c08b80eb0a9e125c00692b7093e051498c811d029a089c186811881d7004400b92c5022e150c08087050e1611049fe864b0cb219541f88ced25364c3c1e0839f001a03ac8eb8275138e0f1c1508341142658a21e3c8c7030d03ae1b782a7264e180407543c1822e139c0088017258a169c2a18441020233b498787050c964a6c32a84170d9605ec00683c1272a53fc91991d726ba052a1e0c55d0af60f1c0dd8275138e322208cc34105e604621d6c6210a8618b406b80b50046103cb4341f9882a575a0afcc4d1f81045e08b8011002e07e40af439f986e09dc95c836f0f3e4e3a039c62d04ee0a9c9f4938300e50e762c792f323c9057e0af811704f7004400b854f09ca5a6a0afc1170022005c0fc815e848f212c5be41f9a4c2195c32594c9029a0514186824682bf139c0af83f5022e004400b84a100ce02fc06d800d029a05148f0827b03f10cfe103819a84f719d4a1283370cae091e1d6967483f305140a68579061a089a0afc011002e153c08bc5430022005c962815f029607e408b94c9186e18b208bc4e7001a07e40088017258a13940af91cb0a860b1c0a594ff024649640bd83c1258a49dc13a89c7022e475c46381870542284c872839d1ad5045e13a89c7054e0aac10c81cf03da045c1ce85731a3d07e600884e50a86005c96281f924c218841238c2e846b032c066906e83f3004400b92c5058e057c2738543001a052ca7f839f01f64fbc12689bb007208d20afc4e70a86004400b92c5001a04f40af84e524ee07e493c833f284a17241538c2f0e1609dc676862d04ea271c13d842483f3048c0af84e50022005c96284e724ee003409e85430b1601cc31682c704ea271c0fc84259c82058479c41f9a58a09ea0afc01709ce04f4006854300224b140fc92790cea169c2e485cf0e0a195c61787ab05e633b41d98473004605ec05b815e83f3005c2738011258a169c0fc41bf830206fc2cc43a386de1c2a0fcc5430022005c96281f924c218843258657185e1eac123cced297a11ca0fcc4e7001a001c2a18011002e4b1436582c70746475c979862324f60d04179864b0cae081c3d592ff030e05ec1cf827f2466091c0fc43c781961cd21d1d3950022005c96282c70a8600341cfc5110af60e7613a89c7084e2be20afc57b0302032c0dd855d10e203bc13a815f03be27321caca4d238d0a6e00880170a9d045e57c848b091242dc7f88ec92052045c48e4275a27205ac71741bf938e1f320a9c5eb2a0a4ea208ec6290d1d04062a193f281d7038c15582a7027a4fb2058c11502363a72051c4531c5102364eb89db02b23cda03fc3a32b89013e11084251fcd012e21384231a59011eb5b8f86802f011c00b852f2785005e008855709ce012c1fc8539008e01fc20b85a7027e0294051800d0a5e14d4274842d05fe1a9ca1a93dd039e0f1c1ca87bf0162013c73789bb011a03ac00b815281d71d0ca7a865e811b3e1c3f98f6880ff139c02583f909b6139c00885570a72011c03f808d014e04fcad5808a811b139c02583f90a72155c0238011027e028427482ff03ee022a025c04b00221394274808d0a6a14e4297852d0aae011c35180df07820034af182c7044e1c0c15386a301be0ab40f981cf18a204fc95b8007082e1b2c13681012b3e5924075857704e9023602580a5008d012e29a85390aae011c03f804b2b8e0044351405385e6022a025c0110aae011c35284e509d2086409f85350a7201fc27380a1001a1a8c51383c124b215dc08e404789ce155c023804b011a549c029408d8aae012ca93804709ce00443658441000e14e40a6852d0a5e4c6498e8067001a12dc8f087190e020c341cf405388821a9c2979336809714d42ab80470a7200440a684410a5a1a94380830d256e12dc00685db26a20d02023c4e70aae1c9c296852f0dce533c023804b0d4e014c01e8085055219d4b3a40538aae139c29a852d0a5e14e4393804b00221b9ca678677029a0cfc02381ab0da213a427283b30d4649643d396ad0cb62cec32f81e300a6121a025c52f0aae1c9c29686e7299e139c29a801105361c0c297852d0dce023429c814d0d961394006800706820e7410c80812a2a0ecc24d86a32632116413f948113ea06fc025429b802249f429c814d0a5e14b43938557001a0d043529319263a1164b31829b00ce188c142802503911c9e29c852f09ce14d42ab8011029a0c34197927d058e1a9c3529319263a520438cc49b05a21b6e0ab90528d4f0fe4a8a46a58a72004411344879b1e3ef476481bb0f4109d6737804f027e4704734827501f21d0c9298487018e284c6e046a389362cec030862b0cb515de2bb96ac8d1709fc22c466181860324682465f82aa386a32dc7891f6107160c581c48c6b100ca9145f38be641fa314c0cf0c510ae632a82b88c67180412945f3a00215a483245ad8c5644022cfc60104120942062c5c92cc902c605880c48b370b6c16b90928b3338bc0b08f2a8b23222c799458f84ee47922bbc3872d71022e42a808a80a7014cb56811b0aed162e1539389068115ee6ab8d950c5636222aec55d1d2115e61a08119843204622bbc0d129ea108c3eb851280971ee4025455d9d9e18ac75f45578a7214bc00881452786) (ReplayFast.packedGroup 6 0x50745a047778eb6290a3bac29114b118f62c682e5069a560431e87748edf2b641728b2a8e571a1c3954265869a184c132476bac5a466a3a2c61f2c151cae344872a8513187c1444741819a5642143c51d050d1ce699c95f8850f100432141e783ce07d4af1420f841e0a1a2d2d38312d500b60168c1a838307042d295948e6b1a044654267840a0d1c133469b8cd21a6a396c355197d1cae33e8b728b6b19a42da464390825aac32145b58b6a4d2a394d0cf09964332393c61f0386160a2dac4c70b691ae632c86b88e331c74419937a8de7438426590e886cf17b41b346d1a5d21b542fc880a8beb16342fa46a984225962321c34b28e21bc21c3c3871451063e10a82bb031d178e2f196368837196435b43c18782106c7ed81d9206d0e561ca905287435a1467683a08717190c15f8f8e870f0e1c841838b207d1a9e0b2816d1dad1a960ea81df200108ae1f6822b11a9106e0f0841a8a17259428546a394de488a0d1c1a31dbe058c7c646a1985a1b9c215431382c61a3a10bc20728d903dea058313042e03dc0154643857e190a347ce1302c23c62332c3f311a9197eb1f90331f1a0e2c825438984da0dd21c3c389070e40d21bed6d720860df482941a3829e068a32dc15721fd195670981551f1d194641e87db107e1f942cb88e30cc6511a2f8c5f10cda5b12321c1631dc518a607695348be7195c25c45df8c020c449188445041a08244d045db8d521a8433243d987b2444a03cc07b00f21ff21c0c381088d0a1e0e182868b9718248c384fe8b5b0d245ae45918bd618249de458b8bf24ef22bcc6510cae1ad22bbc209005515ce33893668acb4e0c89f455788021f2c37945058e3a13fa26fc1691b9d13766008bb50c922e3a25bc2e515a9126e01e804108e9124e49e8478892316fc59444898bd250f2136c26d04f21792243cdcd02b2055471b446588ca058c0b48dba88cb38540b08f1c858b0b14a6244398872371c0b08eda8873053c0aa8db2885b102c4eb8159109910968a4833905a5106e0ee81e313ea0b4c7e3415f82be0564b2a44158c121dba1d1c3d50745103eada95bc84e30334b8e41e783ce09c2205c12913b510163629614826b17c409a43f58a3e499a1f8c5ed08350e9e1e983a6878f0c9c3214109821a04221e0c1df0e590eb6064872a874703342e5439f82ae422a1ced63902d2055c6de43958b5a43d21c1c35309250e060f8818e85a30b4426e42cf90f241720a8c60102a21112164d0ef06810ae6af992330a110a6ea65916b29fd0a2e06687f0850357942b0427b808200ac154839b098109be1378f3d03b63d5213aca3b0c9228ba046c2cf011906fe0df8be484c3001c140827d2b3d06fe0df851d0a322f320dfcbd30a462faa0ced1f723f622f2025c86d0096247a0c0c5df1ee1045e86b90a9070e3eb208ac2930532280a07dc2a3054201c2077c31506e503ae21184271a5a35741c08d6c81c3503c31840df8bd217bc40540b38166056424840b39dc205947dc40a381b649ba046cbc5178501ce37186e50c961592029c0a32229005e075805301be004400b92c500e6023408b926080e703ac02980df00e6004400b92c50d9609ec93086210c96195c32a854f07ea03841218231016503869d8914b014d02ce2f2840b2ce90236075805300e6004400b81150a9e10cc21d80a5054e4bcc136828a80a703ac00b8011016603bc930818101de005c00892610caa196431094c9016603ac273807301c21b2c0468a73048e4ec40ae824b277e014a046c017002203ac039875901f6004400b8073011903be05983f50022005c07584e700e6038496282c7278612843ac84170b4e10e40fc815f03c2033c0774117822e060621c8c2e822f0e0ca4841158022005c075807301c202cc1fa84a081df03bc07dc13f2b76057a077c72913b6275c2828115115e1192059c29b00e703ac00b80110d9601cc05280b3054e475c979862304da0ae493d40b381d603740918073014a105c2a181410022005c96280ef27de06042ae93c30166004400b92c527de13bc49b8011002e4c3496282c7006206ec13a8119021a045c0e7894d136a17cc4b440ef80e603ac2a1813b0022005c96284e70b4e03bc962926107060ca2039c0eb01ba005c008807301f607cc155930d26d503ee0758011002e048c0a0807301f6060693092630cb20e5417940fb802203ac0918017258a01cc9f785430aba04ec16393c304ea06ec273800d03020bec06981cf054901ce2a18011002e03ec0ce92c500e653220cec011002e03ac07d92c5058e0e740a0813b09be150c8e594cb02320b242c88b1515f2143c58540fb8022005c96280fb24c20e0c0758141002e004407d92610cb2195c06e8123027603dc3258543258a18b49d894c9075a09f431092ff08e624f49f3819d006d04761c290bc81f703ac0a080dd024604ec2a184e7073e4f0c0088017258a0b1c36580ef07f203ec13088d5023a188c0cd85d1040e101208ec1bf2a260e8a077c0eb2786004400b92c5058e157413a887101de060408e862b03be42f21cfc0eb2786004400b92c5058e475ca0581cd0b4e21c42ae89f501de047601881bb021a09d408b848b295904664e38274822f271cac88101818e034c6fa40e181c2153a075c101022e004400b92c501d60e74a64849700e503ae08b8011002e)))) (q (q (ReplayFast.packedGroup 6 0x173c2e4880b0c12013c23983b51252299425a8a5a809f0cdc179804f0dbe4e6a027c1bf14a2045a025c091001a124438885450a6e150427484e706522bdc14c800d0cea4d5c19b954322aa29b4584804b162e120c423906b24b2045a025c5cf0b92549423993b10ab605240258819186e496462880771ab203ac02783588653024400684910a6e150427384d506f20ed419483372a86455453685c90b9e10fc239836b107a5154b27919b16d10dae3ed86870c122b84a228b27161a2bfcb1692d686530de41da8091001a124429b84e709aa148c21f832915e62ba41b58aee8a47139c048800d09221c44291916b15e61d745774523801a2bac574876b15cd0de6048800d092214dc2a0867509ca139c26a83792646532c97a8137186a2bac5748ae70a46120c88b43798c120a642f7800d087e1a1c25a8b2b15da0cdcaa18b2706f22bf225ac68725ae14642529224887f00345908609053217bc006867d15d60cdcaa18b1b15f60de633585972a9e17041bc943c8123003424887110cea4d5c27380910696182421f807b864a17bc14c8201086a0fc4376942f278200bc400807b071a0e443e886310192046c235c09513d21cc221fca1d04eb1924506409185fa1244388867526ae139c13a84e70cea12442a08711087e00349ab84d50e6a12d4048882116722c94340944481231cd425a92c904020a6419287612afa0244235892317051cd61008299064a1e043b0957d012211ac3c28b48896b4b245c9443f8cea4d5c49284b5001a1cd410083250d8e2d243c2888b0bfa10fc2a9859707f62c5c30596c6924b19d49ab800d0e6a2d2414c800d18860e9444596132b391e164918b388e6b0bf413a46df8a4e14a452444918cea4d5c27384d5256e19dc37186df06460cdc2e785e7092212ac5c4916b29ae4dc428a812918860e9449289330f0a0d244978735053208049aa8ae12bbe2c2239ac4d514f21cd452f493395de2bdc497d39b15c124965788b4506962c0c50d92271621124633a86e3066e0c8c33b92b726ae139c248492389aa248a3c2c92f101512463c28491124a202c577892f95fe0fc459c4925924a1d74570492986ae553a3aecae715da2bdc3ae8aea924b13541a48ae12a9e248e5848a21164a1a042e0449195e212445a24785802e30043c2892301591e166068baf10162fcc096851b06920804252878507fe2f02491c0170aa619ac58f8b29052e2bc248fc10714b1247615f80ac8b83165c14c9445123a20842e09450923b5114ab788209233172436e96b1277d244e195934f053248a2485c10701591ed63da97191586165c56247b595821ed455f47f98ff204c4ab38577841a15da21bc43708620fd2482c4cd09964282475d0bb02b23dea2cac59511c714842938be891c343fc0ac8f9291b71a4493d484797a2211c2908bd08f4b146c28f8b668eef0c9c57845cd8b9a2ada3adc75b12c61dda394c72909a21e92465cabb0526303a457cbe105262aaa445c64917051df6293877c908f14a442347ef825a4652003c0070fdd220e003961a846f001c11b4389800e0e222edc0070bb50b1600382c4848f001c12344d7800e135a0aec00702b90136003804c90fb001c4de4875800e567a439c007123108b6003822c90e3001cae4486d800e485a231c00708c5218e003923c90b7001cb174859800e57b2428c00711d5117e003845e909b001ca5340f5800e03d2425c0072389209600393da8fc3001c9f045e5800e20921fac0070bc90efe1dd83f4872f0e5c1df405d864e0172249c62109251a9e3f083208d3b1a9c42545959822146c60242e78cfe0b9c2ca869c9097302c28d8c14908f149c5e347df8cda2bfa39cc52109ed0e2e39c867f0715017602e87de86cf186c1b341b3836615b21e2c3c52ac521063f195e68d4f148493f438b8c0e594a0fcd5b303f21a641c581592b7d0e2e9b08fb2857f0b94600426d87160afc3534241800e0904136477d8a522f3235cc6530d71079e03381e68b9714642e5431382520c4a285c50b10551bae03786ea8ae712b42b946d7864e1df2320c60d108110d619286d68107020c21a420f8c3e083a0e0c61f038113de28791f9249218dc1ff864117f213da027c427009d1bae02c86ea86b70f5c497429786b60a5a420c34723bd205e21184948ffb4e5c0a647bf8c4a236a13ac27514f111eeaa493f108f50b5616a87be8fe7078c0ea81db1f891fc615484bc8fdf1b348da46a58d4a27ca3f5c1a90499058e0b181571da51f8692780268b37166c80a47d7a56e1f5a261c3e307c2130a3ebc67503611f36089810f02223dca2f9c64b0be51f2e126965b04a51e5600387948f8b085ca3047bb8f7644ba3e1c1d7102d1efe16d90088f7718ac8a04435886a56e23dcc031005e343a125c67d0d121ee211bc23704961792109c21318011ee63428b8680a7014c22684511c3d185e3dd87b9225a0f7c882422b845615d430b47bb87c21eea05cc1cd0396008403380b88f770f6c1f1910a89db13b4aca47b987ba0f9488344ed8b4613b22ffd17d0bfd1cb61a5872c8f6b16342cb8abc8f4f0f848e945ff841617fc18783110bc91e9626690dc8f432b5c1728b208f3f51f460044b7896e2c4a390c0670e41017e300805e8f2b567c25d4791a4b6202a140c5e90501172e25285ca8f1305ac70047798426) (ReplayFast.packedGroup 6 0x18c049c13d1b5236ec0b28e3f0a7a14e47178e3507aa1334a50406385fa00cc705815d1c06015c02a805900b6316c27e815f044e067c28082f105f20dcc33c82c10d221fa2019c099064e018c0198dd3012604ec0878127aac24eb2087c0990656018c0198dd3012604ec02a805910c24c7c354821100c226d443d40998066374c04980630cee04ec02a8059013208640878939263e1aa41088a0900c1043e19280998066374c0498da900c653f43a187990cee0104712801f00b6220405283b30746150c25d40639b520574701803f1bca015c03189ad0ec6376a031c0930646015c02a805900b6086403187ad065623b2049cd0502ba380c01f8de500ae36a40878ddb01261d8c01f8de51b52043c6ed8055003a007c02c805b18b653f43a18733034e0ecc10c86e1001a105c04c81e5019610c4030822d0556278c1938279233224c2049c03f1bca341408780331ba6015402c80930432087c1568060812701047128e1b07a60434682815d29fa1cf43a187470f3a1ccc3cc87c70126150c71a84cd08f613841cb8a6b0751043e11089ac8067049c01986271bb500ce08780411c4a00fc6f2805700b200cc0e882171c3608ec6d489ad29fa08643a182cd113e38ba11dc03f1bca341411089ad1b51085e01f8de503a2043c0208e2507a6085c6828661044246a42148e3a842f36a401f8de50082389402b805500b2016c4d6821900c6105c43c41278082389401f8de500ae015402c805b1b52085c33080cf024e018411d8ddb135a0864166827100c508ee0208e2500ae006402c823b144e0b34138c41710f2386a10bcda929fa1d0c39f8031021e05cc191815d1c060104712803f1bca00743e18e41042e376c16182710e4a074c3fe806084e30104712805918b60f4c1eb8e1b1c6a4f5c41242179b5253f43a187530062043c0208e25007e379402b805903a25c6c44f92531a0a38bc1e995111c35057601f843f042e05746d442178082389426684d11c6a38fc29a82170e8653f46d4421780823894717803f087e21142688e3f099a38d46f281d50222227c29c8dd283d70aac030415d8e960422080c24d061e085a060c0c1005e463ca7c40f19632149c597406180c23a441388f0520f20434078815d20de03e43a1873303d641cc2a483e1293e133483282cf20ba108c3b28d5701ba53b408083ab074d0b3e96381611be907ae0f582719d2241e40ae906f04e237d408680ed059d09c60ae906f027653fc6ab8449046a3a4408680ed04e241941ea9079084e123c8c880f884e33a44076810d02ba04ec21e905d0ab6355c837841720f203e43a18747027a1ccc3c3904318b209c221ece9101da04340ae906f087a04ec6ab800120f110f622494ff1bea41e4167c2cf04fb4f44a7c415d8a7a150c83e907304fa41741ee815c859f04ec6ab427d8a7a41f42a19073197609f41cd8e9102ca23a478283e520fe50041e4846302d653a46fa427d8a7a41f42a1907320ca0f5c0aec8e91d2101867b490791d2203b40ae8d570d160b7c0b9806102b241f427a952720de1dac042875d02ae32e465a814d06460e343c684270ab2552c3d98743091e1254399860b04e202542f7807882bb056483e817300c21b6c27a8cbb01aa54b4a49846d293609fc13e8e9120ca40043c281d11fa6057421e841710ea0b3a3c2c17309ea018474880ed02b241f4a93906f0ed602143ae95348d1705cc27a808b0d1604fc6ab468b82b241f40b9806109ea1b6c74880ed20f2549c837876b010a1d7408784272a6a1a9434593cb29a11dae1ea83db20ca4b1c82e4461873611823aec0bf01a202dc233906e8b3b2cdc593850f15fd0eae02b806b00da061a1d3c10d01da0a9407c81cf0e861d1c49a849d0f321f1c83f905d0756167495343a39c76386c1d38e2e823f3afc6d48ec91d6e109c1d1409383ca047c0f2809288a311446ff90a9089e4282228c4511bf211346fd445188a21e6a39ac905213d1cc68548d611bfe0e8c85046478666082c404920103da02943238179030e25fc376c3b10881191e19995b08b870af409793268b8304f491b4523801a3002286c97113221ec44d444918a36045a238c897116222d444e91771125115e3118706887f0b5c6f244358c421434b659680883f14bc00b854c87e33d2c0aa8ddc86070c9c9d48831105220d43b6918b0f1e0c0a174c45705d20e3a08dc3f102350ed68c5812d0692191c4cc43ad8cda4ea21c3d18110150de6083811686d7188cb6f4225853200345084049ac3e045c343835906ae47dc41f87e3044a0cdc0068a1115fe107c02487d086b3045c0838b60844b0ca41128357022e1a1c1ac847106d6149c377436b948620ec8b692c916c10d66194800d044b0d5c08b8687160647dc41f87e306d6045c1ab8b030d0e47dc421878f107645b441f87e30ec20d6408dc6090bde0c94100843505324d54112838d0c620e440ed83e302360eb21b5c7d106b3587c508432995ce00345cb41bf8cd219f42e1411795f600345dc40eb8b1a1ec2048c8292751013e252851b1331012e02584910e22013c5c78077820e3012027c4e70096300424887110a8a14dc0278337067a2bc43248ade809f19d49ab954314da238c4c189572b560e1a025c4910e22151429b85410cea4d5c27384d5001a02440258a0f066e550c8aa8a6d1442)) (q (ReplayFast.packedGroup 6 0x194020803d09e20c140aa84cd1c45019601e898112ba513c200815d00ca21a4490848304160ccc08b88ab246100d601a808d0a2a03cc3898715049e0eac020803f07a61a4c2c185810c3a16144b68977112e0d54a1691fb2d41093e020803f12fa277430e915681e700d40468041007e016402d80f32d26093c205897c849f0234020803f049e112c4b8861d087215fa225c041007e006c00c801d003e016402d844b08162f8a225c041007a112c23b89772bd6231a225c5152ca220fc3f1844b127e17b4226859712cd113601f803d117a1f44acb828f10ce46c444b444b808200fc02c805b081718741b8c4470afd093eb49923481e7010401e89690a5e221c079923513b103ce9f188de806b0eac04685370a7e1454127840b08725a4c02b8055008200fc01e80592a6616042bf82f90556192c2e4871722fe0cdc1c1837101e6197c7c480350d3242242278df68873016402d85b0881724440838990849f5a4c020803f0e2a0f4c34985830b0217242ec85d70c0a1614127840793ce0fae00688f0849f015402c82ab08920fac12788a9111a228419a891510a622449a8833322a611c2127c355245620fc41d87e50fc61c6ca16890f13721a2448a866d2ad64ba4498963303220c8c127887a87d7278c4e2891706a222c42f486890526067217fd42d11110236046969305fe0eae4e7800d11bd0bfe01e804108ea0234214805700aa016402d871305fe00fc1d583eb080e388480b911703ae102c88e811302aa058442f8f210276014c0608d7c881700f40208475011a10a402b805500b2016c38982ff07560fac2038e210a8a05547d143ab82d600f402084750852149401e804108ea0234214805700aa016402d871305fe0eac2268e23131a16344c843ab808200fc01e83ab1bc215a470e408d811a0d8e466800d13190236046843906c6041c48d43638a3a1004020803d2336129441d921109fe102c0b085451c610236046836313ee26bca65844b026e139c43f436386c6114e4c0843f820e240a1b1c4392646532c09b844b0a8a139c9d68453105e20a43ed915909aa010401e836312b226744f886810a4a10fc334869f0d36217c240848503c618a4978436386c65972229d4cb026e112c9d684e72646114c4ac915f13e1114ea658041007a11d421ec5dd0879112e991801f00b60e6221fc03d008238ac88b8155099a557c88e443d825204dc36b93ac887300f40208475085325b4211c00d118d101e01f803d0ad2378c227901a87d7010401e91251c7a113c89b43d38d2627ea1d5c041007a44642298e2c848b587c00e801f00b60cf408d824527710ea642b829911c9023638a871100960232192c32520c1023601e804108ea02342ee897d0a4a2672046c041007a11d4046898d133a25744c8835707524e4c4c243a98906045caf588cc811b023401e804108ea006c00c801d003e279c5f1919b223a20ec26384cd2422388488b8161089619d427f935f1349023601e804108ea02344be897106ae0ea419e88c68753010439488c112cd023602a8041007e00f402c805b00a6447408984cd1c42405c88b84830b62449431581d720c2030415682ab1afa54cc052808c874f05cc1c843a3808200f421c41eb80aa016412c829303d50e5e00b86910e1e4dba029c05322610e26ad78159029e3c32192cdf1089e41aa183c2a715960182180c2e515c10b3e3ba8ab0859b100c9a884370111079e0f382aa858719ac160c00d166d022605280888513084c10f4267aa7a563446e41858a5a142428385d70cae50da087c52d2db214b408781012dbe50dc32b82f30a0e569c843813d11d5043e3898ae115ea14b45c485d7299604a4991916b0e26040494f95a7021e1a54947834306021e043bf87e30ee62d0c58a8b0715c617b4af3868321c5043e5a18b15160e2b8c59f85ed2bde16344208780820345ac11681011686005c087852d030a5a442a6854902f61d7c9a14185845a2c545918525021e2c1c1fe8b43090623b408089a3004a14b43898b4708aa2e2459f8695030a4a3a087c22d11da1f04191810f0582099a0c6c7550bb506164838185031a0faa080c373020108b61938aeb020e2b42087c10f0412268a087c85b014a4d6c24f923124da516a080c267064e04048b58ae88203099c1939703020229f43e0844926c620fc11687e30bd60a4cb0e967f021d040619387c10646081c8b5810115d218549b1822d107e17ac3f182c305122baa161d35b243e5892144c32715d226dc08784832d4e0a3c1448b5484cf09c4133834904f259b43e082070646112430a8529020208b4b50883f0fc62c8c1618b0726b646ccb12847f167e0a3c31f85b90c610b0e24183072d4e0a3c1448b3e84cf09c413c8a8504ce2c54af9812910722b8a133ca8504f209c456780af164608b4a5b91d904cd0b061ba86cd080e18041c4962482034f0c08082a3263a48cca6b4279ae062d2a138cb5b020e2ea211dc8ed064e22fa116c7771685088619385be843f0a9c0304217ad32143c38c41d1880205720d3c4e909750576193812d076a0d24414916927521e0c31d850480cb01942f0411baa860eca087cae9060e2b9a04cc6090696046c903409389aa4d2a031c3ff0b9500ce04980630066382c27e8227061a4eb2049c0411c4a00cc0498e0a80c700cc70580411c4a) (q (ReplayFast.packedGroup 6 0x6401e8139085900feb498005006a016402d87130a76151c2a085af007e016402b82f9007a07e4046403f800a0164389805705f2334a002c055007e0164203969300e6001408f82ab02a60cbc0cd815d13c6273c48788a910f606dc19582911ff1066e0028153065e015402c811f055600d402b805b24025584250852f038e11f417c86bf0115057602a80590556112a0a9c005023e23940f58888823f0db4205400580e605740798073023e066c1a0803508fe07ac02c805705e20014444803f007a0cfa002c01706465a4c14788bb000a041c4c340058c0e17d40a986670cda00144df419b8672015402c82ad0336278c1aa888083375a4c00689cf121e24c443d85f904024b243c092730eda20d413285311152300431181c72dbe10a420289a4823f047c00680f2823f01cc01a823b00b2015c178803d023e243c47f80170de614f4023411f807e403416b9086814f1b040fe91be80e74b8402a8059055a029c020803f007a14bca64951900e6066c12d40a7806a015402d92b70941025e23e84a080eb010401f801f00b2016caaa87d70b92111c2bc403b86e6089a01ac03b01e60fac0798075006a019600688c2806b00d403a809701e6029c24d825f0a2a13dc03240a7806a01d4079800d118e010400f803d00b6046417f85390731025e04b92e102b9025e07980550032007c02c805b055a029c03082250766272a03ac03501e6015402c8075012e0ab40308299256e220204bc035007603cc03a811f082e00f4019821925c24ebc9ad80a526a226bc4bb830507f6147404b873726c605843c3883b2422144c27d411f87564b844fb4075806a00ec07981eb007a00cc0208263116a18d44be83ab0432029418281e500ea274c08f43ab80aa0164156888506ab0a640304263806a00ec0798263008200f41d58355089214cc08c43ab86ae00749d780a50ba64ff4b50800d10764eec38d8323075a23621aac055008200f402c82ad00c226d414c863510cd0c16020803d13863622131c05500b24d6c1568061053221a4083885c84bf14ac24d40f3931a041c487403b806a03cc1d5803b06a903ce12f801b0032007400f8be3002e5a4c12f8969003e007400c801b17c603cc4b8858d00b2016c2d7895d008200fc89484cd204503ce12f842900765a4c1d5852d01e626344c389211302155418286190bce17acaaa899681e700f413180f30609098eb4982628757010401e8118860b00ec18283ab11310c1601d830507570d5498643059152005c21c87b1113a14b42a44263820e242201dc3f12d26098c182840b04be113401d810712b900ee01d810707550c16131969306da113c4e788a9036e006c00c801d003e0c1412f8be2889f0db40f58263089b041c44c4263921e098c1b681eb1119098e48783f12d26016402d840b111a113438386910b5e098a226c40b111a5a4c4848041007a188447d80af007638341dd83aa87e30fc4226834d121d11361f883432d26016402d844d0b5e0d34131d693007e00f44888263121111361a1803d0d221c1c310836501e623ea225c9b500c10fc61a183f1081622641a183f1081622a412f88972d26229401e84390f62227409b84648873161c450440b8c9e21ac43143f187e20d241a9889084c7163413143f186861b2c02a803f007a0164141864f10d6188c4af83f4875723fc0db89868077010401f803d00750e8e28787ee86ab00f4019805700aa010402c805b0a5a067c2cc844f02c23c8a182c03d0066010401f9019089e407a17fc03d008233bc0aa803284bf14bc24d424fa15a113c85140f3815e00ca046c05900ae0be401e89110602585a032c00d11a500ee6ef900f089e404201ac08d006a0194079825f1802093c12f8041007a00ec44389e327c6239201dc25f12da00ec172890e807700d4046806501e614fc17f803b0ace015c02c815505f200f402c805b0b5e380201dc057008200f402c82f900750bfe01a808d00ca03cc29f805700b20be4020803d0076010401f803d07e205542b48df884bf023401a806501e61454932883f24e2097c17f858d001a233445688c685ff25c44df969f1321097e01a808d00ca03cc1278041007a221c12f89ed27c62b8212fc08d0892016401a856700ca03cc02d85af049e1454932883f0fc649c429f85372cbe57fc2c6825f2b5216cc2f685e9130a0f5418280c7091e1ecc3ea851302aa3eea12fc041007e00f414787bf05fe0c1412f88b12c3e26d2182c03d099a38ca17fc2931131093e046803500ca495c079c51524ca20ec2b3853f0036006400e801f0d2e1c5400180f313c6093c5f182ff134a26341dd83a3025204dc36b893085ff1a5c932883f24e21ebc3078401131a22b41dd91ed0c7e12d422d81d707c6044c063928a849f1c6c90885150a5626944c69293129e4ebc4dc8ba310f503ce079815d932e041c48b40f38bd61454932883f0fc6183c079862f02ba579c006828f007e00f417f83a9118659842eb935082bb0a3c020803f007a003446387bf05fd03ce2c3800d11b101960328713080d0196046803500ca03cc4fb824511e103ce2b387110a5e14b44f689e30b1a24aa032c035011a14fc29b8515246a1bfc29786fb0a5a01942869719137d019602c856700b616bc00d8019003a007c0328be3134a26343d897191371019633486070b1a) (ReplayFast.packedGroup 6 0x432a145c28b279d0dae0f080cf0549062e1cd83c92802538c2ba818b08ba0fd20edd0c102d638120dac68f02ca05ac6d741b38c12182c5f341938c0e50f2004c1db128e53f40c9874300122a8a095c62110d903fe28d8e5681575c4c05540f18a4203c2001c0030e221c4c1d940ab8e4251ac25081210aa1003e25e88a70975000e08181c70716040c0018b550382105c27384eb030e154425080db09fa1b9c1cc4003872e17dc1b584050ace188c08193050a2a1a5c0018b4f17322e8434686110a1e4aec2c2840707fa10644188829094e12a43d792710f9202ac2b681b30ad65b240da83b701fe04ac00744078a1e17dc31d924b0f9e1f8caf38ba4872f0e5c2028ba8872f040c2b38405080e27443488ba5002e0e5c35a96070aa10dae1b58102880f19c408144058c46040c20296df020e2d4440e87b0880b041c5a6410382060eca1e9c5890b1a2eba081c677080a587c1e9810324f2179c203810716a5101e340866b15a22ba45788a0f0c160b942cb82992879101621a852f07a6040c96286770b4e0bcc5768af1002e146c98043d387a6040e0818ba90cee2baa1fed2c307162e82081cba70cd20e2c5d0850f169e17dc961882f02061f6c1fe8b55169e2e9ca9b921b0b26527c76443fd8fb619a45a79439258a2e6428a84190946486ca258aea876709c41d98ba5001a2baa1d9c38b07660fc633483eb8a462b821d9d34d020e2d421c5c38b2d9a2ba4575836b121614941fe96cd090614b40a98b8907662d5422a83d3820e2d621d9c6950757070c48343a98cd249149a7438b8cf214b4a0a84e506fd0e1e28790b686eb2a5c0838a8686e30a6410f406b80d601b41b84363841257021b0c5a720d60d5489b4125824a2b821aac2930f69050e3ac95b3070a103a07ac0f50285091e06d8246867f17ac334966707761fb48f7838b0e3620149d483852b510cb630383270be90c161f083e522310bfe33c865085f70a4c03042a9ad224d7a002c0050c8d099600287f884c700142bb425f800a124a12dc0050fed095e00287f0849700142764245800a169207bc00501ed08ee002850a844b001435041f9800a177a07dc00501f507ae002842a830f00140c341e5800a264a0d8c0050f6d067e002887683370014196415d800a228a0a9c0051345049e002898a823700144ca40f3800a263a070c00512fd025e00288c4811b00142594075800a25ea039c00512dd01c6002846880cb001412b405b800a495202cc00512a1015e002894c80ab001440a4041800a250201ec005127900ee00282a8805700140154035800a01c2016d44927c9007e0ac8dc2803b182407040198bd2294a002c0f3000a007400f834b05fa006401a847f0c12003411d802d0bd61dec0df83610b8a2b8444483d3119a237c343863f0ce6231c24b95f31186143c469402d801a23b200fc01f005a00340028609006a11fc01d9689119900ee41f87e323e6215a016c00500321ba4498879311c9007e00f8019024e239401d867109ce007401688ec80770d5c002402d8bd60064002803508fe015c02c88bf119a4c9c343865923ee0bc441f88950d75007e00286e9003a1c5c00c805700aa016401d812705f622fc99391630cb20d0c00f8061055627ec12588e5000a00d423f860923ee20fc3f186310b6617ac016401f80324c9c3318653066600d400f805b051e21549008543036100ee00286e9003a1c5c00c803b001a1e4c498403b80aa016415683a900c100ce0b08f10803b006402582450cea587c01980410032001400e8065007600f447a403b807622ea032c90f007624c2020c675003e016c19b9501023625ca01ec005006a11fc3049455107e1f8c570939323e6218419b8386807706bc570403380961c5403a401d800a0d0c1a8834b22f623d200cc0350066006400e808d00e600ec2a38005012e00f42938064807b010401e9519000a0d5c374865511a604dc42c8374812f00d402a805b09424c8c469408d80aa016c23e85fd094101ce01a805500b657ac04b93e280cb00142ee847d27c6233201dc019006600d409480050076125c23e804927c60ffc00288cd0b96239201dc4f30032015c02a805900b600ec19b819e8077016c01a80552a86128200ec0350096015402d854d027a1b943d68096803300641b1401b86ae105200cc0730252001401a803b026e006424b801b135e278c03189528037114c2878065129d006601d813702520014374801b0032007400f8847011a108c5f1408d800a466c41f87e3011a001430a803508fe16e420083fd128a2694b0e86310532234c44e828f10de0cbc1089230811b00148cd883b2422409421f403b800a00cc01a803d007602342ee815d2542066c32a854302a5066e00286e906e5057621e800482a7010487684cd21ed02368b5803b80ae015402c805b033d00ce0198137006a14f429d80050dd200f401d403380e600d429d805700aa016402d819f245e02340198981132e143c08b4033806a14ec29e803d006614d402081552669047e17c808a811b00d400286e9092e14ca039c073006a14f40398035007a14ec4474073807a121c00280350a86151c03991430a4217748b5898080e701042939123099a44f201fc68709f100162038005006a14ec02a8041007a016c01f840d2646128201fc005007e00d429d85470036))))) (q (q (q (ReplayFast.packedGroup 6 0x50e1b682470d961bfc37e8317061a1c4c125814303f21f840a64143854e0bcc0a1424ba9260532123c30d026e0db4002819b048d092633586832cd1091e37f87110e260534a4982f3090e56cc3b795a70a1e140a11bd5f323d210b2041c083046d090e6fe8f0a841f3c2c0b290b283870fbca5e418d8d261602036c5a300da01a430f874504960f0c0e1802a83132dfc0b3c00d15b5056e1778c2c8233165c24440e58cee51fc06ed2b70d450196141952d050900f610580e9063e558401e82f309ce48e201ec03d2a264f9c074940b04160c7c15e80310136194cab08659185601940c487052472150c13d84732786211c08c84b721750196074820b063e059c27386b8807b082c074831f2ac200c4090818900ca06342a1815b00620374074940b04160c7c15e809b049200f423a81892ac230ac09080e5002e02b415f824681cb211c072403dac8e02d401e8872831b03a41059239063d062610580e9063e059e2a29238824304843b140658d72019408a415b8062082c074831f28160af404d865304f503a609d803081ab12dc28f876e80cb07c403240318062139c06a40e58012094c030403181ca00c409087a903360bc2018c0310a950396616820b01ca03541268633061e0b4c07481f102cd03a6a08857081cb1524018c0d501d2053401885470d7900c61058633029a03943d48121006200d2074c0d5049a056c2a686af185a035412681f107ee082c2d586930c6603a40ad854d0312198c18c830f05a61fac1c083e9041e0dda0c4c1f10d9e21440c6415b87ee07c40c340d5831230b406a411d848612445de40d5849a0b4c0ad830f01aa07c4a5296972dee17ca06ac0e90416035438b80610012056c32c831f063206243198311061e09341c2811d1ac909f62468594823b1c5c03080cb00120e1474e808b023a0b4c3528377021a5984a7f90b704fa426c2ad84730a864fd213ec3df0015094e1c290ba82b709341878189185a0b4cb5785a701d203540ad8717023a00220adc24d061e062461682d32d5e056a0c4c7a901d2035438b94e126d61532074c20b01d2192c32c86570d221a5418f818904a61ea49b54253a46e516461684bd0a86005c3168c01015a0b1c172824788a22c4208ec11d00c106260748691061e091c37c81890f5253842a6418981d20c3c12386f9011503a60c4814d02f203a43d482f881d348dc105824d061e0c4406a8633048e03a418f870503120534a2c854708f204dca118c2d04a601bc0f895e304e70f34139825b00a6569a139c1170a061144398851b176d094e616923704160934187831101aa18cc12380e9063e1c140c4814d28b2151c23c81372846094c2f387eb005206541e782730a06096a029c76f096e143c029427384b61e8418095a70ede12dc25283f10f4a143c20c425b8b4e0876228821d0f1242e210ec12516210626187920c82cf1ab410e84ba81d3194c331831503120ad43aa916f28be07c43829237029215142a384b90ab611cc0a493950e2603a40adc1250f3d03a60ad8167096e0e140744247ac6a491a121c527022d081606980cb1b1103c62ca800d01e107e619782b519a6023ca70936b0a95077e75d8e8d1d32346c76088e707c2077c017959083ab161c0ce41d186821f0400441958b0655442be418b840a184c0db92ed100e1fd40b085bc82bb17dc1ff83a282b347f43f99090822b194c20d410f8d8e1912078c6e901e1042628f81d081f3045416740f7a6e2043a05fc30b017d03b605281f881ab1b3c2ff40c980ce1baa063c3d70609013690a804c818719343ca40bf862e03da038c3e709ad014616a859a808f1ae4329865902ba1ada018c49906b90026018800901863e1a004c031017e002487080470de6133486980511c16526ca76814a80a3002402386f3018e00c601880478012438475280ed021a3354a4f80f907c20f741f283d707161cf486d90cb21d6434ca008749079204240c5900d05b60b5c8629087048e096c02340318012438475280ed021a1bcc26690d301f21d0c01894ab1ace032486d40319d4a03b408680f90e8e1f1c3a187970012438426690d30de60144271869700623e1c03890872c860754115900c80e301440e7812100e243ac0f085a12086038c24e853d2196436c40b90e480e3048475280ed021a096c1f690db125a01c47058d6b04fa4392018c1730012438426690d30de6011c0a7815708de3c5486280d508b100260048f8701863a94023814f02ae3c548628c3700c200c431480091f0e053c78a819521b60564874804707aa0f6c86992c7219500c60e981d9201a0ee47ef40099d4a043401881230a8614e486d90e921ca58a40b2816d01ae3c548629459027653fc61b827f1ad61124030900d019a109c00081d32b22432c1ea83e321a643ac9fd94cd210e3f7c01c8008832b3e1c02381592a4e43a206ac58f04fe090c03040c988c2432a061c0d121b6033c06480c3032a410c6b58e0b092e03520caccd5019e032406190431ad6382c0ca9489086610ec426424383a64032063c0c70a7a436a118c21906e106561f490d32786119c874819502b23e1a0cac13b0a863a9478a90e107ae1324a5040d5a762086403e80d519aa289c11882431fbe117ca44892704b209cc875875f07d2403486590d302fe06549e4940687170f5c1ee90d30736) (ReplayFast.packedGroup 6 0x20a441a8a7b24e21f6c3c780bd15ba181c33f858d065a57fc173802305d21a6c14f87230f4e1d5c26282b3037102f60068695017a2b642968b8922d60eac0a940bd86920c9c0278ad68177143c02e4083801a1c440058085010659e2042c713010902d621b84ba81670fc440740a9801a2832041c3270cd24ea441a878f1052462cb10400b8e26002c05180850016020c05180a9001a002c3888af4815319a40068ad105ca0d3ca138a0e81474e145ab40838e26020c1f54085801a2b82041c00b010602b40068ad08107020c0059384810700340058711010619a457a40838016020c07b89c922d608b49d488310fc62ba457396830109020e0058711010609c45768ae7269a2baa042c00306e9020e0058711275e09c4042881b0e364ea41918ae90c021a0c172860b01060294147829326d20dd2042c8b315dd020e08c8aee81030f4c3d84053828e051404184ba80630fc49d4402d864e0d2402784a52c4620a42dd402788020eec28b87e72049008e2f5802c802318343058a7e80171c4c38880110016014c01880b3014609b437d86f70a5e14dc28a81a322c6009c054802327020c7415a8323123a569c25b87a10802182c1f893a910621ebc266845a8047009c35380bd054e212415a8023032a247425b8301010a0a4c04040b38a5a20aa051d0fb0edd02061a98ef6806300c438987110022002c28a85370a5e14b49b2891d096e2b843b7840102521e84812871d1066569c33492b10a064ea41918133025e12eca2e83af005500c6029800b00221c4c01880a32482247400b808127ea4c6a040c91d002e48e49bc82a70101028e389800b123a0044aec809d802e4fd2040c0d5047d014e008853f0a8a151c00587130102014a042c0ad15262a44546833f1515020609e93f52472097438640539056020404290fb01aa0c4c0da81691b6d002e00580530e26021e197824680a7002c38982f3002214fc2a2854700a648ec415808122c6050a042c6210bc611e2040d23b01ae02ec05a8621010e58da029c0530b825162029d28f025e04f4a2e9237039a097c04080530e6a11445e4900316cd0206029873508a22a82029d1c90975002e005809d0022014c6df81691ed5002e04e801100160204297845901650206008826d013a002c0088085251e02d405180670a96072c00b80ad020e2ac48018bfa8017002c98d803127ea48dc191931b0cf61c4438984d5002e30045a186690d3e206c38d8013a5d22cca005c09d0a6e02fc29793190f9a019c034853b121a4c7404082110022188c04295850dee00c4389810500260e6c11587c510ca185c07e80ad01863dd48e78d2b00163db2061c0c3073e03a40f08157020e1e9c8464105810204140e4876902aa030c1cf8157211e356c8469089005e109c1ad84cd022e076422094a51fa905560408f6f1a563dcc017835b28f209ba082c7270b5e041472a91cf1f420a92082c0c3073e130c074815706d63a4a07ec18101860e7c31580e982ae4242061c157205902fe04e80110167058c783814f1ed50276018871305e501fe2e68a09042e03e2018c031065e1cea029c155056d00c6008919925f208549da8cd280231bfc074803100225b4c38982f30711004601880e906da1bfc00883330292524c216401185be334c389891d00221c4c38895a7006203a41b686ff0a9608dc3b782a7016610b403f850f23d2125c3ad403181d20db437e86ff0e221c4c36585470a8a05e40bd8053272a524c44182b9016a173c2e88023004211cc98f82f3006202743b795a70f421b2c1b688830ba24c7c48e82a705e64e542e784730bce1124a49851b017e0c8c10b884f03be030c1098f0120d60a2c6a940c38cd21b5441887e5020e12ec1d2941d031102fe2e8851b094a1b1448e836d054e524c18f82af07e225cc1d2849d039e4d3405f82130d022d042678778817f41ac8388d5302220f84017874080630db4199803127d2079c1e5409d854e027450482130b9a083c287875b088212740d581cf01f2146c8578d6121523f6426c83e1019a5c4204ecef502ca40d2029c5450a8e03a41b686ff0e221c4c04e8053017e06c415382f301fa28243ad82430a1e532c2e640bf82f60db4ab085c30666502c01e825f27d2079c15581f5079a0bcc10e4053813a05ec2a380e906da1bfc3888713017e558407985c30666569ca05803d04be4fa40f383cd00a6140a05fc54501d21bfc05f94cb01d21c4c0d8876e817f1c4c48e809d02e60d0c129854501d206c204ec5450a8e03a437e86ff0e260db40828141013a502c25d83af007602fc0614247856a5aea0a1c2a701fa173407c851b1e1a05846ff4105ab4a4ff498f810505e6092a082d3fd263e110400282a728ae041448e40e986da1bf437f83430e2604dc0998317061a0c540a181730a8e151409d94592d7603a41538247123a1dbc12995a50882041625b80d507624cdc0c392e7064a4bc488e81cf06c203e414f81052955094e38987112b4e0fc43d0830112264d3451142478e260bcc388824b0d9612ec12395b90c060fd2125d5a508820ec499b92e704b5091e2ad847481d31c4c186831502865aec179836d28b205ec09d8547026e1bf437f871101d200149f481e7055607b4aea847904e5050e37f836d061a092c12382a7026e1c4424387590b9a050c504850f0eb5)) (q (ReplayFast.packedGroup 6 0x3dea05cc00b0cb21ef417c931d027a089a041d09302d2380a024c69105d2002c024836d0106296c5b99199069e0bea041c69105d2002c024836d0cb21a549bc8a2514ae29641a782e50b1a424c9cf9100809304ac348869500160bbc1a18267047e02e413a8b6f16e219a42f582930092020c56b40b985ca09245e58bfb015e06dc05c42498c7a09245f842678d221a5400582ef0e0202f41368a8b155e2acc558866905ca005c2f580492bf21534147881b007a1c6c19193e482571a44005812b1562107c0438a8082571a54348812b047f099c5b9412b8d2a04ac13a823f0c7a08da095c69505de1a441a1812b0f420b9404180ac82571a4434a80bd0256045c2fb866905fe2dbc5b8829300910bfe34a800b0d2202f4095811705fe2fec20f808716390bfe32c863d2c8a2fa4287871f17e502e641690090172380a177c00b05d2196417c82ef059e0bfc501933b14910bfe005869123320bee17987a121250be6005899e85df0d4c1a78a8a859f0b3c22c8320814f17ec11b8ab11796029c5fd42e985d2086434880bc85d31a4432c836d0f7a4e04197813d05e61e8400592f300160b44297931d2d590b9e1958a14817b035405e426797fa2acc600826717e90b8e3368aee85c35a3495d800d01550b6e35d81cb0d690b5e5bd810717dd03a6074823a82c33cdc0b08e3e85ab01d4080421f850a087a00fc16b003d0b3e108924e859b52cc25d42c786ee4be2161c003172d003e007875a83430cbc615407f811a50340d093be801f003c03f41b3801e06ca160c00f058509e600782788203003c08042b9801e167215bc00f11950ace00788ae855f003c97e42ad801e1a72152c00f0f810a7e00791e68517003cad34287801e2e32142c00f14110a0e007883681ab003c06a427d801e2d6a13dc00f16f109d60078b7484e7003c55d4271801e2b1a137c00f150909b60078ab484bf003c5e7425d801e2c5212dc00f180d09660078ba884a7003c57a424b801e2fb2123c00f16d9090e0078b90847f003c5ff423b801e302a11bc00f180508ae0078be08447003c564421d801e2f9a10bc00f1765084e0078c0e841f003c6124205801e2b8a101c00f169507fe0078b2283eb003c59641e1801e287a0efc00f167d07560078a9e83a7003c5b141d1801e29720e6c00f166d010602096bd04760c842088413057a00aa0e5c6ab0d624d7a0e4c3e307ca0f620dcc72b23ed06d60059438835b47a49ca855082e31f3c3e987af0e9a2ddc0b8847f02e615420d5d52729fe15420d1c00d0016005c0a093f52429064e30a96a32ae5060e0548a2a8303002c09b818482cf00340a04083801e19a412c82df0bd60a4c06a8061054e4fa404192772b2e440440281670fb215840c882d906dd05561808a7a8283003c0e840e9801e041c5ca40bd854e02f2072d1750ddd03760f6875481a31884166404b8096202a04ac34f06ae16b2029c64d00a501e634281d48097025414c85ef0c120624a2a868906a220fc41d819d0ec21f8c38d91f307c6122c06e832b00f230ec369890103fe109c17182e1009502560c480dd0bde0a643448351033a1824a2a883f0fc647cc1f188430f1e1d8419580790da624041c8820303fe0b8c17080d10e4a1cbc3a8809501d1037600782c080f30a642f786090d860cd448094550d120d44171883f26821d843f186390da655f48f980cd0f4601e4235404b8e4a108411140498cfe0552007c049001e012c19d80dc80d33dec0a78f10801f012495b800f0092012c8e581410aa1003e02480e500d2003c33b82f302c60afc56f4163a16e42b42138d6481cb0d64034c6750092587c33b800f00961b8c25d80dd01ca01a403783d107e60fbc0d682ad0aa201842ae83c102820814152400faa8a19bc024804b001d019e03780670941041615385cd00c1037e1ba82a705f5012638a800b0092041406f84dc82ab16340c940df820a0124005800d15ee037c0058649001a0124572411b874a11fca0e87dd0b65041606f804900161c54b0f8337009645542f380f7001a0ad466984bb101a307416f83a50cae2cd448c8c2681fb28bc0838a5e81ef2b940838b2481bf1c541f540498e2a0facb0f804901be247c51540dfac3e0124405871501be0d5c07b40df81fa012440580df0cfa0d5c17f946481fb0cf4b0f804901fa002c13a40fd866e0124b0f8a0e81ef504c0c188b88093041419b810501fa03dc00581550cf254bc0c0866b015a09f43ff811b229e0d0c9bf883b242213540568197066204a40b18048832f041c5f4418182ca06220b1c3ff02c505960838bf282c75ad4406415581fa050e0568119820e2c7a082c0fd01ee2bc407e81190cf245fc07b8b5705ca0d44082939d16aa19ac10c871524421ffc26a923927ea246208cc0f701fa1b749f18af0820b03dc5d780fd81fa0b941a888b9001a041c58d40fd86ae03f207bc00b0c920d2c07b80fd8532504c0c440f78016192405640e9832e088a06ac00b0e2d033e311926d0029030e0b6865b1f8102fe2d386952d5d02f607c806080471854143400b8e261c440058023180202b41a79311010b1a0c17282b10cd20c9c2da934b10221dc43c5881b05ba0ba41c6838f2a6e074c06789891431020e2cb818880471c4400580850d8e00340418ae3116e19a419385eb27ca0d241818831105e) (q (ReplayFast.packedGroup 6 0xda441d871b24b62bfa04bc0f7008a025c050852123f10286aba86870d122b5a040c08101420cac01b80050306041c17340a18102011404b809b8a1e0de4569409795b2041c58c4081808a00dc19583230102025c3c9815b19a60bb407080b502761bb40c34081806e0c8c0408793026601143678c2d0e760bb404d867909ce12ec2998257076218940c3887d0299026e02280370656025e0cd800d14c6143c5214081806e0b1c01b8215041600dc15a83232771011601b832300e900de1938323045a020405e8045095619e43d584c1283e535c1bf9415001a025c8b585370a7214d461a814d2b6202849e18037011e0ef40778095173e0df47c44045845a0c9c022800d17550116060822d017a00341938323175e2e9433686870a3212944138329014a4ebc0a58b9f025201142ab409782f213a40a6880d0136025a060c22d001a02041938bb4816b152c358854e812f12b425783c500750206193808101720ca2040c0bd016a08b419383230c02029404b93af06c6054c5cf8ba501822eac0408c008183054c36586790d2221c40a54081864e1b2c1168679064602040a58b550d2a21c205ec0b506560c9c51a40b9800602a205ac00d045902a61b78026813b096c04e8ba70152302405a8591180102d65708a5b01720ce405a40b9813a2e9c193825a806302745d3825b064e00c460040b380160612054c00b013a2e9c12d832700122b8419c8a5b01662dca04ec0591812096c04e8ae1065e02a419580b581aa0022054c12717d6096c52d9561000a2fd40948295022d027607885b70ef902161b680268107002c20f40278016009c22b80b90c46555c0418c01015a0d3c0838237010a2e92041c00b004e027422b4027804e02a404180af832e02b2013c0a9004e0be4005927d015202bc5ed8aa7173e0d7c05a818b015902d62c292bb2e5102be17c800b24fa02a405a8401015e0dd4558937701fd02be17c800b24fa02a405780bd16aa2e943d8858501024aec60040bd86be04b470a84591e3902d611582370446083c10b8401077e458407f40a980b2002c00b82f9035a4fd4383822708ca04f40bd813b02ce029e067830e8107002c29687090e16195c951406b8cc60af4114802a80cf130c0e480c72259016601380170092002c90a91db00b2019c002806b2d3a4ad49fc406b8016009c024921500c20a4c0068a7b020e2a0202cc0270092002c90a805900cf0a9c030800d02dd016601380170092002c90a91db000a0ccc02c80670aa1016600580270666005c02491db242a01640d6817b0a7a01ac0538061053a02a412694232d5e02fc1aa85110f7615ec72080832275029e024800b00b205ec03587070a7a009c00b91db242a06b49f481e724ee548415581cf03da0b6405380a9827648e499340a795c21b640928e41228244ec8a2808382260302035c3330b921c0c8b1813b019e1afa02cc027002e0124005921523b615341488231016a02a2013c059004e0124005921523b60604056819712162fec5588bcb0aaa184c0db8365080202bc0418a59000a01ac08b408383fa0bd4135406b8092002c8ed890b242a016405680a714b2066c08c405980d6002c024921524fa020c184833301d60164021890b017903ae056800b23b6186c36581952a7e1fa433880b5820e02f2041c06b001602b402492c5242a476c041884900b202d429c817b02f212ec99b86650ed1016639082f303d2015c02c40b58016010c15f96ac8107002c96291db0c36578c2c1819507da4cdca9f84bb097e136c29c93dd011501ae005861b009248548ed832f10a254fc0ca94230e750166005861b23b61b2cb478671257613ac390946b03ee02ac61a817900d601640e280b4804f01240059215043e020c024800b242a476c075811f025206040028027020e091a013c525028e088c13981d50c161294200848309fe009c3e7836704e1051e4858343002e051c14f827a828f02bc292800b094a10040b884fe81070124005921523b6047c22c8083030208dc125825f002e051c00282e0828f09b411b8293015e0a9c0e88c4b0bde171a08fc0490016485408f9327043d047e07580830092002c15a830909ce194c35c86b528d605e40a340eb8092002c90a91db047e005c0d68465001601248ed921524fa08fc00b81ad0e0e176497c808301d6047c9bc82a7050a0e7208fc6530d721ad4b89932c81d7012400587070bb24be438485d70b92476c29e813d0276110c18c841d0d7202ac35a40838092002c90a91db01d61c1c11f85d9002e4be40d682f30516020a075c049001648548ed826701d6154410f80050666019e5fb80672d3a047a075c23f0016012413382cf0e0a14f48ed9215272a05ec0c080eb03ce0184149826d020e0a1a075c24f00c20adc159824902aa03ac1498270849309b412d824904e9093e10f952127d20aac1e681ed05b20a2c8588e03268a093c12f42cf8092002c90a91db0e06087c148c005066600f4b4e854884cf005c11fc0ad020e08da024c0490cae192c485801709790556083824281730be4005865902aa188c9c0823f04ce02e48f84267a9fe4c74168423f82aa1a44b1382f282ab055432c9379054d0556005823f05a2196417c82cf0d22021c9bc806101060c040aa8291030508fe32c82f9059e1a4417980870016089a095d09302ae) (ReplayFast.packedGroup 6 0xdca023c1db02da05a4703404583e216aa019c691002e5a32017c219028201640178357069e2b92017c219053201842d4913f02820164118802f0036424c13b92810066380a017c21904620a64030814100b216a489f80470266032c940813f027a3e4c6b980b1044e01140bb802f01b208f4b18958f2936549c0ac901500a23f940dd817f2805032e04282050193041c0ff4047828216a489f8047103e4c5cac580e309f9011e08a8047047a13f2063d6a50de1030e02c80d502cd030630080a50f9502f601b834b037d02be006800e815b006c16f8042809f0964083827c8037006c027876f012302b400b800e809f006c05787a1004e0d0c14580b300b202f40278091001d02f6b0c8ae0803702f400d800e817b56242948521096e45ac3b7401bab120a2c0598037003502d619182d4816719a4570403f88de00fa057c037051501e62f48078815b002c15440418cb20102054c03725a5007e0b6801e814710c40e140a18cd20b0204dc1370341023e36580d081031ba40784077806e0eb2035c0371875013601b93e48083197416240138d960132007c013001e028a009c1430136020411f82b5065e334c04793bf00125c240c8805900ee12ec60e8831074a1f94217400f801e0d2458f809b008208fc02788290025003e020812d013608fc1a480a10016002419c800f00d608049aa881324e620d49f286d5180218ec0e3962317ad028604d8081008213cc03b8595076a20a2049c0370325020605680410a4208fc01b836910761c6c974816480ef08fc9748c1c80d74ca411f4041815e3004056823f00822fa403585b5175501ae0208be9047e02bc60080ad006e02a441788290fb64564040805918210106049818105fa123411f80af180219a4056813700ea03cc020832306860284414915900d601da049c0ad0126041c0578c01015a2e940d78c04812702bc60080ad047e002c01389c906de0aa404982c2815f02bc48584e7282a2c7a054c23f25d23032050c6d1047d026e01b823e812f0ad4165407f855e0874292823a807300e42a4402b831e00aa039c27f063901aeb50937f18010196065874e807f0aec035403da1fe05a471f403982f601cc04d8545012e002401e803f007214e42a1812300fe0bdc050806509de51fa050c10104f201841c190ff072a148415b8327175501fe04d817b007a025c01f80390a7215142a1812301420e0c87f807f030e24dc0fb9563072a02342ca407fa1fe01bc1fc807f072a1652050c0390246026c04b84e500cb081c0bd8187126e01943d4409b807a00fc1b9403d812e00e429c803d01c601ce03984ef29a9025e2738823007100fe04b80390a72151401f81f303de544c98287050cb24efc17940978072151429c80590672236c1794039807207bc01f403989ce0bcc9b581cf0a8615140cc8039068614e416f84d503f200341b980ad18024b1493d8c230cb2195c04788d111e6141c1918097042e0ea451a4097812e4d2c1094097825a2dac04b92730a3620d452c8531046d025e7938f351c92348c06688d6807f13940c34039824600e407181f300ae566201cc039004e14e42a28543007e3f9475590ff012e06649b5839501920a6c2ca409780c2076487a80d30d66235c880403f804e02549c680968073570c01385390a8a00e403090ff060e149c07c4039ab86009c2a2803f013604f409d80388137009c1c190fb012f139c179403f807e060a043c21b1359021601b8008810319a490d84cb06d1017609e94ca808b030c470403f869a0d445054003808a000c01f851525ea1b7a01fc03f0007011400180fc808b01140184049865e0022022c00f01fa148401fc80b06ae00dc33692e9082a20a447b8a588063298c0068a16801f003c0248045004e002c01f818306de00c42fb850f00ba040a007c085008a002c0018037001d0126022800b000600dc0248085001f0a9c00780608093002c02184e72576079428a8045004e0d0c01f803702ce28d40ae8a42808b002c02284030a5e06d48ed849700925a2c32583a0808b002c01f80370102021c004800b0089021e52c880b0aa619b40c18297010d0206040803f149e30043348a59005a021e02c8a348103002c04081a3051102062f58027068600fc01b93e510520204524804f00b228c2040c00b007e042402c81a301bd01262979330808b016400682c8807f00fc001c1810152188c0c0852d00165b7c05981292d96060c97d80030063045c52285b50651000e0c180370bee000caf79273106a4f940838030807f00fc005814100924854082403f801a298a01bc0370656011404080fc806f011401f832b006e2b841ab880b1182286a01bc037012e04cc022803f06460ad40438cd3011e0534a7082cd01aa154204bc6e9007e00dc04b879315c1025e195804503061ba401b879305ca0d44022832b143622e44054045806e001405080450136025c01f80a115c201148b282f301aa1e8485b4045812e01140508ad906a200fc5708b2711822ca2050c19b006d025e01f80d5006e0204002819b008a0b5c01f8b092b120bcc1c3408180b200da01fc03700b2011401b832b0102025c00684e7033606c40c18a6314ea29640948351007d025e0408045006e0cac04b8005142e288450d83570a425a8441d871b0f21025e0408045012e2bf4584852115a6)))) (q (q (ReplayFast.packedGroup 6 0xb602c80f6801300bc0044029805203a2015c515000e0ab2014c0110043041c00681fe8037008400d837916c9008e34182e50cd200dc1588345102216d49a587710f16206c16e838f2a6e075c0bb895480430de4008401b801e008400d802306ae006c01b8415004b14540034021803600dc1ab8025177619b4010402586ae006c01b8521082a008e00687de8043540c5af401b86f2074a000c2a50422009418c86c900420bcc00d8001004630dc179800101aa022a012c2a50d920084179801b0002008c18a80d50255008e18d831d02924f0c9d8826100fa00fc1c44001854a0bcc00d802100020c6c039831d01aa09dc44d8fdd1d3a402404380608003035401094ff08920bcc00d813b0f720a94097813302f202d406b90b71d3a0434011806f039e000429e8497016242ea000cd65216e058c8568001019a426cac883e307aa42f4851943511aa0e6c01540239aca11240bc8187033e59f41e88163215a08d4030848f252e0192010c0590549007e01b8204802f02cc36a4007801e024400b800722d60234010964701aa007c0798137013601d40b0807f005e000a00fc007002e03548b5808d0042591c00f809106e5005e4d9808d004601d40038025020200842588029002e07aa014c02300ea001c8b5808d0042591c2a38373003d00960118075000e45ac04680212c8e0dcc023402380ba001a00fc03d02da05ac70a4007800e45ac0468021016e036c00cc54f0a96139c06a400782be10b409b8051000d005e0e580388023004400c800e8023007c007800b0bd60044334804d106a005c3c7802302e6020c2a680af05e6006c03481ab2d59008e007800b010a00dc0138343071e244c05683390005007e007800d001e002c02c81c7004e0dbc0a08013802e002c34892bb008602ac0fb80128033003410240118016030c008803700120ce457040158016059a003c01f000e1952008c243020e0272003c15709bd001600c8005074a4b8a002c01100460a3c0038323000a00b42f480150b0a04d41298203069622f40ce88050c6e1f642af40158032008c01282a10546015c0088007002a0014338860105b61ad49d780290a8e038429d81a7014619344268241012a211c32a40298046004400380150032009415082a300ae19c49d786bb05b608e41918005005a0294300821926a2110420483fb076203ec02a82570dea051461a810b0a9605f4393812900ce145498e81a509a600a412982030c8607d2012c0190066139c01240338022008c14780070646001401680a50c021614122935107f657344778032804b006401180150ce2159435d4011800e008c117828f002a0c8c0028019005a19c43008219002e023c01293e909760e9400885e9006a18bc4028803100247bc8b6871b0ece4ba4129826f04ba07fc01d864125b65a7c0de40358b0a161c35d828d03be2d5454182df068e02a2019c5e90aa604d4317825304de043c40040298be204d40ee928c804b001c011822f011e006400a82a10016004e311885b002e19c4300803300260bc40bc80528047008c00a8007064600b42f48019014a180401a82070382187c12881a9032210940148021004a1c9c2be806d0b0a01041d285f10ac61f64402884b0d960dec47c8202808302240ca4035804600540038323003200b40528601006a109411980410112241c222404183220e942f8826f00761614aca818d0baa01c201dc5e90ac61f74acb40358ce2029401a4023803219c40528023006b167c04f803b09ce12f2011c0a50082006495d80050032001c00a8035014a01040c88323005a19c427386bb02424ebc25d8145074a04a42f8825303ea080c011825c808307c43fd9469008a016c1fb8440806b12ac8bc81310082179200ac01909ce4fd2003c01909ce4fd400c8671014202940038015018a4fcc0f683b101ce00d40bc814c800f180402f84ab22f24c8c132800680bf0064338800501420a3c02f802d014a01e457681f5165e0c9c03b83c7069620d4094878f074e052203cc005003219c4016805f01420a3c9d78283014a180403c80a715ee024c57440a7a75e006402f822102122c5a03cc5e904a6080c0d9825d06961474200922b00f220fc0ef87e32c9618bc0fd858504aa0b4c2be40a1814a18cc104820d27fa095c2a1814c80bf19c40528691002e0284060824d00be07bc35d40a18142005c34886cb000a19c4052860101c6029c0a5935f10e1028600b85730d221b2c0028671014a18040a480f501da098c12a93bb01ba00842f28138805b006433884e7005a4d7c593402da75e2c340e6800502122bba00cc00515c2028400c81cd15de02f459c89c9275e2c6c593802d1619006657080a1000a165c2f480bf019600640c885610fb220140678ae101aa002413c872d1181033e00280a50c024da406a828f001222f413c40bf8bd22b842cb80a1014a0c8c067856f0ac20e940c8844102a211fc14785b3100a200c3ed871b017d033e19185e90b2e1f643f2882f104202fe36a9537040900662f48ae10b2e028405286010196064416985610fb2201400c847f26a21104ae68311294a0a3caf195a92bea2c3a00ccae10b2e17a40c885610fb220141698281003216cc302860d051e02fcb1295e31505032e2cb80a5049a49ac134828f023502c61568081023a143c16b40518016) (ReplayFast.packedGroup 4 0x660068003002100560038075001618241ab86e9000600ac37888430f1e031c2c2800900020a640b9839107260b7cb04831b02660894008c0c9003d002600082990006001c00583570c12035403080090b520c8cacc81b9107e210c3f1878f23e6004423f855080030a64001800700160d5c30486e909ce035410f8061001216a4191802b0de25664421878f00220034000828b2d5900460b9967d072607b404b828a801301240044003802a11240058003002200dc14c85eb06ae1824006916b0102105406388fd0c6e078c072801d11922c640ba817707c61ce4ac8401580161ba400a853300060a642f5800b002a02041ab8037082a18dc00e847f01ca05cc00c401580160d5c0128037082a19b40254013ac56006a008c03705320d5c0df85eb0c12490c2938687107e031c47e801d01ca1d840f1811107c605dc3699253020e0baa003c00b0c12001c008858b00050046005860906ae00448b582af0de2210c3c7883b22da20fc3f18761000e026400681e0800f013c006800b006e0d5c00880070a2a0b8c20a401180160d5c00682a50022094c17180810829004600885bf006100461ab860900f5002e00680f7005a005401485eb0022002c013809102820dbc002801b0176233c0118ae1038e004a00ac0f7005a02e400d80050029)) (q (ReplayFast.packedGroup 3 0x1c6c01b85eb002e139c2b84003801a008410240018002060c001810703a10006005860906ae1ba4001802b0de220fc3f191f308fe210c3c78761018e161400480010532001c0088323065e23f4369839105be05cca08854b002a45ac9ac801304b90056005817702ea18241ab80c703c61bc441f87e323e60f8c37481f50a661124ac8814f00390046006800b0dd2000c01582990c120d5c00a82df002223f200ac00b0dd2001c03a80010c120d5c001802b0de220fc3f191f308fe00542a5853308920a6400480c70b0a0f8c421878f0ec2582418d81290f9a006447e86d30722078c0bb800d03ea564400ec06303fd) (q (ReplayFast.packedGroup 1 0x60068001000a002c001801b0e722b64003c003006e0004005835728aa540c41d866d0e3601ac003800d000a0ae2003c00d0956002c00194551076) (ReplayFast.packedGroup 0 0x78001004a002c1ab8003006e105433680070311)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33401 : (runProg 6 (evenMask 217) (s33401,get4 s33401 0) p33401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h26 h32 h64 h74 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s33401 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R Z7577 u64 64),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),Z5062,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),(R (R Z5811 u107 107) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),Z6990,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4184,Z7691,(R u65 Z207 65)⟩,⟨Z1175,(R (R Z5199 u26 26) u107 107),Z1175,Z1175⟩,⟨Z2031,Z6294,Z2031,Z2031⟩,⟨(R u57 Z3002 57),(R Z7109 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 (R u11 Z500 11) 15),(R Z4338 u91 91),(R Z7796 u64 64),(R u15 (R u11 Z500 11) 15)⟩,⟨Z1470,(R Z5358 u26 26),Z1470,Z1470⟩,⟨Z2334,Z6728,Z2334,Z2334⟩,⟨Z3256,Z7340,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z823 1),(R Z4592 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1612 32),(R (R Z5496 u91 91) u114 114),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,(R Z6868 u64 64),Z2663,Z2663⟩,⟨Z3594,Z7447,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z7625,(R u65 Z29 65)⟩,⟨Z1093,(R Z5087 u26 26),Z1093,Z1093⟩,⟨Z1933,(R Z5862 u114 114),Z1933,Z1933⟩,⟨(R u117 Z2846 117),Z7019,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4232 u114 114),Z7715,(R u78 Z268 78)⟩,⟨Z1209,(R Z5259 u107 107),Z1209,Z1209⟩,⟨(R Z2079 u120 120),Z6406,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3083,(R Z7131 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z589 68),(R Z4388 u107 107),(R Z7826 u64 64),(R u68 Z589 68)⟩,⟨Z1499,(R (R Z5387 u26 26) u107 107),Z1499,Z1499⟩,⟨(R u15 Z2417 15),Z6767,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3341,Z7380,Z3341,Z3341⟩⟩,⟨⟨Z895,(R Z4626 u114 114),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5551 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,(R Z6895 u74 74),Z2684,Z2684⟩,⟨Z3651,Z7469,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,Z7650,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,Z5133,Z1117,Z1117⟩,⟨(R Z1972 u110 110),(R Z6030 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2921 57),(R Z7036 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4266 u26 26),Z7738,(R u4 Z335 4)⟩,⟨Z1315,(R Z5300 u114 114),Z1315,Z1315⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6510,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7164 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4478 u107 107),(R Z7848 u64 64),(R u78 Z692 78)⟩,⟨(R Z1548 u96 96),(R (R Z5412 u26 26) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2497 112),Z6816,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3415,Z7403,Z3415,Z3415⟩⟩,⟨⟨Z950,(R Z4685 u114 114),Z950,Z950⟩,⟨(R Z1790 u3 3),(R (R Z5694 u114 114) u120 120),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u53 Z2729 53),Z6936,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3726,(R Z7487 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4136,Z7670,(R u68 Z166 68)⟩,⟨Z1137,Z5167,Z1137,Z1137⟩,⟨Z2008,(R Z6114 u74 74),Z2008,Z2008⟩,⟨(R u121 Z2943 121),(R Z7077 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4297 u26 26) u120 120),(R Z7762 u64 64),(R u68 Z373 68)⟩,⟨(R u32 Z1399 32),(R (R Z5324 u26 26) u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2266 u42 42),Z6647,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3206,(R Z7303 u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u15 (R u11 Z716 11) 15),Z4524,(R u15 (R u11 Z716 11) 15),(R u15 (R u11 Z716 11) 15)⟩,⟨Z1568,(R (R Z5450 u91 91) u120 120),Z1568,Z1568⟩,⟨Z2582,Z6836,Z2582,Z2582⟩,⟨Z3531,Z7429,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z989 4),(R Z4714 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5748 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z6965,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3776,Z7533,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7587 u64 64),(R u1 Z13 1)⟩,⟨(R u117 Z1056 117),Z5071,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5815 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6999,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4192 u26 26),Z7698,(R u65 Z214 65)⟩,⟨Z1179,(R Z5211 u91 91),Z1179,Z1179⟩,⟨Z2042,Z6310,Z2042,Z2042⟩,⟨(R u57 Z3012 57),(R Z7113 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),(R Z4352 u91 91),(R Z7807 u64 64),(R u11 (R Z517 u3 3) 11)⟩,⟨Z1474,(R Z5362 u26 26),Z1474,Z1474⟩,⟨(R Z2345 u110 110),(R Z6734 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3260,Z7347,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4605 u107 107) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1620 32),(R Z5501 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2668,(R Z6873 u64 64),Z2668,Z2668⟩,⟨Z3614,Z7454,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R (R Z7629 u64 64) u110 110),(R u65 Z33 65)⟩,⟨Z1101,(R (R Z5096 u91 91) u114 114),Z1101,Z1101⟩,⟨Z1942,Z5866,Z1942,Z1942⟩,⟨Z2872,(R Z7023 u110 110),Z2872,Z2872⟩⟩,⟨⟨Z281,(R Z4240 u120 120),Z7720,Z281⟩,⟨(R (R Z1232 u96 96) u120 120),Z5265,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z6450,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3089,(R Z7143 u74 74),Z3089,Z3089⟩⟩,⟨⟨Z599,(R Z4398 u114 114),(R Z7832 u64 64),Z599⟩,⟨Z1509,(R (R Z5393 u26 26) u120 120),Z1509,Z1509⟩,⟨(R u15 Z2421 15),Z6781,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,Z7386,Z3355,Z3355⟩⟩,⟨⟨(R Z914 u114 114),Z4640,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1736 u42 42),(R Z5557 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2714 u114 114) u120 120),(R (R Z6900 u64 64) u74 74),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3675,Z7474,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3950 u114 114),Z7654,(R u4 Z153 4)⟩,⟨Z1121,(R Z5139 u107 107),Z1121,Z1121⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R Z7065 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4277 u26 26) u107 107),Z7745,(R u4 Z345 4)⟩,⟨(R Z1335 u74 74),(R Z5308 u120 120),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2194,Z6534,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4490 u114 114),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5416 u26 26),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6821,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3422,Z7411,Z3422,Z3422⟩⟩,⟨⟨(R Z967 u91 91),(R Z4690 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1814,(R Z5720 u107 107),Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,Z7502,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4156 u107 107),(R Z7674 u110 110),(R u68 Z170 68)⟩,⟨Z1154,Z5171,Z1154,Z1154⟩,⟨Z2013,(R Z6130 u74 74),Z2013,Z2013⟩,⟨(R u57 Z2947 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z384,(R Z4302 u26 26),(R Z7767 u64 64),Z384⟩,⟨(R u32 Z1413 32),(R Z5329 u26 26),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6690 u110 110),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3211,Z7308,Z3211,Z3211⟩⟩,⟨⟨(R u15 (R u11 Z722 11) 15),Z4536,(R u15 (R u11 Z722 11) 15),(R u15 (R u11 Z722 11) 15)⟩,⟨(R u15 Z1572 15),(R Z5456 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2623,Z6846,Z2623,Z2623⟩,⟨Z3538,(R Z7433 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z1004 68),Z4721,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R (R Z5792 u107 107) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z6973,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3783,Z7552,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,Z7599,(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z5076 u26 26),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5834 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),Z7004,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,Z4200,Z7703,Z228⟩,⟨(R u32 Z1184 32),(R Z5219 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2053,Z6330,Z2053,Z2053⟩,⟨(R u121 Z3026 121),(R (R Z7117 u64 64) u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),(R Z4360 u91 91),(R Z7817 u64 64),(R u11 (R u4 Z554 4) 11)⟩,⟨Z1481,(R (R Z5369 u26 26) u120 120),Z1481,Z1481⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6738 u74 74),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u112 Z3293 112),(R Z7352 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z864,(R Z4612 u107 107),Z864,Z864⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5506 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2673,Z6881,Z2673,Z2673⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,Z7637,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z5104,Z1105,Z1105⟩,⟨Z1951,(R Z5958 u74 74),Z1951,Z1951⟩,⟨(R Z2883 u64 64),Z7028,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z304 u3 3),Z4248,(R Z7726 u64 64),(R Z304 u3 3)⟩,⟨(R u57 Z1248 57),(R (R Z5281 u107 107) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3097,(R Z7153 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u78 Z632 78),(R Z4408 u120 120),(R Z7837 u110 110),(R u78 Z632 78)⟩,⟨Z1533,(R (R Z5403 u26 26) u114 114),Z1533,Z1533⟩,⟨Z2441,Z6788,Z2441,Z2441⟩,⟨Z3375,(R Z7392 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z924,Z4646,Z924,Z924⟩,⟨(R u106 Z1749 106),(R Z5574 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6924,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3686,(R Z7478 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4122,Z7658,(R u4 Z157 4)⟩,⟨Z1125,Z5145,Z1125,Z1125⟩,⟨Z1986,Z6075,Z1986,Z1986⟩,⟨(R u121 Z2933 121),(R Z7069 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4282 u26 26),Z7752,(R u4 Z352 4)⟩,⟨(R Z1339 u74 74),(R (R Z5313 u26 26) u91 91),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u11 Z2207 11),Z6562,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3158,Z7295,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z707 15),Z4502,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1560 32),(R Z5423 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6825 u110 110),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3489,Z7421,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z973 4),Z4697,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z5724 u107 107),Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z6944,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3739,Z7510,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4165 u114 114),Z7679,(R u68 Z174 68)⟩,⟨Z1160,Z5184,Z1160,Z1160⟩,⟨Z2022,(R (R Z6154 u74 74) u110 110),Z2022,Z2022⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7089 u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R Z4312 u26 26),Z7782,(R u11 (R u1 Z398 1) 11)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5336 u26 26) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2287 112),(R Z6710 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3235 u64 64),Z7330,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4544,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5477 u91 91) u107 107) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2645,Z6854,Z2645,Z2645⟩,⟨Z3574,Z7438,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1012 68),Z4728,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R (R Z5802 u107 107) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6979,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,(R (R Z7563 u64 64) u110 110),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7617 u64 64),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5082 u26 26) u114 114),Z1076,Z1076⟩,⟨Z1925,(R Z5855 u114 114),Z1925,Z1925⟩,⟨(R u53 Z2822 53),Z7014,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4220 u107 107),Z7710,(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),Z5233,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2061 112),(R Z6346 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3072,(R Z7125 u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),(R Z4366 u91 91),Z7821,(R u4 Z561 4)⟩,⟨Z1495,(R (R Z5382 u26 26) u107 107),Z1495,Z1495⟩,⟨Z2413,(R Z6743 u74 74),Z2413,Z2413⟩,⟨Z3317,Z7367,Z3317,Z3317⟩⟩,⟨⟨(R Z889 u26 26),(R Z4617 u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1680,(R Z5533 u107 107),Z1680,Z1680⟩,⟨Z2678,(R Z6886 u74 74),Z2678,Z2678⟩,⟨Z3637,(R Z7464 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R Z7642 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,Z5113,Z1113,Z1113⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R u57 Z2916 57),(R Z7032 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z330,(R (R Z4254 u26 26) u91 91),Z7730,Z330⟩,⟨(R u121 Z1271 121),Z5289,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6491 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3101,(R Z7158 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z651 u79 79),Z4416,(R Z7841 u64 64),(R Z651 u79 79)⟩,⟨(R u78 Z1543 78),(R (R Z5407 u26 26) u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2487 112),(R Z6792 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3382,(R Z7397 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4680 u114 114) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1773,(R (R Z5676 u107 107) u120 120),Z1773,Z1773⟩,⟨(R u53 Z2724 53),Z6930,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R Z7483 u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4129 u91 91),Z7664,(R u68 Z162 68)⟩,⟨Z1129,(R (R Z5161 u107 107) u120 120),Z1129,Z1129⟩,⟨Z2002,(R Z6098 u64 64),Z2002,Z2002⟩,⟨(R u121 Z2938 121),(R Z7073 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4292 u26 26) u114 114),Z7757,(R u68 Z366 68)⟩,⟨(R u11 Z1353 11),(R (R Z5319 u26 26) u91 91),(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨Z2252,Z6630,Z2252,Z2252⟩,⟨(R Z3182 u64 64),Z7299,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z712 11) 15),Z4512,(R u15 (R u11 Z712 11) 15),(R u15 (R u11 Z712 11) 15)⟩,⟨Z1564,(R Z5428 u91 91),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6829,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7425,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z982 4),Z4704,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5741 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6957,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3749,Z7519,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4174 u120 120),(R (R Z7684 u64 64) u110 110),(R u1 Z181 1)⟩,⟨Z1164,Z5191,Z1164,Z1164⟩,⟨Z2027,Z6234,Z2027,Z2027⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7105 u74 74),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4326 u91 91),Z7789,(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5352 u26 26),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2318,Z6719,Z2318,Z2318⟩,⟨Z3244,Z7335,Z3244,Z3244⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4549,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1607 32),(R Z5486 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2659,Z6863,Z2659,Z2659⟩,⟨Z3586,Z7442,Z3586,Z3586⟩⟩,⟨⟨Z1018,(R Z5057 u26 26),Z1018,Z1018⟩,⟨(R u68 Z1864 68),(R (R Z5806 u107 107) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z6985,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3803,Z7568,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z7579,(R u1 Z6 1)⟩,⟨(R u53 Z1033 53),(R Z5064 u107 107),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1900 117),(R (R Z5812 u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6991 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4185,Z7694,(R u65 Z208 65)⟩,⟨Z1176,(R Z5203 u26 26),Z1176,Z1176⟩,⟨Z2033,Z6298,Z2033,Z2033⟩,⟨(R u57 Z3003 57),(R Z7110 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 (R u11 Z505 11) 15),(R Z4340 u91 91),Z7801,(R u15 (R u11 Z505 11) 15)⟩,⟨Z1471,(R (R Z5359 u26 26) u120 120),Z1471,Z1471⟩,⟨Z2336,Z6729,Z2336,Z2336⟩,⟨Z3257,Z7341,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4598 u107 107) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1614 32),(R (R Z5498 u91 91) u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z6869,Z2665,Z2665⟩,⟨Z3595,Z7450,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7626 u64 64),(R u65 Z30 65)⟩,⟨Z1097,(R Z5090 u91 91),Z1097,Z1097⟩,⟨Z1935,(R Z5863 u120 120),Z1935,Z1935⟩,⟨(R u117 Z2847 117),Z7020,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4234,(R Z7717 u64 64),(R u78 Z269 78)⟩,⟨Z1211,(R Z5262 u114 114),Z1211,Z1211⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z3086,(R Z7135 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z590 68),Z4389,(R Z7827 u110 110),(R u68 Z590 68)⟩,⟨Z1500,(R (R Z5388 u26 26) u107 107),Z1500,Z1500⟩,⟨Z2418,Z6776,Z2418,Z2418⟩,⟨Z3351,(R Z7382 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z901,(R Z4634 u120 120),Z901,Z901⟩,⟨Z1706,(R Z5554 u107 107),Z1706,Z1706⟩,⟨Z2700,(R Z6896 u74 74),Z2700,Z2700⟩,⟨Z3671,Z7471,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3886,(R Z7651 u64 64),(R u4 Z150 4)⟩,⟨Z1118,(R Z5134 u120 120),Z1118,Z1118⟩,⟨(R Z1974 u110 110),Z6038,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7053 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4268 u26 26),Z7739,(R u4 Z339 4)⟩,⟨Z1316,(R Z5303 u120 120),Z1316,Z1316⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6512,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7165 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4482,(R (R Z7850 u64 64) u110 110),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1553,(R (R Z5413 u26 26) u120 120),Z1553,Z1553⟩,⟨(R u112 Z2498 112),Z6818,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3417,Z7405,Z3417,Z3417⟩⟩,⟨⟨Z956,(R Z4686 u114 114),Z956,Z956⟩,⟨Z1794,(R Z5695 u114 114),Z1794,Z1794⟩,⟨(R u53 Z2732 53),Z6937,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3727,(R Z7488 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4141,Z7671,(R u68 Z167 68)⟩,⟨Z1146,(R Z5168 u120 120),Z1146,Z1146⟩,⟨Z2009,(R Z6118 u74 74),Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R (R Z7078 u74 74) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4298 u26 26) u120 120),(R Z7763 u110 110),(R u68 Z377 68)⟩,⟨(R u32 Z1400 32),(R (R Z5325 u26 26) u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6650 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3207 u110 110),Z7304,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 (R u11 Z717 11) 15),(R Z4529 u114 114),(R u15 (R u11 Z717 11) 15),(R u15 (R u11 Z717 11) 15)⟩,⟨(R u15 Z1569 15),(R Z5452 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2583,Z6837,Z2583,Z2583⟩,⟨Z3533,(R Z7430 u110 110),Z3533,Z3533⟩⟩,⟨⟨(R u4 Z990 4),(R Z4716 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5749 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z6968,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,Z7537,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,Z7595,(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),Z5072,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z5816 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z7000 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4194 u91 91),Z7699,(R u65 Z218 65)⟩,⟨Z1180,(R (R Z5213 u91 91) u107 107),Z1180,Z1180⟩,⟨Z2046,Z6314,Z2046,Z2046⟩,⟨(R u57 Z3013 57),(R (R Z7114 u74 74) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,(R (R Z4353 u91 91) u120 120),Z7810,Z546⟩,⟨Z1475,(R Z5365 u26 26),Z1475,Z1475⟩,⟨(R Z2346 u110 110),(R Z6735 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3261,(R Z7349 u110 110),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4606 u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1623 32),(R (R Z5503 u91 91) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2670,Z6876,Z2670,Z2670⟩,⟨Z3615,Z7455,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7632 u64 64),(R u65 Z34 65)⟩,⟨Z1102,(R (R Z5098 u91 91) u120 120),Z1102,Z1102⟩,⟨Z1945,(R Z5869 u120 120),Z1945,Z1945⟩,⟨Z2878,Z7024,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z290 15),Z4242,Z7721,(R u15 Z290 15)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5266,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6453,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3091,(R (R Z7144 u64 64) u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z614 15),Z4402,Z7834,(R u15 Z614 15)⟩,⟨(R u32 Z1515 32),(R Z5394 u26 26),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2429 112),Z6782,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,(R Z7387 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z915 u114 114),Z4641,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1738 u42 42),(R Z5562 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6917,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3677,(R Z7475 u110 110),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3954,Z7655,(R u4 Z154 4)⟩,⟨Z1122,(R Z5142 u114 114),Z1122,Z1122⟩,⟨Z1981,Z6053,Z1981,Z1981⟩,⟨(R u121 Z2930 121),(R Z7066 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4278 u26 26) u107 107),(R Z7747 u64 64),(R u4 Z346 4)⟩,⟨Z1336,(R Z5309 u120 120),Z1336,Z1336⟩,⟨(R u11 Z2196 11),Z6542,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7170 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4497 u120 120),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u32 Z1557 32),(R Z5417 u26 26),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6822,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3424,Z7412,Z3424,Z3424⟩⟩,⟨⟨(R Z968 u91 91),(R Z4692 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1815 u107 107),(R (R Z5721 u107 107) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2738 117),Z6941,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3735,Z7503,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4157,Z7675,(R u68 Z171 68)⟩,⟨Z1155,(R Z5178 u114 114),Z1155,Z1155⟩,⟨Z2016,(R Z6134 u74 74),Z2016,Z2016⟩,⟨(R u57 Z2948 57),(R Z7083 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R Z4306 u26 26),(R Z7768 u64 64),Z387⟩,⟨(R Z1418 u26 26),(R (R Z5331 u26 26) u107 107),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u106 Z2282 106),Z6702,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3232 u64 64),Z7318,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z723 11) 15),(R Z4538 u120 120),(R u15 (R u11 Z723 11) 15),(R u15 (R u11 Z723 11) 15)⟩,⟨(R u15 Z1573 15),(R (R Z5460 u91 91) u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2634,(R Z6847 u64 64),Z2634,Z2634⟩,⟨Z3539,Z7435,Z3539,Z3539⟩⟩,⟨⟨(R u68 Z1006 68),Z4722,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R Z5793 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z6976,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3784,Z7554,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,Z7603,(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z5077 u26 26),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z5836,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z7006,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4208,(R Z7704 u64 64),(R Z249 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5220 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2055 u48 48),(R Z6334 u110 110),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3027 121),(R Z7119 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),(R Z4361 u91 91),Z7818,(R u11 (R u4 Z555 4) 11)⟩,⟨Z1484,(R Z5370 u26 26),Z1484,Z1484⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6739 u74 74),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u112 Z3296 112),Z7360,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4613 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5507 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2674,(R Z6882 u64 64),Z2674,Z2674⟩,⟨Z3629,(R Z7460 u64 64),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,Z7638,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1107,Z5107,Z1107,Z1107⟩,⟨Z1954,Z5970,Z1954,Z1954⟩,⟨(R Z2884 u64 64),Z7029,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z323,Z4250,(R Z7727 u110 110),Z323⟩,⟨(R u57 Z1253 57),(R Z5282 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6486,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3098,(R Z7155 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z633 78),Z4409,(R Z7838 u110 110),(R u78 Z633 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5404 u26 26) u114 114) u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6789 u110 110),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3376,(R (R Z7394 u64 64) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z926,(R Z4673 u114 114),Z926,Z926⟩,⟨(R Z1761 u114 114),(R Z5582 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2721 53),Z6925,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3690,Z7480,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),Z4124,(R Z7659 u64 64),(R u4 (R Z158 u3 3) 4)⟩,⟨Z1126,Z5146,Z1126,Z1126⟩,⟨Z1995,Z6078,Z1995,Z1995⟩,⟨(R u121 Z2934 121),(R Z7070 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4284 u26 26),(R Z7753 u64 64),(R u4 Z353 4)⟩,⟨(R Z1340 u74 74),(R (R Z5315 u26 26) u91 91),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2210,(R Z6565 u64 64),Z2210,Z2210⟩,⟨(R Z3179 u64 64),Z7296,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4508,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5425 u91 91) u114 114),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6826,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z7422 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z976 4),Z4698,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5729,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z6945 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3741,(R Z7511 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z175,(R Z4166 u114 114),(R Z7681 u64 64),Z175⟩,⟨Z1161,(R Z5188 u120 120),Z1161,Z1161⟩,⟨Z2024,(R Z6158 u74 74),Z2024,Z2024⟩,⟨(R u121 Z2976 121),(R Z7093 u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4314 u91 91),Z7784,(R u65 Z430 65)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5337 u26 26),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2295,(R Z6712 u64 64),Z2295,Z2295⟩,⟨Z3237,(R Z7331 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z758,Z4545,Z758,Z758⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5478 u91 91) u107 107),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2646,(R Z6855 u64 64),Z2646,Z2646⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1013 68),Z4729,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5803 u107 107) u114 114) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z6980,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3791,(R Z7565 u64 64),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,Z7620,(R u65 Z25 65)⟩,⟨Z1087,(R (R Z5084 u26 26) u120 120),Z1087,Z1087⟩,⟨Z1928,(R (R Z5858 u114 114) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R Z7015 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4222,(R Z7711 u64 64),(R u78 Z262 78)⟩,⟨Z1198,Z5234,Z1198,Z1198⟩,⟨(R u112 Z2065 112),Z6350,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3073 u64 64),(R Z7126 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4368 u91 91),(R Z7822 u64 64),(R u4 Z563 4)⟩,⟨Z1496,(R (R (R Z5384 u26 26) u107 107) u114 114),Z1496,Z1496⟩,⟨(R u15 Z2414 15),(R Z6745 u74 74),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,Z7368,Z3331,Z3331⟩⟩,⟨⟨(R Z890 u26 26),(R Z4618 u107 107),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u65 Z1689 65),Z5534,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z6889 u74 74),Z2679,Z2679⟩,⟨Z3641,Z7466,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,Z7644,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4256 u26 26) u91 91),(R Z7731 u64 64),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),Z5290,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R Z6492 u64 64),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z3102,(R Z7160 u74 74),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z680 78),Z4418,(R Z7842 u64 64),(R u78 Z680 78)⟩,⟨Z1544,(R (R Z5408 u26 26) u120 120),Z1544,Z1544⟩,⟨(R u112 Z2488 112),Z6798,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R Z940 u3 3),(R Z4681 u114 114),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1782,(R Z5681 u114 114),Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z6931 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3718,(R Z7484 u110 110),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4130 u91 91),Z7665,(R u68 Z163 68)⟩,⟨Z1130,(R Z5162 u107 107),Z1130,Z1130⟩,⟨Z2003,(R Z6100 u64 64),Z2003,Z2003⟩,⟨(R u121 Z2940 121),(R Z7074 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4293 u26 26),(R Z7758 u64 64),(R u68 Z367 68)⟩,⟨(R u11 Z1358 11),(R (R (R Z5321 u26 26) u91 91) u114 114),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6634,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3183,Z7300,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z713 15),(R Z4518 u107 107),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),(R Z5429 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6830,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,Z7426,Z3506,Z3506⟩⟩,⟨⟨(R u4 Z984 4),Z4705,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5743 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6958 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,Z7520,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4176 u120 120),Z7685,(R u1 Z182 1)⟩,⟨Z1165,(R (R Z5193 u26 26) u91 91),Z1165,Z1165⟩,⟨Z2028,Z6254,Z2028,Z2028⟩,⟨Z2999,(R (R Z7106 u64 64) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4328 u91 91),(R Z7791 u110 110),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R Z1446 u96 96),(R (R Z5354 u26 26) u107 107),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2319,Z6724,Z2319,Z2319⟩,⟨Z3245,Z7337,Z3245,Z3245⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4550,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1608 32),(R Z5487 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2660,Z6864,Z2660,Z2660⟩,⟨Z3589,(R Z7443 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z1023,(R Z5058 u91 91),Z1023,Z1023⟩,⟨Z1871,(R (R Z5807 u107 107) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6986,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3806,Z7572,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,Z7582,(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),Z5065,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R (R Z5813 u107 107) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z6992,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),Z4188,Z7695,(R u65 Z212 65)⟩,⟨Z1177,(R Z5206 u26 26),Z1177,Z1177⟩,⟨Z2034,Z6302,Z2034,Z2034⟩,⟨(R u57 Z3010 57),(R Z7111 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 (R u11 Z506 11) 15),(R (R Z4345 u91 91) u114 114),Z7803,(R u15 (R u11 Z506 11) 15)⟩,⟨Z1472,(R Z5360 u26 26),Z1472,Z1472⟩,⟨(R Z2342 u110 110),(R Z6730 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3258,(R Z7342 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4600 u107 107) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R (R Z5499 u91 91) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,Z6871,Z2666,Z2666⟩,⟨Z3596,Z7451,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7627 u110 110),(R u65 Z31 65)⟩,⟨Z1098,(R (R Z5093 u91 91) u107 107),Z1098,Z1098⟩,⟨Z1937,(R Z5864 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2848 117),(R Z7021 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4236,Z7718,(R u78 Z274 78)⟩,⟨(R Z1229 u96 96),Z5263,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3087,(R (R Z7136 u64 64) u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z592 68),Z4390,Z7830,(R u68 Z592 68)⟩,⟨(R u32 Z1502 32),(R (R Z5389 u26 26) u107 107),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u15 Z2419 15),(R Z6778 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,Z7383,Z3352,Z3352⟩⟩,⟨⟨Z911,(R Z4636 u120 120),Z911,Z911⟩,⟨Z1712,(R (R Z5555 u107 107) u120 120),Z1712,Z1712⟩,⟨Z2701,(R Z6898 u74 74),Z2701,Z2701⟩,⟨Z3672,Z7472,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3914 u91 91),Z7652,(R u4 Z151 4)⟩,⟨Z1119,Z5135,Z1119,Z1119⟩,⟨(R Z1975 u110 110),Z6042,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2927 57),(R Z7056 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4270 u26 26),(R Z7740 u64 64),(R u4 Z340 4)⟩,⟨Z1319,Z5304,Z1319,Z1319⟩,⟨Z2191,Z6526,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7166 u64 64) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4484,(R (R Z7851 u64 64) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u32 Z1554 32),(R (R Z5414 u26 26) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2499 112),Z6819,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3418,Z7409,Z3418,Z3418⟩⟩,⟨⟨(R Z964 u91 91),(R Z4688 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1803,Z5699,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z6938,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3729,Z7499,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4145,(R Z7672 u64 64),(R u68 Z168 68)⟩,⟨Z1151,Z5169,Z1151,Z1151⟩,⟨Z2010,(R Z6122 u74 74),Z2010,Z2010⟩,⟨(R u121 Z2945 121),(R Z7079 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4300 u26 26) u120 120),(R (R Z7765 u64 64) u110 110),(R u68 Z378 68)⟩,⟨(R u32 Z1401 32),(R (R Z5326 u26 26) u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6662,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3208 u110 110),Z7305,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 (R u11 Z718 11) 15),(R Z4530 u114 114),(R u15 (R u11 Z718 11) 15),(R u15 (R u11 Z718 11) 15)⟩,⟨(R u15 Z1570 15),(R Z5453 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2585,(R Z6838 u64 64),Z2585,Z2585⟩,⟨Z3534,Z7431,Z3534,Z3534⟩⟩,⟨⟨(R u68 Z999 68),(R Z4718 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5751,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z6970 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,(R Z7538 u64 64),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7596 u64 64),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),(R (R Z5073 u26 26) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),(R (R Z5824 u114 114) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),Z7002,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4196 u91 91),Z7700,(R u65 Z219 65)⟩,⟨Z1181,(R Z5217 u91 91),Z1181,Z1181⟩,⟨(R Z2051 u48 48),Z6322,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z3014 57),(R Z7115 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u11 (R u4 Z548 4) 11),(R (R Z4354 u91 91) u120 120),(R (R Z7814 u64 64) u110 110),(R u11 (R u4 Z548 4) 11)⟩,⟨Z1476,(R (R Z5367 u26 26) u114 114),Z1476,Z1476⟩,⟨Z2347,(R Z6736 u74 74),Z2347,Z2347⟩,⟨Z3263,Z7350,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4608 u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5504 u91 91) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2671,(R Z6877 u64 64),Z2671,Z2671⟩,⟨Z3617,Z7456,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7634,Z35⟩,⟨Z1103,(R Z5100 u91 91),Z1103,Z1103⟩,⟨Z1947,(R Z5871 u120 120),Z1947,Z1947⟩,⟨(R Z2880 u64 64),Z7025,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z296 15),Z4245,(R Z7722 u64 64),(R u15 Z296 15)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5267,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6454,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3095,(R (R Z7151 u64 64) u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z615 15),(R Z4405 u120 120),Z7835,(R u15 Z615 15)⟩,⟨Z1531,(R Z5395 u26 26),Z1531,Z1531⟩,⟨(R u112 Z2430 112),Z6785,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,Z7390,Z3372,Z3372⟩⟩,⟨⟨(R Z916 u114 114),Z4642,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u106 Z1740 106),Z5564,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2716 u114 114),Z6920,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3683,Z7476,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3958 u120 120),(R Z7656 u110 110),(R u4 Z155 4)⟩,⟨Z1123,Z5143,Z1123,Z1123⟩,⟨Z1982,Z6062,Z1982,Z1982⟩,⟨(R u121 Z2931 121),(R (R Z7067 u64 64) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4280 u26 26) u107 107),Z7749,(R u4 Z347 4)⟩,⟨(R Z1337 u74 74),Z5310,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u11 Z2198 11),Z6546,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7171 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4498 u120 120),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u32 Z1558 32),(R Z5420 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6823,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3467,Z7415,Z3467,Z3467⟩⟩,⟨⟨(R Z969 u91 91),(R Z4693 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1816 u107 107),(R Z5722 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2739 117),(R Z6942 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3737,Z7506,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4158,Z7676,(R u68 Z172 68)⟩,⟨Z1157,(R (R Z5179 u114 114) u120 120),Z1157,Z1157⟩,⟨Z2018,(R Z6142 u74 74),Z2018,Z2018⟩,⟨(R u57 Z2951 57),(R Z7084 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),(R Z4308 u26 26),Z7779,(R u11 (R u1 Z389 1) 11)⟩,⟨Z1435,(R Z5332 u26 26),Z1435,Z1435⟩,⟨(R u106 Z2284 106),(R Z6706 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3233 u64 64),(R Z7319 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z724 11) 15),(R Z4540 u120 120),(R u15 (R u11 Z724 11) 15),(R u15 (R u11 Z724 11) 15)⟩,⟨Z1594,(R Z5462 u91 91),Z1594,Z1594⟩,⟨Z2635,Z6848,Z2635,Z2635⟩,⟨Z3540,Z7436,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1008 68),Z4724,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z5794 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z6977,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3786,Z7555,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R Z7604 u64 64),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R Z5079 u26 26) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z5837,Z1919,Z1919⟩,⟨(R u53 Z2820 53),(R Z7008 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4209,Z7706,(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5221 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2056 u48 48),Z6338,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3036 121),(R Z7120 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4362 u91 91),(R Z7819 u110 110),(R u4 Z557 4)⟩,⟨Z1485,(R Z5371 u26 26),Z1485,Z1485⟩,⟨Z2401,(R Z6741 u74 74),Z2401,Z2401⟩,⟨(R u112 Z3302 112),(R Z7361 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z887,(R Z4614 u107 107),Z887,Z887⟩,⟨Z1659,(R Z5508 u91 91),Z1659,Z1659⟩,⟨Z2675,(R Z6883 u64 64),Z2675,Z2675⟩,⟨Z3633,Z7461,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,Z7640,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,(R Z5111 u120 120),Z1108,Z1108⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R Z2885 u64 64),(R Z7030 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4252,(R Z7728 u110 110),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5283 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),(R Z6489 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3099,(R Z7156 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z634 78),Z4410,(R (R Z7839 u64 64) u110 110),(R u78 Z634 78)⟩,⟨Z1535,(R (R Z5405 u26 26) u114 114),Z1535,Z1535⟩,⟨(R u112 Z2485 112),Z6790,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3378,Z7395,Z3378,Z3378⟩⟩,⟨⟨Z932,(R (R Z4677 u114 114) u120 120),Z932,Z932⟩,⟨Z1765,(R Z5583 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2722 53),Z6926,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,Z7481,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4126 u26 26),Z7661,(R u68 Z160 68)⟩,⟨Z1127,(R (R Z5159 u107 107) u114 114),Z1127,Z1127⟩,⟨Z1998,(R Z6086 u110 110),Z1998,Z1998⟩,⟨(R u121 Z2936 121),(R Z7071 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4289 u26 26) u114 114),Z7754,(R u68 Z361 68)⟩,⟨(R u11 Z1347 11),(R (R Z5316 u26 26) u91 91),(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨Z2242,(R Z6568 u64 64),Z2242,Z2242⟩,⟨(R Z3180 u64 64),Z7297,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z710 11) 15),Z4509,(R u15 (R u11 Z710 11) 15),(R u15 (R u11 Z710 11) 15)⟩,⟨(R u32 Z1562 32),(R Z5426 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6827,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z7423,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z978 4),Z4701,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5731,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z6947,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3743,Z7513,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4169,(R Z7682 u110 110),(R u1 Z176 1)⟩,⟨Z1162,(R Z5189 u120 120),Z1162,Z1162⟩,⟨Z2025,(R Z6162 u74 74),Z2025,Z2025⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7094 u64 64) u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4316 u91 91),(R Z7786 u64 64),(R u65 Z431 65)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5338 u26 26),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2299,(R Z6713 u74 74),Z2299,Z2299⟩,⟨Z3242,Z7332,Z3242,Z3242⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4546,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5479 u91 91) u107 107),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2649,Z6857,Z2649,Z2649⟩,⟨Z3577,(R Z7440 u110 110),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1015 68),Z4730,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R (R Z5804 u107 107) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R Z6981 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3792,(R Z7566 u64 64),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,Z7621,(R u65 Z26 65)⟩,⟨Z1088,(R Z5085 u26 26),Z1088,Z1088⟩,⟨Z1929,(R (R Z5859 u114 114) u120 120),Z1929,Z1929⟩,⟨(R u117 Z2844 117),Z7016,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4224,Z7712,(R u78 Z263 78)⟩,⟨(R u32 Z1200 32),(R Z5254 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2067 112),Z6394,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3074 u64 64),(R (R Z7127 u64 64) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4378,Z7824,(R u4 Z564 4)⟩,⟨Z1497,(R (R Z5385 u26 26) u107 107),Z1497,Z1497⟩,⟨Z2415,(R Z6746 u74 74),Z2415,Z2415⟩,⟨Z3337,(R Z7369 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z891,(R Z4620 u107 107),Z891,Z891⟩,⟨(R u65 Z1692 65),(R Z5536 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,(R Z6892 u74 74),Z2681,Z2681⟩,⟨Z3642,(R Z7467 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,Z7646,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u57 Z2918 57),Z7034,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4258 u26 26),(R Z7732 u64 64),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5298 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6494,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z3103,(R Z7161 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z681 78),Z4470,(R Z7843 u110 110),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),(R Z5409 u26 26),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2489 112),Z6804,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3412,Z7399,Z3412,Z3412⟩⟩,⟨⟨(R Z941 u3 3),(R Z4682 u114 114),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1787 u3 3),Z5686,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u53 Z2726 53),Z6934,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3719,(R (R Z7485 u64 64) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4132 u91 91),(R Z7666 u64 64),(R u68 Z164 68)⟩,⟨Z1134,(R Z5163 u107 107),Z1134,Z1134⟩,⟨Z2004,(R Z6106 u74 74),Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R Z7075 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4294 u26 26),Z7760,(R u68 Z371 68)⟩,⟨Z1363,(R (R Z5322 u26 26) u91 91),Z1363,Z1363⟩,⟨(R (R Z2264 u42 42) u48 48),Z6642,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3199,Z7301,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z714 15),(R Z4520 u107 107),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1566,(R Z5430 u91 91),Z1566,Z1566⟩,⟨Z2576,Z6831,Z2576,Z2576⟩,⟨Z3527,Z7427,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5745,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6960,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3763,(R Z7521 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4177,(R Z7686 u64 64),(R u65 Z202 65)⟩,⟨Z1169,(R Z5194 u26 26),Z1169,Z1169⟩,⟨Z2029,Z6266,Z2029,Z2029⟩,⟨(R u57 Z3000 57),(R Z7107 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z4334 u91 91) u107 107),Z7794,(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1447,(R Z5355 u26 26),Z1447,Z1447⟩,⟨Z2320,Z6725,Z2320,Z2320⟩,⟨Z3246,Z7338,Z3246,Z3246⟩⟩,⟨⟨Z811,Z4552,Z811,Z811⟩,⟨(R u32 Z1609 32),(R (R Z5494 u91 91) u114 114),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2661,Z6866,Z2661,Z2661⟩,⟨Z3591,Z7444,Z3591,Z3591⟩⟩,⟨⟨(R u53 Z1027 53),Z5059,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),(R Z5808 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),(R Z6988 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3809,(R Z7574 u110 110),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,Z7586,(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z5070,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R Z5814 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),Z6998,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4190 u26 26),(R Z7696 u64 64),(R u65 Z213 65)⟩,⟨Z1178,(R Z5208 u91 91),Z1178,Z1178⟩,⟨Z2040,Z6306,Z2040,Z2040⟩,⟨(R u57 Z3011 57),(R Z7112 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 (R u11 Z512 11) 15),(R (R Z4346 u91 91) u114 114),Z7806,(R u15 (R u11 Z512 11) 15)⟩,⟨Z1473,(R Z5361 u26 26),Z1473,Z1473⟩,⟨(R Z2344 u110 110),(R Z6733 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3259,Z7344,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z843 65),(R Z4604 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1618 32),(R Z5500 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2667,Z6872,Z2667,Z2667⟩,⟨Z3613,(R Z7452 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7628 u110 110),(R u65 Z32 65)⟩,⟨Z1100,(R Z5094 u91 91),Z1100,Z1100⟩,⟨Z1939,(R Z5865 u120 120),Z1939,Z1939⟩,⟨Z2869,Z7022,Z2869,Z2869⟩⟩,⟨⟨Z277,(R Z4238 u120 120),(R Z7719 u110 110),Z277⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5264 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z6442,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3088,(R Z7142 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R (R Z595 u74 74) u75 75),(R Z4397 u114 114),(R Z7831 u64 64),(R (R Z595 u74 74) u75 75)⟩,⟨(R u32 Z1504 32),(R (R Z5391 u26 26) u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u15 Z2420 15),Z6779,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,Z7385,Z3353,Z3353⟩⟩,⟨⟨(R Z913 u114 114),Z4638,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1734 u42 42),(R Z5556 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6899 u74 74),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3674,(R Z7473 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3942,Z7653,(R u4 Z152 4)⟩,⟨Z1120,Z5137,Z1120,Z1120⟩,⟨(R Z1976 u110 110),Z6046,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2928 57),(R Z7062 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4272 u26 26),(R Z7744 u110 110),(R u4 Z341 4)⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨(R u11 Z2193 11),(R Z6530 u64 64),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7168 u74 74) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4489 u114 114),(R Z7852 u64 64),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u32 Z1555 32),(R Z5415 u26 26),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2500 112),Z6820,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3420,(R Z7410 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z966,(R Z4689 u114 114),Z966,Z966⟩,⟨(R Z1813 u107 107),(R Z5717 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2736 53),Z6939,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3732,Z7501,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4148,Z7673,(R u68 Z169 68)⟩,⟨Z1153,Z5170,Z1153,Z1153⟩,⟨Z2012,(R Z6126 u74 74),Z2012,Z2012⟩,⟨Z2946,(R Z7080 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z379 68),(R Z4301 u26 26),Z7766,(R u68 Z379 68)⟩,⟨(R u32 Z1412 32),(R Z5328 u26 26),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6666,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3209 u110 110),(R Z7306 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4532 u114 114),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1571,(R (R Z5455 u91 91) u107 107),Z1571,Z1571⟩,⟨Z2613,Z6839,Z2613,Z2613⟩,⟨Z3536,Z7432,Z3536,Z3536⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4720 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5752,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z6971,Z2753,Z2753⟩,⟨Z3782,(R Z7542 u110 110),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3835,Z7598,(R (R u1 Z18 1) u3 3)⟩,⟨(R u117 Z1062 117),(R Z5074 u26 26),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),(R Z5833 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),Z7003,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4198,(R Z7701 u110 110),Z225⟩,⟨Z1182,(R (R Z5218 u91 91) u120 120),Z1182,Z1182⟩,⟨(R Z2052 u48 48),Z6326,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3015 57),(R Z7116 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),(R (R Z4356 u91 91) u120 120),(R Z7816 u64 64),(R u11 (R u4 Z551 4) 11)⟩,⟨Z1479,(R Z5368 u26 26),Z1479,Z1479⟩,⟨Z2356,(R Z6737 u74 74),Z2356,Z2356⟩,⟨Z3291,Z7351,Z3291,Z3291⟩⟩,⟨⟨Z859,(R Z4610 u107 107),Z859,Z859⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5505 u91 91) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2672,(R (R Z6880 u64 64) u110 110),Z2672,Z2672⟩,⟨Z3619,Z7458,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,Z7635,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,(R Z5101 u91 91),Z1104,Z1104⟩,⟨Z1949,Z5954,Z1949,Z1949⟩,⟨(R Z2881 u64 64),(R Z7026 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4246,Z7724,(R u15 Z301 15)⟩,⟨Z1235,(R Z5280 u107 107),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6466,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3096,(R Z7152 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z631 78),(R Z4406 u120 120),(R Z7836 u64 64),(R u78 Z631 78)⟩,⟨(R u78 Z1532 78),(R Z5396 u26 26),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2435 112),Z6787,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3373,(R Z7391 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z917,Z4644,Z917,Z917⟩,⟨(R u106 Z1743 106),(R (R Z5573 u114 114) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2717 u120 120),Z6923,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3684,Z7477,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3962,Z7657,(R u4 Z156 4)⟩,⟨Z1124,(R Z5144 u120 120),Z1124,Z1124⟩,⟨Z1984,Z6074,Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z7068 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4281 u26 26),Z7751,(R u4 Z351 4)⟩,⟨(R Z1338 u74 74),Z5312,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u11 Z2202 11),(R Z6554 u110 110),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7172 u64 64) u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 (R u11 Z706 11) 15),(R Z4500 u120 120),(R u15 (R u11 Z706 11) 15),(R u15 (R u11 Z706 11) 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5422 u91 91) u107 107),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6824,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3488,Z7417,Z3488,Z3488⟩⟩,⟨⟨Z970,(R Z4696 u120 120),Z970,Z970⟩,⟨(R Z1817 u107 107),(R Z5723 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2740 117),Z6943,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3738,(R Z7508 u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4160,(R Z7677 u64 64),(R u68 Z173 68)⟩,⟨Z1158,(R Z5182 u114 114),Z1158,Z1158⟩,⟨Z2021,(R Z6146 u74 74),Z2021,Z2021⟩,⟨(R u121 Z2973 121),(R Z7087 u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4310 u26 26),(R Z7781 u64 64),(R u1 Z392 1)⟩,⟨Z1436,(R (R Z5334 u26 26) u114 114),Z1436,Z1436⟩,⟨(R u112 Z2285 112),(R Z6709 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u64 64),Z7320,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4542,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5476 u91 91) u107 107),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2639,Z6851,Z2639,Z2639⟩,⟨Z3543,Z7437,Z3543,Z3543⟩⟩,⟨⟨(R u68 Z1010 68),Z4726,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z5795 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R Z6978 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3787,(R Z7556 u64 64),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7615,(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R Z5080 u26 26),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R Z5854 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7010,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,Z4212,Z7709,Z251⟩,⟨Z1195,(R Z5226 u107 107),Z1195,Z1195⟩,⟨(R u112 Z2058 112),Z6342,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3052,(R Z7122 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),(R Z4364 u91 91),Z7820,(R u4 Z560 4)⟩,⟨Z1487,(R Z5372 u26 26),Z1487,Z1487⟩,⟨Z2412,(R Z6742 u74 74),Z2412,Z2412⟩,⟨(R (R Z3312 u96 96) u120 120),Z7365,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4616 u107 107),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u1 Z1663 1),(R Z5528 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z6885 u74 74),Z2677,Z2677⟩,⟨Z3635,Z7462,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,Z7641,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1110,Z5112,Z1110,Z1110⟩,⟨Z1962,Z5982,Z1962,Z1962⟩,⟨(R u57 Z2914 57),(R Z7031 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4253 u26 26) u91 91),(R (R Z7729 u64 64) u110 110),(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5288 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2176 106),(R Z6490 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3100,(R (R Z7157 u64 64) u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z635 78),Z4414,Z7840,(R u78 Z635 78)⟩,⟨(R u78 Z1536 78),(R (R Z5406 u26 26) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2486 112),Z6791,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3380,(R Z7396 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z935,(R (R Z4678 u114 114) u120 120),Z935,Z935⟩,⟨Z1771,Z5655,Z1771,Z1771⟩,⟨(R u53 Z2723 53),Z6929,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3692,(R Z7482 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4128 u26 26),(R Z7663 u110 110),(R u68 Z161 68)⟩,⟨Z1128,(R Z5160 u107 107),Z1128,Z1128⟩,⟨Z2001,Z6094,Z2001,Z2001⟩,⟨(R u121 Z2937 121),(R Z7072 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4290 u26 26) u114 114),Z7756,(R u68 Z365 68)⟩,⟨(R u11 Z1349 11),(R (R (R Z5318 u26 26) u91 91) u107 107),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨Z2250,Z6578,Z2250,Z2250⟩,⟨(R Z3181 u64 64),Z7298,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z711 11) 15),Z4510,(R u15 (R u11 Z711 11) 15),(R u15 (R u11 Z711 11) 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5427 u91 91) u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,Z7424,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z980 4),Z4702,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R (R Z5739 u114 114) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6950,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3746,Z7516,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4173 u120 120),(R Z7683 u110 110),(R u1 Z180 1)⟩,⟨Z1163,Z5190,Z1163,Z1163⟩,⟨Z2026,(R (R Z6166 u64 64) u74 74),Z2026,Z2026⟩,⟨(R u121 Z2979 121),(R Z7095 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z4322 u91 91),Z7788,(R (R Z436 u74 74) u75 75)⟩,⟨(R Z1444 u91 91),(R Z5339 u26 26),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2316,Z6716,Z2316,Z2316⟩,⟨Z3243,Z7334,Z3243,Z3243⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4548,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5484 u91 91) u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2658,(R Z6862 u64 64),Z2658,Z2658⟩,⟨Z3585,Z7441,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1016 68),Z4732,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R (R Z5805 u107 107) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),Z6983,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3801,Z7567,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R Z7622 u64 64),(R u65 Z27 65)⟩,⟨Z1090,(R Z5086 u26 26),Z1090,Z1090⟩,⟨Z1931,(R Z5860 u114 114),Z1931,Z1931⟩,⟨(R u117 Z2845 117),(R Z7018 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,(R Z4230 u114 114),Z7713,Z264⟩,⟨(R u32 Z1202 32),Z5256,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2071 112),Z6402,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3075 u64 64),(R Z7129 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4386 u107 107),Z7825,(R u4 Z566 4)⟩,⟨Z1498,(R (R (R Z5386 u26 26) u107 107) u120 120),Z1498,Z1498⟩,⟨(R u15 Z2416 15),(R (R Z6747 u64 64) u74 74),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3339,Z7374,Z3339,Z3339⟩⟩,⟨⟨Z892,(R Z4625 u114 114),Z892,Z892⟩,⟨(R u65 Z1698 65),(R Z5538 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z6893 u74 74),Z2683,Z2683⟩,⟨Z3644,Z7468,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,Z7649,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,(R Z5129 u107 107),Z1116,Z1116⟩,⟨(R Z1971 u110 110),Z6022,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7035 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,(R Z4260 u26 26),Z7735,Z334⟩,⟨(R Z1282 u91 91),(R (R Z5299 u114 114) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6498,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3104,(R (R Z7162 u64 64) u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z686 78),Z4472,(R Z7847 u64 64),(R u78 Z686 78)⟩,⟨(R u78 Z1546 78),(R Z5410 u26 26),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2490 112),(R Z6805 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3413,Z7400,Z3413,Z3413⟩⟩,⟨⟨(R Z942 u3 3),(R Z4684 u114 114),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1789 u3 3),(R Z5693 u114 114),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u53 Z2728 53),Z6935,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3722,Z7486,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4134,Z7667,(R u68 Z165 68)⟩,⟨Z1135,(R Z5164 u107 107),Z1135,Z1135⟩,⟨Z2007,(R Z6110 u74 74),Z2007,Z2007⟩,⟨(R u121 Z2942 121),(R Z7076 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4296 u26 26),Z7761,(R u68 Z372 68)⟩,⟨Z1394,(R (R (R Z5323 u26 26) u91 91) u120 120),Z1394,Z1394⟩,⟨(R (R Z2265 u42 42) u48 48),Z6646,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3205 u110 110),Z7302,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z715 15),Z4522,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1567 15),(R Z5446 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2581,Z6833,Z2581,Z2581⟩,⟨Z3530,Z7428,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z987 4),(R Z4713 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5746,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z6962,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3775,(R Z7530 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4178,(R Z7687 u64 64),(R u65 Z206 65)⟩,⟨Z1172,(R Z5197 u26 26),Z1172,Z1172⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u57 Z3001 57),(R Z7108 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 (R u11 Z499 11) 15),(R (R Z4336 u91 91) u107 107),(R Z7795 u64 64),(R u15 (R u11 Z499 11) 15)⟩,⟨Z1469,(R (R Z5357 u26 26) u114 114),Z1469,Z1469⟩,⟨Z2321,Z6726,Z2321,Z2321⟩,⟨Z3247,(R Z7339 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z814 1),(R Z4590 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2662,Z6867,Z2662,Z2662⟩,⟨Z3593,Z7445,Z3593,Z3593⟩⟩,⟨⟨(R u53 Z1030 53),Z5061,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),(R Z5809 u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),Z6989,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3823,Z7576,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33401 ok33401)
