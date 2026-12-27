import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37612 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3490127) (lf 7674674288259443916838) (lf 286727)) (node (lf 1035920284480454790) (lf 131952938975276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 1022421580024102948) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 6493974571253223391252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 1105925) (lf 8117459209618201296958) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 15033172020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632900) (lf 7969669056758351577100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 7231817313704694988822) (lf 7584194609) (lf 7584194609))) (node (node (lf 3556941843) (lf 1008908577555300357) (lf 3556941843) (lf 3556941843)) (node (lf 11511308765289616048152) (lf 8855401037858544992332) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967087259) (lf 8560289126291302236172) (lf 14967087259) (lf 14967087259)) (node (lf 16577781943) (lf 7674566195271317061658) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214813711) (lf 15436144742) (lf 2214813711) (lf 2214813711)) (node (lf 918844288368394372) (lf 138555109113976) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764496) (lf 8191102044336818536462) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490077) (lf 8191147090228696973344) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8191183127821809025072) (lf 1335435)) (node (lf 11879653543) (lf 12482723886) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1022421581366280248) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 8191093040436098662420) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 1035922479140667399) (lf 8117540277710028996676) (lf 774698310208405636)) (node (lf 3557187603) (lf 12214452278) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038389123694614) (lf 6789122472035066576908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919390896) (lf 8191075027137100775446) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 1026932871938015239) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325099) (lf 138552156323916) (lf 12819325099) (lf 12819325099)) (node (lf 8389402717) (lf 5682272792713718054926) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 8560081968405024210970) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375530511) (lf 918828887084220460) (lf 6375530511) (lf 6375530511)) (node (lf 1646665) (lf 1022407284896333838) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 8117423154432903200782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 7674728328156437577760) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3506535) (lf 7969930285327948841008) (lf 319495)) (node (lf 12550758563) (lf 15033172014) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298487368) (lf 5460875833932270125068) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 136348502523950) (lf 8191345279398627213400) (lf 3288473615)) (node (lf 34638441930791) (lf 8412634134196832010298) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 7231916387398939181068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023635) (lf 8560081966206000955414) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 1089614) (lf 10805780631) (lf 10805780631)) (node (lf 4228309039) (lf 15435874388) (lf 4228309039) (lf 4228309039)) (node (lf 15034212566) (lf 6493947546356924235790) (lf 15034212566) (lf 15034212566)) (node (lf 8389599345) (lf 8191246166121964421146) (lf 8389599345) (lf 8389599345))) (node (node (lf 12013838499) (lf 7527091331768779194412) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 990873288526495764) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 8117540248023215046670) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 8560262115688654241824) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3449251) (lf 8191237175415384080440) (lf 1646727)) (node (lf 11879686285) (lf 112155421147188) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898621072) (lf 6493920523659648335884) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906676941) (lf 8191246162823429537812) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 138547525812276) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 8855446063959214129210) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297449857048) (lf 8117423153333391573004) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852433461) (lf 8191237156723686408214) (lf 7852433461) (lf 7852433461))) (node (node (lf 102264984453258) (lf 1135030259721961477) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161584323) (lf 8855464099248444571744) (lf 14161584323) (lf 14161584323)) (node (lf 6510321697) (lf 7305631307199385174030) (lf 6510321697) (lf 6510321697)) (node (lf 3227913) (lf 8117306070738196004896) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 1008900880974069804) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132727140421) (lf 1022408385213284378) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 8117243013746342936596) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 7674701308757696561188) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7231979452087373643814) (lf 286739)) (node (lf 1384489) (lf 102258474123310) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1044959919126413348) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 7305631310497920057364) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 918828887084204037) (lf 8191291221909447508030) (lf 13624270987)) (node (lf 11879686313) (lf 16107044916) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726246480931749908) (lf 6125012663782550487052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7583965233) (lf 8117261029244364079126) (lf 7583965233) (lf 7583965233))) (node (node (lf 83572884127876) (lf 1116994970222804997) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297257) (lf 8855446073854818779212) (lf 136901614297257) (lf 136901614297257)) (node (lf 14966939803) (lf 6051198666989325418510) (lf 14966939803) (lf 14966939803)) (node (lf 8121147449) (lf 8560009910810986151962) (lf 8121147449) (lf 8121147449))) (node (node (lf 4228128791) (lf 16107217008) (lf 4228128791) (lf 4228128791)) (node (lf 1026932878649892996) (lf 1022405085738827788) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013431976446263456) (lf 7674638246268285353998) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490079) (lf 7674674284960909033504) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7969849220534656024624) (lf 1597603)) (node (lf 12416524453) (lf 1080976068271767598) (lf 12416524453) (lf 12416524453)) (node (lf 100949364581849158054887438) (lf 1044959920468590648) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 109412288176133264657432618) (lf 7969741118750436147220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 11543085061) (lf 8560289157077627813956) (lf 918828891648401540)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 7674566187574735667212) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 7010501420816051503126) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 13690830853) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 15033172046) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 6493929531958414721038) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 8117396139432208695322) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613844508686) (lf 1116987273641312300) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 7674728318260832927758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457327) (lf 8560172043696106668064) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3457387) (lf 8191327243009885143088) (lf 1368199)) (node (lf 24741897609229) (lf 16643981358) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 6493893502061884063756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194605) (lf 7231979442191768993812) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 1105966) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1008908577555464250) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 8191147079233580695564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 7969822184643240591382) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 123151745449991) (lf 12416393365) (lf 12416393365)) (node (lf 1564849) (lf 16643981396) (lf 1564849) (lf 1564849)) (node (lf 6510338141) (lf 7305604285601620901902) (lf 6510338141) (lf 6510338141)) (node (lf 211114555015264) (lf 8560226083593100328986) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 1351717) (lf 8264979109117012951084) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 1022405086409916438) (lf 15638143177) (lf 15638143177)) (node (lf 108202919607636519910162470) (lf 8560289127390813863950) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3522871) (lf 6494001601647080685604) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646725) (lf 3375485) (lf 7969930289725995352120) (lf 1646725)) (node (lf 15906218125) (lf 1135019264605519924) (lf 15906218125) (lf 15906218125)) (node (lf 5704933443) (lf 7305577262904345001996) (lf 5704933443) (lf 5704933443)) (node (lf 15906480301) (lf 8560226080294565445652) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1105972) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 125356808634426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 7674728317161321299980) (lf 136903762043081) (lf 136903762043081)) (node (lf 138555110105316) (lf 8191291199919214952470) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1812111373) (lf 15033491552) (lf 1812111373) (lf 1812111373)) (node (lf 42336097181763) (lf 131956428636256) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510223393) (lf 8191075022739054264334) (lf 6510223393) (lf 6510223393)) (node (lf 3178765) (lf 7010510433512864399392) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284114751620) (lf 1008900880974118956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 1022407286104293408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243913) (lf 6125012668180596998164) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227973) (lf 8560145024297365651492) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 8117423167627042734118) (lf 1204357)) (node (lf 7046766631) (lf 123151745187886) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 1022425978204897318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063176) (lf 8191075026037589147668) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 94567060324396) (lf 8191345265104976052286) (lf 1155085)) (node (lf 132503030833297) (lf 8264979114614571089974) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 7305604284502109274124) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 6493974572352735019030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (node (lf 1116994424628641944) (lf 9150611993433217990732) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 120960373571738) (lf 7010429358823966933006) (lf 120960373571738) (lf 120960373571738)) (node (lf 66527500640313) (lf 7010510430214329516058) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375858209) (lf 16644087928) (lf 6375858209) (lf 6375858209)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 7010591488410552565774) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 7231979448788838760480) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3424613) (lf 7305793455477668479024) (lf 303109)) (node (lf 15637881001) (lf 639022) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1022431477776384068) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 7674638249566820237332) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723237347941498886) (lf 3490037765) (lf 8560262136579375169606) (lf 81605370723237347941498886)) (node (lf 31339638579237) (lf 126456051843126) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 8560009903114404757516) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 9060384846) (lf 5972893719) (lf 5972893719)) (node (lf 2072763) (lf 16912449614) (lf 2072763) (lf 2072763)) (node (lf 139103322218701) (lf 7305586271203111387150) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007675) (lf 7674701303260138422298) (lf 1007675) (lf 1007675))) (node (node (lf 794657) (lf 918828887084269612) (lf 794657) (lf 794657)) (node (lf 5973352521) (lf 1022408384810631188) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 7674737325460087685134) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 8191246169420499304480) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3482023) (lf 7231979461982978293816) (lf 598033)) (node (lf 11068532859376786292748) (lf 12214255668) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085556881) (lf 8117206980551277395980) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501005) (lf 8117423157731438084116) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 9060335668) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 1008908577555513402) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 7674674273965792755724) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 7674701301061115166742) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 1089620) (lf 14564139161) (lf 14564139161)) (node (lf 1515681) (lf 8855464093750886432854) (lf 1515681) (lf 1515681)) (node (lf 53332690018337) (lf 8191048001141289992206) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 8191345245313766752282) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 918828887218683948) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214667) (lf 1022421579084578838) (lf 5302214667) (lf 5302214667)) (node (lf 135805324288199) (lf 6124994653782087483412) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277113) (lf 6789194542823244169252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384601) (lf 3473789) (lf 8191327247407931654200) (lf 1384601)) (node (lf 34637904994319) (lf 639028) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 8191020978444014092300) (lf 14430134419) (lf 14430134419)) (node (lf 7584211023) (lf 8191345242015231868948) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 1135007170716205110) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 138550948364346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 8117504218126684389388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147447) (lf 8560280124589605617686) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241394709) (lf 1117018059967332359) (lf 6241394709) (lf 6241394709)) (node (lf 46734412161093) (lf 131956697071716) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212065) (lf 7305649321597894688782) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326221) (lf 8191102054232423186464) (lf 3326221) (lf 3326221))) (node (node (lf 88858040197222780681601030) (lf 8265105209906579554348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939107644646129676) (lf 1022421579755667488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205353373736) (lf 7305604288900155785236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227975) (lf 8117540260117842952228) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 8560289140584953397286) (lf 1204359)) (node (lf 3825606697) (lf 1008906378532012078) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 1022424879364341808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579047833768) (lf 7231862348601457147924) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791237) (lf 8117459212916736180292) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8855355989767643299894) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 8191048000041778364428) (lf 65427317907479) (lf 65427317907479)) (node (lf 132506789224625) (lf 7305631311597431685142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118207768879251) (lf 112159112200268) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751532957843482) (lf 9298194953222417596492) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725987057749) (lf 7969660050658608447502) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775325369) (lf 7674638252865355120666) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228079631) (lf 16912523388) (lf 4228079631) (lf 4228079631)) (node (lf 1035937878814244998) (lf 666610816820346894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859747) (lf 8191183109130111352846) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 8117423164328507850784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3359079) (lf 8560172052492199690288) (lf 1351813)) (node (lf 3959808043) (lf 688174) (lf 3959808043) (lf 3959808043)) (node (lf 44535523155985) (lf 1044959922079203408) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859787) (lf 8560081965106489327636) (lf 1859787) (lf 1859787))) (node (node (lf 9597698182) (lf 9060335662) (lf 8191327260602071187536) (lf 9597698182)) (node (lf 93091568007182266614972436) (lf 138550679928886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 7969741114352389636108) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 7010555464011580047382) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 131950455947342) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 1135030259721961556) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8191029986742780477454) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347548) (lf 8117450182627737239578) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1335331) (lf 1080958476085526572) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1022431474555158548) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229092) (lf 8560181040999756775438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 8191291205416773091360) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1106053) (lf 3506547) (lf 8560145035292481929272) (lf 1106053)) (node (lf 11611234469) (lf 1008908577555300404) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898653896) (lf 5682263784414951669772) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980517101) (lf 8117450179329202356244) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 131948911951877) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 12482936890) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 7231979437793722482700) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 8560145016600784257046) (lf 8389566549) (lf 8389566549))) (node (node (lf 221195) (lf 1080981567373705302) (lf 221195) (lf 221195)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 53332555800657) (lf 6493974567954688507918) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 7010501426313609642016) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 8486421102795223040044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1022439171270885398) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 7231799298206673846292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 8191147092427720228900) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006739467) (lf 3244417) (lf 7674728344649111994430) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 131948912214068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133264076869) (lf 6124994649384040972300) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449731119) (lf 6125012669280108625942) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 13690847308) (lf 66524279119897) (lf 66524279119897)) (node (lf 9150593986187843141784) (lf 8191327223218675843084) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 6789122479731647971354) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279072873855795212) (lf 15301927012) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 97926090784102505085681668) (lf 136354877866086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 7305658328797149446158) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 7305703374689027883040) (lf 3293463) (lf 3293463))) (node (node (lf 127004935774371) (lf 8855446056262632734764) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082829) (lf 1044959918857977888) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 8191048004439824875540) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 8117360117232259432486) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 7969822193439333613606) (lf 155659)) (node (lf 8486322021408760414342) (lf 136350985551916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 1022424878559035428) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 6789122476433113088020) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 94561087356933) (lf 8191246185913173721150) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 1080989262411497524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762089264516544363790356) (lf 8117243009348296425484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 7305604289999667413014) (lf 7584161873) (lf 7584161873))) (node (node (lf 3556974613) (lf 1026922976333217797) (lf 3556974613) (lf 3556974613)) (node (lf 12416639145) (lf 9298122895628379537484) (lf 12416639145) (lf 12416639145)) (node (lf 14832787611) (lf 5534689832924518449166) (lf 14832787611) (lf 14832787611)) (node (lf 16577650871) (lf 7969714100451206758426) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128795) (lf 1135039055815114757) (lf 4228128795) (lf 4228128795)) (node (lf 8412634141899923931268) (lf 639588119544446988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 7010555459613533536270) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 8560081971703559094304) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3408225) (lf 8560118009296671146032) (lf 1597579)) (node (lf 12416524455) (lf 112155823800366) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 1022431476971077688) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 8560027921910960783380) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 1080958476085460999) (lf 8560262135479863541828) (lf 918813498284261508)) (node (lf 3959873587) (lf 1080963973643927606) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 7010483400919983849484) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367650955440) (lf 8560009908611962896406) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026202252887867526) (lf 1035940073541779532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325083) (lf 131948912214094) (lf 12819325083) (lf 12819325083)) (node (lf 68725718556749) (lf 5903633721598635327502) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521933528) (lf 7010591495007622332442) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375858199) (lf 94563637510188) (lf 6375858199) (lf 6375858199)) (node (lf 4899528773) (lf 1022425976594284558) (lf 4899528773) (lf 4899528773)) (node (lf 107598382910851810972958756) (lf 8191210130727875624974) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506477) (lf 7969876233336327274528) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3539303) (lf 8117504237917893689392) (lf 581639)) (node (lf 12550758539) (lf 15301640238) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 5682236762817187397644) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 8117396136133673811988) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957263) (lf 138546786975749) (lf 8560280160873489334360) (lf 5435957263)) (node (lf 34638441930775) (lf 8855355991966666555450) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 7674638245168773726220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 7010591492808599076886) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 1105998) (lf 12416393367) (lf 12416393367)) (node (lf 12819325111) (lf 1117024657037197396) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 6789095451536813932558) (lf 1843297) (lf 1843297)) (node (lf 8389599329) (lf 7969930273233320935450) (lf 8389599329) (lf 8389599329))) (node (node (lf 11476983971) (lf 8855256905078282829868) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1022438071625023508) (lf 15638012101) (lf 15638012101)) (node (lf 57731273252903) (lf 8191327224318187470862) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 8191345248612301635616) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3506553) (lf 7674737348549831868472) (lf 1187973)) (node (lf 15906250925) (lf 112155823800372) (lf 15906250925) (lf 15906250925)) (node (lf 8855446076609772716176) (lf 6789068428839538032652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 425989) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 9298167921729048674362) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 8191210129628363997196) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980582645) (lf 8117459187627968741398) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214813717) (lf 15033171973) (lf 2214813717) (lf 2214813717)) (node (lf 13624729795) (lf 9298185957018279116896) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 7674566188674247294990) (lf 6510288977) (lf 6510288977)) (node (lf 3260681) (lf 8191093047033168429088) (lf 3260681) (lf 3260681))) (node (node (lf 774711505958748292) (lf 1116987273641574444) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388872717) (lf 1022413882771505178) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 8191029990041315360788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 7969849213937586257956) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7305766428382346068006) (lf 548899)) (node (lf 2751782949) (lf 112155286732846) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1022413883576811558) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 7674566191972782178324) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 918828887084204039) (lf 8560226103384309628990) (lf 11476885643)) (node (lf 132503030833321) (lf 16643981364) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400518164) (lf 6493947545257412608012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111225344864161882050265136) (lf 8191048005539336503318) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83572884127876) (lf 1116994970222804999) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 9298167931624653324364) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060556353738) (lf 6124985643284297842702) (lf 122060556353738) (lf 122060556353738)) (node (lf 8121032793) (lf 6789140494130157486106) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375612439) (lf 16107044871) (lf 6375612439) (lf 6375612439)) (node (lf 1630279) (lf 1022407284762116108) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 8117360104038119899150) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178789) (lf 7969822190140798730272) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8117423173124600873008) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1135019264605519918) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 1022431477373730878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 8117315071340380995604) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 11543814188) (lf 8117504250012521594950) (lf 1171471)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 7969714092754625363980) (lf 135804653084887) (lf 135804653084887)) (node (lf 958515) (lf 8117306065240637866006) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 13691297868) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 15301640270) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 6789077437138304417806) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 8191183115727181119514) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1318945) (lf 11543101484) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1022401787740766228) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 8117450176030667472910) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522863) (lf 7674737335355692335136) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3506539) (lf 8191345257408394657840) (lf 1630343)) (node (lf 26941055082509) (lf 16912449582) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 7010402336126691033100) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389501029) (lf 7305766418486741418004) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 100059182432261) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 1080966172667134010) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 8560081960708442816524) (lf 1777753) (lf 1777753)) (node (lf 1108019663920054450) (lf 8117396137233185439766) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563877013) (lf 126452897726548) (lf 14563877013) (lf 14563877013)) (node (lf 1564833) (lf 16912449620) (lf 1564833) (lf 1564833)) (node (lf 53332690051105) (lf 7674539167076483022862) (lf 53332690051105) (lf 53332690051105)) (node (lf 211114286514272) (lf 8117540254620284813338) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 29140078338083) (lf 8855274919476792344620) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 5682272796012252938260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 6789149506826970382372) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3391869) (lf 8117504242315940200504) (lf 1253521)) (node (lf 8707655931444491223180) (lf 13690830900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 7674512144379207122956) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007367613317292) (lf 8117540251321749930004) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 100064618512438) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 126456320278586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043033) (lf 8117450174931155845132) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 8560226081394077073430) (lf 2023543) (lf 2023543))) (node (node (lf 6241345557) (lf 1080989262411497479) (lf 6241345557) (lf 6241345557)) (node (lf 55530236715075) (lf 136354475212896) (lf 55530236715075) (lf 55530236715075)) (node (lf 106389051217826615441096736) (lf 8560009904213916385294) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195149) (lf 7674593220167616217120) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284316102788) (lf 1035922479140995116) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 100344237589254090412032012) (lf 1022408385615937568) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642341) (lf 6493947549655459119124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 8117450188125295378468) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 8191210143922015158310) (lf 1335429)) (node (lf 3288670245) (lf 426030) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1022435873809694758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063144) (lf 8560009907512451268628) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489035) (lf 94563637493765) (lf 8560280146579838173246) (lf 5167489035)) (node (lf 16174686377) (lf 8412553067204515938358) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 7674539165976971395084) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 6789122477532624715798) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 12483354682) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9298185946023162839116) (lf 1531963) (lf 1531963)) (node (lf 122059885199514) (lf 7231790287708884205582) (lf 122059885199514) (lf 122059885199514)) (node (lf 113643491687329514818043960) (lf 6789194537325686030362) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1812127759) (lf 16643981319) (lf 1812127759) (lf 1812127759)) (node (lf 127008023060679) (lf 990868890479984652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 7305739393590442262542) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 7305766425083811184672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3457381) (lf 7674728336952530599984) (lf 565253)) (node (lf 8560118009301034123428) (lf 123151745450030) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523156041) (lf 1044959921273897028) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958115) (lf 7969786154746709934100) (lf 1958115) (lf 1958115))) (node (node (lf 79174434898054) (lf 100064618266670) (lf 8191345269503022563398) (lf 79174434898054)) (node (lf 31339638464533) (lf 131953610063926) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 7010501415318493364236) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 7674593214670058078230) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 117656804573262) (lf 2214797333) (lf 2214797333)) (node (lf 16980074669) (lf 1135024762163740756) (lf 16980074669) (lf 16980074669)) (node (lf 138553499295948) (lf 7674521152677973508110) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 7969849208440028119066) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 94563234906156) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 1022413882368851988) (lf 7047094345) (lf 7047094345)) (node (lf 134706081079493) (lf 7969885230639977381902) (lf 134706081079493) (lf 134706081079493)) (node (lf 3309873) (lf 8560181050895361425440) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3359091) (lf 7674701319752812838968) (lf 598041)) (node (lf 11068532857727317475340) (lf 918836583665713204) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178579089) (lf 8190993956846249820172) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389500973) (lf 8191210134026410508308) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 5637570565) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 1026922976333430842) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 7969822179145682452492) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131093) (lf 7969849206241004863510) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822190145161576596) (lf 688135) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450145) (lf 125358687682646) (lf 1450145) (lf 1450145)) (node (lf 6510338129) (lf 8559982882616152113166) (lf 6510338129) (lf 6510338129)) (node (lf 3416479) (lf 6125057710773940551712) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 918828887621337132) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1022431474689376278) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 6493929535256949604372) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 7010555471708161441828) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646745) (lf 3506557) (lf 8191345261806441168952) (lf 1646745)) (node (lf 34637770711055) (lf 123151745450036) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 8559955859918876213260) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 8560280123490093989908) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 12214255621) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1008918473160114252) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 8191291194421656813580) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798679) (lf 8560289131788860375062) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241394701) (lf 1135032458745249797) (lf 6241394701) (lf 6241394701)) (node (lf 55530505183301) (lf 136354743648356) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179345) (lf 8117306060842591354894) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 6789194540624220913696) (lf 3162383) (lf 3162383))) (node (node (lf 88859811084653856798556166) (lf 9150548925446248644652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114897932) (lf 1022431475360464928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404901) (lf 7674539170375017906196) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 8560289139485441769508) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 7010591507102250238000) (lf 1335431)) (node (lf 7046832169) (lf 1135007169977434158) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 1022435874480783408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052578913616040) (lf 7674584206371291693076) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743115) (lf 1008900883591462956) (lf 8191246189211708604484) (lf 95117487743115)) (node (lf 3691421747) (lf 9150503894947532996662) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 8559982881516640485388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 7674566193072293806102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782161559) (lf 963882479503720524) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104749883086422042) (lf 126457528238156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 8117234003248553295886) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238745) (lf 7969786158045244817434) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375563279) (lf 16912539772) (lf 6375563279) (lf 6375563279)) (node (lf 8486466154191170060422) (lf 1022399588314824718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 7305766415188206534670) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 8191210140623480274976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3408231) (lf 8117459201921619902512) (lf 1613957)) (node (lf 11611234467) (lf 14362001454) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 1044959922616074328) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859755) (lf 7010591491709087449108) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 9060384814) (lf 8191345275000580702288) (lf 1187857)) (node (lf 11363716796102272647188) (lf 918836583800078394) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068439) (lf 8117315066942334484492) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 7674638250666331865110) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 138546787237893) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 15033172052) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338127) (lf 8559964868217642598414) (lf 6510338127) (lf 6510338127)) (node (lf 16980549853) (lf 7674737332057157451802) (lf 16980549853) (lf 16980549853))) (node (node (lf 2617548835) (lf 1116987273641361452) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 972858890016981012) (lf 14564270279) (lf 14564270279)) (node (lf 8707908163813707907236) (lf 8117504219226196017166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 8560226086891635212320) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3539315) (lf 7674728341350577111096) (lf 1187975)) (node (lf 11611234445) (lf 1026922976333217844) (lf 11611234445) (lf 11611234445)) (node (lf 1008921229187940496) (lf 5903624713299868942348) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175177933) (lf 8560172037099036901396) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 131950455947316) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 8265105217603160948794) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 7305766414088694906892) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 7305793441184017317910) (lf 8389566517) (lf 8389566517))) (node (node (lf 483355) (lf 1135024762902249558) (lf 483355) (lf 483355)) (node (lf 4765294659) (lf 9298276023513268551766) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 6789122473134578204686) (lf 6510321753) (lf 6510321753)) (node (lf 3383707) (lf 7305649331493499338784) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044227608580) (lf 9150503889449974857772) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663115) (lf 1044959918186889238) (lf 1663115) (lf 1663115)) (node (lf 9076843046387410583718) (lf 7305586274501646270484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 8117396144929766834212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1812045835) (lf 3277185) (lf 7969876249829001691198) (lf 1812045835)) (node (lf 1450033) (lf 688180) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 7010438364923710062604) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194343) (lf 6493947550754970746902) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 918836583665713157) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 1008918473160163404) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454455960) (lf 8560262104693537964044) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 7010483408616565243930) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279072873453092876) (lf 1080990363466727526) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926681079912863791333380) (lf 138553901154406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 7674593210272011567118) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 7674638256163890004000) (lf 3375389) (lf 3375389))) (node (node (lf 127005875314855) (lf 123156845821996) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 1022408385884373028) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 8559982885914686996500) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 8191147093527231856678) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286731) (lf 3342673) (lf 8117396146029278461990) (lf 286731)) (node (lf 1035927981128999046) (lf 138550008840236) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306960662733) (lf 1022431475628900388) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 7010483405318030360596) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 94561490010117) (lf 7969930293024530235454) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 15301640244) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400632852) (lf 8191029985643268849676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 7674539171474529533974) (lf 7584161841) (lf 7584161841))) (node (node (lf 5704458261) (lf 1026922976333217799) (lf 5704458261) (lf 5704458261)) (node (lf 12416639129) (lf 117661435084876) (lf 12416639129) (lf 12416639129)) (node (lf 14832722075) (lf 5682263785514463297550) (lf 14832722075) (lf 14832722075)) (node (lf 1117028512710705334) (lf 8117288053041151606810) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612443) (lf 1135039056553410672) (lf 6375612443) (lf 6375612443)) (node (lf 1026930679425286276) (lf 1022398488668962828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764448) (lf 7231916388498450808846) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 7010591498306157215776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3440993) (lf 7231979457584931782704) (lf 1335443)) (node (lf 15637749927) (lf 1008918473160097838) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 1022435875017654328) (lf 52232104501263) (lf 52232104501263)) (node (lf 811051) (lf 6789149498030877360148) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 1080958477629521964) (lf 8191345268403510935620) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 12214501430) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 7231844329804901122060) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085497268139327664) (lf 6125057705276382412822) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870386017198214) (lf 1080976068271767557) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12550824091) (lf 688206) (lf 12550824091) (lf 12550824091)) (node (lf 6241820749) (lf 6051207674188580175886) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 7674674281662374150170) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375858191) (lf 963864884029014060) (lf 6375858191) (lf 6375858191)) (node (lf 5436416071) (lf 972855591482097678) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 8560145012202737745934) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 8117450185926272122912) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3309929) (lf 8191291214212866113584) (lf 1171591)) (node (lf 837764100167843978) (lf 15435874350) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901350691461298487312) (lf 5903597691702104670220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8389533805) (lf 8191183112428646236180) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731789) (lf 376837) (lf 8560289168072744091736) (lf 2214731789)) (node (lf 31339772698647) (lf 9150503897146556252218) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 7969786150348663422988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 7305739397988488773654) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 117656804573268) (lf 14563877015) (lf 14563877015)) (node (lf 12819316918) (lf 16107044948) (lf 12819316918) (lf 12819316918)) (node (lf 53332690051161) (lf 7010456380421731205134) (lf 53332690051161) (lf 53332690051161)) (node (lf 8389533793) (lf 8117504225823265783834) (lf 8389533793) (lf 8389533793))) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 1044959918052671508) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798918) (lf 8191345238716696985614) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 8560280130087163756576) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3187075) (lf 7969885253729721565240) (lf 1253509)) (node (lf 11611185293) (lf 1008918473160097844) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 7010429357724455305228) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 8117504222524730900500) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 1089588) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322647) (lf 123157785346106) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 8560145011103226118156) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114405) (lf 8191246163922941165590) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214813709) (lf 15033475168) (lf 2214813709) (lf 2214813709)) (node (lf 8338874188302428700867) (lf 125359358771296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7969714093854136991758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 6494001599448057430048) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 11543363628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140365) (lf 1022418280818081818) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273498697) (lf 8559964871516177481748) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178821) (lf 8117423166527531106340) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7674701309857208188966) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 5234917422) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1022421580158320678) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803273) (lf 7969714097152671875092) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624369291) (lf 918828891043889196) (lf 8117540274411494113342) (lf 13624369291)) (node (lf 11879686289) (lf 16912449588) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 6789095450437302304780) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 8559982887014198624278) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10000416900) (lf 1135009369000722437) (lf 10000416900) (lf 10000416900)) (node (lf 16711622825) (lf 123158993305676) (lf 16711622825) (lf 16711622825)) (node (lf 122060556353690) (lf 6493920524759159963662) (lf 122060556353690) (lf 122060556353690)) (node (lf 8121032761) (lf 7010501423015074758682) (lf 8121032761) (lf 8121032761))) (node (node (lf 4228128783) (lf 16107233392) (lf 4228128783) (lf 4228128783)) (node (lf 56630687948871) (lf 1022424876948422668) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 8191147080333092323342) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 8117396142730743578656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3375461) (lf 8191210149419573297200) (lf 106501)) (node (lf 12416589993) (lf 13690830894) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929432590) (lf 1022435875420307518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941731) (lf 6789194534027151147028) (lf 1941731) (lf 1941731))) (node (node (lf 5301739535) (lf 11543085063) (lf 8117540278809540624454) (lf 5301739535)) (node (lf 12550824083) (lf 8855464076158700388406) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 8117288045344570212364) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 8191093041535610290198) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 13691314252) (lf 2214797335) (lf 2214797335)) (node (lf 855786745484361882) (lf 16107044942) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980386013) (lf 7010438366023221690382) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 7231979445490303877146) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 270361) (lf 819749693805723692) (lf 270361) (lf 270361)) (node (lf 5973286981) (lf 1022405086275698708) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644037) (lf 8191237152325639897102) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211569) (lf 7969885240535582031904) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598023) (lf 3285391) (lf 8560280138883256778800) (lf 598023)) (node (lf 11068532859376786292772) (lf 837769590141796404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178579145) (lf 7674485122781442850828) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693645) (lf 7674701299961603538964) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 102258474123269) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 1116994970222968890) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 7010591487311040937996) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 8191183113528157863958) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 131950455947348) (lf 12416458905) (lf 12416458905)) (node (lf 12819243169) (lf 8855446079352376918102) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018385) (lf 7969687072256372719630) (lf 53332690018385) (lf 53332690018385)) (node (lf 1729450434685173856) (lf 8191327230915257237530) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 55528894275619) (lf 9150422824656682041388) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (node (lf 131407277777095) (lf 5903633724897170210836) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 7010510435711887654948) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384593) (lf 3416479) (lf 8191291218610912624696) (lf 1384593)) (node (lf 34637904994343) (lf 5637783604) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761491) (lf 7969660049559096819724) (lf 1761491) (lf 1761491)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 131953878499386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 8191237151226128269324) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147495) (lf 8191327228716233981974) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241345549) (lf 1080989263955099748) (lf 6241345549) (lf 6241345549)) (node (lf 46734412128323) (lf 138553498501216) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212121) (lf 6125057700878335901710) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244301) (lf 7969741125347505913888) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1116987273641623596) (lf 1368103) (lf 1368103)) (node (lf 100344827885064449117683724) (lf 1022413883174158368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454227529) (lf 6789095454835348815892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 7674737337554715590692) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 8560145025396877279270) (lf 1597573)) (node (lf 3825541157) (lf 100060793061422) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1044959919260631078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 6789140490831622602772) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167521805) (lf 94563637493767) (lf 7674737355146901635140) (lf 5167521805)) (node (lf 16174686353) (lf 102266795671606) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 7969687071156861091852) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856689) (lf 7010483406417541988374) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 112159246368844) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751532957909034) (lf 125358016593996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 7305577264003856629774) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 7010555466210603302938) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228079639) (lf 16644104312) (lf 4228079639) (lf 4228079639)) (node (lf 127008023044291) (lf 1022438071088152588) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 7674674275065304383502) (lf 1892579) (lf 1892579)) (node (lf 3326245) (lf 7674701306558673305632) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155205) (lf 3506533) (lf 8117450194722365145136) (lf 1155205)) (node (lf 3154485291) (lf 125351037141038) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 1022431477910601798) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958091) (lf 8117360107336654782484) (lf 1958091) (lf 1958091))) (node (node (lf 79174434898054) (lf 102258474074117) (lf 8560289158177139441734) (lf 79174434898054)) (node (lf 11363716797751741530148) (lf 9298276005921082507318) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631447) (lf 8117306059743079727116) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 8117315072439892623382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 123154362794062) (lf 3825410069) (lf 3825410069)) (node (lf 2072749) (lf 14362001492) (lf 2072749) (lf 2072749)) (node (lf 1826911) (lf 7969669057857863204878) (lf 1826911) (lf 1826911)) (node (lf 8389566557) (lf 8117423161029972967450) (lf 8389566557) (lf 8389566557))) (node (node (lf 15100813457) (lf 94563637559340) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1022418280415428628) (lf 7047159881) (lf 7047159881)) (node (lf 134705543946405) (lf 8117459183229922230286) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326257) (lf 7969930276531855818784) (lf 3326257) (lf 3326257)))) (node (node (node (lf 598057) (lf 3391859) (lf 8117423177522647384120) (lf 598057)) (node (lf 11068532859376786243596) (lf 102259816349748) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353737) (lf 8559928838321111941132) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315497005) (lf 8560145015501272629268) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 123151745187845) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 1080966172667183162) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 8117396131735627300876) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 8117423158830949711894) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1106004) (lf 1269787) (lf 1269787)) (node (lf 12416589985) (lf 8855473100950141190230) (lf 12416589985) (lf 12416589985)) (node (lf 53332689952801) (lf 6051252710184853962766) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 6493992592248802672672) (lf 3449251) (lf 3449251))) (node (node (lf 88253503491431971867082756) (lf 7896125292435443646508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679563) (lf 1022435872735952918) (lf 1679563) (lf 1679563)) (node (lf 131407143297191) (lf 6789077440436839301140) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 7674638258362913259556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646761) (lf 3539325) (lf 8560289150480558047288) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 125351037141044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728659) (lf 5682272791614206427148) (lf 1728659) (lf 1728659)) (node (lf 7449927759) (lf 8560289130689348747284) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 12214902838) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1117004865827618892) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570648) (lf 8560226075896518934540) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986798647) (lf 6125039693076896153626) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241296397) (lf 15301640197) (lf 6241296397) (lf 6241296397)) (node (lf 55531042054213) (lf 138553766936676) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179297) (lf 8191093037137563779086) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 7010555469509138186272) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120685952419553286) (lf 117659287601196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 1022435873407041568) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835916005) (lf 7969687075554907602964) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 6789194543922755797030) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 7674674293757002055728) (lf 1597575)) (node (lf 7046897705) (lf 12214255662) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139655) (lf 1022438073504071728) (lf 44535523139655) (lf 44535523139655)) (node (lf 909421) (lf 7969732111551181389844) (lf 909421) (lf 909421))) (node (node (lf 112711552835723) (lf 1026915279751708677) (lf 8117504248913009967172) (lf 112711552835723)) (node (lf 3959857203) (lf 9298077847537477845046) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 6125039685380314759180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587504) (lf 7969714098252183502870) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145171) (lf 1008918473160097797) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124557991190806554) (lf 131955086458956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 8191020979543525720078) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238713) (lf 8117360110635189665818) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375858203) (lf 94561490026540) (lf 6375858203) (lf 6375858203)) (node (lf 1035945575462789254) (lf 1022401787338113038) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731139018789) (lf 7674701296663068655630) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 8560145022098342395936) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3424615) (lf 8191246178216592326704) (lf 122887)) (node (lf 12550774955) (lf 1026943867054456878) (lf 12550774955) (lf 12550774955)) (node (lf 62127843418185) (lf 1044959922884509788) (lf 62127843418185) (lf 62127843418185)) (node (lf 1663147) (lf 7231952420594004721684) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 117656804573230) (lf 8560280156475442823248) (lf 1140973581)) (node (lf 11363716797751741415444) (lf 918836584202731578) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804116066455) (lf 6789194529629104635916) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 8117360108436166410262) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 138547525812302) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 1080989262411497556) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 5903651735997144842254) (lf 6376054863) (lf 6376054863)) (node (lf 16980484317) (lf 7969885237237047148570) (lf 16980484317) (lf 16980484317))) (node (node (lf 11208532131) (lf 11543150636) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1022435872601735188) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 8191291195521168441358) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 8117540257918819696672) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3252619) (lf 7969876246530466807864) (lf 1253511)) (node (lf 11879686309) (lf 1080966172666970164) (lf 11879686309) (lf 11879686309)) (node (lf 1080978823225868432) (lf 6051198665889813790732) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177901) (lf 7674737328758622568468) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 136347495333893) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 117660227125306) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 7674701295563557027852) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 7674728322658879438870) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 14362001413) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 136353804124246) (lf 13356277955) (lf 13356277955)) (node (lf 6510321745) (lf 7010483402019495477262) (lf 6510321745) (lf 6510321745)) (node (lf 3178761) (lf 7674584212968361459744) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130211) (lf 112161729380396) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679437) (lf 1022405086678351898) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 7674521155976508391444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 8191183121224739258404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597722763) (lf 3309953) (lf 8117450202418946539582) (lf 9597722763)) (node (lf 62125695688749) (lf 14362001460) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 7231799293808627335180) (lf 48933972254741) (lf 48933972254741)) (node (lf 16108085478) (lf 6789095455934860443670) (lf 16108085478) (lf 16108085478))) (node (node (lf 7748434236364146507923) (lf 102260219002885) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94300641405253634983526424) (lf 1080976068271833164) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967087315) (lf 8191345237617185357836) (lf 14967087315) (lf 14967087315)) (node (lf 16712130743) (lf 7231844337501482516506) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279072873855746060) (lf 15435874309) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 125907840311491) (lf 136355548954736) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 7969741115451901263886) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 7969786161343779700768) (lf 3440925) (lf 3440925))) (node (node (lf 127005875298467) (lf 125355869110316) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1022413883442593828) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404841) (lf 6051252713483388846100) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440975) (lf 8560081975002093977638) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548875) (lf 3375445) (lf 8560118003799113007142) (lf 548875)) (node (lf 1035927981061849222) (lf 100059182432302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 1022435873675477028) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388457) (lf 7231844334202947633172) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 837764092583575557) (lf 8117504245614475083838) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 15435874356) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974708232082422267924) (lf 5903651734897633214476) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 7969687076654419230742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704687637) (lf 1080966172666970117) (lf 5704687637) (lf 5704687637)) (node (lf 16711622839) (lf 8412724216084984234060) (lf 16711622839) (lf 16711622839)) (node (lf 14967005339) (lf 5903624714399380570126) (lf 14967005339) (lf 14967005339)) (node (lf 2039929) (lf 8191075029336124031002) (lf 2039929) (lf 2039929))) (node (node (lf 2214780943) (lf 16107044869) (lf 2214780943) (lf 2214780943)) (node (lf 1026932878448541828) (lf 1022401787203895308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714698912) (lf 7305703364793423233038) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 7305739403486046912544) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3473761) (lf 7674701315354766327856) (lf 1597587)) (node (lf 11879653541) (lf 1026932871938015278) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 1022438074040942648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 614443) (lf 7010510426915794632724) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 1116987273641295877) (lf 8560280149878373056580) (lf 918828891447050372)) (node (lf 12282388643) (lf 8265105215404137693238) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 7305631306099873546252) (lf 119311441748119) (lf 119311441748119)) (node (lf 958563) (lf 6493992586751244533782) (lf 958563) (lf 958563))) (node (node (lf 963870385950048390) (lf 1080976068271767559) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550758555) (lf 14362001486) (lf 12550758555) (lf 12550758555)) (node (lf 8389369941) (lf 6124994650483552600078) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521802424) (lf 7969822186842263846938) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960966120767406094) (lf 1008900880973807660) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5973286983) (lf 1022439170734014478) (lf 5973286983) (lf 5973286983)) (node (lf 134706081112293) (lf 7305793436785970806798) (lf 134706081112293) (lf 134706081112293)) (node (lf 3440943) (lf 8191237162221244547104) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1237127) (lf 3359083) (lf 8117540266714912718896) (lf 1237127)) (node (lf 1417261) (lf 16107044910) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 6124958620587021942796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194637) (lf 8560117993903508357140) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 1089582) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 112162668904506) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 8117360102938608271372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 7674674279463350894614) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 123151745449989) (lf 10805780629) (lf 10805780629)) (node (lf 1564857) (lf 1135043453861691476) (lf 1564857) (lf 1564857)) (node (lf 53332690051153) (lf 7231817309306648477710) (lf 53332690051153) (lf 53332690051153)) (node (lf 8121098337) (lf 8191291202118238208026) (lf 8121098337) (lf 8121098337))) (node (node (lf 8338730055520019054755) (lf 7527109346167288709164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798886) (lf 8560280120191559106574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 8560289137286418513952) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3219847) (lf 8191246182614638837816) (lf 1384581)) (node (lf 15906218149) (lf 1080976068271767604) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 8191291198819703324692) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 425991) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 8855464078357723643962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 7305793435686459179020) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549861) (lf 8117504223624242528278) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241394715) (lf 15033171975) (lf 6241394715) (lf 6241394715)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 8117288046444081840142) (lf 6510288929) (lf 6510288929)) (node (lf 3326217) (lf 6789149504627947126816) (lf 3326217) (lf 3326217))) (node (node (lf 1026913085091496068) (lf 963864884029325356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458639373) (lf 1044959918455324698) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642343) (lf 5903651739295679725588) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 8191210142822503530532) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 7969849215037097885734) (lf 1138821)) (node (lf 3825541159) (lf 5637570606) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 1022424878693253158) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803241) (lf 8117288049742616723476) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 94563234840583) (lf 8191327250706466537534) (lf 7453250302387237781643)) (node (lf 16174686381) (lf 7527109351664846848054) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 7010456379322219577356) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 6125039690877872898070) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10201768068) (lf 12482723845) (lf 10201768068) (lf 10201768068)) (node (lf 16711622809) (lf 8855464088253328293964) (lf 16711622809) (lf 16711622809)) (node (lf 122060556288154) (lf 6789068429939049660430) (lf 122060556288154) (lf 122060556288154)) (node (lf 8120901689) (lf 6789149501329412243482) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375612431) (lf 16643981317) (lf 6375612431) (lf 6375612431)) (node (lf 98530627489893313900199942) (lf 972854491970469900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 8560081961807954444302) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 8191183119025716002848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3391845) (lf 8560145030894435418160) (lf 172037)) (node (lf 15637815465) (lf 5637783598) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644899552838074382) (lf 1044959920871243838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 7010555462912068419604) (lf 1941707) (lf 1941707))) (node (node (lf 5301985295) (lf 11543830572) (lf 8191327255104513048646) (lf 5301985295)) (node (lf 837769598262853778) (lf 125356540198966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415303) (lf 8191075021639542636556) (lf 135804250415303) (lf 135804250415303)) (node (lf 811091) (lf 7010510428015306260502) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 5637783557) (lf 3825410071) (lf 3825410071)) (node (lf 1532077) (lf 16643981390) (lf 1532077) (lf 1532077)) (node (lf 16980353229) (lf 7231799294908138962958) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 7305766421785276301338) (lf 1024123) (lf 1024123))) (node (node (lf 270353) (lf 837764092583641132) (lf 270353) (lf 270353)) (node (lf 7047028805) (lf 1022407285298987028) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 8560172033800502018062) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 8117459193125526880288) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598021) (lf 3457393) (lf 8560289146082511536176) (lf 598021)) (node (lf 90673421184014633310388236) (lf 100061195714612) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353741) (lf 7969633027961332547596) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693613) (lf 7969849205141493235732) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 112155286732805) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 12482887738) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 7231952416195958210572) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389599349) (lf 7305766419586253045782) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 688133) (lf 14563942553) (lf 14563942553)) (node (lf 1515697) (lf 123159664394326) (lf 1515697) (lf 1515697)) (node (lf 6510338137) (lf 8117261024846317568014) (lf 6510338137) (lf 6510338137)) (node (lf 3162371) (lf 8560262112390119358490) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 102266124582956) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214723) (lf 1022413882503069718) (lf 5302214723) (lf 5302214723)) (node (lf 131407277777063) (lf 6051207677487115059220) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227961) (lf 8560036937906308562980) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646737) (lf 3441021) (lf 8117540271112959230008) (lf 1646737)) (node (lf 26941189316623) (lf 131948912164916) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 8117234002149041668108) (lf 14430134467) (lf 14430134467)) (node (lf 7584211047) (lf 8560262109091584475156) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 1080963975187660854) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 136351925076026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 8117459182130410602508) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147479) (lf 8191345243114743496726) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214764557) (lf 1117018059967332357) (lf 2214764557) (lf 2214764557)) (node (lf 55530505150531) (lf 126459138850916) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212113) (lf 7010501416418004992014) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293453) (lf 8117315077937450762272) (lf 3293453) (lf 3293453))) (node (node (lf 56628540203047) (lf 11543412780) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 1022418281220735008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227497) (lf 7010456383720266088468) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 8117504231320823922724) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 8117504232420335550502) (lf 1138823)) (node (lf 7046766629) (lf 100061195714606) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 1022418282294476848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 7010501419716539875348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167751181) (lf 94567060373548) (lf 7969885260326791331908) (lf 5167751181)) (node (lf 1080961228892078224) (lf 918834385179476022) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 8117261023746805940236) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057660081) (lf 7231844335302459260950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615582834835) (lf 112155823800325) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957909018) (lf 8855473095452583051340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555767885) (lf 7674512145478718750734) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775456441) (lf 7305703371390492999706) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375563287) (lf 16912449541) (lf 6375563287) (lf 6375563287)) (node (lf 963880284776317062) (lf 1044959917515800588) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859779) (lf 8117396132835138928654) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 7969849211738563002400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3539301) (lf 8191237171017337569328) (lf 1220741)) (node (lf 3959791659) (lf 131948912214062) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434573) (lf 1022435876628267088) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958059) (lf 8191147083631627206676) (lf 1958059) (lf 1958059))) (node (node (lf 9664848006) (lf 112159246352430) (lf 8117540284307098763344) (lf 9664848006)) (node (lf 11363716797751741530132) (lf 136351656640566) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068487) (lf 7010510422517748121612) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 8191102048734865047574) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 131948912164869) (lf 5972893717) (lf 5972893717)) (node (lf 16912957612) (lf 1080987063388209236) (lf 16912957612) (lf 16912957612)) (node (lf 53332690001999) (lf 8117243010447808053262) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389501021) (lf 8191210137324945391642) (lf 8389501021) (lf 8389501021))) (node (node (lf 123156108083344) (lf 1008900880973856812) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 1022421578950361108) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229124) (lf 8191246159524894654478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 8117504229121800667168) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 8191210153817619808312) (lf 79791760605869320014184452)) (node (lf 11879686315) (lf 102260219002932) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353681) (lf 5534689831825006821388) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177957) (lf 7674728321559367811092) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 125351036878853) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669479) (lf 1116994970223018042) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 8191183108030599725068) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 8191210135125922136086) (lf 8389566565) (lf 8389566565))) (node (node (lf 221203) (lf 1008923973335646294) (lf 221203) (lf 221203)) (node (lf 104465954111648) (lf 126458199326806) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338081) (lf 6125039686479826386958) (lf 6510338081) (lf 6510338081)) (node (lf 3514795) (lf 6789140497428692369440) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 8265060173910305767468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 990874388038123542) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394310) (lf 7010438369321756573716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 8117360116132747804708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7305793463174249873470) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 126450682986548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972369477) (lf 5903633720499123699724) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449927727) (lf 5903651740395191353366) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 12214255623) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 1135019264605536332) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117012018962432152) (lf 8117540246923703418892) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986667575) (lf 6493974574551758274586) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279072873855795220) (lf 15301910628) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7010510423617259749390) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 7231916398394055458848) (lf 3162391) (lf 3162391))) (node (node (lf 100616656707747) (lf 8486511174787770613804) (lf 100616656707747) (lf 100616656707747)) (node (lf 121510062301387) (lf 1022438072430329888) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608659625) (lf 8117261028144852451348) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440973) (lf 7969786164642314584102) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 8117396151526836600880) (lf 1204363)) (node (lf 11342766245) (lf 1026922976333217838) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1044959919931719728) (lf 52232238784583) (lf 52232238784583)) (node (lf 893027) (lf 8117306064141126238228) (lf 893027) (lf 893027))) (node (node (lf 112711552868493) (lf 1026915279751708679) (lf 8191291225207982391364) (lf 112711552868493)) (node (lf 3557187619) (lf 112162400469046) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 6493974566855176880140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8892402629997261095088) (lf 8117288050842128351254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 819738705199775878) (lf 1026932871938015237) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819325107) (lf 136353133035596) (lf 12819325107) (lf 12819325107)) (node (lf 6510321741) (lf 8559955861018387841038) (lf 6510321741) (lf 6510321741)) (node (lf 136905641107641) (lf 8191147086930162090010) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4228046863) (lf 837764092583591980) (lf 4228046863) (lf 4228046863)) (node (lf 1035945575395639430) (lf 1022405085873045518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 107598678076773038304280644) (lf 7969849201842958352398) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 7305793446681575456800) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3457383) (lf 8560181059691454447664) (lf 188423)) (node (lf 11611234443) (lf 1135030259721961518) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 1044959923018727518) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071986468854513834) (lf 7674674278363839266836) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 2214731791) (lf 125353386082350) (lf 8560289163674697580624) (lf 2214731791)) (node (lf 1499191) (lf 8265060181606887161914) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 7010555458514021908492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 8191147084731138834454) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 638981) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 15301640276) (lf 4228341807) (lf 4228341807)) (node (lf 15101321431) (lf 6125012664882062114830) (lf 15101321431) (lf 15101321431)) (node (lf 139104597410012) (lf 8117459189826991996954) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 11476967587) (lf 6863008545114027376684) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 972858891627593748) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 8560226076996030562318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 8191327234213792120864) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384583) (lf 3424633) (lf 8117450199120411656248) (lf 1384583)) (node (lf 97318390243469) (lf 12482723892) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 6124985642184786214924) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16980484325) (lf 8117459186528457113620) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 138546787024901) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 8412724206189379584058) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048137830297584074776) (lf 7969849200743446724620) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564533) (lf 8117450180428713984022) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 14362402902) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 138552827412566) (lf 13624713411) (lf 13624713411)) (node (lf 53332555735073) (lf 7231844330904412749838) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 7969732118148251156512) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565667) (lf 94563637772332) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688581) (lf 1022407285701640218) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 7969669061156398088212) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 7231979450987862016036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10403029131) (lf 3342721) (lf 8560172060188781084734) (lf 10403029131)) (node (lf 62125695672361) (lf 1080987063388209204) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 7674521151578461880332) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 7010456384819777716246) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 102263641767994) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 13690896460) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967087307) (lf 8560280119092047478796) (lf 14967087307) (lf 14967087307)) (node (lf 16577781975) (lf 7305631313796454940698) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813719) (lf 15436128358) (lf 2214813719) (lf 2214813719)) (node (lf 125907840344261) (lf 138554572243056) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 8117315068041846112270) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 8117360113933724549152) (lf 3473693) (lf 3473693))) (node (node (lf 819747502366670982) (lf 126455380754476) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301381) (lf 1022418281489170468) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 6125039689778361270292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 7010591501604692099110) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p37612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f44bb88ab051e47648f785df07be25fa009c05900ce004c034801523fa07fc8f88039006a47fc01d883d1d4a23d402c8067002607fc4558039118e23944bb897f03a607bc1a08fcc9d4b00ec41e806900ce0054009805923fa00e401a91ff03fe47c475252018b1e20b43db85a1056a177c17987249d4b00440328059023e003c03180b300ce004c0ff8039118e23944bb88f5115625fc0e981ef1d4947c62ca91f09d4b3a946b6834b030e3d4a8ffc28f047a09aa8fec6fd060e0a941a191db05d645dc10085f90cf61cac2eb84b1072d47ee3de87a190a21e828fcc0350076113c20d51f782d22f728facef71c0205a464f50d1847243428f9cef5193a05a46ff51f18bf21be48eb4f0f9e1e38940b18f6684af095c31f51ef8bf247b633d869c8fff21443ff51eb9caa33940b78f9c99b300dc01a803b1c923e44314c16f19b10f7e325858f0db61cbc01a803b122218a44638239053a0c541e587d510ee20b4434859f0e7214541ef8419125518a648888c704720a7418a86770c5147a615786caa3cf1cc411c833b062947962bf81b6a3c70ad4419c83310a21ef28f0c24d23bf20c4430879ea3bb18dc350515f9ab60acc68350519c920acc82842778cee1bd40f7915f04ed476e183834305d1476601a80390d3a18dc13551d78cf617628eac6fb09ca1c8a8e9c3070dfa1c9241ec59323a51ff641e88610ff9474e37286030b6d468642888328ec321743b08056888f111c8d08056a357015c8d581d4a3a320c4430886ea39f083c8a151cd828601da3bbc8650eed472e277807690ab21b442a86b4a393124c49951c7875a13828e2c28505fe470e3e787aea38302bc59851bf89de46f622b80768f8b21843e251bb8dbe215e43088570d691ee643687b89037217440d477390ca1dca8dcc33b157146de379849b102e17123b5c8670ed546d60a780df00ed46ce116828f03c546c60708076a35f201c24251ad80ae075c8d5c78d0ebd46a686a87c2a34f13843b1c0570ec620728d0d1a10ec1469622491a39036468642e8802a33f0d3c34e519d8eea1e3e42e878ea33725dc4bc8076a333035c03b5197852a0a4c03b519585e20ba407981430241464e10981d4a3131bdc8c4481590c22052400c82b1001464607180768fbf1f8c3ef5159878e186a41fc851107d18a631491590fb5463e8728868a2b716448ad518d81aa02d28c5c6390d8a14428c4c113059d461e1c685c4a30b147c32a809721c5460e0b381711bdd460604b837707e145fe1528343065945f61e18076a2f71d8c02b50c78c7a090412190c68f9f21743e747d390421f4a3adc75b0f3921264248628a2db1b2415582ad22da144a435c50d0d920cb23a9c75310d545060378073036d20a60578d688eaf1d5c41444f580ae450418044f181e6049a263c4f100e613d2260c4c70d8213022e5c5910b9545e6112821f0b7145de2ca85990401211e3ad88470c5145d639c91738c5221a443b8846a2e31fec41587a2a2df02340ae916d87b200aa8b5c3d707a600aa8b4c5970b3200aa8b3c8710ff321443fc51658c9210dc8b1c3cd012e0fba8b0c66922391eae2c986e70cbe16e23acc7590f55457e2e387a722bb218441e515b871a172a40bc83f10a2205a8acc85110910c7611c82a30639455e0a2811ea2ab119c24d515388da142a8a8c52f0e7d453e3448683209d1ea642887a8a29b02e405b801f00d604828a5c0d301aa0d5a8a4c0eb0215451e02481fea28b1bf41838728a2870bfc02b91418fa21d8e4268762a27f0aa436580f705d544f61ae8398a27701242e78200a27300e410f81bd03cd44de024822103fd028601a8261014144d6236850ca26703c407786caa263047c3818120821300dc1548108821f00dc087512f8d861b2425f512d8aee1a82251c4a309561b2a7d5cfab1f5a0e947da4fab874e0ec47d5512b806e052403b510d8ba60ef488651298b2a175431f5127837a07921b1c04b06c60e5a892c04904760802891c5930b2e0e0a890cf9307523e727cfcf9f074a0e8c7d04f9f9f560eac7cf511fa23e3ecc1d18fa8a23f0ea41d78f9e86570cac0e18244a23b08f431f511b841a084c7a9510d8092443288cc0ed0211445e7b185011ec144560b0832b2227142431f511181da0524084510f87aa18fa886c20300520e6a885c3b908c1442602583bd00ed3eee34286891f75441e1329102a20b0c8c0b05103806a0282880c7ad0f1b219c3c650ff843e01240de8202a1fb012411082048fdb21943f647d7889601da3c3c7d710da1e1a0d4c33f015e06a287dc1d30ea943e6186830f00ed43de1e38076a1eb43d439c88690eb61f5442983150c4a1ad287ac61f0c461ad418a885710c21f62879c0eb02191d5629283770dba025c2c785a510621d54878c79f0fee43be869862707e143b603584f290971fec3148757109543ae23384cd093543a6236851321cf0f641cc50e590ee1f5222fc2a7060607dc174445988b201bc22f50e3886a0f341f749a99352144a869c65521a5433e2c786df0c9e433a870c1070909437e2c985b6a1bb1c0c36550db87aa144286cc2370631435e1e08722a1ab21b43eb50d3812e094a868c29d0629433e0e985a4a19b0a8c18d50cb86ba0edc3728384a193025c0bc50c78a2226a623984750055184e11c82371351184630880750c25) (ReplayFast.packedGroup 6 0x1e040bc52a58d964a6e1b08380a2f317d42eb85db0c5645e494d52a38382078a950c10709124a7e39c880d10e54a76293873889371be42fa87230e4a132c186849b0716175c2ed862b2537451c0de85b8a5330d741cb529782b6492a92dc53124b54a56112861aa52708948a35291838a451a947c0f322614a361bc87e100ad4a2e268849aa513197c373873ea50f0eec1de8722a50b1d4c40945b78c1216da941c66106fe437a930c65f24c14a06371923d24ff0f243935175879a45d293ec0f324f7050c08f50e188ce4382556c02707312a8e0a884fa93872a6455689c321f62a8a93cc1b521f149de1188614a4eb1ecc3af52738292042a938c29d062d49be77f84931e0549b6157802102c149ae0e9914ca4d3021405c52678ebe1ecc14251bf8c9a46fa83ac70f0e1641d2862d0c520e1499636c8738a4c7194c39c4f4f9e4e1c347a752618dce437a92fc6e70cbe4976296873ea4b7199439f5259810a463292bc08501694956317873ea4a703cc0b0525189961caa864c1b12191493e2cf8481249b203441a524b84721ce48c78318a493035c05b50c58e1a43128a8c66522a1491e295850aa2eb1cbc11c9174a48b08648a15243844e07aa91ec6e30e4948e61178614a4670a341448076a44303cc08f521d8ebe1ecc143521b898212fc238811ea403177c2cf51db8a7e454a8dfc3770b3d46de3258738a367035405b5195846a21228c9c1392285461e3a78750a29b1b7c90050f5808648f2874c0432471436639790f481670114059430b8b260c2a868c2a9243543362c891b690ff11548df487da40e46522dbc5930b6d09de2c8827690ef00e48d9486d8de6461a433c04b21d11d5632a875490cb0fdc91941ff8d8207fa430c1712441217e39890d090bb0a948ed485b8df6487242cc73121b121460189192909b011c8a6431d86760c7241cc07f220917262c885c886331cc418c459f8b1e167a2e2c5910b89075e01881d683b300c40ec41d5806207521bdc03306f50de60198378813300b404c4115807e0452058c03d016107ce02081f283e301040f841db8062076a0fac04103e920be39890cc8723010c1c8438f80860e3a2e3c5910b8d20ae436882e8ecb21dc3b2481190ee20e23f8c87710211e1643b87848f3721343cd4791909a1e423d8c84d0f611fa642e87e88fc721743f847c98fc61f223e0c7e30f811e963f187a48f071f8c3c1481990562062406c82b10191fee41587fa8f1320ac3c4478190561e02424c8511091213e428884e9063218442f47bb90c21eea404c86110111fae43088308fc31f843f548058fc22012422c7e110fd1fce3f087f29043208442247b390421eca3c9c8210f25214e410887c801b219c00647e790ce1f9a3a7c8650e9d1e5e43287968d6b216c35a476790b21ad23b2c8530d69015e3b380568ebf1d9402b475d8ebe015a3a8c75d00ad00363a8800c862b1cc418a43178e620c5a18dc73106351ce639787388b43163c2d045a38b1e168a2d2c58f0b4943ee32a90faa1cf012c873522f808a48ba8abc04722ad4636022918ca3af16548eb51f98cb647e2898c0472261490610f91468143036c05051798b2645e28a4c037229144f6025913c89e3011c2785127843e449a195c08b0655444601b9110a21b08948865119806e446291fc07f220d080602482008407012410142078092081a1cdc04b07350e7e025839e8733012c1cc439780960e5a1cec04b07390816024820483cb00e40f240a7806a029a051c0350145071e2cc81c686cb165c1b2410d806e043205cc045017117762ca85dca1e700dc8794121808e0482091c0470245049e0238126824b011c09240b7808a02da05ac0450169029601a80a4815300d4054410b806e042a08fc047023d16e62c985b88b7b164c2de45db8b2a176a2ecc5950bb1175e2ca85d683c700e40f141eb807207aa0f3c03903cd07a601c81e8870700ec1c1438180760e021c3c03b070d0e1601d8384871300ec1c445bb8b2616ea2dfc5930b7d48c60229230a42300e4908483d8cae20f28bbc04922ed448e01d9122a19700ec865474f8e9e003291ec0cf247148ee0679142a4730e9422340b38166021c044863ea46f31dc6e681691ced48d631d824304821b2c237c46f08e200aa919c56f08b548c606b922f811202d2916c6e50c061c8a915c64f03a60932914c04b09810c2e2cc863b03ce09aa184c30b061116de37290d70b6d489e37d84c30d761c9a396cfa50b3a3d82395c72b0d6e1cb2912d1cb0b15488e6708e5102de3e628e5c4ed239548860b1816f192d487e0a281430e4d487627584c4a437481c01280f304020bc290cc6fd240e0bc4174919502360c261848076a42f485c0b8817318e1485e738816f19f9485637e860f06121c92909cf631c220acc7c7521180be006c0f3520f994638140ba8f98a41b13b42c585010b11482e6888e4d0842392a904ce671a3a10847305207808e012417852059a7a31140b48d06a407357c74b91ff83263bf28fec52506ee3a928eccd511a3a05a46294f399e0a3a7c0c98d669d4b396479c816919d524662c886770dea2462009c01311c901661e69174802726640098ea5118e004c02c833f12213a96123833680b3004c02c491983de171a3eac13522851d6e1f3891887bf1d6c3ea41ff8d76129c39340598076)) (q (ReplayFast.packedGroup 6 0xed47ce81d907422fc48be8225045608c41178f691eb23e147ba81bb058a1e4c1ee840307ea1004651824b0f3235741cc85cd269618fa3ccc05100aa09bc03c879903e14d1e1da8f9d075a3e441d38f9306ba0e841c185b11eb2166c1d88f9500aa0e649a685c10ba603740718f6919463dd40dd826f268d15162a28f99075a3e441d083a71f260d741d893599f2a0ffc1c04545874e3e4c1d68f910742151489e535787421e4a2a2c51507420e9c7c983ad1f220d749a984cb0b0a15129a3c24b03e64d1c0eb535580a20154137807903e61e6604c876b0f3115161d38f9307420eb47c8835d26a63e6c2a283a71f260ed47ce83a107623e541d68f910ba63da402581d926aa035c0718d5d1eea09bc5205355a2fa17f4230535389720e5a9a8c07f01454d361cc85f308b907660ec8f97075a3e441d38f9306ba0ed47ce83a117e20e041c285ad072e0e6437f934d1c0a4d3e899810ca69b07647cb83ad1f220ec47ca83ff1f32100c0ba8ca2a697021c05a53478f2e1e2a99cc4c70c06118a3bcc053009e01343bb874f022a06ec15f82031ed1076e1ff920e83b307640a88f85028a3a541d093371f2a076c7c883af07463e747c9839d0ba617447b482ef058a1de40a58e0500d64ce423085791f3211fc5525339889e4ce23bcc15100d6440422e41db83b24cdc7ca814b1c0a05447c2806b07424a64890877908ba19fc34c93231eea3d6415981da8ef3076499b8f9502961de299bc3a1074a0eac7c992991f21076603583a109ce076422d8f95074a0eac7c98f910f270d741c0477987fe100c90741d9a68e3e4424681451d2a052c70280e902a23e14029805507424cdc7ca83a507663e4c7ce835d227a0e142e9859b0b623da47ac82c503760acc08a81d90f261de299bd3471f22139c0a8814500d601c41d083f5080211848809121095e0d7489e8385266e19ec2ec934b0386017403280710d7a16e48a382a9005608fc0f1534b83860bac8a35349834235729a3c4e702a201ac1d083af07563e747ca846122031a641ab41db87420e241c0859b0046076c123824b014a328a0edc05100aa076c8808286a68b01e4058533f8af2118403580d701c635747cd933f268712c49a0c1a11d294cfe27c933d8e420d5a99dc3ab1f2a0eb47cb857907463e4c1d084a9267643b4230533b87463e4c1d083ab1f2a0eb47cb84a9073a15e41d78f9d267317e4263533787422fc4230845b0cb618fc346867b0732448299ac3a117e20e941d883b31f263e5c7ce913d06ba0e5c2e684a91f36108c6ae80b90112021c31f93338b520e12998c10b1c094cbe2d68384a65b0e8c1d58428a65701f406880b4a6531b1c35f82eca64f020406e80a2a64b1bf4174517d807645f2991c5b107114c8623684c2a63f030405f8f7a904303340618d58888b00bc01980311c3111062208051088917c63af88210be14c7698e8a8b0dc22d2298ec6d30daa29ea237c46f09854a8636d92a0a6371b2426153198376075298bc25f03c94c561c28410a6270cfc11c81a90f0e0c628a4c21924390036198800c86db0a9486e42bd8296043a14fc14f09e601bc0db4255968a2c745448b7121f62802006d1490a5614fc28a800c839f060c0bd4159812e05f20abc3cd232900365bf898713162d1458e8b2d16b21b642338651079a0cbc39c8a89140221c44378873020e4a8404b87f90f4220243dd878102f60db41b883ef090a05f40ac8157019a04ec0e5800d0eba073c12a82190579072e14f81cb0575126e24d8b76a29314545bf8b6922922d641978a8914021b6c96e886f10122d14870c4cd21c14c462338484a60303640545235828204928a4cb69131a26245bf85010a2a2cb41978a8914021b6c96e887110de1fe440487bb26022d14083931115660a94381917f048648d405c8a47015e4b2c3818343054a28045448989060e217437282eb224e2dc408d914903a63422988c29b056e0aec17982f50392074c5be8b710df6198437285bf0e4e0d9c265848aa61f034c05b530d84364872985c5bf0392434a984c1931ab94c1e3dd82b6a60b0a6c981c107056d4c0658e8b2d230a280296cc6d925b11276233849ca5ff1b6493152e38c9a4b8a5b0ca7f16c2074c4fc52fd81e60482166c29b05992b2e565843515854bee31b832ca5f3025c0bd52f7854a1b2a97ac1c906ce16fa541c6e1150629e2979c1d30dbe1682541c6dd15054bc637285bea5df0c1c3718726a5db1bb442b52eb854e0802974c62306354b9e3118738a5cb02bc1c6842ea5c70ddc2d252e1864a1b2a96fc6ff0d9545e63729178a5bb1b6c931449b8dca126a96dc6db0e714b663288738893b044c268849ca5870a8c96152d789a2120296ac6530499187e36d87670c3e1ce2250c113071a12825aac6f50dee2d52969c13f023d4b462c886f510ad4b3e3a18b7ca59b0cf457652cb96fa1d0c5b451958cf2465213ac0af0cf209d2964c17f03063b4a5a1c6cf0db22d0a963c76510d14b1603a807109f54b0e14d8a5ca583051409252bf81b2105295ec22304094aee0368071036d4ae62ef85b8a387470c14352b780d6118a95ac15b062d3bb677681871b85099e133863ea567050408f528b88ce4a2a958c6630b7d4abe3308384a55b021c05c52ab8102440a954c14d00ed491e1ea9246a2f31be48bc52a790e6) (q (ReplayFast.packedGroup 6 0x17841bd400b87f2102431f400985de1b0c17340038742000c7ba800901c63e541d283ab1f263e441ae838100063dd400480e31f2a03546ae83a51f2615147cb801500aa15b40054055874215147cb80031eea00240718f9507563e441d98f9d074a3e4c1ae80152666036c20b83630952161a00ac0031eea00240718f95074a3e4c2a28f9703b20e8400a84a909e500560018f750012038c7ca80d51aba0e947c985451f2e002e7cd9343266d00260018f75074200247c883af07563e747ca869908c2002c0ec80091f220e8c7c983af1f3a000c7ba822f221200541d58f950a8a3e5c1d08573072e1294923400b83b200247c883a31f260ebc7ce80031eea08bc88480371c0a00d465183ab1f2a1a642a28f970742118c2bc800b0eb63e62004c0031eea076401d80091f2a0e941d98f931f3a08bc88440098076000c7ba81d90742002402a822f00ee01247b483a10a8a3e5c00e932f008e3a547cc81d90702100407384f309f61bec39f872105de3e1416288eb0092011c17982c505de23b428c88f081cf01146ae80470f323a5202ac0090a8a3e5c1d0912106ba4d5c1fa83970952129428540098a8a3e5c1d0857907fe116a001c3a10006328c00480551f260e8c7c883a51f2a100c06e827b03b20e0400e80e722f901560018ca30a8a3e5c0ed84a909623e6c74a81150006328c00481d9006a01520edc0031946002413d85451f2e07641d0933d09ed0456068934880ab4424118827b06ad00261d08f9d22420ecc1d78f951f22100c3c940038742024400480031f3a44841d983af1f2a3e441ae81db0701000e00480031eb202441d080551f224c8c9a6835d1f260e940ed8f9480ab000c7ac822b007209ec2a28f9703b20e8c1d58f931f2a442406b8d5d267a0e8c7c985451f2e07641d0805509ed03a607c86ca8163035c05a40558a8a3e5c25484b126823e6a028c1c103cd00260018f590a8a3e5c0ec83a117e200247c883af07463e747c9805100aa042a03dc57909e5015611580252266014e2d781e680a31c5425784f68013000c7ac85451f2e07641d08bf10216009c1c285b10b6a448489984af2531000e0018e0503b2043a001c0090006092c04881d9074203fc90780531ed206ec03d8f9119b204546ae807904de014488480771f2600741d2935880a315147cb81d900a201541d0823101d23e147ca82b3266a07548ce80b0822b15147cb81d9074201148be80e91f2a0e947c9835d070a182c16f40e98af20ffc27d860f08c501ee04880ff241e0024001827b0a8a3e5c0ec83a107460eac99d8f931f2a15e499f807b2212039e118835680f700541cc85f909f5014e0ec83a10092089403b801519b20e8c7c9804f8ba60e62026d3491d29002e2a28f97075611fc7ca85791f3100268908f9d075e3e441ae83b31f2a07242a28f9703b20e841c283810cc216e437284f7096212a474a8f9b034249246ae4003839215147cb81d90742000c7ce912107660ebc7ca8f9106ba0e141c0866108a216e437284fa8007002c70280031f220eac7ca80d71aba01e41d18f9300da092c2a28f9703b201441d0804d06e602643b687690f1e01ec00480e910a23a5415984b11f0a1c8427b404d80063e441d58f9501ae357403c824b00a2013c026805500a6075c08a878b0f1e039c3a7876d06d20262029c0031f220e8c7c9806d00a504561d58f950496014402a81d70f1e1db404c836926b5002e0018f9107563e5406b800b1ab901ee1d18f93009e01341b5874f00a706e40dd8f690ba60802005c1d9021603ac0768e9503263bea002c48d09e5000e036824b03b201541d0800b0006001403c807b1aba3bec06b8f95074a3e4c1ae83850b36075c3c5878d0eee1f3488c85451f2e024402980551c0a483c08a935505bf0e841ae83810a8a3e5c0ec852b09f504562a28f9703b2014c1d082b31f0a1c8418884f7057e123425881151d290b6616c82d30d95002e005824b0a8a3e5c0ec805300a201541d083850712009c1ae83dd1f2602641d2876d1f2a1f3c22884fb0e0e1c847c2830105664cc2005c06d0496014402a859b0b5a0b7c1ee80990eda1dc43c7880503ae06e4004800b03763da43bc854308a23e5499a868908811de62a28f9703b20e845f8877909e63a54253935c85bf0e841c0835d1f260b7c1d28d5d01ae3e5216fc3a10b360e041b083590052009c2d6806d012209ec2a28f9703b22fc405580e5268e3a549ad81bb1ed24d749b084f709661b2c16f9146a6c3139438a812326bf0b7c365535d89e613ec25985f50d960b7c101535b849602442a28f9703b2014c027804d00aa0e840eb878b0f1a1d3c3e6810b1c0a483c080857909f64d56383872106023e129a3c59b049601549a381d70f160764027804d07420e04013835902161d3c0748e04a68f09ec04880ab01ca01b42a28f970372002400581bb1ed21de43ccc57326a91de62a28f9703b2014c02a83a109e613ec24687070e4217d43bc8f8504061f2c15f82fe8a8b0ec47ca854501ae35743cc9346a6ab06847cd479987623e542a280dd1946035c6ae80e31eea01b41d68f91074e3e4c1ae83b51f3a0e845f883dd07ea10041cc85c10b9a174c31f8f690f324d540dd8f59269b16c41c24799848e092c7ac85b1037e07922a2c5451d2a0eb47c883a71f260d7402583b11f2a) (ReplayFast.packedGroup 6 0x46c60ae802aa35305048d842cf85460b3c8d48314a917035405943e9879a0fa2a44c6e324b5521e96d829b258d521635d86c10e4d520e26086fb03fe12faa40c5970b2a1b1435f84bf28ef0ee41cc5469a8d251dc59d545b8dfa516aa3fc50f0a2211b42a0547d864e18faa3dcdc3092636daa3cc0af1a2151dea34852716d951d62fc872aa8ab5154208546d828251b4090947388ea142aa38d2af082d51a628d9468a8df0a941a1945aa8db0504a35d3ef25fa1442a34c5211695519e0a3810b223203c428854658046009c23981610a21518e35e82eaa8c30364a2fc07f2205517667181751ca5516e18382eaa8b30274a2bc23f011d2bee294852715f542be6e190b9084242baa2ac6692206104aa29c67b0bad51468bd881d09bd03a607d80e883eb09cc0fa544f8016028aa26c3bb00ed512e37d90eca89319fc22c53d581ba4f520fac5c303e9511e1598300a88b007c05a54438af6053c27d5441829e4ffa476c025228e080415488eca87f16c430b543d803e440aa1dc1510e420c42a1cc5d3040550de1dc8396a86b0f0c1c25433877a0e6aa18c40b014550be0a88721079213daa16c0d9014550ae06c9102a8530d741db8380a84f08c403b54258b6a0482172c2dd05ca1b2aa11c3bb072d508603e80d10145507e20180a2a83b03ac090541b84564422a0cc08d02c1505e007801700ed5056035806f09f5504e2bb9398a823102c1c0540f80860d6c946540d8462185aa05c081010618faa04c4ad2805501e1e28145095a13caa02c5b107054d361e1934ca6ff087c9bf5403828a4bf2a00c0d122054ffe01a80d900ed4ff61d1835b071e0de43f387eea7f70d841c340a581ba0fe404180a4a7f301ac03984610cb6116a873c3bd0ba6439a9fbc5af22714fd60a284ad02414fce3af87d305f54fc6037806d070a00a40f353ef896a03dc09053ed81e6455a9f5c39d073e01bc01180b4a7d3052c08550ed80de43b29f3c231045216e29f2c46108b64f8e32d8418a1ef038c87b53e18402008405a53df80660eb48bd53dd808e012499453d3a7a630cc1d58c38a7b743cc5e253d987820e129ebc1ef17614f5620380a2980700cc0188c02a7a70ecc1d78c30a35706ec8d553d1802e016c05153cf8d3249da9e6c8490fb60c6a5eac26f17512ef6096813317aa43cc5de53cb828e043a9e4c317278f05dc9e2c7810fb94f0e076810ca78302f48bd53bf8b2616649ca53bda1ca1eda9ddc3b1276d4ee600f80a2a76f032c90e53b581464ece00f810aa7531afc36285950b2e0e642624c25a7521c2c3868c24a75330a43878c3a97eb4ea45fa53b18b26166411581e6a75f08ac135524f8c9a0ddc92753ad8b26165c1c253ab80c601b406e80e306152fd65f9856317e94ea62b38569186d4e9e1df8382a74b30245e282b3185105260a4810ea747164c2ca806100be18525e1cc3d17f2059c0b8938f17ce2f1402e9118972b4e8c5ca816f17854e8e0b8817317094e3e61e8167271d0b9e06e82e6a74349d4140539f98721a2460f539d82de2f129cdd23924794e6606e845aa72f183434d52878d7e1ae494353958452079a9c9c6df0b3a0ad25f7cbef17d20acc5d642a182020a8415b5391884243d29c7cbe7187a05c40b98bc5172e03b403f9168a71b164c2ca938b80e601c430a53898d721cfa9c3c3c70d324e1607184608ec71d8c26e5383877613da4b8c7110b3a25c29c0c35d07094d7e1118202a26344c49af811ea6ff06f40f1537d81b6440a9bdc2a50e020baa9bcc5bf0456437a9bbc14b22311e663688798a6eb036c0718414a57f038495f53738cb6114c06c8416a6e335a4750819f1f354dbe0699256a6db1a5c348863ea6d70f54295850ea2db1b248b653698c7a090412189a8a6cf1a8c1aa872aa6cb43e403b860f0e554d8e1bb91aca6af139437d935708ae115487c87270e561aec2fc90e7097d4d5e31a862f0b121a8434d81b326ad4d861ea850aa6bb08a40f5535b8cf617e434d53598dfa0baa9abc60d232d4d569aa872b09da13bc352d1970d471a9431586a2a6ab115c2b9845521f21caa9a4c65b089e1a6a436c59110d94d1e0a08120a6871b2427e8507218e0cb2073c21701cd4d063719150a67f044c750533d828604928b6c51307b645b299dc46d097d4cde37e92f6a66b14fc89a533384020ba2998c53f248d1eb63b587aca65f17cc33d869aa5df139439352918dfa4bba8f2d2a50b7d46b62cf83e9233b1fec41a50d787120f0c86b5133845607aa890c3c3071133662fa872893e70bcc265872691e308dc18a48ed8e021b2a428c53f097d1f261e384608f3317ac2cf4793923207bc42187c9059d1e2e30092910bb91de63b881450242455c25382dd0eb51dde307801300ed1dc607a80f70eb51da607091e48eb71c6c38a86ca8233009400f811908dd17b615981d48bd3048c2dac0f701ea1b2a2a2c0d30169106e31586350829104e20d862f08250ff620783fd0c7d12960a3810a8883050c11182d506210fd6349868d0c7d0dae32b861686d315e43504283808600fc77241f38ebe1ecc14140e7808200c40dd80e703e61e5c3c587510bda075a177c0e308c50b9e203846285bf037423041db877a0e720ecc62b0c6a105a08ac11509b213544f3411593da13344f940e7806217a42f091ac80ab01d40368460802b)))) (q (q (ReplayFast.packedGroup 6 0x204e40992feab971214aac82b6ab87041cae155c98cae437aae3c65d04d55716364954307b2144aae1c86f10121212ae0c19102ed536ea6c94db0a1556fe95f81b6aa8f1644aa355bd8bc64bcaaddc29d04720c6a9f0c22127c156e61108296aa870a9caa15173879a19e48b955b7814e53ac0418510ab6b52cca8486a090b3196439f4813a31e2162312c2a3093a119c3128812ab672c345b290fb150156c6122863eab5f1acc18a55ada78653ac63755ab9eea3ae40c38d82ab5344841c483bf0d35189639890d50c49475e38091d6ab4f087c10055a5815e341aad1c079017a0262ad0c3c109f545a60af815d22d1567e37385bea96b0a8ca5a559d889a0e12acdd3bd299921560ad93128c4b189442a55998be61a7aacbcda11daa061c7cc5595877e0e2295cc1c90dce4ae2ac9c6b3090954fea5d83c92a7d56461e083889097212c1f4558f8dce197c2df558d807600e42df558b81a602caa7ec46729f956260de826aab0f113c32d852b2b0b0f5420b558382c63c6aac0c11d08e203f2976c59125d955fe3e08874aafb502c053552f882e54bc20c557ba1ca1892abcc6390d95558e15186d92ac554e636c872f08ce54e2312c6250d620c52ab1c4672ac54c8627286fb264155de2ce837aaaeb1b94a77557387661d82ab8c6bb0a2155be0b48cacaadb0574283916925ed55ae1bb83e8aad3041c47255678df2175aab2c1931b8945d6328867922e9558e37b90d8aac318f4135555f80ea0802aaec66121bd556e0178033091154e62c89538a77301ac9dc51e9804e00a48f45559901a1efaaabc43707d155560748160aaa720fc436555188fa3ef2aa7c64f0b3d12062408767901a1d9aaa6c5910cea2122aa5c46d0d95552629f933aaa8f19d44235545a66229f2aa1c2a900554b5e0aa831a99a3119c96b479986ee1e62667ccd107c2333aaa0c0732a7f01c430d553d9c6a54246374f2982c63ca2a9dcf292786390aa9cc6f310ad53f62688484a0bb0f041c04e3da0ba38f4a7e55379f8e35ac0d08ea2aa6b435418c55338046009c0b05531831e360aa97c44b07092c4e3238643162554b683583e319a9443e32d910eaa571e040bd54b58b2252d2128c0970caa0942a94c3cd07e1549e7178f1502d232faa92c4d116bd548e32a88489d2f357c0d08e96aa433a740d08d64a1eb107c87a505da9fa11ec23f905caa3f359c74f81a11f855316a62951e9c7b38f423c8e40aa3f3e3c74981a11ab55316a628ecd031e34aaa8ecef91f1e065c749551b9b9a38440d08d06aa3332bc62281a118ed545e0c78d28aa2b11fc727440d9c6a3c740b48cc687f70fec206863ea96b07bca5a5513815e3622a88cf291f1a059466a550fa816028aa86c7651059542e21b8b30aa13036c05455078c5618d4208435f86be0e1a911d5072a1205c491154f3a9de53cc1c05223aa1205ac77b520fa446483c0b8817318c954266f581671c01541e7bf8e3502c63c72a82ce431e5205a466a550380960e54015550184460802838c0dd28bd41960a28120892f41c4764849720c953fe2f38b6ea9fb41bc721847d20bd53eea1490df077a4de2435c86b0c7a143aa7cc107151153de2688a7ca9eb1b241928510a25f44bc8ab84c8a6f34de430c90dea9e753bc03a83c303c616e2a78c64904a145b69b4916d065953be2df937903c553b68238e3508fa40d2a75c07f014d53a614794e78cba1a82a72c7a90f8d538e0a18120a9c309ec35154df8c961b5c2d054dd87aa143aa6dc3db0055536623983d90a15535e3348418a2c30f548b047d788a21f5a9e6c7312799535611a922aa9a719342c781d3046a211c3ce90d2a9a30ef41cb533188da4cc2a67c72b0afe1a8a8dec4552379533614e92b491e30a74478540f8dbe1f6c3ec91a10f76168438682b48eef18343bb533987924ce2864c3a3281d1e2e361878aa18b147c86441f5842207d2476d17711d9046603281188f271bd43c9449d8dee127283ad07521890c2e316830a89c30ed427051a9808e46a289dc225227551961ec9464a8270fe4a094bbd82762ef29f0c0d527c117b610a85eca59f1d1496754a7878213daa1fc22b287d013e1de804ea92308aca535459877a5242029c22b00a550761eb9458827f04fca0e54078ae6501aa1dc231287550161e19404a8730894a1c54118782504298cc20b26314eae31693aa8f33190c3cc486d8cea21b2997c657265d4d4e1dc9352a68b02f49a254cb8a4e4bfa98bc227262d4c7e061931e9043033c410485d8dfa217218ec7310639500603e9400a993051c88c534b81aa4d2a9c0c3b72701531e1e093aca5330edc94c5241837a490289ec3b72279449e01c9126a98b061c0c58d98a507181494154c38dce4542a60c6030dca474aa5fc4070d4152f638085dca9770f2427d54b9844e078aa5bc3c70d3208bc30d54b590aa1f0c16554b381ba02a2a58c3c509ed50fe1e1943ea95f1bfc2ed54ad842216740dd81d6a9571b942dc54a981ae495a991c3c32645529e2d881e68e23197434f44e1827a1c4427054a581b6517aa51c0e1036d528606e840726a1527e0a781b68ed3053c3b4549d8cfe1172a4dc01d070952661af8380a92f1bec26450f7845e43daa4ac08d011618faa49c0e3045e1a6414b446381c2118aa48c5cd0731507e06e941ea91f035c22d548d9352) (q (ReplayFast.packedGroup 6 0x1364b0e81a897af196419a86d30de20a8c4de82f517ae1f648f389aa835306a436989dd13fa26f41bb810729c255642454bd78f7620c415a92b90e251e660e5874703522c7419a961d140100460088625a6922a32008c3130a5a1e6432c873f0d6e1aec0088bd70a6a4d243128a7c97af0c4c29687990cb21cfc35b86bb002258842928707057e49549e184f117ae0bd408396011c852f5eb10852517ae29f2008d4650021485e90b8fc31c2205d465747998f3258860d4934914d51e66b08852d0fb61f648d087bb29c22a243cc962085970a8c16591e6ac53194439c9545aa8a21a2aeac58f2c51566e31a850aa19b14f486643938dfe19ec34e869b0bae0a541c9845aaac70f1422d41a9a69206a2aa2d0e52c214d2619e959a83b3113c20b841303b20f4ca1a9348835306a43a181cb0a4e284c19d95632a8906a6546878702b614d4b0886250fba29f43c49331039629c40d881a914251e1e1ea86650a5e575218ec1b102b614ec18e8787035158be29d81a8ac5b113c350562b8a7a2cc25ebc11308ce1b4c37882a30e622f5cb14c6b50fbe5842312c33d0da61bc431256278a4a29aab12c5270a4a2c0ab11c0732c2558061a89600ac434a24542561f8ca2492aac6c0af0a7635a22f9c65f2b1916ee2f985baac3b056cb0893c5a78a4312b0dc06b08b55866abf9304ac2f0e241b2484b879a212ab0ac5171641584e035845cac230a8c19e92b4ac1f0cec509560d9f2e061c6cf51e78546479ab05c2390629582611d914686bb0d741c1560789aa2cca3d6c7ad0501566633d9598a5eb4bd486956058bce21b2b01c52d14e54956286850f0d764952008c53f266a476c31a83db02c20094008801901e611bc26484e309ce0e648cb869d2c061a82acdd59b29c31b4c15194e0ac0717f48de5601a96205442c255ff8c5e18d434e55fd857e0d12afdc06d00d60c42a58c5852962161aafcc44f0d4545ae2fd86ff0cf60e4c2eb44818b1e0ddc240437d8cc245ac1be802aabef1bfc26155f58f764c121bec37d082157ce0ad817aabe308d413e8250a52f149c94b42cd85ea0b321efc239012e09f418a83df29e14c163699304abdf08e4ae952df8b2a4b7aaf6d0e510bd2b7e87294cc9393272456f55d5abaa1cfaaf5c0f5024d57a632e869caba70c5442bd18f0e710dfe33d837e856f16445b341cb83960adc55542b18562215aa7ec6d329f90adeae98331056d579e1a08a40abcb01ac14b530585ea4c12af1c1071ce10adeae986d316da2a0408382f505360adc3dd886f2996578619789faabbf149c17a829b020e4c1e98392daabbb05340db55db807600d420c5307a60e21baaecc4fb09894b7e23692deabaf041ca0755d58d76142aae9c1cb15561b4c5728a8105ea2904151833b10be1f643dd9302859707bc3ec87c5059556cead989fa848b0914ae8c02502c1573e19d8a40ab9b16d409355bf88da144cadf9134a5cf43543a992e7062956fe1ea8532ab5b149cab1437f8cae0dfaad3c3c708b54b2e3838741259555ee11c82a0aa470f34a9154e185ea4c0a96ac2250409258e0a381b68c3b06f4ad341cb83964b544b1861d0bd6190c0e586d31502041c14e940f066a27ea8efc64304fa4bcc8ef922a8c3b072c19a861c908f01fca16480f853a0aea30ec61d25aa072a30ecb650396197c373873106261b4ca708847251214544fd8a81161a2d3c11b8107053a119c26886ef090a203c30e8807067255ea423ca81020e211aa70d4c30395503e0e992f3277b20cc15d49c9939243ec55f532d853a08dc0e9831b277a0aea96bc09706ee193c8d087f90f4246fc1f982510bbe46be21894e092c7258c0e591af25ab0cc457251af83961b4c2cd8a81020e0a7419a89fb046e074cad982bb07aa14bc8a887b70d76439496b851090c74f140bd480f812e1b4c242880b101e20343d0878310c6434c128817d039209ec0d585b906ae177c179871292c7072c19a833116d2072c383865916ca2b9454092890dce1cc4083829d0a2a14bc42384c7169e13444b18b8f8dde18724b1c9fb161a025c2c88b8f16ce19ecada484793f62c3404b859315ca1c0c23686cb05520a9c08694f30046029c0b0815b18b11f96236836c8e9f52540b0461d8da6119c2688765235d136e327829d11e2074ca0743d186360be6872882c83972db4369874103960ce44b3896306862b9452082390a4e056c92583190c3a188432987db0fb21f743d487ff10121eec3c08a8116520a7408380af04ea0adc0bd82190e1e0be4063921d265a122a1bfc5f30d390a8633c83cd108d072e36995cd15ca0cbc4fd94cb0a4e2a04437810710120a840e594fd169d072e3a0832f13f61c1c9658a812996290411a88710f420a941bf81ca85430cbc4fd896512d214cc58680972b5a431c8bf41cb8e06532c43787bb1012041c293896312ce1d0438392cb0da60f741ea865b1652072c245848506ce1acc15b82f305d60d5c08d95be8397041c36994cb10de1eec0e588712342149c329872f0e1e136c38582b705424bcc35986b1254246541e883cf0e9e1f941bd437f8e0625944b4827b069e094496a922b05d62c340e48b650236196c8cb860506fe16eaae6c7410e0e4b2c369852702b6290411c833f24960c6432989fb051e2a0414e81070fb21f743dd8781056e05dc17981ab06ad) (ReplayFast.packedGroup 6 0x2de2418c5930b2a53fc5b94729a73a2e5a389c1d314010ad614e86df046e074c91591fb05691bb639383c9247107b62ca8b770d7e1b1c2c986b903da18449c68307148e49fc39382ed0792185403680b70dda04745ac839f16591bb609093f509ca2da459680af0a762e9a2e3c219247507b65d1859316e2261c4c589890b2a2ddc0f682f3060e2ea41a78b7d277e2a2437686d10bc630240e88c1f03a6032c500832f066a2bb45bf829d1786192c28a8739260e21c44378103234220c490e859f075a1c4a0f6c1ed0d7e1ae43948c2516f907b60f691770b262dc42ca8b770d7e1b1c35c82e906860d245238aed0e4a2df42f18c1f17aa056c9348be683db2e8c2c98b710b2a2ddc35f86c70d7201b4b7583430692291c57687250cee08e45be86ed0bc62fe460f81ed05da2f5492b80b517ce007c0c293f5187d07b619c81ed05c2171c5ed883b02fe54d2b75cba30d7e1b1c174822106ad2e8e2c98b710b2a2ddc35f863b0d8e1ae40d58ba906960d4c174927f0e4a2df42f18c2f22ee01b45238ba324ae0cb419f8aeca4ff1afc2c985950d721844112927f0c292ea62c98b710b2a2ddc183861116fa178c1a88bf897472ea46178271183d0e7e2ca8597015e0e341cf8ba297ab2f5460a56e9a82a5b9e1e28460adcb5b345b554f9a9f22d128efc23523bd5b8e4c889990e862592b70c6a12dbf0f1cb5456dd9516041c5a456dbadb615a42b390b6adb73ef42b18fb6adb35b0c59d56d795162a142f18a86adab2a340838b4aada718c431b869cada32d145a485eb167d5b3e546874115154b2e96596cf16d54b2eb6692cb0e8e2dfab67d2cf17015b360e58b3aad970f148de84faa3330f148cc56c99ec23dfc1258cacad8f072c5b556c59ca2423423e907cad87041c54056c1805207f41cc56bf8e3e128a86ed54321b95af6306860f00ed42ce85d8dc5084242ca9b0c46d26c121de43b8724904f209c2b556bb884234da9cdc3070dfa4a049cd55678bf2559aa0dc039283511ae576846b06622dfa235c46b15d95ae6192954a88d711acb5bcb590a7a2cb2235c46b16d214ec59656b5a5fe4bbe1978a00a5c74aec10251698c961b945b8446b9312263429a9331163a14a42358a892d222d1443981070f0245a45598343065e45b4500815525f145a6544969110de1eec43891a10d9a0a6c982930316fa0bcc272872b0dca177c8df8b7088d726244c6853522d211aa897c6c3225d45a6236834306da45a48b6446ba6622c745598b450db22a24b48829b10de1eec982930316fa0bcc37d92ee88d3041cb4888730f0205ec049809502ee21bc404887123421b6432883772c9e4b8c950848b042e0ed40e6846908d604ec8c356b38e060a9c36556b18a9a3e52b57c62704a54b4e05180a90cba502a075c0eb25a55136025944cabb3047caec55db8c7a18c4aed56ad84324eda240c6dd0a2e1202a72d18929ca09e28e2c21923895aae0a192fca5d34ba496d552bad22041c04b952b10e555e60c08da2a2b70a7408390d990c60c6a358c29d0db6574a356c6f322b51a9e87291e68c4355e428942cb8dea0b2a1f9c6af0d4e1ab435890d887d70fcc31083eaad5316542c98616ad4f21c48d092f2ad4b45441ea852f2ae15a8e22c8c6aad4308ac0f2569f90a61d7ab4ec2ab04820cb2b4dd40b01415a6666681651f094a9e95392dcad2f074c600515b8cea456a6ffcdff1c0209bc68356958dc25a4e08382baad2314a432892daad1f01fc015568dace62dac2668b5cad17155484256899aca067c74e484b8b1e212a8d5c04123555a1e0ad852924955a16325964ead070ef41cc56718b1e59c2b40c51b036215aaabdc7312af559fe0ad8319867e08e418c5669846a056cb34567d8a560f54a5f841908a2517ab3dc15b063559e632d844f297f0f542958410810318dc32d8081014252fa6e0cd670aea3702b3bcab303522bb2945c6ef251500465788011157159d612980c7049959ce26c81caace3193c8ca48518d761adc428566f8cd21042b36d091031a3712b35c1b102f94c462669310acd30cfc18c56678a2615c428842498c4e0922b32c0db26a1212e1bb864d0a2e212ab31c6170d45212e21a884a8f231e443e84b5b899a2d6a8bac52922e95986071845ca52f0cfc94b564f8a46593c8df565f87aa144ab2ec6950c7d596e0f78aaeacb314ac86d5657895a131ab2ac3c52709594e03980710c2a1caab28c7eb237d593e3f5886f0e71593614783f18c061a8a124c24907e1592e042925287370eec1cd5649810a0582b23c7030989591637d8728a84f0f1ca13530b90161fe43d083f307de0d9c313930aac870c1c37e8726ac8307243d5563f844258f60e19146ac771ffc21751ab841646aab1cc25d26fd58de092811f0df616d2b1ac6592c671b8c39f56318e3e129c365562d84c25292b10c2ad0659580605380a929d65424980801f00d6042c91155bd994205d470150f1812e19548785599803e01ac08555778cb658b2aacc64f2b7953861d795768233017408c54878cae5662971c6dd25c54c8629f9320a37f1b748df4b138c8a2c4a979c64f25e54d260e09394a5731b6ca4351e380da186a5ebc64f25e6074c8f147998cb61a72312c5e316e106a600885270da658a4b104011802218940e584d90f320cd4b1081a92c3a2f5a0d4d6210a36))) (q (ReplayFast.packedGroup 6 0x14542cc83350b2607a419886bf0d8e0894174834b175e26f45098a5f2cd2056c3ee878117de2a040d88c3b02f12fbe60b834c975f07b41a686b906962ef499490f30b320cd42c981e90c5a1cfc5f7923b175e06c42968b64a4770d3435c83350c5a1cfc0d8852d13f52ebe19c81ed069a2ef42ef8599066a164c0f483310c9e0be40e992f314422ebc41b823502de471e3d28252977b18cc316869d0c4230e217cd2f305f223c25c8d41722052e365de8b8d02de2e4423e91c6971b05bc5c651f7915622bcb5e4bb5976a2eae0b7816517552e5e11796a88b1b164c2ca858d13f90d361a68b97046207b48cfc30722ef5b7c5f3c6330c5a0d3c3504b97972e0d325eec06f089a028a5e3cb8917da092c5f44bc5a5e6290a5cecbc7173a061c5ee4bb5a3ee2eb21a6d3dd03da1afc3638bb5069a0d2c5e2434d8d7e1b1c5e1834d05d12f1617582e9028218cc2c9862d0b2a1a8434e83c701c208943bb8616976b2ed412381ed18720cdc1a18356978716542cc919e976b2ed454689bd065e297c2c98a850dae192c9e94bb5a2ee2ed40f686330c7618b491d8bc315e22814147826b17ce4ca48798bef29d2292c5e293ab02b6113c9958b3126a202bc5ce523b8d7e1b1c2ca859906860bac17490f3274a48e61128200978707b435f86c70b2a16645e1833905d20d5c8cfc29304012f0e8bb81ed0c660cdc1478be729d22f0c8cf4bb7980230841598bb6a33f28840f6932921e62fbc0d894cd14821f7c22788752d2228b25e1c63b0c5a45dc0f6828f04d600d436d8bb50b26467c574864b1786101c91c4bc38b262ba432586db03da2f0c99490f317de06c4572844f24732b1cb278ad8a33f18ec316917703da0a3c135803527ba2ed42c985950b32165c42f82390fb61f7c41f8875233e2dbcb488b15080e02745e1802b16564ca408e886d16a5467e0f686330c5a192c35885150d3a0d5c9948839231545de0f685930b3245dc113828f03c945de8bb81ed0c6618b45f3822b2dc145de35c93b123a5451610c80cb050d30ee31d862d012209ac5f68be917de092c4de4c1997fa167460c4c0f97f616746074c238a32147457f4bb5976a308c0f68c398d7e1b1c149917706920ba2611c5df03da2f9e319862d0d392ed62ef8b9783da1886319862d233d163650185e313fd0ac65a085e3169107b635c81ed0562177c2c642b18c42164c2cc8b97176a0ac419a81e927390ac63108bb5172e1afc363859305620bac174913921e64e92158c2b113322ed431081ed0d720d2c1a491d3273e2e049658c250af22f0a5dacb970c420ac40f686bf0d8e164c2ca861126522ed4174885d0b2a164c308834b0d7e1ae439393b121e62fbc5f384e52806305c57896d502b62eaa60bc62d0d7249725f3c593178a0cd40d88b6514822f968ef89fa978b06c45b64bb58c4249fa5cbcb970c424ca42ca85930c220ac40f686bf0d8e2a3419a8331137a297c9cd927f046e0ba4879834b142659a413e87db17662fb43d0816f29e12e5e31093dd0d7e1b1c5cb835306922fe41758c3b27b52e5e5cb8335137a07b460f827d14252e5e1588a8c8c430ac40f685930b2a0c1c30888310c422a345458335137a4efc60486b9069e4e7c60f874704962a045cb925b296518860f68307106216542c98611277e0ac435f86c50c761b1c31686b906a20d1c1a78bf9240e4e7c5da833504d62664965938f0ade52843104bb5868e30bc1a88bf9277e30242c9862d0d722ed439f8be5178a058c0b78be729422e5a5f2d11103062f9a5dacb7503a628122c6d1d310610ac69d69317247645149948c3903da1afc36385930b2a1ae4393927f07920ba442e8615247208ac35f86b90e4e191487982b1176a305cb6c868909ca308ca01857917ca05ac61342b18d7243cc35f87270dae53fc397858d0b2a2bac5728a5f15b21394293810715ba1ce45d786f308ce0ac443754ff8d7243cc19c86d70e661afc31d862d02b64f4ca66833721ca09ac14e914d05662eac41cc0f310714f4e53d929714254eb63a281eca62f164c8a28c39247607b4322927f167e217436c8ae9252e290a8a2cc390d72474a61dc5990b2e058c0b78be7172e01fc0798035005530e691d93dd228a1ccc0f682bf0c721b142c985950c2220c49658c2918761d0461c8bf90af615d42854c399326263c4c8859316e620c431c862d0b3204e49c794c7169215e461993d306ee30e49cf8b1f019a10548a19317042a302291dc1ed0b2616541838611106248ea8a2c1ed0b26165426596ed2d06451291dc1492a6945168a284cb2dda1ccc2c98599275a01d40f394fea28b07b42c9923b228a0c1cb7751458b2648ec26596ed03da1ae4b7590f326524514b77c74116e55bae2c98a850b2a132c35f86b9167e041c5e287270c2148ee26596ed24765baa994d1fb265148ee35f86c70b2616640e493b1277e07a489c94df18660cbc174882d24760ce48728a7b15b2217c51c56ed83da1ae42ef9145106148ee23e8bc521e6043c0a4923aadd7132c39981ed0b261654a7f9683860e05243089535978a1d04b6e54ff83da1afc2c985950d721c9c30896cf273b4e94879810f24774ca4038917697a71d045a44bcf979e1a245e951fb844a45da5eac5930b2a2ea6037806d0c292e9e21f89fa974716542cb96829063165441885eb0bc2) (q (ReplayFast.packedGroup 6 0x2ec454f877710761d4c55285190e712ec60f686bf0d720da43928593155e2ae436b864b0bbe2ec23bbc5df11f2114c550877710da13ac5544bb983da164c1018aaf0dae192c26d86bf0d720da439287270bbe16545588ab30e8a2aac2728aa51552149c39c88712aa62a825dbc74515551b462bf8aaa89b707b41018ab70da2188426d8ab88da307b42c98203155e2adc36885951562178c41886330c5a2edc3504baf83da164c5d78aae976f136c55c864b0e862aac2278a9f1763593c55244db83da164c1018aaf066a0cc44e28a5109b62a525d7c335138a074c528483184060da40f6834910622ebc55b483184060d4c1a48bf103da23d447c83690d7e1ae439287270dda1a6411782951856472c2b48aaa8c4307b455b87411565080e1b486211062080c1a48a49175f30843868bb8840707b441882030c420da435f86b91192231c1a48c21181a1c9437682c50c1a465c90f8bd08ddb1afc2c985950d721bb439242038b2a16641108202973f2f240c98b9e96f319143258b70906320c431085931486292c3258b79065e284c51094cd0fbe21d496d852714712de63108a130c4226ac4188a4b0b26290c36b8baf148214849318871234218cc31692f30bbe1a745bc4baf975e16542cc81ed040e18841b486bf0b261ae45098ba117fe2fec17a82c514921c9c5e5814509ca04925d7c5930b3207a25d0ca4303a626aa418cba106d220c46104ba18c42284c2cc83350b2607a4418836903da16545db90f317a20b141038c0c90630cc44184b8b8b2a1664394c225040518962ef87248c4316542cc81ed040e18843128c0d03da0c8c1a58be117d6058c5d880eb02fe2f32312c6250c42164c2ca859903de2dbc3948323065e0d2c54381e913fe074c5fe8be917be09bc0b28ba128022e2a312c6210c4a07bc1a487288c4b16542cc81ed040e2eba310c6250b2a16640f682070c423034418c1ed06891ca62ca859316de16641978a8713fe07a4b4b46258c4a0a8c18985950b3207b410388312c161f6c41f891917aa2dec5ed872897ab0cd45ea4bdb8b2a164c5b783690d7e1ae4393823905460c4c0f686390d8a1b5c32595d30a2a142c8c59409068a2f441628c2097ab164c2ca8b6f13fe0be45434bb9984230bc3878b97079230b2418c59503da2ee441881a9178d2ee62ca859903da081c1898729868a3032312c5950b3207b410383690d7e18cc31686b90bbe1c94312869d0e522ebe1a48c0c8e531afc35c83690bbe1c940f68595106206a45d7462195d607bc510401180222d2a1b4c72903da2ee41b485930b2a1664310834f298e2f6c3128b79061a079c5ea86851832302cb2d8b6e97ab07b42c9859517a92f6e39494c703da2ee41a38351069e0da431086c50b26305460f8bf9185e30cc1368a1d148e290c51c82c9273e0ddc5ed8a2d280e30fc2ab924714812f565bb8b71156607bc6074b798b2616545228a470bc2290a418cb79156e07bc524472997aa0da435c86bf0e4620c431281ed06d218ec3638351068e0cbc5fc832d2bf60524a2f872897a72d2c5e98b4497ab0da435c86bf0e4620c431281ed177230541a78347183e30bc1368bcf943a0cf4510483186d21882312c8310b2616545be862516ed2ee62ca859926bd2ece2499450975f164c2ca82b1167d2e8e47c898103de23225c6c6dd2d090da62c98595174649dc1e381ed0b3208c410193b1069e0d1c1b48c0517fa2fec600868904da291a1b4c34f0b2a07b42cc823104060d1c1b487210b262e8c93b83c7175e0d449d8928700d24e8c5ea938d22fa2e34185810f176653e45bb8ab327ae291a5d9c5890b16300c5d983dd0a022f8c1098689186e2fcc61a8c311772032c09d847d21912ece2c49351014614fc5f1801f02462f3c3448c2b03122fca5c6c3690b2616545d19277078e2ebc1a883470c761b1c3898b8d066e48341964b8d86a20d3c1b485930b2a2e8c93b83c727462f54118938d22fa2ebc2a187210e0e1ae4399925b029202a43a4887910362fbc3448bb3171a2fb25f7cbf3171a2ee25f1cbb317da058c5f1471396e21c4c5444bbdac1e297a5d1cba3177a2f9a5e3cb4103de2a925d1c3690c1a1c842ca81ed0b3208c41018ba3178e07b42ca804711f2260446493a903de257c6098bcd092630425e3c3690c1a2ebc319862d0d42115c2ca81ed0b3208c4101912b21f223d44bf88c712a207bcab48bb0977b164c2ca83c7279d2ebe1b487210b2a07b42cc82310406164c1a3830f2762305c5e383c724ee2fbc5d78bf5185a159c1a88bf0975f164c52188c711922ebc03b80e117792fd62c98595078e49dc34c872104da0d445fa4bef8b2a0da439081ed0b3208c4101835117dd305e0f685930b2a2d9c5b28a4115562a040f78c0d17f60cec0e995e115c92fd65f6856718352fbe609856717d52f1e1b4872106a22fd25decc070ace2fa25d7ca131192074c9b293ab13550da62ca85930c2208c48bb434d953e2bfc58f81a9158d07b60f68bbd069a08c48cf434d83da0d3435c8bbd0c5a1cfc35f8633265230e43508bef2dbe4a4490f8369178e2ebca518356978f07b4316834d0d721cfc3198c39177a1a845f796df25220da435f9329243e0f1c9ee8599066a164c0f489bd11ca2a048d496bd01ba06c45e34bef83da0d3435c8bbd265243cc61c862d0e7e) (ReplayFast.packedGroup 6 0xedc032806300ce01a48cd4401876e0194031806700d2466c200899092d700d401d896a880325446038c21066a2394200892a980f0edc01b803b00ce01a430d89890bd6301c61295691cb530a632c86a0984b24ac1bb8950984314c48fc4c1f9c5e32fc0b78f7498370f948194c198566333260bc10729f9305633d95668b77195c01c803b0b75304e14d8bfe98230ddc2918c0a981b1b946064c0f8dc2193caeb4c0d807200ec33085be97b300e401d8bd898174b748e890ce981319548c04c078cca00d401d83d50a5e1062602c37703a63faa601d393219d300632b85be97ff163c8dd4bfd9c1a32ac0b48f0297f7066c0c98ea097f335a40cb8d2297ef3bec9848e9497eb14e499f4bf19c1e55bc7824bef9f4a55447074bed92a255a41db897711ca00dc01c81d321f624aca4489650a3614bc70f4bd98dca4ac24b5c377012e3302396c72d1f89249e09c8e4092433c0c23e8de691470e348aa489f8dba493a42bc3990991175614e86e10a4619442ea47e182b65704a66479586ee433a2f9c30706ad175642b8316880343ec45543b78dce17ca1aec4e525210a0e32c852d2c65001e063824b295a1e543c787e10eda53840038098800b0d6c02b87f3000a0e3a043c041007a0a0c75b8d39010e2fbc6428bf106ba196c330912717d63ab477980d51d7e092c451889f17b2167477484011dc1035606a95b886bb021c14183b70cae17541ae8ee900823adc5f88087076e195c8938ead17de32141f1888b1242092c2ce8ebf0d2a3bca1aec0411d6e2fc404383b70cae449c7568bef190a0a0c1dc86970d260d7475f8ef31dc2092c2ce889e876f00f469c8283076e3ba406b8bec876f0edc7798bd9124d0ede1db8bf117de3214043803d1a72010475b82250b5216ac7708ead07c6222c1258ebf01aa0a5a493cbf117de32144518097124d0ede5f88bef190a010475b8283224e2fac7568ef317b225ac493859d076e0d747704bf197de321404380411d6e0a0c334865d0cc62fac7798bf107720edc7748bd9124d2fc604386630cba19a401e8d3905060d747708bf11dd22fce06b845c97e30a0c0208eb7010e19743318beb1de619a45f78c8517b20f8c4934bef807a4cac69c4beb844a0ef42e98614876f0ee41db8ee907c63b8234fc32f02c1175677083b706b9021e01e8d39010e035c77480d1190a035475f806d00823adc1418beb228e081492081c30baa174c756826b1de61a7c1258bd911452fae01e8d39010e01b403780411d6e0a0c5f5803d255a34e25f5d6c1040244a404480b8810f00f469c80411d6e021c1414bd997b21a1c75f4087816a008c0108087011244a4aaf839897b300f469c80411d6e0a0c5ec8beb0cfe010475b803d1a72088406a8297050619a43418ee917db0ee422e4beba7c21754a454be9805a00f49e04be384de0a025f0c64d26c52f7eb2f853297b72f6c84f842121352f6e212842321292f5635f86c5098a0ee49d44bd186b60e3a35cc6bf0c6618b435c86850e1a1a743928b7c979b0ea48bd4bcb8e1e2daa5e4c6df281d13761d88443234613725dcc68517712f0e118912a97731c345be4bb186964c925d7c56316d52eb60a081b697431c2c5be4b9f88ce12225cbc6330b2618b42ca8611172e1a825cdc14125f90bf602380f305f92e2e5d68bf702ea2e22558c57301c2527a418c047009613123cdc0d9036d1dde20385328ea7072c51946eda766440a0f8c12f058a07c417f879b0fa11b4620394b28c4b18b49c445e381a606da2c6c4dd2ce6137a17ec5990b2e00d4b4741d585fa1e440ea41f1841e0b140f8439f8c6618b45e191fb0d39080e5cf817f03022e6a0f6c203073e07b41b4c33d068228820f6c39f0406164c197834103da163452141ed8b32164c0f4839f04060da40f685df0bc62e84509458d8c4a080c1cf8341065e1634509839f040618941a082f5149116362cc859303d20da42ca8bff18525b5c0e9858c8c4b080c1cf83411426080c1cf83410b32164c19781e906d207b43128ba10bc518961b486bf0d721892310c1a914f5178e5ff8c0905822e2c5fd439f83da164c5578621066a271432785e3073e09ec1988baf14a22a54979823723c118860f68a5103da28741cf8ab90c420a3c4e2823504f616545588593155e0da435f86b903a648ac3cf87eb29be55642ef86d08c430e7c1b486ed0c41178e0f685951562164c55783690d7e1ae42ef85e30da31c9455b439f83da164c557820306720da435f86330c7218b42cb86b906ae28741cf87250e4e177c3bb86a11566190c3688ab90dae1d14555857b154a50d420887528da307b42c986d1155d1dde1b486bf0d721c9c0a787250bbe07b447a88f90b262abc070857f2d7a2aac559874515721b4619a89c523be29421cfc203067216540f68a1d06d20d5c55886330c5a2adc368869d0d420f1cb6f80e100e208ac3bb8831175e2ae43a18aab225a2a8405b9481073e2aa2418cbff0e1e301a3bbc57f09f51b460f685951562164c5578ab70bc6080c19c836906ae2acc3088747273e1b446124753ac9e2a7a26dc5271549080e0f6859304062abc1b486bf0d72136c39285df0ea60cd419889c514a20be454a4753840620c426d83690d7e1ae4393872503da165455888f511f2164c55786330c5a2ae432586d717721a84307887f1556))))) (q (q (q (ReplayFast.packedGroup 6 0x4da287bc00f21ed45be0079364a2ab003c9ab514d801e4d0a897c00f26a911be007846ea25b003c93c430b801e0c2a895c00f246544a600792248613003c1845115801e472a43fc00f10fd44260079218a18f003c86350f9801e465a870c00f22dd26a600789a89983003c884402b801e00aa03bc00f00ed306e6608c1b20860f8c81a4c1b87ce306a660ccc719860f8466050c987c6320a840c6c30e4d00161d18004a0671b5c8db4ee5840a4af4112872a9dbb1b1436086bb2b99396e00783c5232113760988493084213725f1c6fb2c611ae60608be2806b0a7401a427b84f61ae20f8c20f03e13876364912e9b5300c48d54d7f8c9a55aa124c6230491334636c92969793193c5e448778a3621da4b2c08b12c931f62cc96b298871b4c66842cb86760b2a61ac6e118692f461d18bd085530aa4ac04087807e021a61fc6dd25ad30ee39792b89873525488a41d98cb6076261bd0ed26712f5e36f8bd6986b0a749814c338dc24c0a618c6df265930be01990c8985b149c9504c2b8c8e555a612c00f079208bc8da4c21a5ee55524bbc2f105d203dca7148778dc24382333c1811a6d14763a2899a8667016c02f896912863084199892d086a14744cd9635131a58cc3338297008a199c45788c904fa544a28ec96912860ccc4968435008a14746dd80af11910cce610894312d214ec00d801d00c20f54a3f8333133630944bb85410e8a1bec4c6865b08220e1437286030a4621dc351433380b6006400b866506665612612c52112d130864b4899518421d0c4cd4c21932a25a461087471319308602d8019002e1964610892d07aa5614199947e98434a244b48943086a0f7400e806112f20e0c4aa8c118a2e0ddc84e4c0d831a067c74d4c07841a49d45f14bed995a3edc1f18fa48873199498a433382c20ccc881442b8096011c23686fb098902b61e68439015a10aa5eccc7d07ca3b725e3c04b008e2b26236949693333b942108ee8932306340c48d389313012c0228fb91ad210847d8497f8ac215747dc4977809601148594965801e09048d8495185ba1b2a4a0c4ad258110be0a193ef05b2047c09284bb0b690d8e0578673085e10b4313868904e9019e32d8c1523e216548f7935b00ce58fc1b1936c925717f48f64911801e43e247ac00f284d039e106803f02620ed407381f291cb04d4463c2b305f522ae01680c90ebd1d4601680bd0ea11ff6037806d0c3117162e287fd084d213e00786c10e46521411892a88f4b002497582ea8d4f42046d08421210d1a767298d110342375a33bc02f005a316a2e5c27104de404224acd8b1afe09b46d042cf8a52147c5b6424d8c9208d413e824c85632cfc0e986df0c9e0a7411b82b125e6503c15ac82d106e43943d2831b02d2094a158c2b1046e0a7459f81d30dbe193c5a582cf25ba0ad415d849506361f6c3d0817504a50ad632782cf25ba14542ef823703a61ef48d087a1219e0934129836704f61a1404883e7168a2bfc15a86a32bf2113431a845327c912565a582cf25ba0a740e986df02d60aea167c237053a074c36f864f10e221bc43487a10f76439412982bb02d20c6a15ac23703a6193c3de87bb23421e8443790cf049a094c96e827b07ce1e6457f42b18bbe2cfc1678b492da20ac432c867b0d3a09ec38682b4859f177c11b829d0e622cfc0e9864f0dc6474c55286a70dd61bec37c8b35168228e48f3833b178e19dc3ed87d9059e20fc5ff84950b951a9e14e914d0d4e28e2354c131025e41ba345c669047e027413545bd887e10dc56445bb99d25424819448b8dc6177c2f087230df22baa241c48b0d52120a291c6570c0652aa1dbc00f008e4732034d08719c20f8c83e40678cb619ec22680658bf61a6a031cc4902de343201dcd5904e63d9201ccc75030e310a01ac6db2bdd003e00783b7133226242dd83b71332254401c8523006a24aa01cc00f1312250447a887112a2213c3fc83b7133219144638673007200ec3a08991006a24ac21b956b12ee2f6437288ab0b7a09f42ef868a806b0edc4cc800f13121d044c888f510e21e8446388e500ca018c01a803b00ce01a4606919b07aa14ac20c8669115609f4a6a48f591ca003c4c48951076e266432286db17da1ce22ddc74512c901666c8826f1ffd00de0c6819f1d21004e1598f54801f0edc03280630076019c03488e5001e20f4009865b0cba2664455919b125630444a8400f91ca0edc488832f001e26644c888f511564c744a886532bbd003e4a888c712220cbc4558235076e26641a188e500ca018c01b800f0072019c0349569299621c43d080b500b225fc2dd919b03a648ac70b82711a1101664638235076e266436d85910cee0164610491191ca301c4bb89110b7625444bf88c70cee164411c83b713321b6cb718059876e2664397803b2cf2250449586510a460162610c3b72dc5301e46388e5076e244419b8239076e2664325803500721974147826b180e0cfc3584c07876e266428a85292bb624aa5f6c3b70a4e26624b5c96b0ac6159c705496b9cc615a4706440182de058c64543b7876e25dc472896b132210044b283351156074c0328037007201a44a884fb09b255a470e496b97da0cd4455440188020a0c4b54bdb97b636a46d6841f1b4d25ae4a88c07080252240318067118e24ac4c4833511560a5c13e896a980f) (q (ReplayFast.packedGroup 6 0x237e547829b14a5236654a829b14bd234e50481ef149909e6198877d066a1b8c19c827925221bf418391d3242a53041e485df0f4a011c90f91bb21f20d5c0708c290c6644fc469812103fe1d6c14c8ad915d2273c6078a5e91ab303c50f48d384f21bf437192150efa0ce4183929123a61e9402383c9243e43e48dd835701c230a431988c50bbe530419a88d521da07fc3ad829911ae234c19f89aa91af0cfc50948d3867e234a46ac27929820cd453d82b113dd16e62ef8bc884f30cc4b1a83350b72273c52f8a9515b20a6c13c8ae921f6235213cc6e1020e58d428a85230c0649840e4836705761ef413c88d58a5e2b1a2dcd6350a2a196419a86e3067a27145288aa5020e0a7437088d511b22abc86f85b906ce072415d87bd04f2235a46cd0fb11af14bc54f48d58bbe180c5e48aae91a7303c52148cf938a0cec4d548cd8dfa1e92465c46d0a7e455428948c5836a06cc46291bb09da15fc35248c5836a06cc8b791bb08aa4d9a461c45708aa2444880872a916b0d9c1bb85bf16c90ad65b285df06620cd457289fb046e0a7432781d325e60ad45e448b18bc24bca454ca01174e277244cc92d131a10fc4b44223a28e088c1128724912728043a38a029113025c083852518dd221e3869142910b01cc95b4883907a2ba21b0c3c306c20e12201c40307012206a05944e90c700b4063917a8b1b04c41d384930b19210e28d96c6906f164c37286ca905f1914668480f8df217d437287248ff70ee4a47477d8cb21df23d1c33114b91df637c85f923de0d3c91e4759900e1edc3708107186a27cc24246f5827a4fca355c67b0cb218fa337c1fb0bfa475a2d8d0f90d41169604b87f90f424bd41f543d394fa0a7419a89f5046e0f4c3ee967a87a727d432f963314fa145459a81070a5e2c1404b87812be509e632a87a10ff2025c877427787a60d92129c02d006200cc0178e1f18ba102c70c417d83c205f4129832f132e09dc32988a884ef09dc46a86db25b621bc13c894684ef09dc3c1887525b61ce436c88d284ef00b4017966a84a705f413b82530b4a16c446686db0cde4b6c437827911f919be4be802d0c961914481866f120d16c60be85a502b616c2337d64d107a180c1ff88368b6300b4017817b0efe1df43bd878323421eec87288750dea16c446b87590cde20bc35588cb0e72530432288d88eb308e4458466f805a00bc86c425382fa094c2d2c90d10c6230a129c5a50cde194c016803104a61e8443892ff129d19be11b8235116916964438863110509de0be89290b4a14cc13b45b18db6203a2d2c96111aa1d64480427792fa05f449487fb066e16c43d182770b4a19bc4c145b192fa00b40188459106e16c41328fef086a24dc13086891fad16c60168031006632d42d88cea906f198c37290df0b72474c41b47fb866e25f401687fb0f4620f42918603298220de87f8265197633fc89e85c319dd1fee32685a5106a1fac3fd886f23da40cc49d47a38f46240a2d2c6f50c9a169446f47a392e6235c3acc6db2d2255fc407417d866a0cc49a0817d0062251c48b889311fa08dc86987a30ff64614497417d866a00c4019817d11f6233444386e104f243c20bec335006200cc01788370dc20a7413c82bb0f7e203424187f70efa00b4019802f02fa210c44c87591111210e017802d0efa05f4018803321e2159c48e4837805a00c4019802f119e221446a90f1046e202486984830f461e043fd817d0eb315941f5427784ee4674016803323f11bd601880330c964732337d1d12065168e06e845c87db01fc0b042b9ac46160a13cc031005e47c213bc6430b4507864be8837132e263c484897d03c225d4372827723aa257213bc6e523a623cc13c86f50b22253c233827684f30a6c47142778db21cbc019802f0eca1edc40382b924a2121a0f0c1e112ea177c4be866f0dca24fc4a78277060e1bf439384cb09ca25741c68467219909de479893f0bbe25f433788c5015e0d040f7891904ee210c13e8759115209e411c832f121d0ae6018802f05e6238c36d82b885431b6c14d9306849f0e3429e8db683c325f42c8872f005a00c401989751102261c30181e1124a22a449f88c51252194c11a83cd05421e743fa824f235e0fb2492c6e50c0657e494190f909de479a48fc4e50df65522484c97d106e265c4a7864b0dae47843f5886f25392376187830d225a1f5c2c548a78c9647843f5886f0dae1ce244ec53f0b09203e018802f101d20de01680310066227492f896f066a237419888a7219e24243278837046e471a44ec335291200bc29692892c6a58cc3208331113a483447d88cf123e4864492489d806200bc442889d110e1b7c14e93bd0b494836017920d11c6261c4ba92198bc20a745e445a3806200cc2f085a2a41b233448190fb11f947ee0ad8c30a3f310fc1f545a5806200cc36f85a4a3e320243dd955b0d660aea431c02d005e056c431967ea3db00b4019952883c30a3c291860303c21a8c43f919723cf0c3c39551e1806200cc8e6c6d70b49472e0148398a33342ac1f18cee801f003c8cc51bd801e5b2a8ddc00f2d7946de007944ca1bb003c86e516d801e45b2352c00f0d490df6007837ca36b003caa151b1801e536a8d5c00f2b8946a6007956ca33f003ca8147d7801e1f5a8cbc00f2379464600791a8a303003ca465177801e) (ReplayFast.packedGroup 6 0x1df63429044856329ec4f782b115b1193e1988aec8a6f2b94ae78aaa86eb0d0419f8a9484f309e419a833f13410a0e19d89a084f30cd41414275838216fa126c24d15e609e40e88b0906622afc11b88f1144a1f6c13e87a904e9093657c827905f2074458e88f10fb21eec40490e5053a1b8c324824d0df649ac58a865f2512145457f8107186a5a5417981c90e4e16fc26583670905093632488f10fb620fc872829d0dc6093437e91d324d6177c5828b1510da17d458d424d8c9223c43ec88150fb61e84872829d0dc62a7c58286f706ea2c6c37c926b145a2c5412685f52c810dd629b838d21d62bfa17cc331158d09e619a89d704f20a0e19889c684f30a7419a89d1066a2684b0587dd0f12056c0d8962e83a30cd413c881111a6238c1ba81d114d60be44ee41d190220a0c0e883752522234c13c96350a2a08dc52882a3062a1f6c61f8a7a8b930b2c5094283866a26f40e8c37511a6163c408873104f20cd4371829d0dbe0be432781d105060d1c39587270bbe1bac8df882d21ca1d9442f846713490a0e0e888d30c9e0ddc13c881106ea0be414188e30b3658d428a877d066a172439585df0c1a44844a7839d20f6158c83b89f713e20e344f045c991a6193c1bb827910220dd417c828311c6166cb1a8515066a0d4441585df224217244a78f9120f6159444d482b91a6166c19a830d03d60d3c1a8963506ea09e4383877d0a2a05f433f88fd11e6010483f8f9120f640947ef8217076a04ec9db45c991a6166c19a830d03d60d3c1a8830f0c9e0ddc13c881106ea0be447187070efa58d428a817d0cfe177c89091bb129e17247c8907b204a3f7c05d83b10276084c90e41d191a6193c1bb81ed2c6a238c13c881106ea0be42cd87070efa14540be867f066a1b8c37d954b0e461c9c86b93490bbe0d441a3834f1f2241ec7ef894f0b92409409d81d12775193e13c881111a60dd417c8629866a27ba17cc29d05f223c42ef87db0fb21cac8d087bb05e6300a1bac6290bbe183c306871506ea02ec44686290bbe234c13c88110c9e0be43be83351116223c3ed464f8c52177c3be827911a6193c40843758c52234c2ef877d04f220441ba864f905624fc11b84cb2c6a14543278a6d187e227c3ed95ae8c9f14541e6864f14ee46fc8ce8c088c9f0f3432782370e62551c41687f5237e4614b01482b8c52177c19a88d311c6163c40889b1136619344da91bf105a55ec4ce437591161f743c087d90f7620243ed882b10760cd43be82791022234c47186290bbe172417c829d09961c1cb1a851502fa223c4ec89a113a6246408384832d2a30d41ba81d12326056c0bb488fa3421cc432691bf13be268c4f583cd04725532445c279299a2042415c27910224354a6645c985f2010c020888f1142222c33a85c9107620ac8df889492df08543ea49038a7614e4593462991c6240c469859b066a0a4c0f5950906920d4c13c9591057a18a47ac8e1702de32ca484c5792ac5240e19a877d2c6a09e446988e3120648f437d86a30af243b448449038b36564415e87070a2a05f433f830d060e50ec1a88347069e07ac35192bd296615e448480bb01ae240c4b7862992e618a47ce859d1f2125ce72a859d1c9118a64b9859d0c5125ce0b78ce492df01047f48f591c2e3f4c7ef8d6f075e086c099826f24cd258660c8cb292bb3e147ac82b31c09253e36f829d0c9a46fc1bb882d235a43943138314911b238c469858f10221cc413c96350a2a1df419a86e3127e0a7417c86df111a276403b84eb13a6275423386f30eca1d6249fc8e314d524ee0819186926f025c4da492f925e159c2b49084925f3e5c2b18f949253403c2b38f68924b0e9ca28491d804e00a4157491782de335a487c135027a39b2486c17f1e55241e74581871aa1238e297963491ab3e6c76b817f1e6d234e4698603120e148a469c33513fa204413c96350dc6454458a852d150a2d9447887db0ff24614595481191a6180c1988ae90662297c4718331066a20444e788d521f64d0454748d591a6177c19a8331139e4bcc41a880d11c61b74b1a85152522132c08395931791204614d88d30c06177c47183310efa2bac19a89cf25e620b4408891911a924163b287b72d25234e32c86e323a6238c198877d15d609e419a88f321be241c48288d3121e24340a48347122e074c4df81ef133d2436198877d15d61b8c8e9865911c623cc86f8907120a243c46991512c6a14b413c923d0e561bec15e90ed12120d244868917820e385a486c90d0b3a4142487ca9303de287a486ce55056641622f8c59d075e17c2484d5630d45241e32c86e311e6437cb1a852d066a48440f5807500da01c4186916f09e61bec91e49058cb21b8c47188f321be45448e982790e0e1df4b1a851502fa0cc433f833511fa54241a78353069243f47ff8fcd1ed2405465b9009043a031409c859d075e24142f848fd91e61b8c8a896350a5a474c13c87070efa14540be867f0d4623f422d806d00d602ec06b80e1040a043c4818347247a512c39549039f9a3da480a90091c4e35dc10b859d075e04cc01e85f091fb01cc03a83c5021e08143958347201e402423e8e2691e71b8c8a896350a5a0cd447987ab2b220e2439583bf11f70d3c35148f391e60d3ca5c872b00524172479c6a3077e0e0422d802900da078a471c33115b1))) (q (ReplayFast.packedGroup 6 0x149444d4223866a074419892890dc61cfc3328275060e0d1c1a7835102920c340f5862b038a119436093fb241e5804a75824d0916029c010822329660bcc446858b0e4217642ce89df0e621a2457e8a83153228a458b8b552969122e4fe848b144e09f4587448b8a4a2b4c51a8a7511fa2cf2126cf991ca2058c79a41c5866a1b8c39f866506620c1c316824d0e321b2c15780a702921c841a38351038a483c19a86e30e7e199419883070c5a093438c86cb055e029c24542af80420aba0e2c62b0bb20714111448b8dc61cfc126866525120c1c179833103a20cd42f0833506620c1c371873f05f21c8433292892b2205241a781d113ae1494444848a85f3233c4e7424d868e1b8c39f86650c5e05241a88335049a483ca758510849b074413a830d060e0d44371873f2512093431687170d960cc448e87230a6e0be430a83c713a10be61988275060e1b8c39f862b049a1c5c31686cb123a17fc17c4789a9d60392391c62b0b160f1c93b82f9872e1e2a126c6e30e7e1994944830705e60cc40e883350e461be44e48789049a0be42f0c9df0506212c5358b1b163a178458a49df94a62bac56188df158217844e349d9866a226a17cd28902920d3c18382f30662074419a82f9113517862f08bd688ef1a145eb42f98dc61c8c37592890a4a0be4398848b0dc2041c14e8c351cb239ac5e084770f6d122e24583771509122e81a90a71cb21a14a7c42f9a512122a126c6e3068e1cfc332814906a20cc40e88335049a276490794b30b160be456849d98a4a5b12126c6e30e7e19940a48351068e0cd4126858b2966483a126c24d14c91e261a883470f12275c28d8f990ace42324ebc33513ab4a2444d49d3849a298a3c4c1d125120c1c1798331066a1e2424549d1a5120d4419a96db0a36226a4e4c6e30e7e1994944833128ca0e1a4e0c1111e7205fc0c38d4e937f3e841f38ca89367358c7b5826f1ef526c666b83e320d9267e2b48e66933b059c0b18e70911b0744126888d2446282c13e8a66931f2c7451689dd14d6477c58a484b853a0a8c528459da1163f842ce9078904f009408548119e8615a478147f7853a26723d1c16902ca3812314c1951d4116f62de8f8b0ac63e222dec5690ace41a22dbc5b719fa31c40b58c988b6f16dc7a881751bf116de0b4816d1ce10be64f48a73166e23f4519427584ea0cc456c85b7046e0be404b86550662056c2de851f218a1dfc3bd87f921ca438c18d829d131d16f617c85b704ea07444d98a73166e0a7451985bb867e0f7a2dbc2750c510be637d86e313620be49a08275049a0cc455e833f1445164e023804900110abe00f82ae85f309d49a08a6284eb0cc49a085bd05f209d45298a6112ea282a1aec15b0a764c4a13ac2f90b7a4d041ae86fb03a20cd4371827521ae204428b854308b2164c21f809706ee0fac2dd87f70d0a59422c9c54308b20ddc0f687a314de025c3988237086a212c6748c110cda029c39e940a84eb16f428b82f90a864d041ae86fb0662074419a86e30b26197c2db934f08da552c13a929118fa132ca79957500460f641b38c21014e144c22c8535133e29bc21a8826933f10fc413c09707d6324c63587f902c6209a408ca8505f316f428d82f9053a20441ae4825853a204611b810710650be608385bd0a3620441ae8331104a4d0417c4825a1f62ba2408c5bd0a864d0437d833103a20cd437185930cbe16dc9a7846d2a9609d49488c7d0996244ca799575004654cc1b391ab090614d4256881108b220246ee8df3104a05fc2b545bda6820d7437d833103a20cd4371899f13662afc52c8ae11392025c08385930cbe16dc9a7846d2a9609d463e94f30046029c2de96a293671bec37189b0933f1bec371899f1363139439383511139269611b829d2cf5268e3db89a1a1ca59ea44ec52d1139267e540810726820d74371899f0a2a149439f9289160e18bc618815528fd267e083829d06ba08dc9a0815b2cf61f743c0817b012e2c324cec29b1521265e024822500ed263e52a9669141922a608386e10dc648f439182f30996572a419c1b102b64f1cb3d435d8dc645441ae833513f60d7437d88a90dc6435c4c18279020e0cd44fe81ed269e07445008377087e116472b435d86ba0cd445489fd13061bec19886e324b6475427285df0e4e0bcc4c789bf138e0a6c8df88331865263e61a87bd234246fc4ee447788ee1d921aec9830dc60cd445489fd06ba474c2ef898f101646848df8996931f260c08386e3066a22a44fe835d2522132c4c78997a2a209e24c7c52506ee120a454c6e322a2260c94488a90a5a09e613c824c91534a2428a865f0df616dc2c989830662074419a86e30a5a11b4aa58275252231f4265957529e60d9c00e8023184246ac29a81070906202c40487f9104a263c4549680931f27e461589e084eb2474a79838104e9260e19a89bc92eb14ec0d8885492e75874527493f8df248f247ec29d07bd1d9e2338767173d23ce87d8ad491c74d3c0a4810f0df2594a469c1eb22660c3439548a1820e30c244dc3310561223e0e081e8911b0cd412689b091171b743708a84907715a42b390b885070a0c4e0482b80de01d414b448b95da297c57489cf11b2122c5eb48118b7a2b2c57045bd8b7a2afc21d8aba8f531ea434486851e911ea678c86831e411e2619f833d1439) (q (ReplayFast.packedGroup 6 0x1e6ac8d551ad6355c0038d5e8dd70f941f18daa8c9f312468681691a811926218864923324262324c3e507c2339a313ccbd1c5a05a478945e1989a345c0b48d4a8b4b07bc29e838d0b49172630883bd227a4de22ddc8c308aa115c43f891105260d5a2dcc14d01c223d22d2c0af0cf24624a7287c70c4e58ea007c045001d16760df81e2891304dc09d813d1c05038e0718699078e1172240d38709ce43da1efc5b5268d0f4e0a784f286372acc17a8b7c856b06045fd42a380e25792141c29d020e09e611c883284eb119c14142499a823bdc0c38e7a844726d413e8a0e83a3377470581871a2d071619883350dc6092415182230dc2041c0e281d12682273c563864921f6025c2928ae90cbe4a242968ae5262210fc98541d1838a09d41988adc838b1b8c13c925b04460a7439882a3020e1b8412481c504ea0cd40e889f513ba119c323852524be27f42c783770ece1224375880b247a468490041d18dc609e492d8223054609240e281d1066a0ad41e9925f03da1b8c92d810706362c5429280970a5a2224a9e94b30d1239921e9c467053a041c37090fb17920f7c2ef893f16350ad6371827924b60a8c111827507a62d4c87d8b0484f3088c1518275066a1b8c13c89f507a616ea13cc223054609240e286e304f2120415a8b670de6167215ac6f9101e0ad491e459d88ce0a7439881070dc216441ef876516ca1edc403865f25125a548a8851503922c3445a8488890309e411b82a304460a74083851b106509e6151846704460a7439881070dc2071419a86e313f6146c2669311100e454413c84810dd61bcc91e89ff0bbe203c14189fc89031d94240859113fa203c4ff43df8b1e0a7439886f32a1a22c216dc225038d088e1248335066209d415182db0dc6297c528884b0446454453542238dc626f453e86f708ce088cb0e8a8084471cc492d962714d6025c2969289150a222c2c787550eca088a16dc2a304ea1b8c94891d30996177c16d8a8124b6497c1ef42db8dc6474c2ef929109960a8c13a82db0e7e4a2433283dfac4e0f7a16dc73d0a2a4a440e286fd250209d42a184f3029e0cd403881d121da0a5c1ab81450dc6474c9c685df09960a8c124833122a20b6c1efca8514fa29ac233889e85b70ce416d82ed0532284c4de8a5f07be29aa16dd37f05b64792151c2a314f512867f290550566394218dc2bd11c50a8e1988ad906620cd437182a313de2a94158928922a214b457f961d16750a8e19a89ef0dc6474c948829d049209d4198833505624a2428a865f046e0f2415e91510a5a2bfc61b8b3b21da13cc04b85a5087e02a40a787db18d632a40b1831a849307445a281d104922a22141c525113d09260e88335140207441248ab3050608dc37181d105461284083829d04ea0cd494886fd23a60af42ce846713421d622cec3c916a24a248a8852d160230dc27990ed169a025c0a780a918d615a462d44a18a2a149439f92890cca2c3a151c283053a09240e883350dc6041c15191d30bbe2f2450042a38b3645444e1428383a2193a124c1d10c9e074454481d104ea2d6419a81d1038a0cc49618b45140253e41248b770df2203c91e85b916e1092623386e10e624b442f041c584ea074417981c504920a0c25082a3151112860e8828316890a8e61a87bf101a2d64296887716d10a0e12481c50e7a0c1c1798275066a167415184a1138a27d414e86e108ce1bdc14187b718690a0e39887650b1e16444fe828313fd12861518982856f119c37b84a08547092411b859d060e0bcc1518a51186a0a744d142a38492167439881c50e7a0c1c179827505460adc37c82831116172453e8a8508ce1bdcaea45e18fb258422e4c2a30a2a1b8c61a87bf101a16ec2338877115214b415a45bb96a643ec8a88b04856f0924151859d0e62071417982750b7630d43de87bf0f824684406852d056e2d5c1e988b116a50ade37084670dee21dc15b86b48b771724543459d866a27bc12481c5060e1b8c29691510b3a298c4b98a728b3b1b8c8a881c50a5a092428a829d0b3a274c47883df0fb61fe48b28a2e8b4b0ac459d843f0b49167618382490dc6454419e8a970b76285a23bcdef1df605bc64742838dc60a0a124c33104922b62141c5f522f24a6486f42498662297c0e2830705e609d41988add11b230cc3df880d10ee14b4572422386ee20b43ce87f5237e0fac124868729e1071611186e30e7e0c3419a928903d619940a48307066211dc0e289d90b3a0a0c58a848b14d516765298ac1138e122e08381d31c3d071623b92890dc61cfc33281c527f60c3419a81eb0662122c15889cf14be3014574448b88ee4a24371873f0cca07149fd86c108ca0c3419a81eb02920d441a7830704ea0cc40e882b109160ddc81a8feb1f4a3964389868902de4274a598cea8917222c4258731150a2d4c55781070eb21bdc5e0876488ef4a2419a848b0dc61cfc332833508ee05541119289060e0cc44ec8ac705062c54450962688ef1b8c39f8665251211dc4ec8525162911de19a928909160d3c1a8814924460c1c94486e30e7e19942ce833505e60cc42f08a5311be11dc4e345e1860e4a24371873f0cca088c4ec834f06a20524911859d066a0bcc141884b08ee589a2cec1d113b2149458e4223866a4a240a486e30e7e19941a38351241e53ac12682230917) (ReplayFast.packedGroup 6 0x274a734cd4b02fe34ca72cc6011d0a352c70cc19f1e61180670c86011a6538660cc81931da138566b58f0903263a8a6e4cd8b1d7a064c78e49c1a4461a2448ec91d1381298e50487a902fe298c514c6891451298e5048a630d0a3722471d1b30eb10336066868511c537ee3428eea9bd70d243ac4983816e2762467c9830d0a233a6e5c0a304d2502a60dc6891835339e70a8dfa9533480c54c818102fe34ba4ecc2491c32372c6f589d8923b24746738e0a9caf44ac19b4e5584c2542270ac6891c2937266e487a89c3f0714299491d923a2702654cfb71c1605d46544e198d1209226c4cd890d0a36fa70bc6891b053856341904c9bf7410c34290bc969b3fbc5a68e649bd706040bf86891a65372e3448d62849309246e5818102fe34a26e5cd5903263a426b1ce9b1ac6064c7804dc982fe3baa61fc9830d0e233a5f8cc3f17e127067a28e6502c63eda48ec17102ce37ca333c91d1382199c79c4ce98f5228246e481630d0a39a2300c1951b39172e3008076892b172c24a8ce92055372678c8e3102c63dea6d5ce6519e205a47a24a099f7628226a9cf5102fe3bba65ece9f033e359a64dcf951d3606547804c6199ba05bc72649c7938e32f469d4bfb8826008c1eb947097af2fec739816f19fd2eae5eb8d5302e605c46304b87970e326c6fd4401975610040b28c60993705bc64d4c9382c605bc6494bf997f2346a6a9ccc702de38d2685c62d0c72106267ac243005533a61398ff899cf05ac78049d1807e2742672c3c1293132f60c58dc898bb01d462e4cb3808600fc74c4c6780de01ac27b4c5d80e213da48ec9c11d11098e0a2891c84af098c12b4c3f90c237dc0b28c6e976b05441884bab880237aa5c4cc8d02de37b25c3c16302ca31ca5c2cbb517122eac5c28163170d30de641816f1bc1172e2e58494985709b41388d56984331ac0b98e64983305bc0b88cee97af3dfc5eb8e00982341146c481a11d7513d609c84f495e751540514a0d941a2bca607ce13196205a478443bb87760e72133c25904cd30360b48ca8980719a420b4bfb82e205cc6394bf982de05c46284bf781ca505a5ebc175193d2f360ba8cb0974f163c2c88b6e80b3016480d4b578c5e558236fc6df0b3e57b44164b559e6242240cd8d9c96a30ebc1d49094969b0acc8354b3d9612382a009ce0100263dca58bce31203a0acc7ea4b0f92ba484c0d2915f1aa92c267c482b31eb92c1e0218041007a35e2569c02f006600b46334007800e3112062c0c515a52c060c481871b39274602189d095fb0e941d58eda95eb08641098e1495e728d46e6812f1c052b86570818302fe3ae2570cf15031239ea062c0cb01892b4e06280cf018e32a2568c02f006200b462e4acb8312394a561cd6b1d46067c7ce4ac19b9a38140cf8d06957f2af48298ed1058a403255ecabd1d8e0b047594abd85860b248004abb85860b24802476585860b247b347598eca1d62511ca231ac5165e2cb91e894db00fc5364a999a8e061c7404a97831e3482549cd33181a3b42537c03f14dd282e0658a0a8eb32fdc3ac8d3d033e39da547c2c11d1d277e4ef8a0a950f05fc0c4818b1e6d2a0e76681851cf928360998a0c94ef084c10c8f5693bf033c4ef4a7394e640e41d1903e94e70ebc1d490308ee71d443b9934494df010c0208eb094db010401e8d2694ab00fc52a4a678092088403b4a65807a34da531cf7b1e3205fc75d4a6194c23c540cf8e7a94c306640c98eb8946715a42b390409077155c41d49e19466278252ac03d1a45249e244892694a73a1c0c48f32949f324c66e8199189928d609a813302563a4a519ca33030205fc6814a339b9a064c68347658eb21d940c681891a4128be09b812b190102f605e80c91b1128a63418ec0944f36243418d8e819b332c3418cc2818b289c06280cd1985289e64f80c91ef527de4fb8d59017a327a05fc0bf1452289a50fca1f1ac528a606480c31889289e65480bd1ac502fe06280cd017e3132512cd630d0635aa511ce9b03423ee250fcc0d1f29283e0c3818b1b19283609c812d1ba9034602280d100ed282e98f88211b1128267bd86831f05260e71c86831c6123f64c188fd1a0527fe6ac8e9103423e024fbc0c5017e312227cc3c909f127ce4cd87411329278e4ed843713c527c67058df30302345a4f5cdd51c06061c68749e9a4d203924d0c133134127866828de7030e372a4efc0c11ac527666a589d3830e3a124e8c03d1a61272606080c71889271e0c781871de5270e0c781871bc5268e0c38c84934304dc0958e9c933f04b409d8dde9307061c0c68dd680f3347c03c8c7292e7062469d4951830e063476c493f80862f3248ec0f3024523f60c48d1091e309b41388d0a91c71a2467a48df8cfe4b2a467c6891cd1230e37290de916b00cc94648b18aba154c67e48a9808200f46ab48a1913e407c1098fda913f085410c8fd69137226c44f821b041a401a44fc89b1fea0844811489b841e087410c8ffc911b12d476e488b8a864b2a3fac21d2ae51f1e10a94468f830ab470e47bdad8e2cda3dbcb7d087e10ec57a479d8dfe13123c5c6851d191d9e3428d528ecb39fc77d81871a891d663ac819903060654691475997ee06040bf8d2c8eab129c4a842b58e460ad40bf81851a711c8e39182b517f11c8e69e8e7703423c1a38cc557133d)))) (q (q (ReplayFast.packedGroup 6 0x40dc0c78d8484ff085c10e889b22723f42065c67f1fe9026681e818f1fea361a03ccad3118612c425684eb09d21c1c33f848d01961a143408dc91bf63fd46d783a306b6026462a887b04fe083410980790eda1dbc3f4885306f20dec36e85a10fd621bc39c87490a763fcc89c901890f702641ad83a30086032c617917b0ec21d7443d876d0fce01e41bd824b0dba16843f5886f0e7206c43a44c5581962f4400287ef04fe1dac03c40999a02063c62a4079813205bc03c4dafa152063c6d74dfb826604e45f18e469b9342d40c78ff51b7100160218004802b0d6c00a83909a771d9c25682bd0efa3d5c0c781911db24cac41c8e171b111d9e157867f0ece34ec6e48a089a771d9c157867f1a7637262808ff51cf534ee3b382af1452062c280877c8ecf19fc3b38a091a761a146e44d3b9fea38523c5c68519611d9e33f8f571b921e2c0bf81871fea1d9a3c5c67f1b921e2c0c086851a7537267fa82489a773fd469d4a29945237ea157c1ed1b920abc33f953f2512237a758c0d9293d37261579415293e37245048ce7057a41626e4c2af187f19fcb744c1b88da436a157c2af095a129c023905b0e3613ac3b8963718fa46c2157ceb120b61c841ab871b038a0abc27586fb09d251a40db80d901a637242368c3f2062306c58687451641306e0348c1b1dce067c6dd4dc99b921a247a2505b855e339c0e294689eaf28243d48a63030a12b43be4eb186960abc37d846d057a3d5c38d89c120723ac46104f5786960abc7ab505982e2233a829d1b505d530260b888fc8eab16d43aa811e92ef1b244bb49278a4a3022430c1ab10c123660998926856b055415a47c1854a1f02445c67f11151f1e09a87c69097212c46c417d8e0e05f23a8c03d0ea1239610a88e492ff15244bf46b9841a1ae213dc2f304f53a4607c8e9096a30ecc5a8479b828e1e6a4cfc133133d100e1df84028d57165435548a78452078a234c8a708d1301e0208c0681cf00c407345c58cea17120eac21503a9414636d9306a06b057c8d44d0b965210dc5864c3f987e2fec81a42af89d219fc157845905be342a710ce21049631c2694cd831a5206546a0504d86460d5a80ad32b17e12ac60c781911b410abe274867f08b20b7c236901507aa436c15794f506465afc55842af8df611b486d83d5038a519482684a301d205848288307055d414623690db0df603a40b09465038a0f543929051066d2ede5db8ab8a0a319a4345934d08314136372833727b2535a01bd5ab006e34a40c48d58a08b062c0c78d36a08359b47e14be38e3e13ac5f182d32c6d40fe0c2818f1a9d40e636580e91d2140d607492e102c140c6891905d25c25192812d3372c6d2b0e0fb82ec92e72b0c4a88972a047408c8164ce9a81633a2811d5311ee94076afd945ea02b4d8422c500f9ffe2902804cf73026a3802803c043007a36d2685d4c71a153cfe372860b0e49397e11581c699df397c79f816919dd401694d94290991400607084609fff1d145254ffd8c1644827fac0d72dcd3fae63b81751b993fa662281751a0d3ad616182c11d693f861378cb69fbf36bc1d48da69fab48bc2874fc987921c5427b4ce999d2440a7e3c9fb04fa290228ec51d12d11df68a7877d217d33b620f84231a29316e67690bb19fa0f8c8524a7794ee3d5410a8f7298332924577833b156d2fb660c8c5a937f26fc5f64ccfa6563f1a1f2cccf07ca0f9c82d4ced9f9233b41f08cf29f930f941f3909e994b4dfc95182e8937f32944df4fc79f8e3f240b3817319313f26783816d195d3b760728edc933b3f244ce8f0702d638424cec99d02e237e27e4cf511ce2058c7e14fc799fa3d440b28fc29f8b0cbc955832c98d304cc7214c5b98d205cc72f4bf197e2218462d8c8702ea379a62dc16d02d6316a610cca9184205bc0b88cf09f7733a483847d5805e1f527b5cd1b18a205a46a74d539ed6354c0c2818b1d113dae7828e9f032e3f0a779cc8718ee065c657403982e600e25f9c3c517e520b677990aa8e6b1cd4416859e9ecf03842bf96e69eaf2824467817119cd3d26a3981609e8b18047a24ec18d12453c51381a11d813ce64678ce702d61ea25ebc1a11b112f365eb8fc5179a384a790c0cd119e05d46734eeb9f8e35ac2128fb29cf727dc34289c7938e54da3c5c78b1cf536fe6df8eeb03263d2205ec0c7017920b641690e5062d283e0b7803893ff191461649f7941e27fa4e4c9c913ed283e50795171d7d3c2690b8f092a3e062c61b4f099e12063c0c581711a053c26a8c81752a353bce2128dba97132e240b2816318c5324e1a48c6b981a1a242004c0d981a37cc6498f00981b3034649816518d530366068e0a989b0744511816f18993b769d780769db73e0c76081871b1d32961f283e1194916762ce863e989b31fc0c38c4c9d773b645044dfb9bf63aea76cc0cd02de233a558cab106ad3ace197926c9d631a245d546df86ee1b7a624c0c9019e030c6244ea3855600aa74dd62d06ad16961a085a49d2301fc192816098c331847ca4e8d8eb20d244ec4ce98cd2096c31f4c59a36637aa200c40123e930fe86d84132b0a11cc1e092ae973b28243d48ce902c630fa101c203173921864308bf102ce05cc62c49c981962722505c669047609aa4efca0b13bd3a06b04924104d539a610a8fc89ac7358c4e9ce690302) (q (ReplayFast.packedGroup 6 0xcdc32e91ef013214cc3f18603174e09e456c8a7b15fe1944b488869164a55ec51c427989960a0c13c47e38cba1a8cb6994a32ac64e640368bf104d654cc1c0883d03ce1e2e01095d08507177c301869f0f160a0c3dfca6b171a2a123c5ca2d171a290a34fcb0d171a2d9213ccac714be5a44083886f1012120c1b383771105026604c8ad916762c9429d81b102b64c4c51c4099899613a427587130df60af40e294690ef60cdc3df80990d4610c422994a30d3e09e45408a7112ea284a13cc27912d229044888077006a3cfc3258b6484f31b6414e92e71046041c13c8a310ed714ecb404279853a09e204cc6fb0e260af4275871b0f16005c02d896911d20264a4f81070ed51efe4898ae514be2b3c3c5810703621a8c22994a3016e5694510478b8cba180c8dd8453013e53a420d86370f074fc4135477b838a2db457881b102b62cc429d931314950db637d946f094e0db2389c713038a14cc0029469163a2da415e8459165a10d4a7c8e648eeb0a6c619476f9c4238da3b6c15b0ecd1dae0d8815b1bcd1c7e19c94cc8e27071400284cb28d22dfc5a286d90e3e0cbca7c8a8914024b7443788090f76120c24283670d660aec0e487130cc24bc238fc0050df62bb40ad8b45038a2dfca3494f915121c7c0d58767853a05dc3bd878321ca21d497446238c464b6a38fc29d038a2dfc265876b0ece0d5c179871f186641443df864b101a2dc424183672ab91d9e0e28b7f068e1d9c8b487248ed70a740e28b7f16d21c841ab87670c4620ca3b3c33925b62b7c434475d93ba2e344fe47518a461b9441e92a325491a7e19c869f06ad1d26301949b23751a7e18389111226232419d88f88d172bb419f8a468c33291c5448b7f15da28043298034800b07b4002443f844e4a8a157d3d92a0d001621f80050cfe0cd40e282ae8bb305143ac443b8bb2215a007c00f1a1610ec57c42af90560aba300d1190eb110fe0028349069e10fc8a580b6887f10fc27488de887f1804256800506a610fc15e86191d19180600286012b7e4ddc30cd62d000a0d241a988df0a3a178c37d84eb201e02bc30c8341176e51bc72b4619989634440b78d5c8c0300141a9843f008e129c0a284b121e613ec72b87c10eb6403c2f180af144a06c45408b3b020e48246768d168bc72ca43a28b308bc3547c8228eef030e371221fc67f2caa0012157c2a309f500560cd8d5c800b07b4002400f887e342a002c2af001e00140a794bb002a1bec38d81c50a6611b41ea92e1293e0264a9983370cd21a2c9a692be880b101478c442583be282a00ac005001e053ca5d81c50029101666181691c610e46a93868906b73cc466e81691c990056002800f029e52ec15e95bf002a12b4a518eb106960d6c344838f94c234a21adc5e10c023864742400f855e0d6c0078005079219fca5d953f00e2051430c86ff072214cc2809005071d0e46157800f0a5e237a1adc005001e0d6ca5d8145282a260a1c7c73b0e7a0cd421285be86b7003c61f42e7a0c639741598fec8197348c1378e8e80ab0f6c8d5400f801e387c157400f800a1c6c39084eb0df60f24157867f0bc6032c20280550c2a003c2808099292a173434f400f855e0e3c00283c909d6032c2f1867f00aa18542e0800f055e0af41ff82e70e42123454c824901a212a44f08a0d0bde481491b81931dfe321c77c83a306b608643a887ed07210156065867f00a91a7e34f8ac88e470dec6b085a19d32064c77f437b856a35240c38e82856b06040bf8d3081a30ad4391890703162a5a065c0050e3613ac37d83c906f6032c157838f000a0f241bd84eb0b4203444ec45a186f61bec002871b057a13ac1e485a086f71bec002871b04561d24253837b01324b843459151066d0dee3a484ad094e0dec1574749800a1bec38d87490eba4cac4ec475d80fe02623a4c005055e1bec38d82bd0e92140404c8755810a27dc3448c4c8e930af463545e3800a1c6c39084eb0df6178c34fc75506ad178e33f8005055e178c30586610e360ffc2df83f70bea1bec212867d04cd17be0b18a0e8197026403f80ca8bc70014305871b09d61bec1e4846d057a1684068903913b116860658c6a884b4a8caa5438f895a129c1bdc1c517bd032e04c808517ed026607496b902c1001604c867f000a5ba204cc0cb06f63ac400294151eae03cc04c945e86f7032c00290f3282a527c75d43798e8e5b7213fc1690f51032e06582af000a5054a4f85011ead032e002877d14525054a4f818b1411026603f869e800b13ac00294a3000a005404c84ad0efa032c513834b034a40bc341902681971a143448d89034a0d2c845409994520abc002801500f20264513850103261ea204cc2af000a005403c86850d1214046df407994521df403c8c110d063b0203cc68917ad005627585e2800b13ac27482af091a1d9c25684b1002a387c15e867f14120b9c33b83dd07fe447c03c89c901323e0c7008f811ef23ddc6ac835b084a0e3c9fe87ef0fce0dec08285ef000902663c586851f663ea46b58eeb17a21fbc3f1876b0eea568c13e934480f3032c5044015855e387c33f84e9055e34ec1738767096212b415e8515091a0f7420283ff11862b4c03c8a730132032c4e48be306f2168400a904f031e363a00ac27f0029168609981391c590056021875d00ae1f9c3f9801486f3) (ReplayFast.packedGroup 6 0x2b0e2fc923893cf1b043648ac289a7135c26989e69bf71bf439386bd05d937261e189969b7f04c409b813d1ba936be06380c11895302e60596889b1f02c401194369b13370c0c08f4c9b0f09b410693a091d723ac0898944875f0ebc1d190b09b0b36140c195789b0b3cdc0c68d509a17342c5438e8b032239fa4bec71d0e2e1b2a2e1c02d0b8625f26b6c5630a9e3ee26b5c197033a3a526a4c5631e0134ee77c81991f0934a6694818302fe3b42694cf3103123a12685c18302fe3b5a529d2c914a533d667a8f330302367a67ac183031a3532676c9c31a39268e65789a318a533766d18ed7030e3e6a661cb4f0a7a2ca265ec9fb14822a048ef8b6499771acc65e959696731cac39386e522412c2e37e946e95f72bec5858525167132e6a8a907a996304c46584c9d81ba3274a594cb1827a3a4a096c139025a3b2264ed2ab001518a63148f06985f11e46174c819aea3ab40c38f628b8732742e18cb098ab1994ac24a6194c22df2623c3d508b130fe06e9350886b01bc8f1400f801e10d2619d2cd156510663328385083130466698c81058a32e2605c189031a34d25fccbbd14a12fde56e8b35155206a45ae4be3984658545a545c38b86329a53ac12f1d391b5e36c86d70db629d25ebc3070e550bbe41582ee84f3194c13c4bd1a90e1c0437486ca802300445c044d5860a0c0c03b44cdad1a2cd426a84cd16912b7e0078b688be32b7cb6d45498a9217c25e4c453089a01da565c0732c3517c6565854f0aae3ef210bc2170be12e9e11d802a972f15842ad8f9695bf15742b0855b1f692b26076874e8a9315245644acba182159c7e14ac98ab615847df47498c1a1d2254bce5320ae0acc7f34a739ad2067c7504a61acee2d122afc5550abe4242513ca4b23722bc2512cf371ca605a46714a0fa42e517c4ce4a0b88a603924c1cc371d3d25fe12d939907f218fa483cbf91acd23c665d8e2b02de3dba461ce511e6a05a467042cb8e860b2a456c09f08a60cca441cb0d012e27ea3f6c7ed1c2232bc0b48f06886b2c7421a8b2c90f733cc73381691e8d208e411885290af086c109820d1f9d214e429826d04e2311a429cfe11895208e3f781690fe71fcc13682711a7d1fce6a2826f1e211fbe4788e2704de34423f6c7ed1bf2059463847ed82de058c64c47e98cf61f8a3f3c66129dd03f607e969d19ea0cb23f1c36d2cc51dee5a4874316951dae319862d172e1a6a3aecfdf075e0e8c6dc47519dde55947a847198332067c74447139cfa350c0c38ef88d671acc0c481871b411ace76a818d1a6d18661d283ab213117965658de286db0f241e286a285972bc45468a4b15722dec17a82ca8667196c1b6409983da0ccc04c84eb09d217944b490f88bcb0ccc0028b68866718642f2809909d613a423690f900b61acc199845b0d22436c193910e8d6713a427580990c3243e40228bc706a614040238dea8d3f37140c08f508c3307142f2832f0132179437d846d06920014189846b09d20d3c1a982bd0c324e148d9869f095a51bc3ac8ab3064a20dc5238a8928d2490c1a084a08d3f25fc82046198a660f54002831308d611b437d84e9270a00342898325106e490c54494f90e32484a2f2c5e5013213ac2748353069243e40238045002e00640b0875885170a2c14880768bcb07140028b45000a13a4275809916fe14644c6912b0d1618621f5c62f0c6a1a821e7c63507b62d5c9ea86a086db106c35042998ca200d2141c527299640cc4fe41038c96334204cc6fb0e260af40e284e9099651a404c832f0506040c29982990d4610c4a59836d2b220f3c4f78a7b15fe2cfc32992dd012e074c43887f90f425abc1f743cf879e27744de88ad13fa11a40aa91fc879f1b64a65887110de1fe440487bb079e2a145358377012e0faa1e7c8890d662c521b6c6e50cae1d449f38f3e853307142999469053227bc53d92dd23a20db214cc6032266177c34f87bf0eba532c4398781020e122c0d881591629040e0e2871301320cbc141872f28d21bec15e84eb09d20f7432d91ef02fa0a644f7895514f62d044a98b3b164a194c96e859110e246843d0836d0d46114c51c8077122208d48ca82091e7e0f3c59f81d318164bccb3a85e52946492494681b1015e040c683436d8bbe180c9798b3e85331c4c0e28099065e0a0c37d82bd09d20a64351845306da148c37287251222006c453436d88620cbc0e2946909d6132ca51924906da27ec4de89e5020e06c468380af13550db636c94cb10de21cc40487bb0eae0db43598a810ed629c2359c10703a61214359969486db2d943b58b2a853313ac38981c501320cbc14186fb0c061c6c390829906da23248dd436d8cb60cbca3484530d421dec50989ab14860d9c60542998e26026427484eb065e1c6c1b686032266183c32d91ef040a0a648dd91f7016e466c4748943174602bc0e98d6c8533132c3898099038a51a419782830e421c6c1b686030bbe196c8f786fb057a114c350877b06ce44f49ec836100461d6c05c831f053226f44f289c5020e0d0490542998db2532c438886f2342202414c477b8c6a4afc1ab831f2a950a66aa78483020e2a12141ca8d2daa28145b682bd09d62cc42368a4b036202bc14186a32946492468342838bbe180c3ad8b7505322f2213cc64b13f902663bd81c528d21c4c15e84eb09d2))) (q (ReplayFast.packedGroup 6 0x2ae455b8743155542ae7f2902b04963382165ceb50596408460c84a0a13b42748a350a98c62477280dca490e86292a7f1ccdf2052092c7f14fd39c5e406c1598fd2a14f0facad395fea01340243504e818cba3a02804c6a30cf64b52741cddb02c63a0a447d009111d4296351865d066650fc1354b17a0422c5c2b48012a143155c2a78bfca13f09bc9024e8183863a0484ec92b040d42660b28cf6a12f15a42b381631e85425619a907ea117140c26141c38386562283fc10f021a3e36035943c9d6b2a0429b84a095772aec75a8eca98d33e3409c8c689f1b3e3409a8e0ea0f705cc0b88c409e8b3d146ab5003ad921cb44fe488181ba22027fbc46d0982130c37f88669c4b3e2c79381631c810b266ea8e25059238ea48bc9171c893f2e1608eb68f4b1c0c3d24fa1842608641068fca9e1f086478745558aaa15345fe4dfd807a37f273dc4c109861bfc1cc4e73841a0864801499f87560e9484b4131933e04c2105d11b1eca082c7aa4e6582de375a6fec27124cd18e631c88d498bf317c8f94de984b609a431f446f8982012c2374dcd8d6e1aec2614db98146008c1cc4c8da16e399423e909c98c739cc861847d214d2cdea828b3702da05ac6314b37991a05d46f6494987460e9c85041cb83962cda4a3cb6b0396251c4a487629b673bec0b58e0498af0ec41d290ac934305c40b98c56905b26844164d71805e00c46fe49a1883e108c6da4131934239ec0988dcc92e3010c01e8d931b6635c46d389711b7132266448c6d02ca37d2644c16f02c6325262fcc8918be05946f44c8982de058c6444f0f841a3c3a6d4c8d91f6a0eb47d048d987620eac7d1488f9eca3d540098da889132364244888e996304ec6584fe1805200941cc89bb80e6042a4d7cfe1159d26b64d789b5137606a44d64a8f8762469a447cf8b0bff04d409c8e0c89d70e9c1d69094843717b46b842118422086c7fb44438762110c8d18fba89d313ac27480768b9717fc2e547e7951e3a4a0e0c88f03821f9a7c7c22b03c52b7e2e6867c801f003c56f4917922e3e3a6c9c043007a364a669cf8b1c8205bc669476387621d8a08cc10f021a0af408c4fbb8762137a603c0c1180d0fe61fc8fba8b3b44cc11586610b3941e60b48e6a91471bcc45145618ab6158483bccab02ea3832836c1071c6541a615f9244a0c742ac2498ee6a0b739ac7de816f19ed41669e1810d08ea436a827d18f20654086546874315153f662a192cb06622bb43a38aee9c6f40847ec82b31c6d41160b18d1aa07b2cac5388af913ca43ec5924f29814e02a4a598e552b6a008c010806f00da1a8c33d94f30c2d3be6a7984349c8751748484cd79c8a335c0ba90729993332471b4c9f814e56640544c8b993e390c0b981671915390e78e8165198d327e77b8f7f02da327a650d511194205cc0b38c8c9943328477c4e039c06390c0b881671bd9390e7948e429c073be47c6816b1c0540e681c8e431f1a05bc66a5039ab7a05c40b98c62994305b46505037a6a230fc6338588a0632fc4191920ea04f53e4a7e8b4498271bdc609461f90e6187a2c7c6e10b1d105e227865b082d3feea49872a9fdb2a2c36d8b808f3f041c3cf880929f9241658f8fed163509462928ffb04a1163e2c781d3120940665018b7315165b746185005abe23fee8b891649feb15e49bb920e9fdb0e349454fe1965e2c940d48aa0985b0ddc6164fcf853a3f3a356c07721f224aa24fcb8d16550fce29483f2858f119c1c686f310e221bc41f88152a7221b435682c70bbe494424f4fdf8e5e1b6429392c70f453f468b28a029f9f041c5c74fb9ad9e191496d4fb3965a1d045974faf9cae0d5a3a9c75316d530ee37b8c3a9f53180c29188a70e550bc6a8082f08bd717ac9794be18bbe477a36ec6dd17c117161c685c48e2319ec38085fb0e220ee4a294f6397be143266cc6f90dca33625c4cb891ec53de6a4a95b092ff4b4c32e826119d225fc1f543fb8152440c64e83fd07f6196c04184109eef2fb47d743f387e645d27b7c7e90d411e8e322926488ef11dc3d18ca302c631927b1ce03194205a477c4cf399e6399c0b78fb89eaf0f549f1425f81b6097c5c840cd8f5228240b280cc9ea3090415581c69e7f415c79f8ed69e8b1fbc0b788528ee700f43b94f3f858a404a775c27104e63fea664ccc902ea412a76cc62f0c6a1a6a764d0890d1240b2760c33125953ac636187249d5b1aec36087249d3f23542884e99884243a25f2ca8117ca2d926e5ce991b9602a274cc40f19d109fe467827f01993a36411952691ab18bc31a83d52a1d18a631488d49d0f35ac77d81a31ced39f62c990529cf7267c4d08e0c9cbb0a3caf44e4d9c423812047c243011d2d6e8a68510968f3e3470782b31ec113665a384d916b52d1eb038b469c57164c17590530d9209da694c07300d611820cacdcd032a379a64dcd2919351c6638c8da11daa064c79a47198e32353c0ca8d369c43341c0cc8de694a7294c7818f97032a3a7270cce211c323b4c0c98d9e9c3306540cc8d34907720ec7154d6d9c3238040ca8d389a93159c6a4483b907635b2715c83b1f7e154c7da4607940a1d0c50146058c0e181403b4d3b9a76356a67accf51f2e33d478181991ac938866a68f33033e3a1a70cc1991c01342e0c681991e0918a668586289c03368c79b81931dad) (q (ReplayFast.packedGroup 6 0x2db45408ae50fee192c39a439f8dd2185c07488ed0e02125480d8eb486573ddc5f68e0902ea329a04ec0ef013a14041cf8bab20720cac9658bb925122f3421a87c92596003e6108c55001d0cae077809d0a020e7c284953306ae150421294a90c320cdc944862510b21adc35e878f2b2a2b4c32c94a913922eac81c8219068a0afc19580f3281212e417084a91872122458387d30d1a1d7c5e6911f07522fb2195c3450cb20bb4195937f0c7e1a341588843120e260c0c390028f1f56747ab4619939219fc5d5903904320d5c1238335050e1ebc3e79039068a0afc30c8b6b05fe1dec28d8c688c335b3480d874328d22cc40578906895340e407994091872122434690bf05fd109604e850101de0e7c81c8bab0a1215042368c21084a0cdc614928921e210e696287e8884b1a8c06290a90cfe0864a998357048e0cd432e94e9180609ac14390d70c664c8c3d79269068a2b4c3e780e5057e349450689d105fe4874b66855d0c310e7e04e839f084a44fc8384425873e02741fcc5010a1254cc89f945f066e53ac037928908710e7e04e83ed004a0d5c41c8e912a6615042368425187e41c432d911b068a0bb41cf897f07f2131433d92c522a910961f6802510723a4428485412152109419a86ab28be01b47e044258d462f441a292391e350276077809d084a2fc4965852f08b2003c6064425813a15042368425188e11642038510884b02742a0846d01de109419a8af50e7a14bc39d80a70152008c010806f00da53cc30d8b9d04a91096965809d86ae150423680ef013a2fc427f878f084a14bc39d8acb21de10045c48219170a15042368489104e1c3c5b58567068a0afc38182e519624924262923714aa1f444e4920528524f7c8ff442588022e2410c8b8517e219fc2a083370a66091c22683ff068a492415f82a91392515c14387af0f9e32c425484fb04ee017486e802b084a1ba23c7c0ef013a10045c4821917e213fc5c2867f06ae1504236848d2152031460686a304360cd439d86ab068a0b9463e8a0d24723e3c62f8ad104a6209ca0a84a9016e1e3c2f789e08f1f010410c9205246e09bc0c99267074a3bfa129c563128d086e19b8533214a53a204ec54108da027410d80dd066a02a43688c1a813b150423683eb0a22027419b865903af14bc39d8f28813b150423683eb0a221454351932b13be19fc1ab80ef048e0cd413294e90a6618cc33d840b013e0274129834505522c5c53a82870f5e1e3c69288851b2628343b0836d258a12a427d8f9f0fc609dc02e859b005606e40eb96e5204215a43bd81071c35364e4ef84890ec236a4b72909712d5349602382e50236406258bcb172dc932c65c48489104e1c3c17f48d587d6037446a4bd1a90e2f4257acc1b2b6d086e06e877723163a7a000c287243a1ebc3c78043007a00046c9821b1a2929d653b821915ea084c0b18f0a910b00fc01e80011a0634942f68d2a8f7b11f49fe4109ab0638ca077d3c327963f8453a810f21e6042419a82bd021a00940138073070201c40f18cb1110a01ac07780f106ae15041a291550e024b7c176873b212a17c43de4cb180d601c40398659219e567c30b867b15961a8253acfe1021a043c29980f10a224b2c56583ea825b32c40968a751f153f867f090590a5e4b2a84ac54108c21e742e980cc9fc34f0c2a086c521e6436c9e5810d021e14bc1ab802501de01c47e0837f17a31ba496f4109a12a4b2c3cd8357212a2f447f0834520fe0424388867b2732539a5e8cbd1021e01c48b84fe180da01c49da4db981da0fb25e8c59520b2043427e8407068a03bc5e841098a821b1487983450e06042415e84c482130d148798fe122aa0424039806b1b7145c6879810d004a03bc7e0d1550a813d3e70c85631cb10b2ea3482ca99f71c347a78cfb02ca3f028b5d2490eb145a605b87589fb330cc29b87471fb20cf455b515f871e1a2472c5155868a080478dc70305d933167198f1b02d233128a7c06b021d452e8a58c9502e63c0a8a5c16702da32aa858c42f0eb1390606c95dc919f5b941bc88cf16fa390438790b0a27f0cd4965512d803e0432891c121024a009407a93329a17342c6b3511b8e060d12880d1b709853e0e138826d1e89384e7098133027639ba709cfc1026e384a71cc13702763812665cccb1c7205bc7c150fd9ca605bc7cd508b8df6422a7ddc3b1234a3eea221c42108853dee7be85631ef543c62f896e4a1df0db427d50eba036290286fd0df181943a63858b86a12743a429b40e7892a40ac8088fe521263b546d0908d0182039a1bcc37929f1434600c83030e06434433d916b29d2037426a50e998321d0c51350e3892a406a86fc5630a6d436653d8b3f13de28e4a698afe9c8f38ec66681691e453906720870b1c8d428687993c3057a043c0398ff692ff435c06e83b9214225fa86bc6a30d420ef4850c67b0731414e3819052a0331814374423d847a4aaa28ec51d1319334e386870b19a537c685087ec991340645774bfd992237c40b78efe904f32245fe4207840a081c0388826a1ab05ac69e4c0f8e8200425c3cb87181d1b1635d86c10d8a4d3a869cc610ad2154c7cd50cf88b61a8a866d0ab0942181c4db50c3ab42105285fc70d179942f637d9485098942e60b78cf8a14b19ec85490a4a16b30342b1856917f942c63868e6ea15b) (ReplayFast.packedGroup 6 0x317c2b387cb0fa248143cb8be9033207d464840e7898e1334413400f80b214041a790390692483c3c5850900fa0cdc0078fd901ce306434790be801f0164280834f207201f419b878b0a1205540ca800f251252dc5e6870d191106561a4834f0526039c42c867b0d6e1af4999407d851e44fa02cc19500b239040a4819500b2094c03e95fb03ae02a41ea876a83af0cd49658195066a01641a3807d039657ec12982d109fe08ec351823126560edc3ac41cb80e601d418840a5aae21cfa03ec19504a60164182807d014a075c19b82cf173a2df40e582d70a5e1cf439d80a700460084a79825485af5194944891d0be215a49ae855d27b21cb45b842cfa97643c4297873d0e76029c054802300423be20ebc19500fa094c19b86590a8211b405283eb03ae1442052c6d1014a51fa03ed13f00b2065412982cf05a201f427e830506061a8c19a8be70a8252ec16b809f0a650b5e38186a319821314023901905b108463f981630fdd01f6182830301ba4f54010801700fa505c47a83a1078a0ee41df87112a022c1c33f824704ca0cd422290eb04220b5c1fc803b0ace04221fcc7f30fde09b413881631aad0b5e49482d72052159c7ba42d78fe61fbc13781631ab908465b5843905ae1c2c8148f970422393c09993b685af40bc7ce8e1310ae4eda168d18b11aa51fa167c34700b1094e0ca805904a60b3cafd913f28bd0b3e02c81950a0e0fb400c80f304a60fe406e910b09aa0f14b23854084a706541f680f300fe14042848059068e0b3c19a825305a21a8ca1d90f085a34cac5ee8aa32dca32ec8498b96859f517c838833700de42a4351928905a1094e8688540832b01641a88253059e01640a48bf1170a4b2c1a3852f0e7611dcb72842f06f2116460685690329094e02c835104a50b46355940c84a701640a482d1059e01645f88b85080213fc27e8347066e11dc39d842f05ae031460690a90d461aac2a0825321be50ec4134253891a08c41828c7d29760804413813118be083412942d780b20b3c5c28bf105a20cdc39d842f068e45aa168c05902921974167805917e22e1420084fd068e0cd4875847704da424c62f82d105ae070c365950106fe1ba2167c05906a20b3a21cd0eb067e2b92167c059222214041a3920f17560b3c19b928908723f64181868b0d121a146109159179910e6280805922220d1c167833725121e2c453920f2a6614d433f878f0d4630a4a1a84392dca49a42b0478f8cfe1404a99853529521e3c9d396e5159643bc2b0c9c915a22eac2b0905b120e159c01e8271222e383cb648fa5042604dc1d681f2859f44445d58347241e1e2c19a92cb21d6424c136827106060c1493489071e8a0124a80867b29d22f2419f82cf158d1dae19b87538a5e55c48a846258282448a30cc3ad074e369a20cc0b92b3202da1b5d14b1e9642647de430b880e4e620efd18b0a221aec9a740ef8d460dac35040e78cb20cd43128f78813b1eac93081e300520e0202cc0e700b20274077834b03be106419a830b2d4a4c02185c3a922824aec30c852f07525b941bc830b0d161d1c3db8a03149209f4718430b8f920c2a313c79d0a811866944861b119d106602c92ca83bf450423196a52595039e073809d28c2016489f40e7813a4aec077805901ce44fc2809141066e4a2430d83a9119d039e28085092a66016404e914108c644fc19b92890831016604e80e700b2077a202cd1904de38a202cc40501b22eb4995949f22824aec1a583eb0ed651fc6e5862b0cf615043d2900900b20cd4297930080b33864875909300b2086c72c4405a282504c165c23b066a1b44a3f423b8eee51fa0efc1df01ce19fc04e914101de0d2c11d83eb0ed61504a3f930f08da1ceca21861902822eb425c84bb0b6a44c405d95d9057e0b2c3a98627043610123a9c7c910461f8c3a985631b2a066479247e38e1e04f48e247c99c8e086c1ad42cb960e3314165830b104639cc0cc82851bea3cf464a8f431e4e1ecc09a83a5115518667a796e48477077c04e94a3047614bc565439f8326312a185cf3319be05a472742cb9a9a313c0b48d1884775194944878f1595086e3878bae83bf039c04e92bb01de0d2c19b830b03be13fc11d82670cf61504987821b22824aec8c894a30f4a053c74082ca84774aec185865d228209ac31b823f047642a48c880e1016614cc1ff85410c320e7c875461985521c0c3d2919f1c550e7e74090931d190b2e8498e472a4e208c70c901b1795077e2a0947f18360fac56594a281cf02740ef9461066a077c04e80ef07da006406c949f175a518403f878b0a0e1404a99914125760d2c91f85410a8a414c8a382cb01ce1864a7340e7a8c2091c5ea9469073e424c07347358cb656121d4d415293d077e0ef85012a6602748a092bb066e4a2432c83850752192e35086198d4612a633d861687531424280914101c24f920efc09d0752140432e936f22824aec1a5833529ce42a4351867b04d6185c0ef913b09510ea604e80e122824aec8c8850926de197428080ef06960cd42a093e506ce0ea431b867b04d61e9487f84a9a8d2109687196e487530cd41a594a300ba450495d919106164dbc32e953302aa099ca4a8e5d20a6177c74082cb084a424c1d48fd320410b2e1bf82ca884b424c1d490212036128442981750fdd0ea68498eb516ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ac563864300691afea1083470c4e1d62355ce5509fe17fc31b8501284245fc31dc62d0c6704949dc81268c5b2764006462783da1c7421745ff83da37a4abe45d1a26e42722e1c1551ad916ee5ad886a899b150c266459981f23aca2cac8c50b75164e29387a28acf06146b54291852222b22b0c6c112ed157609e85fe875f0eb41d7443f8a5e315212ec25d087d156e018896e88d314a423444dd8d76213a061c0c309b90ade29e82b689d70cb419b409989ca026225bc09909e512ae3bb84a3866a1b4222cd42101a110e699580d0884b03cc1f643fd80320ff20cac27b04920bc454c8219032a00cc933440793361d0c4ca43fd80ba042a1fcca03012e2c7a1dbc5d10c210e8e1ea90a6872750cc2fe8cc086f3010401e88a91af615946be42fd8d1e5972177c34506ad0b668588356859f0ec427542a9979242a2142c6370c622b2213dca99075a0e8c1bd8fac832b04e40ca42038fa21ec414241f595e21d0c577408199ee41e47a5400f87564872003c00f066202040fa80070c761b1c0078203065a0d24319862d23161b4435092ca84071afc36385950b320bf4191962d28c2517c1ab827b2bf507d6197800e81030204198800e83833ed47a181631cc5020696582d9001e0cbc10180070552101c20581f501020ff4196867b0d7a070460082cf22824aec1a99662859f080c00382a9081607d400782d901020cb419786bd038245fcb72907f26560b3c1a7877b204206c40838e2112b90b66007832f06860d2c1a492cb059f080c1548007081e101c995900920fe5b94875877b204206c40838dfe855314cc101c00f065e07d4003932b0406085e60d854084074c0464f80a9014e52cc48e806b003e090c8bf95fb023e0bc4333855d042d07d6003800f03ea0cbca3041f5801e0cc49658007001e07d4191832f203a3a6a0fac32f29d65294a2f90710cb601bc036805b07d61a8435185410cf6185c3818501206a16b42084007800e1b1c0fa800f0c760cb41a58b8521e61064101425384a60b0c1608c791cf20594747425381960b1465b8f6902ca3c4210dc4190eb1001e0038252840f0ec490e4195825e04f474e40cb9d2a31ec0b28e7e811f5a647914043808600fc7418cb2800f07d40078007011e0d4c0ca81470216528c15680ca832b003c0fa8007011e450495d835306a2065410d8331040d086e8c881412152588408f4207a5764c3cb4e90eb228e081a10bcb6b215a0bd4540420790460e3a0cad69d22fe0b448c890a8811f003c1988007011e0d3c0fa8149080211dc875834104da42b462f917f08824ab43ac40cba1520cb2047c00706ae0a54149800f066206540fa969d21d6032c23b83410a8202dc85684ff09fa0aa438182cf0b260a94047802b05d212e408d836504023724a29419583ea003c5f890f30eb206541ab9273055a077e956832c832b07d45f880cba1e6238a003c00f06620cbc1a1831f06420d1c1a5834903be0b6415e90f309fa13fc0fa90eb0a82106412482f106f21bfc25b82072dca06c40658007032a358c0c9821b1ac9001e87982f1049206c4065812f13a2272415e867f07ea0bbc2e18e15021a14cc087802507ba0ffc03881e3000e2a6413782171ea50de615e90f30d96131408686e9021e009c1bf807307310bc638982f11ab6064c74942f1830205fc69542ef8e1e33ea16cc1f5171243ac27e82d90d960bbc25584c685b307d48758b8905b20bbe413821b0e1e30345b581b1249248140578b2e85b343ac20086e9282a4b14b72837f040a06c462f80b7213d077e0fa8bf121e6077c9a786c10a22436c1ed85410172128c16c41df97e243cc35b86bb057a077c86d83db01720b66333914b0ab62bea13dc2f105d507d60fa800f0662140416c914125760d4c1a896a928d230f460e827b184d0b669e18b9517150b5e070910a85a300249bd8200859f4dec3d241f584a614040fa936f001e07d41a8835325764504a64832306620cbca3483a905a2150416b8735059e4dfc21242cf859e43aa16bc67b23221e94102842485a30ea4284850725764504007832528fa195c37492e105a203bc3518bd10ba22e6c31342d1a7f2528a167d0cd059e0b442b186071fe233dc125904685a32ca444180af18a10b3e6dd8271208507d60fa82539d82003a118d409047507d6007815d27860c8c28081f50e6a308412992590461094e1ab86a32dca17c40a894ba83eb4f0c0fa800e8477075c907818d033e3fac65d4231a41e003c198832f03ae43ac139827117560d3c81c821b047608c457d93f520b508ee810855d0ad223c49bf8b46846332ec2ae8afa83eb0c8c280920f0a120c9c19894a926da2eac875827103af241c83d8fe881cf039c7c241959a922042073c2c51ed1020e1dc830a80b31a145d0400f801e43cc02c8083021e043400f806b06a60d2405a875881074f0c007407d9b4a25447ce400f801e0d4c02c400f80b201f419b800f2c5a028472a80830ea5003e073805900fa0cdc0078bf10a5e5b941bc882b05460bbc27d896a81cf01641a4800f08ee0d3c5c480e717f2306417a83751439039e02c807d066e003c5f8873d23661cec297834908ee0d3c5c480e7181a086c41396570eb1039e15f91b3052a0a4c5f884fd17121a645c3870d043a2dac0738c7d0726116c484820107420ee424488271962) (ReplayFast.packedGroup 6 0x424167804305c22c1c13d888f0e961c3c36f474b888a1d2c8a1820f1cd11d2e7b986df9e26058c71640438912010c1784109888a277c1a384890382389402182e1133e1224084827b9e1e0002084c109111d010e021827b0fd10fce5248aef165e0fcc58f46798912091c4138ad304d6031420082cf0c3a3c3c62f80412439193614790f30292043c20c812913be27443f9403380660cda319d069068910ce0ad8812806714d40198b3116be2e043c785a516965b54a7e932f100e2dec3f888a2806700cc0cac1950c66542421988268c6742a41ab917f267a57ec8b44433a3660d3c5c4870f165e2c7c5018a492dba086e04b80af18810656879821a80af007c8c640338e5e4c7433f834306920d1c35180330912015ca1080a7015218cc4f08a991ac6277c12482f100460084037802f2dba0eac10c92931f1e0e5c3878a6d00020654223876124c619e411a80af100621c45d295230891015e2448827181a2b4c062840117121c3c1d8821913265a7c3a54033a1e6327c087810d0832031403980710252009c0128a991ac60924178839703c64a4c01983ab1f422c1c0ca8057088e48740578805108a11243a580970e1e313a056c5890a7e09542c4883d015a10cc280864d066d19b631987588c9b0a3c35185df0cda0c1c1ab833916422dd45468b4b15e2292c32686de8cdb0d141ab8a27124d16963368b2088670cbc12a80ad0b12140421988ed107a19b42d248fb91f61caa2d2cb03153a2bdc5158b1914d20a6c2d2466d96ea281454690fb169502b612a85890a6a20f428a80ad125219b4081cb15158e2bfc0818a2c8cdb194441e86d70e7221c43ff883f0cba4d6c47883cd051e53a4351866d0bbe24244834929815a0cda493c149267a20aa056c5890a0214540564909971a2d4c4368b6e920f2cd45a092e5147123c63288b25164e2cac5388467185902b6476832f015923b642e830706861cacb4e8ac2815b10cc41e88e3015a10ce2fc88fb28e902b62c485350e0e150c0f08651107a1b5c39c903d086602b233acb3f13de59c451c44339dca1c1c879933d0c6621345c48489058e30344138c5f017e083c4a98a8e815b20f436b86510e7240f405686790cea2912056cee5207a0f3443887ff0e5e1c1c33f80ad21b20b1c0a48347069e04c464d875926561d2c21993eb18be100443c8a6f041a1d82163c87123421cac2ef91bf155e2d4c1638b6e91c72be45828b1b153e2c5457f82b7250a40ca46ac3cd10e21fe449348cf857e044c2788ea0915b3bf478083e3190d22a63a08ab68fef33b4a8d425584aa16245a28b7f163a00343288aed19a2291a3bbd0f3021e04349e1806b003e02d406842558fee1ddc12a88a90b1122ae4559521031e062c69a48ab9dda3efa454d0f30a02298c44287ef0e82542c5904885a366358a3fbc2550eee1e5e0a4872a8eef1fdc442825516fa1624280853f115200343cb877714c122a687488268eef0d0c19c8776914f070c100488584aa213a435c86b067e297c56e8c1715b121ae5098a3b182e28e242bca49067e2bba429d6dd163e4be4501484f8b1214043e547f784aa1fda408c6ab0fd91fde2c4853f0fed1f2e5ce87cb1caa2e1a3fbc5010e560c1c99e88110fee30cc421c345105711dca1087589023140400687f7869e2e723e5c683173a3954606425584aa1f2c2c4853f0a0243cc087810d029201cc0358129004e007c1cb80a3016a274405f87f384f60bc454c80330fd11fbe58f8437165d1fa63ac83370692091c12489d92291159e31485671d0e2a1c73f40cb8c523a1c5438191019505967458c8502ca3a823e5c5890c5b1404879810f021a01ac00f80b50c5a0cbc151425584aa1f2629f85888f6f2bbcb088ab68f572a7c9828a6a8f4b2c7c7e88b2e8f473374995873c8bcb1794708479d94f653dc54545ff83223a1a00ac0150bfe06740c881a51a7917fe00a8d851e0e06646b440158bfe1e7400a8efa8f3b06140c78d448bff36147cd425584aa17fc2c44735a84218cc4ec45ff8bfe140439a87978f3a209c3cb84768f3b50843bb8cf50f2f1a2c3b5878f970254945a547358a020ce41a384890eee2b4c4138c0d17120ec439a4777a8421ddc5bf96d516622c8421b89f08eef1dac58e8a89168a2bb40ad85d48ed71d043228aef149233445a445ff89fe140419785ff0c760d243a9c2a3236604943ac463b801a31aca10863a8bff0cbc28a917f0c6218dc2ff8827181a00343448401069e2e2438789e3163e2cbc8028a488b4f07b417280f30dd2169c3a746aba84218cc06842558d5609542c4405580aa144a39ed0fd19c51c4e0f6850325c109562808827181a0ec438984890d7e07b42808c0d0e262e2427f8ad30e0e177c39a835708ee095419b8257236619f456f80bf0b9e2c1c62f82c1239d0956197969d065a18c4aba903d131e10dc12a47358a0230341a480c508021a2410c800d066e091c4c5921c8e270c1c1a3834f08ee1004344800d18651afe35e90808d571aac2c481ed0a7e18ac31794211caa37a46e580a700d6007c09083370a0218b2355c5890a7e13fc2ff85010bbe145472a86ab0d7e0d5c19c83450cfa1bf440787270d9a190c3638b4b16fe2dd45258a8d15e22c4c36f46c78ca21ce443490e50d8e59fca668a128d8f2ba45c68ad88c872c545168b1d1642)) (q (ReplayFast.packedGroup 6 0x588c5968d7f16e21b9441b872705a61fa21c5c7410a2a00042b780e3077e2c7c2188b2f079a19c432187030b5a5b7499d887110e60e2c3ff8781084e10a40c7819b02ed190e5a48ab70c86235457746438a2a16b443887f9065e1e921dfc91f07721bec990846d2c4611742d1966100da0efc18386bf0e561c9c1ab88370bbe1b3419c83430d8e040a1dfd0f30c8a1cbc08f92210fd2009428984010d9a1b940f383cb0d0a2d5c39c903d10e246843fc898f0cea46fc8b289fc81c714ac07143b58a2648c406842a185da054c4cb40e3800215bc28a80e30542214c28a8926854324641898515054245b4355832f068e16b43bb8b8910e2204441387f908d61c3c3d242a189e20a840378073078e495c88c89c711561c2c5978b5d156e14f408996dd1bc50a86b30845d2bf64132071c0010a2a0a8437e83070e4e1cac36686e50bbe038c1ab833906861b1c32142a1800215bc150856f076a01bc03983a1078e0efc1dc81250f2e1cac098871301970d1c0654713a942495c56989c713a20d1c1a78337006e27241238712876b168cb30845d00d602ec06b8125115627dc06885032a6644641c0839702622b4c4e882ef066e091c2cc884d138e0ed4389c68526190a86150916d068e492439580d1078e584c09242a18a2a13c4389806f078e495c39589c705e60d3c15089f68e271454b30845d120a035c17989f70e26271c150c685163a2acc54494f90ca20a82389c7170e3a1c4a493c3750ed6291c5768b1d0d16056cb0f4853865e0d0c2d6916d10de21cc0aa88090f02214c3a0902716b1246653088fb181e241e5a48aef05b22ada482c72b2786054c87b904c91f72cd45ac8aa915ba2356aa2859282cb1aac408813f02c9228e7a6870f1e5507b60f6911287eb07b41fa42fd83da0bf2440c1ed1101223e0f6958a850b07b4142459d83da1672442c1ed28f921ae0f68de8909f07b46e543fb83da0fea426c1ed12f90b960f682e4908707b464e474f83da1d3a415c1ed19d1205e0f69024902707b4a12425783da095a402c1ed2af917a60f685e884cf07b413343df83da0f7a217c1ed085d1fce0f692d28fe307b4b4d47ef83da552a3f4c1ed2c6d1f960f6934e8f9307b43f2477983da52523b8c1ed221d1d860f691608eb707b4a0540e983da03a23a9c1ed26d916d60f685b48e9707b497b473583da1dc236fc1ed0ef11b2e0f6875a801707b400540b383da02ca34dc1ed223918fe0f6863e8cf307b4365466f8cde465a336c6530ca2277231dd16707dd18b65508af92c522b3a2d9c2a506861354381835705d20bac08d8a668b5b3ee42d4cb1d2d222a2215bc2b7102e21b22cbc16f18a511060b78cda87132dbc48c8aae86eb1b3c36c8b48800314ac00042d9867a56b215ac32f13e9070631886370d35032e3558015019606560938125003e01ac05a4043a84219b2000c0010b1100ce011802907b226a2000c1c10066010c280853f285219fc19b82470cba53a414786370d460f0c89093230b5a0e041358023004e0654a1080a313be072c0358121068e04c44f08d63049200bc53a800107620e947d582b51e7909ee1a2847704ab0dd45e741cb83da0b62021c1c1006614fc12a832f0a02010c35e86e90b5a16cc351869b06924bea0cac10d021e009c2d440438a02010c1a181948087140427e851504f60e1c89083890086008c013806f039650c40868cd3170d09ee0f6932f0e0a065418f86ca84ab140401981c1065e095489088fa84ab0fc47d483492d3907062c4827b0a7e0704280825516fe2bc4590878f1662056c21b8f4284ab00cc13d859709fa14fc0e0850116fe2bc45908b5f15722cc4220815b022610dc8798e84838300cc13d85890a0214fc00682550c5a2c84598878f086e070212ac59704aa18ec1a4832f0ea509ee13d85888c9b03cc947933b024116a6039838084f700cc1b385150a7e09ec2d483670a2a19143a08b490fde2cbc58f83e922ce164a2d4cb7d16862d1458e8b590ca24a7c621427b806609ec12a84fd0a7e14042cb8441186616a4395933d068e20aa2d4c59707860e040138127108511060198597109e0f0c8909323070216b42d484408b2f0c1c37e8b388883009c2cb8337024e1c5c0a9912b13b21cd4956826a84f700cc2c48501001a09ec31687cb07860e0401187410fde303419780a684f707b400684fd0a0214fc13d82550f960f0c89083810b5a008c0139337024e18ec8c68aff13c2041c535427b89fa140429f81ed001a09543e583c322420e042d68023004e4cdc093863b110a463421b89e1164a041c53842558f2e0f0c1c08027021908363a08b1e827736446bb82c51a590426a75810880671f240194109a842029c05480d1003e01ac09040ad9b123efa021ca0316922cbc5c08b1f16e6235497f4033815a09542a185150b1214040194041904e1c3c5c44033806607b414786a329d219ec0ed86370cba091c29a867f065e1934021835700825084132875913be33d42178441059e1b34583813b02121e743c7886b100e20243f8886f2d222bfc57c8905160904ee2228137027638e490e413b841a084c7e641379eea360c0c08f148213215c1f9878e8083091c4138ad304d603142008477059e187462f80411b0e04dc09d8131109a3882021c247068a0d1c15f84890cf2508413289df088a) (q (ReplayFast.packedGroup 6 0xf2e3d18e951bae063c0b78d2d284231ea194c2bd06520c8c06843bf953e2aa45288467072f1b64ae1969086535084649925906520e5a0b2c2ef019615b41da831309ca14ac2358ab302ca0d04523416595664b045ac811302ca0c8c76b43b584aa0bbc06584e5258215b428a88fb068a0ccc9bb87a30a5614f459286d90c590e5e06693771d750bbe17785f9019615e427684ef0d490e2e35e82e8866718a42ff856686530ca428186ca85df032c2b684ef09da13942bc851521f21a941f885df0e361c8438a8357071617a4177904d065e0c7c365846506c20e5c21c8332872f09e436b873910de1cbc1cb8aa514f62cfc6098b34872f09e436b873910e220fc471890920790bbe06584ef09da43e42bc86a50e420bbc1c5c0cb0af213b427790f90d4a1c841ab83430dbe13bc8dd860f0af20fc4854856d0e660cdc32e838b013e1e0c148438b8e2a1c8403182cd0d960bb4281913908b209aa166d1b500a2026c13542c78de20b32111c42f0e4d0836590820d1639086e1a08a508113022431f41e1844629e2081d0f301a1038e14e81072791032e296804081670d1ca4240418082032c000856f01661c0c99d83b901c6115c17b85b300c5038e1dc96d5151a15bc850852b164214545bf8647166211741e6867101ae038c578810314960cfca3c41038e620ce4a668a4b0fb608e40578b991091038e1978a05200a292a059c041019611b40598b810a562c84000856f15720044071845721422a34b6a82f50206144c8b68639068e2e22081cb31294252a41978a050436292a071c0010ade010405980cb00222ae45c0852b2c46428454682f501c6488408f916d003e0d1c9ea8b8881c711b426083b5077252a422e95fb0611032e0208b5f01661e3c5c080010ade14540658b4b151a1ddcb6a8e0d1cda2eec5df81911f9e393c1a18af081971e3c5af8b8115722d2c54687772daa0a6c5dd8bbf171d02ce020852b1642000421880cb08ae1154059891116622d7c39594750a7a0f342ef8b7b0de61712065c0410a562c845a580010ade10c428a80cb08da1bec48f9321151a038c183811b0d7e1cac87b88370bbe2fac1ab8b7510ba0ce44a78af081c7247c1dc932108da588c22e85a32cc21fa4910811f00da1b94289802503ce2d5c2d240cb808214ac5908b4b0a2a2d7c06586fd060e2a34b6a87270e561b8437285df16ea0ddc8df924d173d032e0208b5f0a5600042b78ab902262cc4b11853d024a059475094a122320b1a031d5330065010600080630082113c059846d08aa115c2b784310a2a0dd407180331fee144c17b90f3079648c431c882701960d3400a8651068e1ce45c488690e1e43943db40cba2da0cbc1a38b890e1e032c5a440e38002018c020844f01660dd422a856f0862145407181032a660bdc1a681e1135d0bde23684550e064cec2618399023619ba0f0c155068a0784147835724fa16642608dcd25be0e620f0c6510e7221c43fc916305f2273c92589aa8207113c22a8457086216cc197866d02061ce4438886f0ff21eec0f091630f562bfa0f0c9ef138a4c144de4103964a2a844f2926310de1eec9828a7081c70dd45a48b1f165e0f34065832f10ae0fca065cb1f0ca20fe431d92d88167115422b891128ea232c48f872b07321a6482695328083032c071800100c6113c22a84570ade0102056c21923860bfa020c4d50a2a0784019838106e20dd421880ad05ee01040488639264e144c1fa86bb2b92040c32888f10e720f3431d4041816643cc02040b3a4920c22056c38b114641d40ad86930d1a2b7456c80b309a202b21c5cb49163e2bbc328838a86e345dc8bf41e1a952140c28294a106e20bdc0f09533072e0e0433f830921e603cc2448ad319a60584045875307ea0d5c4e48ccb05c22c1c44d8337048e487488f818f0eb90dc6a54837120ea1a6434683f506ae413414285a7122e1c3c455437196922c7c328837115de0e2e6688a4886e30cbc9e196dd07f231c2163cc8502de378a0f0d04d0d221a5c16340cb81c60004031844f0ade07840a48371267a0bdc1c580cb0a0a52a4455870b138e0c9c1fa4371a67a2044a5488ab068e1e7466e85e5020e2a9459a8113119e063469c41e183c20bdc1b886ab0eee01021c5c2f7135e14f45548b3503522b721b8c4f129520c26455870f29890bde5ae853d165d07860f081650222492406841e1a94213c4a5488ab298a1c3c5ae8ab7120e044c19783f91909038e031800108aa115c07183090e5617e41ce81e0858f141444241e18e0e000422a845706121cac2fc81e1237604a4227868d0fe61a4c34c94850d7e1bf43938b39057e19fc2b78595068602cc19b89c9058e144c1e793f71bf62c1c8798b890802209c62f87e3248a09bc30c42c7a7861d3c08b82a081c7018c000844f08aa115c2b78515122245bca3a872b290a0e74349868d0c0656a43f980e30a0a1b5c3bb88e30fda1944478853d0e720b1c59a40e38a260fd41b284f112ca0a140a940638a56038c000856f0a2a0e2c1df8b1d165a0f345be8651168a261c4c58431084e1c0c85085ad151253e499d887110de0ee43fc87bb08ba168cb3083e907de035c1b8809714020cbc576815b0baa1d9c61a818d035a018c17b93b6884f2df45a28ab30b5a586454443bf968a2c74236843126421bec2d488710ff2) (ReplayFast.packedGroup 6 0x39e40c38d3e84a7012402280470ebd030e2a18045008e034438a89e11532056c2b7856d0bde30344568f03124234f40618e76835306a4198899a835306a40e2899a8353266c00c801702c20cd40d48717115e244c46488e9132a017402d8045008e59fc12981b70ed5094e3ed91a10fb21b5414e87310cb2006c00e898125da556423289792cb21b9ca7941a9866a22bc02e8019002e0584085805b0092011402382472206244c0d488b3067e0d143ac83531d1906a602d8017048e440c489805f00ba0c4400c816102160124022834504a60d4c19e8e8d0351094e024804704a62e223b5c00701a11d7e7478d5703263bd23aec04b008e420c76b8493211d093e0258045049d1d260258045008e34c40c48d60883b1074aa64723960a248c43689148e3b140465d433b809601240228913119223e45d18943067635dc805842120191c5e02580490cf652f238ac04b008a011c391471388da1bec41b46f381f23a8c0b046f1905a42ca363ce97031e062c69746abaa3a2a0c0c5890c85df15c417746939f4e36b40c38ee08ceb287c5808a928cdf036406f806b00da2db43378b310cea1a4c29d834b0d5648849478307065e329450296d50edd1aae1a580d32daa378c729819f1a391a4ea64867580d6043c3378b3101b2034c5b6853b23b202bc525466f8696036406980df00d601b4546866f2d3a1a4c08786748d270cbc502969d00da292c03582a50dfa2c2c183885d27de080430b883728ea2f5c5ba8be116fd19d65258ab9228e0d04746466f8cde292a338ced518f605d46eb466f80d6446406980df28d25b542808e511c6a09c468d43b99e6e0d2c78342df87720b7a336cf231d86064c6c84643910a1d3a1dfc0d121e60efa2cac59509664b0231dc1c52dc918b607992b28c530f1c035886507ea34a230cc3b1027a1d7a30bd415013243b22ebd1b70bad17fe9ea830b003e26ea2f4c5cd03b512de25b84fa8bab1bec39390cb29050f4e04c83d28b8b0f1c4cb45b3843a24fa2d6c1130b590ed61da84968b63266469c45ad85361e4a2d1c007218110ae0da81b300ed0d5634c858a84bf0c8c333422d89ca1bec21591d50d7620c4395822d0d46115422b8910845b097c272842b0e5608b437d91d50d7620c418780cb232e168a12fc4e508561cac1aa84e508561a8c2bb825e8b531944248c6d70e7110ae306842b0bf2139448f853f0732536446280ca88571394215425f892223120ecc52b0cb6113c2d494bf03b2162c06c825f03661d222d4c1d904be180c227865b07aa52fc29583610a223a4436541d984be180c29581d8800300042c545a797b6482423e90ae8b4b0c1c02380491bf5097e2d288c52bf2113c76c852b082e196c2088061003a097ca55838484bf017402f806104bd1696afc844f1db214ac20b865b0822162c27784ed0b4a017c00e93d904be148a2d2d5f9089e14ac2c584ef09da0a2c76c84170cb6104406d9115044e52ac1c2802326f90e0e00d801d00c23ea41c145a38e560d542c545958b6a455a2c1c0cb0b09159e41d96e4835323040d488ba89ab487c40944d18196160a24ec6cf0a52498a248c0472451116659d84e5169110a62da8126884f1bec04c8726848b1de41224089a55a022405c43f9a4b614c422795770dce0764a8386a30cf650d41e180230c2e01b488143f3a32e16c21f7ca4b07d3291c3a08a48879f08fc5d3403b985600ea1dfc3bf1c22341c0cd8de6877f0efc68e81811bf10efe0c781851a090ed6249849120cd0dd615a837501960e6e27184e721f10dd606582b506ea15e427384e30ada14ac1f5846d0a2649a41cd832f0f1216ca1cdc3eb08da144c85486a30e06018c1cd865d1dba435c21284c887371ccc19b4375819615e415a84e709c643e41f586a50ada11b42898375072f50ec8264375868a50ec1ab42ef8ada032a168d45f1f890ad6065856d056a0594399851505a214ac429816505a21dac1da42d1819615e42b682b502ca319c62e852b057a0e5c1ba8343065e0dc417781090a0a495c1a780bf057e0b4450694c526f600240148241073606f482e82fd13a22b444e3821d16a2221a1cbc14525fa048427b8025003e0f2476c89a886eb018c82e82bd18ce1ccc194903724ae508c1ba828f066d0dd64e880bf15a619fc35189f7285e2834a628219066e091c90e8f9f189a2bf41d283ab0316426a194c0b701a1086e10d8a1285df1a8ca17904c856b032c96081650a56317415a8a9f160a2bfc0898a9f163e2ed415e8a6b020e0bd46ea42b582ca0dd428a8651056a2d2459a8aa5022628e41a0873910de29ec3e282c6856b19440b283750a2a0ad45548b5d0e7221bcafa8a7c856b0594065852b09961454233865106ea1ce44378809102a1214b6e83bf093a14f41cb8a7082cb0bbc06581650ada13b4277873309ca0ca41da86450996145429582b506720f3c56c8a39006a29ea1e7c645079e119c56e8cd114750f3e28a83cf158e0e5c52f43cf8c8a33441e743b595da2d145238cd10ca214ac58e432986862c2c97e916c856b0c1c7d7416581961394960852b02ca0ed42bc856d056a2cd4552832914710ad6065856d076a14ac0b284e50af20fa45828a3b14fa5a4443887a12be20ad21f4c51509960efc9608467099614541e78329857a044c1a0832907950f3e51683971425)))) (q (q (ReplayFast.packedGroup 6 0x436a00dc0490aee15c42ba853f12be006c14185a50096094e3b7899a849f06a44a685271309012e14181a900b6012c00b801d008e0184129824f0c722bcc1c2917904e624e4477897b02261d82139c9430d0626044aa82b711f1093e00e8061049e104c9579584849f00740308381125a094c19d824e84a7012c0239063216d093e1fe81a900960114023894d127223bc64681132d76192200dc3fd0352016c00b801b003a017c03081c525120cd40f183850c36440c21f892d12aa14946318c8d0d06236c4b6848b11490126025804704a613040d4805d00b6018402481b708c2093c139883b12ad09ce29e85391269093e02d806103520124230805d036e012c023825309821d240d8895708ca24d2024c05d00b6006400b8045008e093c051838300921cdc0684049849e01840d4805b08ba0e0c204846504a60124022804706961d742d38d391d6e09cc45c45a784a6012c022819f28f51196129804b0032005c0228047215e16c424981131b6e02bc0c9819f1e821d740b08343116510261c180610352016c127845d0096011c12984c1008a246c4998959086e36f405788bc849f4dac00c801702c2093c198828393e60a0a1c1c04b008e094c2608792849f14ac025804704a61304a4483830f260ff4025804704a6130412784091cc2378c7368e710926149c4ad4409849e041c474424f8096011c12984c1128a24c44a5824f015e22ea1c1c019002e4dac0b092470d8214ac1ea804b00ba016c024801d00be01842ee85db0c5617d43b5952e84a7094c02e806109f62f1c279425384a60ff41ea805d00b6012c0248017008a011c03092470a564cc436486c109ee1e4c1c185db0e4217d4176836128aa15fc2f087f702e23a847d3847f11d50e0e129852b2662018402e84f729120a0c00b924708ca0f5402d840928aa0d9c1c1893d126227fc468438384a6018402e933109ee522400c801726d6058429583fd009601140238383241216c458588eb020e149c470440984a614ac00c801726d605841fe83d50352016c02280470afe3c2450784090cfa1a6a1c1c1a90096011402385e11ece1bc2141c1a91319094e1c1805d00b606dc2bd828304a60174030933509ed094e1c1805d00b606dc2bf857b125a005c00c81610662094a1c1c05d0032042c2d38019002e011c02280d102c20c4c141805b014606a478487150a5a27cc2354283925a0a0c00b805b014606a4030845d0705169e03081a900b611740238045002e028c00c93e9113231321c1c047008a034400c801702c20c4c0d483fd189a1c54235833b886e250a141c05b00ba06dc2bf857b038a094e022804b1336250c29486f08353016c0258017003a011403082530ebe1c5c0ec80a30ef206a42ba857f0af61bc41c089150f2e316a0d4c1a904a601743af8717045a076419d832f050615f41c1883d03561de43c4815504f21b5c39c88730f0205e4438883f0032042c02580450ae230543cb835106a6533c2ef8723012e225c2d388908f13016c129805d0ebe1c5c00b81d901460a0c00c810b0ae21e5c1a587888f2f1d7c38b822d0f27250c29e895e8f1301140238e010b8647643c1c19f1d150cee025875f04a60a0c38b857d0b4a30541a2833a8507006400b828302c21e22141c717003a01843af81d9070220f43c1877904a606a40248045065e0a0c1a5835106a621c424a94cf234222dc2ef91bf117d1e2600e80610ebe1c5c0ec838107fa1e0c3bc801700b6028c022804701023dac752847d1bee064c6f047838ebe1c5c11685a50ef2012c60a8047128a24c44a588eb0ec30e3477147178e2e0d2c12947178ec2011402388c912be1e0c4a180af0a7a34e4127811313021c5c47c478384a623243af8049008a15c43bc835309291de60d4876f8a4e25523b5c32f17211d863af853f0ebe094c0d4804b008a011c03084c112aa510c2bf89430a4e1bc23afc05d00b606dc12947498096011c7d88ea11f7e26248e4473782161c5600c801702c2011402389a30fee05bc191937087970c8c65d425f84be32ea188cfbf217239b2129c94303520c444b4852104a601140d8853b119202bc6b485011acd0c46129805d00b6012c0248019002e011402f80610622196c227894302c24cc4295895f2b0a2e444648761015e19ec4c0838d1af21d245d183431b350c460d4892d0a52094c00c801702c2250c1888717054a260446480af06860114023920719761c0c280824f12bd0c4602282531286016c00b81a9125a14a4051804711f20c4465d850107fa23241a080af0e7a0f2c18cc18b1ab90c461298019002e4412129c1a9008a011c18c825312d20c4438a892c8623094c4b4831903b2265447c805d008a011c02f831111d20bd417847158a5210763338047008a034429f805b002e0074030856d0a560ff41c080a313c22a6441385ef08fa23ac91b4407865e0d12129c4070b820c640d88ba304a5101e0d48733080e012c60a898086330c648bf8319008a011c19087588633244c3b58045008e1d640688995000e056c3af87150e2e06a43978349068e0924178870f1192260411c831904de1f6c6a68d3d0ada15cc4e9866712861cdc20e476b808e0114489815b057e06a4399867f00ba0064383810b066e2784183828f048e28d41788249015a06bc0608d3c8ebf0124022804704a6) (q (ReplayFast.packedGroup 6 0x9c40cc8421043204f43b98c96820b2cec246853307ba0414b618e4f1bea066468c410596760b3c082813d1bda343c0cc8e3a859f02ec167864f2a4e066478b84431e310b3e05d87350e46293c16784df074e3cec0cc8db0859f00b405d881f0fa61d2410c873706020b3c1d393f105cd1d2679281691c7d1cde40e821912ce45ea39ac35b0e471a247dd44c5adca07141a894690df60264393872b290a0d4c38392bb091a1c6470c84c5071e16cc2998dbf07ba1c8ca5180830c5258f44118a408e470e3c72c915f019e3eea38bd6e5038a28fa38ac6fb01325914236933b085e1312150d0db2a5e109415046f580ee030e06580c28de715f406546d7965e1d0c59846cd857a4f2c00046ad838a2bba352c33513b91a6eb5392dc8cdf1394268463f82be0f2a302c1d7034a485a2f1c25b0015175e87982bd021e043426280731559040e6678103133916ce35b9462849b09348c18db28abf42242af8f9a8ab70ad42c543d380ca19ec302806d07e5019633d845500c90a5e2d886a30b160a541498076844311b429f91350a2615e41f541ff87da27a20f0c4b90a81069e5e6903906560bfc2d987d081ab2c2c42e830706860cbc06a81a706ae088430d8ffa834f03840a085c517ae0f142bf83d281ab03540ff81b50c2e0c1c1a180d503fe037c197885d036a4dfc58590f301b2034c05d81a7028206ac37e81c50e0e0a9415f872b290a1c9ca3485df106e1b345d48beb03fa173c13c81e1065a017c06f80d901a6003480785e3052e02bc7e3864e852f1d1433741e1a1e62b440aa80f3064e1a94284815f0c7e2284803802b0c820d941b382970ab6175c5a690b720d6078453f84d70de9175e62b85d722861f5409e8e6a8baf3f6c837856316c1156e8218fd7203e38d462b855a852f0a5c8218d8b207610842f14297a01e09f44fe859f106a1fac3c0886f02ee40ccb6a42798c9a11720ffc85d161603540a08343054a07fc03a822517ae02645cd84f3065a15ec31e946c83ff069c58580d50282217418386fd06860a940ff832d2d3a18dc10085cb0bae2f5a0ffc6fd175a2e6c03b81ff0e561c9c41b8beb10a1069e18383431616035415280db17360264197815510ba530489385b102821bf40e28bad22820a5421f94691586069c28096c10c99069e1f587270d9a07fc08893731672142c29a8117035619bc13c873910e221a443987f90f0a1e040d38179015e220c51691851355045e5958af914e22c9460289e481b70cb41a990a881ab2c2c42e83070dfa0d0c1ab8221022e1a6c5eb809901aa0a548db8c152245035634d8343060e2f5c04c8117161621741ab8221065e035414b807701b61ab42b692fd00291ab687992fd17e10a5e1a183070d362f5c04c885d06ae088419790ed052d1a6e08b8b0b0d36026439a81208d370c1c1a1835710ba0cbc08b864904421a6c14b46a58a02193234dc6fd054a0c1ca42883710ba0d0c1ab81170c922fac19780d50bbe2c2c879937f038a02ec5d480db0b9e1a6c0008bf117be42d40068be5201d1a6e37e82a5290a20dc19390f30912521437e8707057e4bf424684bf0a0207b42f8866b07ba40e490781d718420cac34d803d031a0e947af855b1c191a6e0eb8c2108860caa324c29508c1045e42e830706860d5c58581c5065e01ac0a2811b022e1cac00095b911da1a3c34a832724b2190c2a087710a0a20ec57d8cc32081186e0a285648907149c0838482802f005c37942ef802e0bba268c01709a1160e00b85828003005c000442b802e10aa1bac01706e90f3e00b83ce859b005c166439b802e0e6a031c01700c50bde00b82f682cb005c0b243f3802e0fca065c01701950dc600b8370856b005c15a4041802e010202ac01700a900ce00b80328553005c15445b9802e16e22e5c0170b9513a600b84e88c0b005c35645f5802e18122ddc0170b7503f600b80fc8517005c14545db802e395a240c017090116c600b88c48b4f005c46e44dd802e13722d2c01712c9159600b8e5a8aa3005ca204531802e309228ec01711e9122e00b8bc288cb005c8de4461802e46ea22ec01722d910fe00b86a486fb005c1be441d802e46d2209c0172361102600b87d687fb005c8cb43cb802e46021c1c01727fd0cee00b91768507005c87b4273802e45ba129c0172299093e00b912e8353005c8be40e7802e44aa061c017225101de00b911480c3005c43f405f802e431a02ec01721f1016e00b90e08057005c015404b802e01da024c0171221011e023876501cd011e3f38e94808b1cf448b82c31f95007600e908f0aca422200ec5512d15006e843855f1f3100662a496e4802f005c0d48019038a147200cc017000e012200bc0170662017a00bc05f0676123400d80490032005c0b0805d003a012c2c5401d8092006c19d848d00be006400b816100ba016c00e8045008e018429880a307020ff454c80c3104e278423e88fe80bb0174030856d07fa13dc5f8948927a1017e00d80490032005c022804704a615cc2b6827300be0584333824f0142276202fc06100ba016c02f876b04e70124129856d0036017400c810b0032005c5f8827302c1094e14182530092169400d8019002e0114023838300360114023841c8707058428083ca8677012429f895e84e701140238bf1064608ea025c1a900b6018422e925b0d76) (ReplayFast.packedGroup 6 0xd4c3918293069e0d54082805d02461504120833b00ce14540be820507ba19fc38383d508ba0bf427894a5016e02fc5368a0d189a53144e383b3043a1fd48a18803008e01142ab844886770c9c19d4241824604141a982950e460a4c1a783550a82019c02e828f29260ffc1fb844d1d5a1d4c1ce8241048609dc1e5456f8d7a3ac21dac56f0c51044608883b48bb302d47b5456580b618fa02ac6c900a90b5e2bb82d689d715e437940c389da01bc03a80c2878303046fe42638e5e187a0e0c7311f9d048e1a9829505260d3c1aa8e1f00bb1a3c082872305260a3c0e2834900ba186c13181450c92048c0e080f509d5017634a835300ba0d2411d805d0d2a0a541a9925717e101761a4868f06a60d3c1478e9b1caa50042ec865b052601742b283c12a0e4e5a34ac68f05260d3c0a586490aca3ab476c93770a211a3e1a9829505261c8c1a783550e560d2434786990d2a17c437185370fe2028490746e386a60d3c39586990be21a54347829505261c8c1aa83490fe20b9c050903086ab01dc06583550e5504161a7810489d30954497410585260a5427486fb245a1c8c147872b28ea1a3c34a81050e564b5435f88d30dc60c9c44281c700b504160e2828f066e0d24149829509d21cac34c868f28ea1afca4286fb045a0a3c19683fb08ba0d4c9a585d7216a0412391c0d5051e1b8e0e283368d5b196c208464f976e2aca304c8d714bd159614185650e5517ce5b3874516f516363a287470d5a2bc22a8c5cb0e5612c4a5742c98592154471382c51bad154616182c11ba1103e55d840e89b7136c55c43fba5560fea298c5310506160226fc341156d0e2e35b838a898b0fbc345833f10ae1d0457844b599c6312c0d08c7a895b1b2436191011c39124e276839e88e302d438c439f8c121caa05ad32b073e44b41cf914f0169110e0a594a68843034ca2284a4881f404455d8ed5058a41521e2c3c9132d0e7e9878bf084b31e2c0f49289066d02c600f80b0837f06fc12c96a086b715cc5dd430b8df21bfc27b42158afa528a03dc3c500f508460ba869c826f04dc108818b031e31ec9958d2c842333749958ce2826f3e6c74a8ca303424cac6ae40c989822c12050d3c30101023e82b81a11b21020604793cb0192028473f808f22824aecb7287071bde04dc9958e410aa210347918e1901020844797858d0926207c55387d3058a1f1c78892411e19084606c932b081a02048a092bb0aa2390431c872b290a17a44278510826f03240508e7f1bde04ac017803f011e4504b728707191e05d479a835106a63c8c78a8219018e04dc069949f1e661cac1088f2f042a3c44162914307620eb47988f2d07fe1fea10ad4390ba6472a108c12b005e00fc10a41378192323c0478def06a63c5406383511e4608640508e7f025600bc01f96e50e0e103404081370422053c70c872b221a3cbc10ac3a71765084606480a11cfe023c6f7835306a23c8c09b840d0102351478a8219025600bc8a096e529460d6c8af93911e5e4434279872a826f3a3478882c514310286b72808f038a450495d80c921e648d40a092b3036e0e0c23880d328d204145ef8f34811f0324b7287071df606bc0d6808f21e637bc23b824d005e4cac6a28015007a02044a08043267a04940938cf5081601c4012801f1e5a028423e83ad228e3c5478791a6811f3bec0d681af0e0e1d6473f932b191e11dc0168149011e084409b9249057a326c1d88a528423086410a820f15c23c34b1c8f10826f00fc8a1811328a20af452940c9819204dc23b80eb22d204dc064914f08ed032609b96e5038a0324879923502824acc0db847101a651a4082842117be4242064c7070422034c4b181b72bba527c094924906b60c2c01f80c918ca333466f802f07620d4c65f8219019e0e7c3ea40c9807e00b40b480c91c9e38ec1a983b11c5e491410c839f82265142185cdd702d231ea108c21102d20c2c9e58dd68617064c9e58d1084230e7c63d413782b604dc06c96e526564aec8a083830282103422180810c72390433681290aa20d4c35f872b290a0e3c7e2851104322b6c4808a910616213c0898e5922be17a469693911d9d04de9958443002a1d6412680812bd64cf40928127008601c40358025003e028488383d5081e20ac09b8637228e0cb45108a5904222572221c0eb0f361d62210c19b1a2205a4625440d9c02060e0c1819b032e34b20c1cd45034239fa040c0810eb212b467a81052dca10340e284210306063468281711a9e2cec299847d0816351a210c1c50eb212b467a8e4d167611f423d8d0b0a66102c77e81991abd103604096e5020a1d642568cf5097609342068e4d08422cec299847d08163e42206c40d02c60604688440d81020934b7281050eb212b467a84bb1bde1034210c6e30445103659d853308fa102c79642cf9a76060c0c68d42820b020423b8bf10eb212d40828007059e0354173d5e715550b3e2568007038a0cdc29b830702362f5c1ab84610b9613fc33e8256820b001c23b81c500de01ac08285370bb617ca082c06b00da01bc00381c508ee2fc43ac969d102e035435e86e5023e451c1968533004e18c431e838526ea10041548f83201e0032040d2bb22825b9438386fb038a02641a883530e4e1b94a3484c509722eb48c880d9020a230c2068f6b19de02046d58b3718ae))) (q (ReplayFast.packedGroup 6 0x1054b7281b104b220ecad08145189a154c87588290dad0a461a9804504b20a2e8d98349002909d61a4835301960e6c15a804504b209cca01925926ee14b45af8b312daa14f43fb4273a366005212cc2ef000d093e0038df0848301141ab401d803a3e5cb588f9a847f5324888904c845b031c13887ad2b450876582853d15f101ee92d86bb0662199494490db2cfa519404a807b0709023e0478ec283ff2c9424f8af883cf00fc532416582ca1454b1a8b4b03b205320b2c5152c6a076411685b1000207840b2824f0bbe17e40f3962482cb16140b2858683c316c4116830f061a07841fe942f0209079e2938525153a2bdc15b8b1883c30c3c1fe8296839b583476941a7989631ec0c38ca282cb115c2b9804509de1184aff810909da142c0248eac829b14a42938afe822f0a2caf44109838a15ec0b284ed09de08b408b828b0212048eb158b5e822f0764116857b02ca15e426583f10d46177c08acb2116962d7c13a8b74821315b40ec82bd0af605941168b21140a042404b87ed195e500c642811503121cf208ac32300020d12082c0cb0b150406275850a81630ad42c3409b836606d41a985f50d4501ee332806f0896440c011807b0eb50256a9983d52a5d01ee94482af00f5022e8d980d080b30cd402c407b8b165b94003854880b30cc402c81b103560f7494481c52dca51941c3807b0b16161444e94b3011643cc9e1810d016200e2045d465035e06b40d5886115a652a428481d7031a061c9078349068e2eac81c8219012a4bf427880f326a6588c15f816101160fd45e6870d034d02564d08c3680f706ac1ee82bd00f6218404d8095280604042b992571842075c0c38c3707c22f62080c5871e1248c40428f48812b06ac8ed853f245e025490b409b8356319c29f8587242e035c04ac18f03ad01eea7580a9266a319a01cc1ab0cce059c01c405980b214944ea405980b201ec04a80970122026c4f7409f8aee001a04dd28913fa0f741bb93cb1d4a0d7c9fd8510812b0cc403d92890f1607a41ee9533070e0714a648059012e02441a8834b012a027c39f862f23b62e6c080850b0d921b04175809a82031e2c0f4815507ba14d408b89cf262626aa04fc34b06a24a240f494c90d6e1aec04f85770a7e01a45cd85b305f1027e285841307b603cc73e809b84aa12844d640958f16071400396e50752025435b86bb0a16104c1ed80f308de04544fa85390b45025642c889280f70cc402c809100f6024e05a8bf121e6199a03dc1c52512016404b89fd01220f74a99878b03d23d841c389bf1f4a1cb41b9837706de52dc7bf8213012e024c04a802d126e4f0c44a81cd1c1e040449d405987ba026c02c8cad29d6056c7824059a602041418981c526020164678809f024651942ba8cf725125324637838700f611f4158412386260714980805919e2027c94485812b220af403d8ad306a631bc1d58cc7019e495412c834b06a232d46708cd5114204d415988e7177a4fca082c15b192d027e00388b12dc90166980928901c2016495d95dd12c607ac66a8c6f020a32d202cc1b3260215fc67b854325121ccc1a98cc7013e33fc38580590d0a1d3402a887906a2043c03d881b19aa31bc23e84e0813f4a2489985b9196a043c66a810518dd026e1ee9289013e026c0a6930106a6331c0e286850d1233fc67885b919aa5504a51857f19ee0cc438789cf021e2a2c4448ad6820b048ca51857f0209053665694b32c021a247db409f87ba4a24b1a8659013e32b41a9928907ba58d432c809f195a4f2c637805500f60cc40a681070561053652b837714b5048e0a6814f19aa041667b870f05662a2a06fc06f00da038406f864a813f52cca8480a92b6a1a8c037806d0951026e1989289139629744798ae680f73e949808cea80c314dc0404055a2425654351400181aa0714000833680a3041c51c4001860e011432e91ef00f600042d8834b119a050437e9123036e109c06c88a70715000603d80450cba47bc12380d5060e530437e82bf0cfe1c1c1ab8051045a076400082bd00c201dcac883bb21520fac35180bb00ce0b3436f86cb141a0bb423a820103fe008405c82f1015a0922000c65d008a01440ec807b060e47bc06a94c10dfa07143959485000201042c2868d08ae51943f9805503da571c89c8dfb21e62fc202ac63d020a048a028c07b008a0c1c1ab865d23de0354a6081c500a2521402a80631ec61e2c0f382011bf620e407983cf2b8d0156183805100f6011402a809b03c2027c2a041058a2203cc1e7409f8c7a521437e811b023a0aa41e78b3906c9026e1838051008a01ec02a90f306ae0b84395860d290a1afc06a94c10dfa07142a0811b09720474230810503ce571c06e809f01360fac59c83650055041601481c70f160e1413282910a662fc202ac72b0c1a19748f78dfb040204142a0405181321504183807b008a035432e91ef01320db427981450dfa5304031812300a20bb4100878b0c2e0ca2028c05100aa3a44ae34123a24a08fc20e82ec80f70c1c022807500da01c430782730d4657fc756809909e601ec127850a820b5b0485e40bfa02640b41378da281430284844854f210902862b18553211d019e239836480bb0d1c3954045851e071419b8349048204141a982950e460a4c1a783550a82011415e883b05ce0282022c28f052a) (q (ReplayFast.packedGroup 6 0x14fc998858326ee0ae42758c3f17e63c2215cc08b0a7e160c9bb827f264219fc99885870a5a0ae4a1082312d9e041c5e942b9811614fc2c3852d0b0609fc990933126ee19fc147820d086e49a4626408b84fe14fc89a84eb0572032c15e8439011631aa15cc53f08da144c317867f226a09fc990857b2bee373426085c909d60d4c3be8a29032e1ea213fc67f057214b4236853f07464cc41c3851307b650b407584eb02820d4c13f92b301ea0f4401285450af618bc0198385036a0fe435b86ff097a1844a79832f06960da44d78a2506be2d521fcd21b0fde0ef466086e90bee219a1e8c1410a7e11b4289891f109a439c1de8867036a15421c3d3310cfe0ae4296853f074613ac075866f041a19fc1c38437051d0e1e33f8c0d26562f4cb67810713e10e1633f8375152a4cc454f853f01d60ae427583a3154a056c55084371be6041c52842b98a7e4cc415c4375a6622a7c29f846d00f62ae41ba8aa115660e1c21b90f3070a0ae699a862d27da0ae4910438589d60e8c289845d07b60cbc1a580a718190dd629f846d00460dd41d191350a2613ac1f5437580464cc454f8aa1079a01ec55c853f154a0e141ba91db266a57fc1f585df086252a422b86dd0bc22abc0d985f486eb008c29f8aa500f62ae49988a9f08da23dc275837507d6026c2898aaf02aa11a452843a38c5a4fb42c14387a64222a21c2c52926622a7a167c49500120b3a070c3c701c2012a19ac7030fdd02fe1d880be859f103c50a42b18b8610343c18d50852f34ec1678f2303023642088c111092e3b342478ec4849f408c12781a503223562127cd8d031a3e020e2c197033634da005c00b187d054605a8d66821b01dc2c240df80f64b2a05cc1510e4213e2052c30724f9027628f851b15fd02560c58c7480f701ec02c852d0c7601ec1ee81c50a860254011800700b2027425180a510760cd498040a5a82a131c9a8846d0745027603d809500b21cec19a81c50a86001c011865907ba0cc40ac80a506a245041a592bb013a037c22d864a813b01ec1ee833100c645041c092bb0cb20dfca79809d2b1e00843c5937f021a0fac05c85130d8211b42b0862504aa1032086c0e12b4d02962a1800700c60f7405294f3004a1e2c08687ed049e154ca0a836d08b63032052c543000e0f741589673014a5054962836d08b63dba052c1b10eee32ac7068097052d02560528095066a2802052c1590e8e029211bd3cb0eed029603d80970a3e0cc45768237168a2a240ad915a812b1d1c0ac407b812a0e145868aff00f62c54373865f014a1cfc19a8a6b0a2a20944ee4385812a01ec92f8b14814b01ec1988ae929862b1a03dc331014a01ec56340a5838a02941c28387000e1e1a1c3c1c5066a0e1a1c2ca6b02b62bfc0838c310d4902960ac807b163a29ac0ad83850d4901ee2cd833506620f542978665038a1e1c03d80a4870b0a742f5823707a105660ac809586620714332878722a214bc19a86bb0dce436c03dc007012a518403d41598662056420881c5070a2b120acc335083a07145458b6b08220cc456b8ac507f2041c0d881590efe1fe48c28acc883b07142088331139910460e28411083a14542968b6b066a2a2c4f6829d020e184c419441d838a0cd402c89da882310440e28059151614b40ad89a5278a2daa208c237038a2bfc2088b111516041c8fd4411838a4a2454585150a5a0a74083883316d50fe656b851715890f5e10f82711c6d087e6cc8d1d056635d20f2c1bd043e18741bf81e487470e8c28940e382b6038a1e5c4e50b050eee6f081871a350ece115804a87633bac6c0826d1b190eae23086a2870f008c1fc43858a5a016219dc0c104320cea1bbc67f1a510dce2ac847b16750dbe1d894510a7a111a1afc423083e366a1aad1c114950cee13893a08307060c0d181a5033a3482194c70326360baa193c1a5034634da18dcd4f03423a2217ec02725650be662886eb1b750b3609e81351cd50ade84881a11b410abe2bb94a2852f041c4de4295ac2e1592149cb7d08d641d2148c3b1180d0a3e7d98b3084eb0c6c5444231aa36270c681818b0fed0806159824b137103b632d84148037006c2af85470a963e52011c04506a609d41a48201000e0e6c8d98023029604fc300402386a6080413a802323660d24076823117e108068d98275057a008c1a480ed051e0a541a981d7241e06945074023852a0a3ca84910307ae03b4a52850f052a0a3ca84910307ae196c1a494a501da0d4c14982750522093400f802100460d3c02280070ae64fd420893d9265e080400485bb04a90a460a586ec84eb0a4c1a9804504ea001c076858b07fa0a3c34b844f29661a44148835317e20d3c0a980f30a12190a148c353008a09d400380ed0b1643cc92493c31bd509d6076804506a6161400c42458a0a190a076c04504b20a4412293770a0a09d414b80ed06a620ec34b86910c850a5e02296e4848b0a442829259051e529413a8353008a096412282972dca06c41a4834f06621e2c86994b9161e182214bc291051e011412c94a524b209d414b828f008a0d4c87582af16d62c344fd8b6d1652220c32a82350e5e02bc5c1917309390abe0d8958d0dad091634b86910ea60c9c12242978522141414b82af0ea50a5e13a80450522141492c828f294a0d4c14b42af851e0c9c19b42978cb6) (ReplayFast.packedGroup 6 0x280c13e815124d23564b1682a32232075a0a8c1fd02a1082602c8a8b02b219fc5c0815b041249c43ef88750b262f4a104c05902b219fc18984c483fb149c5e941c780b2056446f853f014701640ac867f1702222c46f85830146071c22c852700c64cc41b8832f041a2a2c0aa952b1405071e2c1815917020ad45e994b118ce149c0a28d5324ae1782051c05902b2237c5c0867f0b06028c15a8b5d15de2a2c14e81c7029605145e996dd0a4e119c7388de1178212647ef41c780b20564a5888de814701640ac8b8115de1914445867f08b233441f44059838e01ec3a0867f01460afc02c8b5f02262a345e982090f8607f41634209951a0bd43dc877483fb0d0452540a380f619fc5e986d30e82071c54696d501462bc4398815b053a07e41f78673047256ec3ec87df10121eec61a82bb0e1e1c240e481fd16be119c60b86b5090e2ffc28a852506ce2dd459092b107aa59bc82c86bb06b6142a0fec6d3038e01ec33f9331051e08341e686470a4a4f34357848483f301ec19b40a38e8201ecb6a8a8d0cfe2f4c55c80a316f61c040e38343065e0a9450283ef046a09f40fc8b5f0f1e082459083d50a5641642dd815f02ba21f40fe802b08e653643a5835524d21ba468c857306f90826292879f2be107e60e3807b0cfe4cc414782510419028e3a0807b1572071c33f85c10bce028c5788343065e2814b6a81f90a7e1c0c998811908ba0834a75809718ca31cc63887fd034a495c62041f98e8201ecb6a867f065e281454685e70b82071c3c781f916ea184408a81d30a5641647378e2318ba07aa0fcc07b0e821e3c5af96d50cfe2f4c546832f0686071c0fc880b107e581459841f988ce1b5460b84870a2a14941b38b2107aa1984b3e85ba8247399c2758e7081471cc418981c700f61d0433f83ef098a08e4546829d051e028c998820d0c8e0f34aa687db0629028e03d874116be179c33f828f024621b41c688411002028a0e3c7472dc903d636482a701f2104a051c0af0ce610b41b186830f4e4574436408597de11e423f8e0c80c70214236853f014601041d184c12642018c02c858306be0d4c2758a610d460ef473d40a38082016429f913509d611b428986350c5e021406583530d42028c9908a6081470164020846d0a7e44d428984eb0c6a18bc04280cb06a61a841a892b301ea29841e8872a8083021429f8331014644d422e834b0081028e042853f0b06028c0ae808525660d7a051c53f0746021419880410366130402c831309d60d4c990835101460ef40da8997038e4dbc5369331108e0cbc6e694292836300466082090bbe05742528ad30a861234191837505922afc62481f915fe27bc04b8c11145e1d8a0fcc1070f7e5b520e3c0850a7e0cc402081b503660e8c2608059062613ac1a9932106a2028c1de899702ba1294559832329f20b22051c6a30525021602c853f08da1394271808506260cc40e386ff057a0ae41d1815d02be13248cf82ab0fde1ba40fc80a309d64cbc11341f986a610ac1a885f703f2077411941c7810a01640e382bd0571071e13f84b30a7e021418984e500b24cc4236937702ba071c8ed8413014615fc1a9884706a20fac235827519ad028e29f93310b0e30fc051846b242d071e9bb827f096614fc042805909d615ec0e3822684ff021402c82bd04fe0ae6189853f266211b489a851308ba13ac2bd862f0c6a0d2419783eb100a11ac3f642278626089a13fc53f08da0e8c2648085057a0c4c271805907325364275857b038e089e235832329f217920e3c4e709c60e6c1cb843e810b14fc03184e308da071c113839b04420e8c26483990a7e089c1cd82210746071c27384e309ca4cc41e9837f0c5e196432e86e923b653ac07487ef09d615ec0b0843f010a17f407284ac844f139402c8a60838f071c1a284e500b229841cd83570afe15ec1f591da838f09540a48351068e12bc25984e50a7e09fc11381c684ff0d441a3853f012204da113c4770e7a3fd4630841f135d071e7c984411c95028e22a845723b618d431e862f0a7e5364236835f09ce0ff40e380a30d8624aca3b84c8838f18d431e80a32bfe171472f40a38902299c113843b0d86071a045c18b1cc901e67618f850316415a02cc08b04fe4c8429f933100b218bc8ed84eb057219fca109665014601e215cc0590c5e476c296933104fe4c8433f820d051e10dc045853f05724ddc2bd84eb06163aec8d98c4c861714fc33f827f2642022c02c862f23b614b4275862b057215ec9bb9331041a10dc1c38cf317a6139c271830b0b560d321c3c08518990d36b67943b020e2cf40c58ddc86171ba4308929525be0c2c2ee8395002d028ea75807f0146198c21a42b98116016431791db0cfe032ca64933104fe13ac2969321041a2f4cb67810726de0a3c1f78437015e345a02cc08b04fe4c8433f853f266211b415c80592bee373426184c106be13aca7d83b726de0d4c03c4059869a022c99882b9108e09fc990853f0af615fc8ed8ce526de016433f838580f6083202cc67f00b2316c14784371dce06846dd434d84fe4c8433f8515069a275c5e9434da66214fc13f851506be0ae433f8f6709ce138c04594c923b6023431e94d9108e4c842928353002e06d42158f21078a08ac0e3856506990d7e29f94d908da57dc26094770b010ae6045827f0cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x362a0ddc6891dce3fbc80b906b169a04bc16281bb03e209f40ea41758af603a408a8161029e15fc9c1857504024dbc0ba4201816a05d6378828e82c304541a9814f0b620db427b41158aea15ec1a984e502a203a427280590af6009c2ba857f05260a3c378868b09620d2c07740e98aea15ec1a9814f01d216c41b6815109ed03a6013857b0aea05d415e83530afe08040da814f099606ac168835500b21df427680770bbe3f24305871b01d205841f68bfb029a04521aac34d0a4e2b545918855146d0b46b5b805909da0b0c92380fb02c20fb45fd42c3829a0d54292838c840306d4286850f1faa1aec360863907be16dc1a5818282eb139499883850a4a10ea013c17500c605d4271842b0aea15ec1a88343054a1c0c22f82eb004e129c209417586960cbc0da8175054a0b440ba80d506960d4415e8353065e0c4c0da85750af615fc0a7805f173600241e2937f0d463c842398b7d1992335c3868ff31cea0804680417586960af42ba857b0afe0d4c1a8923508de11ec7218cd707921a8c3be8ab305863bbc64281751bc50f262bd85750696017ca6c83c888f715d42bd83530afe0af41a5846f00be5364189847307930f242b244738d463c8423543c9836a053c1e48997085608ac7a8446f86960cbc0da857b28be017a108c21109690f865ec83e707c231fa18ac31513890e4e01181b307261a8a062c0c52952272218dc31b150108e6065823887671cac469839f07650ade35f83c90add03be15b8ed4812711bc372809306a620ecad98b3a81273954237831d0d6e0d4c1a4834f051a20ec59c8b3b07f2024c9e19257242e2ac4077446f86a6160a18dca890e8a0cc20e2c751038a0c6a228c4511e0a359c0cd8fc288a340fc34f42a187aa519437e83072c862f5c08294850d7e1b941e38451054111a67ac8ea9030e35ba230c4df14910936126907120610c5604b831488b74ab4934832c804f009c00f811d1cf90896112836288b33b9c8648ede87b70f6c52343ef8ca201645be86cf06720d0c1f7968715d90c660d0831888a71cf48798cdc8897490c5a344498d8e1a4a223cc0d0aaa1fb203dc07b0be5045603d8114888301ec26d443b80f62f4a0fac07b03e910e603d864e886f01ec366443580f61b5a147c07b051d10b603d90ea884701ec856441f80f640821f7c07b07dd107603d8f62882301ec26c440d80f6181a008c07b00210fe603d8afa87d301ec3bd43e580f6403a1edc07b1ffd0f4603d8bb6879b01ec2ed43b780f62f7a1d1c07b2da90e7603d9624873701ecadf439780f62d8a1c6c07b16950e2603d8b6c870f01ec50d437f80f62ae21bec07b15c50dee03d8ab486eb01ec5c0436780f6292a1b1c07b16bd0d7e03d8af086b701ec598435580f62c821a6c07b16fd0cde03d8a04866301ec546431d80f614ca18ac07b15390c2e03d866a830b01ec599417f80f61ba204acef302fe061404a417f990a05fc64c42f785ee0c2c83e847b1c910c2e23e84791ca10bde65c908c80bf017cb4e85bb065a0f641ed82c7855a00aa064c11101910aee0a783c4857308641098fdc82c72a2c52f862114a1054603d806323b653640a881632bfe1ba417b845709ce17d20b6ce7702da31da055c0ab06f61682153cd670cce353c8799044853334f40b68c44817702ec05b882084eb09d40b890d485274dbc05a427f816a199a13acd0702ce3412128d07702e205cc63640af892602ba11cc4d129b20bda11ac07b16da14e45af423380f651a2113c5b520c9089603d8113157108362b18f4d1cda05a467c42099206330a101d327110107f61018300822f19ec02585fd022d01160fe822506260824425833f2c161f7c43a87db107e0d141068227008a150c11982350e66177ca349033071108d63518453089a012412087690e5508ce02285430e66148c41e83f124820ffc92494690929089e1068045044a082418983450a86089c37286030a4620f41f89241227a492438a8541120602fa113c3130412212c19f960b0fbe21d46119033150a0a6458a422586260824425833f2c161f7c43a820d0e6619ec0fe80450bf247bc1bf87990c822f8c248420d8e8a0824559831d1659082619f8209259e0c1c3a282391512217c3ec820d16b22d1414e92cf0e8a1464a9c86b116ee203c5bc420d8e8a2a249678307168a14643588b790dca109a104c00103fb1d0c4ba8b2e838f041c59d40f58b2a03d4832418181ba319c2c541638b0e16041f58ed9029e14c20acc3e52a5a417a0a8d3350a7e03d607a8334810b02145f78fa308f6381a077c08517de32a47d183731c0d013e08480ca80531a8c1de85d3044a013c0778029227502be305842a8147076c1ce84550d45016602c81591702191405181ab015e2a2c96d88730f02058c0aa815082c7016454580af02b2237c05181ab1702058c577815b2dba1d9a0b1c34b08ba0bbc29f80b50e32017c8bf923482a35b740bb40af80b2056433f81fd1701028e02c81590cfe2e040fe805902b2237c0518b810c8a071c7f6815105de1ce410480af041a05fc0c081631a6e04fc68d420990d2439402c81590cfe2e04577967f07d102be02c81590cfe0a3c52480af041a353c1918208841b49a405a42098d6604fcb558e9b206206340eb415180b2056433f88df01460bbc1048aef051e2e0452480af065e) (q (ReplayFast.packedGroup 6 0xfcc0064417882e003216bc67f05ad0fd61fa800c85530aa4006442fa1ae0032210d0a900191056804800c881b174400643fd8cfe40021fdced900190fe61fd800c87e31c4400643ef8bea00321f5ce5d00190f8e505800c87c30fac006436d86da00321edc67f08c50a8e33f82a287b316c400643c987e200321e2d5ff00190ef6291800c876f19fc3fe43a988ca00321cad67900190e2e21f800c870b1dc4006436387fa00321aad4e900190d3ea3a800c869b180c006433f8bfa003219ec5fb00190c662fc800c86271a34006430b8cf6003216cc65d00190b4632d800c858f195c00642c18cfe19f215dc44f00190ade22b800c8557113400642a188aa003214fc67f06150a6e351800c8403008c100429784e627120e9ca4303a6284a020c0d500810a0e15582c684db0a94af5409d813a0fe203ec97300f9098e3e387910bd9094601d8189031a09b4693420180b20032080c4750201073e128905a838316c408241ad83460c620bbc02323dd013e2d8804e82eb008cafc413989d612aa033c3d900cd048e09c96ac823314fc1e5400d968a00341a681190a322a24a7c81b10ed9003608c834d0a32048c1978a8914024b74437887310121e04544834d02321464a7c81b110ee05dc5ac8155023206c41a685190a860e6c006829702930d2c02f412384020466544812302322d641a6852702922df460b880910de5ad20a4c12315120464189846b16b2035455992ef069a149c233829b0dee098c40c872f0ca6163c61d8b710b22126a091c11916b2261c4c58aed151253e4233834d0db2149c0e08485099e132c16c8ab3053a05245be86fd02322da40ad876703560ad40d781ad03f2048ca9d94850ab62f5c35f9143106e06dc14181752272227a0e0c29d100e2024872886f0c4659ea0a4c52708ce1bbc60b880d04c5048e1a68527060e05245be8bc10381046614f870316d20d34293853f2662046454494f9163a5a44434887321ca1e0415b82a116d20d345be83ef1ca6048c01383511cda1c3c72241238a4e048c738969110e61e0443788091c22032c265848307c6073a15bc7e108d50a8627296430dca0c1c35f8bd70a7e247c2c18beb17610a7e0318b68852f383c9e190f304fd0a3e6ca8ec7030e3e2212bc40d13f5083627280ca836f13acb11866920b20a8209fd38119b244f2090c3630e8a2d3a085c42f084d03de07b805788720d0402b40f781aa095c10740f18a7a0d8a06fc23306960d440ea80f1036e258c0a0839b01ee0edc36486c1290a037c17596e5051e4cac924810b041a21ea085c53917ed03de05a81c481e30e6c06c806b069608cc078813f024203dc1db829681e3034c0358233053e042c07883b703890a7e06c80d303aa0d441a58233052e0edca42828f2dc90a5e2ec85b7034a230a149c0f708390a3e2668e1881bf0d2c22e4033876e4cac18e83dd08ea0e6c0198333027e41943f68477104e06740c88de701be111c29d853907fe363c77e87bd17f9037e36086bb09aa5b92019c31d076e492499583d5006611d436086bb0eee30343f680df082a0a3c0fc8035068e09ac2a9934d0e4a5b92147c3cf03f1037e18e865b0cd20edc1cd83390a2a00d41a380df290a0af460687ed18d6154c11a846b13f210cc5a2428b88421dda139c3411355097600e96e4829700d41ab40938d7a0d5c35f8427022900d61a98349069e052c0498241041e00d412bc33f00af0f6c52040358466015c1c4835306920d3c049824116d219140a5820f063600d4520422f8e3a1d6202bc14b06a60d241a780930482083c0ad805703623bec28082331f31083e57282018b1a2bb20f8c41f1501053e37e838b0012109c26a414b80ae001c8d9832f00ae0d3c1a483530482035418d843902960a5c3ac90f312821afc19686310c6e58fc3f88c5f058211da0a5c14b0a0208cc65d414b864a58b4879888d09e2140425d903103ae20dc119818d0895024e00380578046024c1a483530296015c06f82732806080497e40578126052c02b835325820494694883a8297015c049834f06920d4c06f833302964d6435f825d26ee0c6c92c94c504622c3c15985571901052e21c814f03623a845fa82350e8a2d6202bc0230296024c1a4835303e2048497e8057002907c60a5834906a60cccb16911903e204dc39e808b1d2a496418c41f182960d2406f834f05ce03549ac82b70799052e0f881450296008c59d835306920ccc92c8231020e0c6a0f8c02301be0d3c1a9809303e2080427893c302a508061a786bf0e560d4c1a4824100d601cc06a91092c864d6437280f32716173c151941904ad07c61a9828a8127008c06f846d069e0d241a982410df6026421384bf0e561b941de822f0c2a2fac2e68395270a024c1ea839b04ae16740fc8f510c7d075608a802701320ea20ddc537186610e419e858c832f2a5c18d4175841e08647fc416187c211620a7c43902262d643a28362822b009c14f40e986a63afc6c6819f069640b203bc9b120c1009e0a7807702ea0584074857b004e045415e85750afe0d4438396b7217641cc73880cf026a0d2c0fc9091048e30cc15f80ac829f0d4c2bd80e9022a15d4825807702c25ada03bc1b502ea01dc38380e90af6045415e85750afe0d4c1a8814f19ce0aec7e4871b04560f7c0dd904b1d7a065c0d08f1d26de) (ReplayFast.packedGroup 6 0x440fc8261008a14fc1778543068e0414030835507c20a6c1b685e9068a144400084370d761b0427b92231c06247411381290432278413f80b7805e05c40b5827527223bfa030c04505de07e404182610022270487989d8808b020c0fc8011008a43cc030800704c24cac3ac89d90391018604181f904b609a402288810bfe18d4a3f4045810607e412d8269008a220431a82ca808b001c00880450a8200040308099068a13a2022c00703f2020c1308011173a270428a932b13b2189c1ab833901060244107831b02b60a7418b80450fba1e040bd80ab820e0e32041c01101562fc404180110161020e29a82ef016e020a055c01121e6032c13f841901a21d6401c8347069205b414c8a5505e22724124812f03260864643802d28ca034c2a1853f086e15cca1b836b24de02ac387892481a7085c04e40cf819e49bc49280aa819f4a64a1b8a9906b20f9c23c83ad1169032e20c8011057a032c87980d10eb200d40038347031227641bb810e816f004405b80cf13c217bc91b9205032601141d140cf80222fc418e94070022209c01a840117e2001c38380b7139207e41238669283a0fdc1ff8ad309fa150425c8365019e0afc183811d17121224015821903860bfc62f8b070fa2450c3d893df074e1ae46d340cf802209ea05bc011016e0a2c3f640b7802202dc20c8bf0816f033c05b4083806a001c0418c6b00c1033e1778035000e00440d8924900c2106463540cd819a0a6a05bc2ef006a001c00880cf016e056c77b80610d12492478040618002072403040cf85de004420c92490107001c85a802581321502008c083261e0094008835103f20d2c1a981d5030643cc0a0821501a6036409c813d019e350c0ce8d90827b360c0ce8d408273367c0ce8d4c81b3352c0ce8d9c819f04f410c818321e6033c2a680d902b6067405b8d111c2e013c387802f12160dba06cc0cf027a091c6a2870f0d120da405640d3807a066c0d28f231e2a3ccc0508def16aa0864060870f027a00bc344836e81074c3c012801106a206ac0418f2b1aa207e401e824706a607541dc8f1f1e9a067c138821901823a2c14090f302821ecc6fc8215005e18647a34083a61e0094008835103f20d2c123835303aa170c8798141042a020c0cc91d91b3236346e18dbd01b21c3c34483ab10ad020e6d18ec920ae40b48478e5316aa00f44878219018200bc1034025804a034c0088fd4804b0044286913529ba1aec36083df05860712008c083069600440da83530aee15d41a8802522be48bc09c4025810607e41a58011036a0d4c29f82ef0aee15d48799235268e51b479c80250c5e18f431c826b00b2014cb21401186a614fc177857706a20f6404d83e105364c3cb33946d0d921b041b0871905d60e540a680108107001c1a581ef000209541a881d50e560d341a781f90a824f2c119817d0442020c13281bf11860c7427f83f501d9020e000872b069a0884119930f25760d3c102825500c252141238353046e04a40a0885b071e386453687191f42158c72c80831d1a36bc51081f302b60eb47964237a2824aec1a994a30706108421c42218e5604fca1a82fd217907be003834b22824aec1a983fd261e457c9e58141070603dc1c84139acce521402c40b782f20df2058c237020608dc058932b17e2032c27581f9016e008c144828d0dea016205bcbf118d6013c1108c67016d02c69b580b105861142058c23701a200541a48583077e15e409c80b1074504e62bc936b072611b425880630442144c17087cb18d618d431c94bd076d040e20e839b0d761b0410481030fda4cac09c80d10852089cb218566808b05e40f7853b159e05e40f7853b008a28c20f7c17903de0bcc1a881d50e860114524872b02f214843a2804500020d3442582551486413c95a42f382f206c478380070e8a00040e482551df507d60f781790a4206c40fa82f3000e1d1400083bc85e706c43a28743008a2924000844683eb05e40f78743008a29240bc85210e8a011400082f3143907be0f781790a4206c43a281f500022a5417983bd088f0d1412a8f9a877b14041a282551f310bce0fc82d902ee00041a892bb069618b410282551e7e140420741ef82f206c40fc874503ea000416c8a9502ee07245758a2104aa07bc77d92e31e210726000834482f32b94540829d05e605e43ec87df0f7621d4b728b3b04665a5481981c9077a2d92179ca810c8a0a740ad8b3b0466041c2c9876720a221a40d582f321ca1c7c0a5418980020d141204179acfe29020abc3cb00b1025e328872f02aa025c5c9832303124a9c0bc8a711426055c3bf418999c206340c8818918a233f4641925700d64bf4910853f0002001a101cbf10bc609a41014393841a4cd20cbc67f032d00361c9800c836f19fc0db423984720032107c67f041d06ee33f81ba8047008c00640f78cfe03da02bc67f00ad10fe356800c82ef05dc006415182a2003208bc1170019028e051800c805300a4006404f809e00320b2c165001907860f0800c81db03b400641c1838200320f2c1e500190906120800c87570eac00641098212003202ac05500190006000800c8137026c006443bab0e003218dc67f06350196032800c81b7036c0064439ab8e00320bac17500190886110800c87a70f4c00642df8cfe0b7a0ecc1d9001910ce33f962287e7))) (q (ReplayFast.packedGroup 6 0x9ac0268357068a0afc00080190a02141c0039409175640e40eb91db28d60b9421d855d007a028c039805300c10066007802300221e2ca9981f924a60b64079874f0616002c1e7826b009a0d5c1a282dd011a00642c19403066a454c02984eb053500660fc82d90022003c079874f00461e2ca99830b00160f3c135804d06ae0d14000801905ca014c028401981e61aec28180f5003101460fc82d90022003c079874f061654cc011829b28ee1e2c00583cf04d601341ab8345000243cc0aa8051028a046c10496e5062207d420840518c9a0db427d404d80465aac93e80a5028608a49ca870308da0b4c33c85af05360d8ca3b83a9000e1932007c00b0022003c888834724d208ec2808231002605bc0d380451345004e009804514e5004e026873c801f0044007812922322832007c013002207e4011926900a2531410c800b13920b64123953301064ddc1b68f090462140c017807f248e13ac1c0842f189a11244e8800e80ff01fcb66801103f2008c1ab926900a2531403f800b01064ddc11889c9048e004c10c82870f5e1f3c3a195fd01560bea03fc01103f2002c028802306ae49a44e48247002601fca6240838016008c00881f924d22724123801300a2531410c82870f6a211416c878b0b0622ac18480ad057e020c0d8854f1d420b142068f70810705e43a64051802207e428385010026002c011835724d2272416c82472a6601440f6874f06aa0fac14280f9141a40e404181cf0ae61b2c00340838e1e01feafe80ac80a3140401189c906ae0b641238637061609ac1a2861d057e000453680070a7e10ec05180510ae60c4c150812d2786018681c838115a6032a028c54313920a6c2c5940526ee2b4c5068c212072075c19582191d31004e008802324d227dc011800b002214049e18baa801707e412380112a661e2c1f68db9084a4cac12d82652c5a09a407d8051068e28340308a771ae2002c0f6807f1ee6004c7aa808306160d1415f800105f62a2c3e6870d0f1a3b6c98c92391ec9020e0fc826500c20044b16807f00a20d1c6dc80132a661094995825b04d20fb407d8a0d14ee35c400581ed1d22020c18d407f80fe0044a9981f9084a4cac12d962d04d20fb407d8db900a20d1c506806104ca29dc6b8800b0a0202c4042853f286e508c0824085800e150416f80050be22cec09f8084816301fc008953303f21094995825b2c5a09a41f680fb1b7201441a38a0d00c2099453b8d71001602c40038541000a42f2058c07f002254cc0fc84252656096cb16826907da03ec6dc8051068e2834030826514ee35c400581ed1d22020e1a282c10e020bb42e781fb141230fc2b98153081101fe008953303f21094995825b2c5a09a41f680fb1b7201441a38a0d00c2099453b8d71001607b4123830b068a0afc00080070a7e028c03f82bb187d01fe6b88a7714aa28344ef8287243a1ebc3e7807f074a382c14788e51eb901fe7c38f5b118e3822005ca55048e27dc0058a230d1201fa005c00b2942566a03fc3e113be10bc285921d1f5650447cf406180a20d1c0fc80112c5a099499584251b72020c0c7818700fe27dc11894c5190205c477794a11dd21a24030407f8106061c01e81af00a20d1c00883ed01f607e4134962d04ca096c748842500fe14040f680b1005e05c47658ebd1d562284159806106361a2434280590a7e3b9c77887070d9617a4a0f84f512923b8a058c1f904d2004412d81ed0a02020c0c3803d035e36e42128051068e28341f680fb2c5a09949958e9100fe54cc4f583bb1ba6373c10c803101621a24342805903a237943658c3f283e51646ef83dd1bb230bc6ed40b19ba606bc123830b02460d141d082bf00020e6405680071bb61c3c1d280c11bbd020e0d780111b7210940288347141a0fb407d81f904d258b4132825b26563a441239533010605c44f58d03046234246868219007e07b401880b10616048c1a283a1057e00041cc80ad000e345438783a51a3203062b981d0816301fc344868500b2074468f86cb187e507ca2c8d1907ba344c6178d14810706bc0d88051068e00441f680fb03f209a4b16826526563a44212807f1b7254cc041850111420eec6c58d9703ce35cc01782b300c21a243428059063636ec6e387070d9614fca1b941f09ea25246da4061848e45141a287af057e0182041ca0d13ee08c4a6285e1005e0864a508083031634cc344842f21ea34c2041c247010e36f4344842f02460e946db405180224cac2128db901220144604822f026e01144c8405180224cac212962d06ae00dc1f680fb03f209947488db9048e54cc3c58d711582020c060805114aa000c2348e95042604ac90e868500b221347ce40519b722b04b16803704e2014430440839b722b041328d7114aa58b41ab803704d2091c6ae8d231aaa0114539812b042609541818305060e001c02c83d306c610bca8089df0cea358412883a5274101863e788e4808b06b40c881a51a45004600880b10022020c0fc825b04c209a4022853f05de091c132932b00c215cc440863528ca144420194370d761b042df87e5244611140e583471c061224a42805906260d144b882bf0196030413a82a68197086490e80ad075e1c3c38690a280c3020c995801101961d64022853f05de07e4041826100220414030814507c251aa065c0832656) (q (ReplayFast.packedGroup 6 0x3041e580c102ae0304031800b0f9200540af9331065e029c236823909ce138c934805b0a1613ac1c5817f07de008c072405b8182002c03187c902fe0b1c11c84e309ce005431a805b018a3d440ee85af07520fea062c1f707e5030600a92690182011406880c38646002a060c0152806160a052ced103163e52051c0a504be028c1b98674817f38f40ac8afe80970cfc19e804a809b28cc7bd4045808a013205bc21903f9025619686310c6e223a046c34b06590216078835a802b005422e800a802b0d2c007c0330b06021400a80d1001600cc1a1800e810b021401982bd0b050216005932b006602142758bf0810b0254019808509a212c4046834300c5021604a8033010a018a04ad32b017e02dc01e800b066602540198589010a0d241a38587056a1aac63583310876042418a82f506e902de00580c1255a02da060c343032902fe01984eb202902de199826d065902269178416810b45fc1a186310c6e0ccc44780848067037c05f80b70112037c06880330a1d022606f86350c5e02fc04480d0817f0a4c00583710736049a05ec31d17e102de1b880b701a203ac08140b78832040a058c14b06924132056c13302563a52055c0d5001502363e081de808b011404640a598160732051c8fd158101f6341807c811b06b4696818f1d2902160c182b0810706c40e3404d809a337203fc54f2dc901ce178932b194101c6362851080cb03fc05b40619aca3db41378f7c80a71a1c03e404d932229ca01ec32f0015005e06b851c80272cd40318b3a80230d2c0058349209a03440818583001f018c960400d8aee0f1c923949c8017002c1a58011001654cc3c581f9001a1404007852b09d606d40d981d506a60d440098017005f1cac0284017a47201342e580588027211c0da81b3048e07541a98351002600240a780f30c9a0f3c028941b00b210e2009d36f06a653241a8862d04aa023c34e84b5026a00bc05e8013002e04ec55f81a11d5e3b4c1488eb8802f005c552810702c62934198882f07b1005e5038107142d004e76480bf1e7e40b4847870f2389003e008800b001a450495d85030a0207540d5953302aa004c8c8800e8027004400581f9001a0c74334850103aa0d4c1a8953300262e6c0798141084a1934122841b085e175402c40138022002c00691410a0614040ea81ab2a660554007ce7b041207d40078366801b0034119800d0016075400894c906a21e2c9b780130b02005c01e83d5058500f628581010d921b041f682eb04aa0842009c011001606d40d9800d03f20d4c1a885770a7e2e6c009803d001201443c58997247201641f8403d8022002c1a881f9001a004c29f85770a0e166401e405180b20a6a01ec1b5036600f402c804d85b2019408b403d8e0a19e402c8019813605fa009c5770a1206d40d981d507b21cac2e582c110d6300c161400d801607540fc835306a20044a99878b002606cc0da936f007a15dc29f800d17361afc39585cb28b653443948018807b005c018c0ef064e37140cf8eee801b06d41a985770a7e2e6c02c83550536003418592390012006616782550d4d004e005801129921e2c00980072dca4dbc00b80ef064e107caf183e8802f2e6c079846d0825004e00581d506a200443c594850d7e004c20980f326de516c12a80ee802700440aa853503ea002c0ea83510d7e4aec1a9878b0026516c9879147081e12541c340138e5653243168141251e088c000805301ee128418d400f86b60e241ae835e8017005c01e800f00a2006400983390062005c01a804d001600443a2820f063653343ee875700c2132c0029403046a27dc78486890a2a15aa030c7450672152428a80e30719014600b81b1007b05e41c44019a4d20042009c031002e00d4026800f0016004400c8503007a307c009964901f2052c02c8685109a47aa009c00b002e00d4026803d00621cf4008800f00a201840094051831e34440b78c4a807b00c400b804d001e002c0fc824700220144038803d031a165c68e403d806a093c33b8013195e35a4708803d122e029402c403d807a04d410c833b045a0f7421e944919e501c600b80510022003c022803500c30164052835680a30044b25800f002e592407c805928b606ea018c017009a003c00580110a02001c01880f7241d00c600b800f006200142a0403180160044280804d001e005c01a8bab0d123084a5481d7007a0d1c81c80c5000e14d40e786bf09121a0434283390e0e00440aa81f5041e0c6c1c6829d299a1b843ed87d923421eecb4a80310c660eb426b84cf0b3e04843898396802f0134007800b002254cc3c5801709d6014403094a90a7e15cc0eb943725fa073c01e832b026208ec02c83a7068e0d24383872b207203145d5863315a25244569406189d60184784815725f90186b2492310201014600b84eb001e01c40358051021a0162028c073002e13ac026800f03f2004429f8573086601642d381b709e2054a00bc00f020a005c27780588033483c90b801903460644b258feb1305005e00881f90016003c0269533020a01442c3850300c23aec03f820d0d96500c3aa801680ff01640074061801e0f34061805880a3140461080590d12030c0738baa809b4f0c00840198c0a483a007c02303f20b640058247002254cc3c5800f21e603ccb2592530e9e0f3c4e4808d0616) (ReplayFast.packedGroup 6 0x21492b945f002608fc11d40138022517c92b8009001a14fc2788069010a150c00781b3004e53241a8802f0ce2057c284803128aa4a646e4801d044a110429381130025007635382ce8023004402f801b85de0052008c05f002a001c383800f00125a74197801b004600441a892bb2282078c0ea80930e560d3c04a80db01c21ca436891910252051c746866d071e28746d782c9016e258415981691e19004600a801b0046001c007800901020cbc0088241125e50ec14d401b806a0054003832f001e006c008835125764504a51876905ae0f6c8c88147290a1afc1ff827701f9006e0078009010206c400a80072d3a0cbc00d83512576024c19680950486457c8a3942b01d63a341f2401b829624bca1d8a0880231b4423b90f322d50026004801500aa002400a834305de017a004c01b16160d0c197800f0022001c00e835328c253241a8800926fe075412b8fe303e201fc54b401d80362c2c008800706860122008c01b16160d0c0088351060a0c0c888805900460d8c00e804504b214fc03a401d801e4cac04290308023006c585834300c60cbc00d834300122c2c1a99461036606d402c801d00a20f846e480ed0021007604f800c8037035400d8b9b00ee07540a08343001e528c00380a12dc9006e00d832f003a517c035807725f900768798343001e0214907401b803603541a1832f001e52a4838800708a65b9429d843480370354003801b06860cbc007801d2d56052a00ec50502361f2401496e5063a05fc00e8661218500a6a2f806f096e097200dc0d50686003c003801b2dc9003e014804b0672003c02b80070076012693480448077012c02b8007001e00d4024802901620b54033842d007606441d84067a4d2003a02bc0d50091003e02580490052003c02ac0d5000d012602582e701361d1404d803d052e194c10d804b05ce148496d88730f0206c401a80290672015c0aa8325254e431404880c108b60f8c024805500890126025803500520ce400380bf0556012202bc04b05ce00d40148339001e001c0a5830d061e015c156832d0c7a0aa418e947e80af49cc93d87592656492485a80cd013202e202ad27d029500a602a802900960d4401e81d5000e0354395834d04360b9c04d82970bbe148434d8aaf0682290a014c35100ae050419c805506a6012c0ea801529460c94910928f01aa0ba4014827880af0ce402a835300960d4419781d5002a08fc9b7805701aa0024194842d03e2079410483d680af07541a9821b05ce026c14b87430db614842309263244e0d3c3958209069a21c477285df23420ec45e240558096016406a805680970034025833900aa01f4011835705de14fc03395fb267a026c046875904fe4cac04485290181023629f82ef00d201d2033c33900fa0154033407d80b20156025833905de023419c805501aa012c08c82ef00be01a4278926900fa19d202ac2ef00960ce4129805f00d20c9402a404b86a606cc01381b50aee14fc02580d507b20d4439581250bbe172c10d803d25aa0ecc04b80af04e60d0455e8a3b03a61a240898ea6815f271455791df1439025e0138351015e1caa025c53f0aee15c40da81b306a60ce4197805f28c22e6c02c806708760a6c04d80c1009614a404b92d506a2103c4e240c1945a0d0454f40bf84820c3c1d540ab904e14040e7409b86fe0d041b34067854a008c19780070a7e0bbc02f845b02be01a4033942b00ea3a6a033c00705de14fc21d803100cd02360f08240810b0bbc00640778a7e003203ac58b285e0a6a024c049209901a6061853f295215dc177803d20e2019c05584f1278608ea033c06704760164b55802306ad019e888806384020d5a02dd3770b150156365858a806300c4005815d02be0034284853f173600642ba8059036606d458583510d7e1cac2e581db00aa019c01585a500b610ac1cf82c125aa07b47a88267053d016e11582da80ab3ff40d44031803200c40558058806306d41a98055003200342ba85770a7e48d402c84dd06a2599c35f803080ab006402c8041801a0d4c03785750aee14fc055923506a21afca429667006318f4917808d068a457a00cc011001a15c40a4800a8023002c16181b5001a15dc011829b0366057c04d80550a7e012c0ed806702ba00ac423832f0aea070428391331ea2265c1d0817f050619e438282bf05c615c4a648351017e2e6c9b789d115a622840088aff02c201a40cf82f8802315d42b882cd0aee06ac17b94ed191a0f042e3870f1b810036006802300b60f64005801100c605443e484eb00310046006805b036a0054005832f28be10ec9b78351299206cc0118b9b00820a6c1e2857d06c65364285856513ce0b0c00880308083016c00a8b9b001a06d41ec800b065e517c21d936f06a2532401381b30046177c1f791330096015456881db00ce15947a892d5132e17141a183a10b021454020807500ee1c3c487908f1b86412415c83c080ef01dc0644075810a08742d481ff10e214f48d08b3514fa2d4c3ca89f4808300545cd94c926de2d7454581110082021429e81fe80832b440748a97043e243c10c83c0801b016c0208059002a06cc0da81150156002c19783510e5652141d9800d0b96491c2c081db0a0a01d421589970c163d4414a407583b6005403a83c306ca15941028f5080830164020800a80b7)))) (q (q (ReplayFast.packedGroup 5 0x5c01b402b802e0014013802f006a41fc0199222800b005c0058035004e002400280eb00060af41a3832100561caa01bc037049100ae00a810f08320ed44ec4005804e00d401e802b000a00bc3688033080100ae01a80270056100401e8037805e00ce13e83e4805f27ec3a283368057009c00a8009007a00d4a0086d1173a0c74313800113e200ac08587e91f1a049a015c6e5063644cc0418b08804f030c012c003001500762a0801480130024005400f803a0964000c001004a0072002c9d9265631aa000c431003a005c002800700460f242a0829b0a02002c197913300061bec24685df05a202ec000841502ee1c1c27e83dd0a2a05f42eb83470912003c2b48b3b1f7602ac99580291502009c8364029934e284438b869b1479009e54081070809003e244848d0e0e0f74105800f1f763d7c70680ab1f163df4159932b00c202da007c431216a0134205932b11b20de4933856300c1001600e84fd007a001c013800b001e000c18f8009068e1cac2ef8005106e32f2002c6fb0df20012013c035002e10c4344804c803b002c001800b064600ca00bc00b00270d2c001400580f60f4418d81210b5a0f92001c009001e0044009801d00060d4c31692bb06a2075411f872b0d7e00f4a3080050372005c0de81eb0e260d341048233004e140479f83d0804f103c1e840178e0e009c1198016804f1c1c280908b0412415c7298ce31fce40b41258262802f39447f290ab04c64152002c351007a51840ea872b06a608fc0ae815f001e00ac7c78ad104660014280867119c240ac250908d114242ac01f86a9018e0c6c90e89b709ae26d2002d46115a253648458209010e3b5c82b8e5319c62a5c8478fe7032e40b409582190496031c90e84d3136d000e01e8029002200240138011005e004c0078003008a14049e19031049a028ca2f800521d9000e0088029047e4cac008802f003a00a4383800f183e40c428081370e7a00b4063808b00063a54702803f015a005c03c8219248a218c02387d126fe25741804017861e1a2434280a5002e47aa017c013003a00a40088009001e090493e9111065e49a40228501049a028c390829a8053004c01a401d8402004400e904d0052004400495fb24ad00a600e8013002200240038045004f49f4826401d802200243168013001e0d44a64936f000e023c34e842303e2041c17a83e916d5004e00680850022002429f84f10026008c1a99259007a0a8ca5291190475004e01e80090022003429f84f100d20214007801300d606d488c9031265653ac33a8037003a014c0ba401da9d606d40378e9b2bf650ec2d3401380120044006853f09e2) (q (ReplayFast.packedGroup 4 0x340a3801506a60abc1f09466801b0034002800900260054075827f0a7e059400e803d000a008c1f08105088610fc64f401d802a14fc0028009057652cc20380428027004c00e4007800e0052009c00901d609fc60d809c801b003400980050875004e10b8014801b003404e800901d6004a006c00901d60014006801982ca004a006c00901d60034009c00904fe11c40098344801b001400c8027002a00240758005001a0af4082836b05420adc015807309160f14038402b801200ac089870f153614a41bd402b8a7e2c141ce85290309009e0028022801b05b40b3817318e9001600680050056009c15e8104801b0014006802700560bbc01694c900b5009e0138005001a0bbc0158009005a04144e0894118b100b602c8005001a0bbc29f8115006201040da84dd21b500360068004805700140158577001900ae00284eb0056160c0348059001600b4017863500be02cc288402f97e2080c421402d801600140158583005a037411e802f108609a4440402f80d213ac31a8070805b0014004802b0b0601a427580eb04fe002c02c87070a7e150c1b58003068e0d24924812d1942322c01c89c9043205b414c8a550326321c01680ce805700142b9800c800b01640028027016a00f40028027005600bc00b8bf0805f009c00480eb006a) (ReplayFast.packedGroup 3 0x1ac06e801900de0e2c38d8105001600441a3800d091200240368319040a008c1e491330bbe1c1c10b8515001e27c4009c01d005206c459e8012803b26cc0d8808315010066004800700d600143f4800b00220d1c21380150a82013c00c4007802e003400280090046009ca00802b000e150c14d8105003a247491185870a7e25044f0875904fe0d1c1788a0d043201942f4818107f100ae013800529660aec0034027801a2fc400ec2590029006e005832100210036006801b004a1064006801504b200741a3800500160af4190872b09fe0fd200ec00901d6005c6b1800d001e0c72009c5bd009a277c05b400d800a))) (q (ReplayFast.packedGroup 2 0x341a580bc801f001c00a801728021c1c00680050012008c0058011068e0c7c00c91030152008416881d9081a150410b871301321454368800f03d21cac24489f10bbe004a00cc00b000a001c00b9401001201bc03580dd0716006438d8105003a029c18e809d003e047c12f401da802001c00a8017000a) (q (ReplayFast.packedGroup 1 0xc8c01e800f000e0034002800107b2013c5f84001800a001c00a800f003600340098541042e02641c280010016005c606801106260172009c025001e) (ReplayFast.packedGroup 0 0x2c0018009068a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37612 : (runProg 6 (evenMask 217) (s37612,get4 s37612 0) p37612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h90 h94 h96 h103 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37612 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3686,Z7582,(R u1 Z10 1)⟩,⟨(R Z966 u87 87),(R (R Z5189 u63 63) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨Z2701,Z7070,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3970 u63 63) u127 127),Z7778,(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2157,Z6759,Z2157,Z2157⟩,⟨(R u64 Z2874 64),Z7180,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u14 Z446 14),Z4393,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1420 u32 32),Z5676,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2325 109),Z6881,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u121 Z3040 121),Z7301,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4708 u63 63) u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1760 u106 106),(R (R Z5872 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2501 u128 128),Z6968,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3456,Z7431,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7640,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6498,Z1984,Z1984⟩,⟨(R u53 Z2724 53),Z7092,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4171,Z7808,(R Z275 u78 78)⟩,⟨(R u57 Z1245 57),(R (R (R Z5463 u63 63) u103 103) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2215,Z6782,Z2215,Z2215⟩,⟨(R Z2909 u128 128),Z7199,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4491,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u94 Z1475 94),(R (R Z5707 u63 63) u127 127),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u14 Z2364 14),Z6901,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3098,Z7341,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z723 15),(R Z5061 u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2582,Z7005,Z2582,Z2582⟩,⟨Z3531,Z7462,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,Z7673,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5297 u63 63) u87 87) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2051,Z6713,Z2051,Z2051⟩,⟨Z2753,Z7123,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z340 4),(R Z4244 u87 87),Z7843,(R u4 Z340 4)⟩,⟨Z1346,Z5526,Z1346,Z1346⟩,⟨Z2237,Z6821,Z2237,Z2237⟩,⟨(R u121 Z2937 121),Z7236,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4550 u63 63) u103 103) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1570 15),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6920,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R u64 Z3275 64),Z7380,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5090,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z6153,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2613,Z7027,Z2613,Z2613⟩,⟨Z3570,Z7481,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,Z7709,(R u68 Z163 68)⟩,⟨(R u94 Z1116 94),(R (R Z5352 u90 90) u103 103),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2081 u103 103),Z6736,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2785 117),Z7155,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4308 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1384,Z5568,Z1384,Z1384⟩,⟨Z2268,Z6852,Z2268,Z2268⟩,⟨(R u57 Z2956 57),Z7269,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4665,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2470 64),Z6939,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3353,Z7407,Z3353,Z3353⟩⟩,⟨⟨Z903,(R Z5141 u103 103),Z903,Z903⟩,⟨Z1935,Z6242,Z1935,Z1935⟩,⟨Z2667,Z7049,Z2667,Z2667⟩,⟨Z3613,Z7533,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7597,(R u1 Z15 1)⟩,⟨Z970,(R (R Z5194 u87 87) u90 90),Z970,Z970⟩,⟨Z1966,Z6394,Z1966,Z1966⟩,⟨Z2706,Z7075,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z214 65),Z4141,Z7784,(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2161,Z6766,Z2161,Z2161⟩,⟨(R u64 Z2879 64),Z7184,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4409,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1429,Z5689,Z1429,Z1429⟩,⟨(R u109 Z2336 109),Z6887,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u64 Z3059 64),Z7305,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4718 u63 63) u127 127),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1764 u106 106),Z5970,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2505 u128 128),Z6976,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3465,Z7438,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7655,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5254 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2000,Z6526,Z2000,Z2000⟩,⟨(R u53 Z2736 53),Z7102,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4185 u63 63) u127 127),Z7815,(R Z280 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5480 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,Z6787,Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z7206,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R (R Z4509 u63 63) u127 127),Z546,Z546⟩,⟨Z1485,(R (R (R Z5737 u63 63) u103 103) u127 127),Z1485,Z1485⟩,⟨(R u14 Z2368 14),Z6905,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3102,Z7349,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z729 15),(R Z5070 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,Z7010,Z2598,Z2598⟩,⟨Z3540,Z7466,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3806,Z7679,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R (R (R Z5311 u63 63) u87 87) u127 127),Z1082,Z1082⟩,⟨Z2056,Z6719,Z2056,Z2056⟩,⟨(R u53 Z2757 53),Z7137,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4252 u63 63) u87 87) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1358,(R Z5535 u103 103),Z1358,Z1358⟩,⟨Z2241,Z6826,Z2241,Z2241⟩,⟨(R u121 Z2944 121),Z7243,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4563 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u64 Z2457 64),Z6925,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z7386,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨Z864,Z5108,Z864,Z864⟩,⟨(R u68 Z1864 68),Z6174,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2636,Z7034,Z2636,Z2636⟩,⟨Z3579,Z7489,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,Z7718,(R u68 Z167 68)⟩,⟨(R u94 Z1122 94),(R Z5361 u90 90),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u57 Z2091 57),Z6741,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2789 117),Z7161,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5576 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2276,Z6857,Z2276,Z2276⟩,⟨(R (R Z2998 u90 90) u106 106),Z7280,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4672 u63 63) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1713,(R (R Z5849 u63 63) u127 127),Z1713,Z1713⟩,⟨(R u64 Z2474 64),Z6943,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3372,Z7414,Z3372,Z3372⟩⟩,⟨⟨(R Z915 u90 90),(R Z5150 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,Z6294,Z1945,Z1945⟩,⟨Z2672,Z7055,Z2672,Z2672⟩,⟨Z3635,Z7537,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7601,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z5201 u87 87) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z6422,Z1971,Z1971⟩,⟨Z2713,Z7079,Z2713,Z2713⟩⟩,⟨⟨Z228,(R Z4148 u103 103),Z7791,Z228⟩,⟨Z1224,Z5424,Z1224,Z1224⟩,⟨Z2196,Z6772,Z2196,Z2196⟩,⟨Z2895,Z7190,Z2895,Z2895⟩⟩,⟨⟨Z493,(R (R Z4418 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1444 u90 90),Z5695,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6892,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3072,Z7323,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4726 u63 63) u127 127),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6983,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,Z7453,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,Z7660,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5267 u63 63) u87 87) u103 103) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z6606,Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z7112,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z304,(R (R Z4189 u87 87) u90 90),Z7825,Z304⟩,⟨Z1290,(R (R Z5502 u63 63) u127 127),Z1290,Z1290⟩,⟨Z2224,Z6791,Z2224,Z2224⟩,⟨(R u57 Z2927 57),Z7220,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4516 u103 103) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R (R Z5752 u63 63) u103 103) u127 127),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2388,Z6910,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7364,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5076 u90 90),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1836 4),Z6118,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,Z7016,Z2602,Z2602⟩,⟨Z3548,Z7471,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,Z7697,(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2071,Z6727,Z2071,Z2071⟩,⟨(R u53 Z2761 53),Z7141,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4272 u90 90) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1369,(R Z5544 u106 106),Z1369,Z1369⟩,⟨Z2245,Z6833,Z2245,Z2245⟩,⟨(R u57 Z2948 57),Z7259,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5803,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2461,Z6929,Z2461,Z2461⟩,⟨Z3319,Z7392,Z3319,Z3319⟩⟩,⟨⟨Z879,(R Z5127 u103 103),Z879,Z879⟩,⟨(R u53 Z1887 53),Z6198,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2647,Z7040,Z2647,Z2647⟩,⟨Z3585,Z7501,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,Z7724,(R u68 Z171 68)⟩,⟨Z1137,(R (R (R (R Z5372 u63 63) u90 90) u103 103) u127 127),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6745,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2809 53),Z7167,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4364,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5586 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2289 u106 106),Z6870,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3003 57),Z7288,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4683,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1723,(R (R Z5859 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2484,Z6952,Z2484,Z2484⟩,⟨Z3380,Z7420,Z3380,Z3380⟩⟩,⟨⟨Z938,Z5158,Z938,Z938⟩,⟨Z1949,Z6314,Z1949,Z1949⟩,⟨Z2692,Z7061,Z2692,Z2692⟩,⟨Z3645,Z7557,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,Z7630,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z5215 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z6462,Z1975,Z1975⟩,⟨Z2717,Z7087,Z2717,Z2717⟩⟩,⟨⟨Z251,Z4161,Z7799,Z251⟩,⟨Z1235,Z5450,Z1235,Z1235⟩,⟨Z2208,Z6776,Z2208,Z2208⟩,⟨Z2904,Z7195,Z2904,Z2904⟩⟩,⟨⟨Z523,(R Z4474 u106 106),Z523,Z523⟩,⟨(R Z1471 u30 30),Z5700,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2360,Z6896,Z2360,Z2360⟩,⟨Z3088,Z7337,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4730 u63 63) u127 127),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1814 u103 103),Z6029,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6989,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z7457,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,Z7665,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z5276 u63 63) u87 87) u106 106) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2034,Z6666,Z2034,Z2034⟩,⟨(R u117 Z2747 117),Z7116,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4212 u87 87) u103 103),Z7834,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1312,(R (R Z5508 u63 63) u127 127),Z1312,Z1312⟩,⟨Z2233,Z6813,Z2233,Z2233⟩,⟨(R u121 Z2932 121),Z7229,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4540 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,(R Z5772 u106 106),Z1553,Z1553⟩,⟨(R u15 Z2408 15),Z6914,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3183 u30 30),Z7373,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z811,(R Z5084 u90 90),Z811,Z811⟩,⟨(R u68 Z1851 68),Z6146,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2608,Z7020,Z2608,Z2608⟩,⟨Z3564,Z7476,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3840,Z7703,(R u68 Z159 68)⟩,⟨(R u94 Z1107 94),(R Z5333 u90 90),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2077 u103 103),Z6732,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2781 117),Z7148,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4297 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1377,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1377,Z1377⟩,⟨Z2254,Z6848,Z2254,Z2254⟩,⟨(R u57 Z2952 57),Z7263,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4608,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1659,(R (R Z5813 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2465,Z6934,Z2465,Z2465⟩,⟨Z3339,Z7402,Z3339,Z3339⟩⟩,⟨⟨Z888,Z5133,Z888,Z888⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6222,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2661,Z7045,Z2661,Z2661⟩,⟨Z3593,Z7509,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3889,Z7770,(R u1 Z176 1)⟩,⟨Z1155,(R (R Z5378 u90 90) u106 106),Z1155,Z1155⟩,⟨Z2147,Z6751,Z2147,Z2147⟩,⟨(R u53 Z2822 53),Z7175,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4368 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1410,(R (R (R Z5662 u63 63) u103 103) u127 127),Z1410,Z1410⟩,⟨Z2293,Z6875,Z2293,Z2293⟩,⟨(R u121 Z3027 121),Z7296,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z4692 u63 63) u127 127),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1734,(R (R Z5867 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2491,Z6964,Z2491,Z2491⟩,⟨Z3428,Z7427,Z3428,Z3428⟩⟩,⟨⟨Z947,Z5174,Z947,Z947⟩,⟨Z1954,Z6342,Z1954,Z1954⟩,⟨Z2697,Z7065,Z2697,Z2697⟩,⟨Z3675,Z7574,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7583,(R u1 Z12 1)⟩,⟨Z967,(R (R Z5191 u63 63) u127 127),Z967,Z967⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨Z2703,Z7071,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z208 65),(R Z4121 u87 87),Z7779,(R u65 Z208 65)⟩,⟨Z1205,(R Z5404 u90 90),Z1205,Z1205⟩,⟨Z2158,Z6760,Z2158,Z2158⟩,⟨(R u64 Z2876 64),Z7181,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u14 Z452 14),Z4397,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u96 Z1425 96),Z5678,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u109 Z2328 109),Z6884,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u121 Z3041 121),Z7302,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4713,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1761,Z5953,Z1761,Z1761⟩,⟨Z2502,Z6973,Z2502,Z2502⟩,⟨Z3458,Z7432,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7641,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z5248 u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,Z6510,Z1986,Z1986⟩,⟨(R u53 Z2725 53),Z7093,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4175,Z7810,(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5469 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6784,Z2216,Z2216⟩,⟨(R Z2910 u128 128),Z7200,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z543,Z4496,Z543,Z543⟩,⟨(R u94 Z1476 94),(R (R Z5713 u103 103) u106 106),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2365,Z6902,Z2365,Z2365⟩,⟨(R Z3099 u128 128),Z7344,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5063 u87 87) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1822 4),Z6074,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2583,Z7006,Z2583,Z2583⟩,⟨Z3533,Z7463,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,Z7674,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5302 u63 63) u87 87) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,Z6715,Z2052,Z2052⟩,⟨(R u53 Z2754 53),Z7124,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4245 u87 87),Z7844,(R u4 Z341 4)⟩,⟨Z1347,Z5528,Z1347,Z1347⟩,⟨Z2238,Z6823,Z2238,Z2238⟩,⟨(R u121 Z2938 121),Z7239,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4552 u63 63) u103 103) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1580 96),(R Z5783 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2454,Z6921,Z2454,Z2454⟩,⟨(R u64 Z3276 64),Z7383,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5098,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),Z6154,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2623,Z7028,Z2623,Z2623⟩,⟨Z3574,Z7483,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3863,Z7712,(R u68 Z164 68)⟩,⟨(R u94 Z1117 94),(R (R Z5353 u90 90) u106 106),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2082,Z6737,Z2082,Z2082⟩,⟨(R u117 Z2786 117),Z7158,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1385,Z5570,Z1385,Z1385⟩,⟨Z2273,Z6853,Z2273,Z2273⟩,⟨(R u121 Z2973 121),Z7274,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4669 u63 63) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),Z6940,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3355,Z7408,Z3355,Z3355⟩⟩,⟨⟨(R Z911 u90 90),(R Z5145 u103 103),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1937,Z6246,Z1937,Z1937⟩,⟨Z2668,Z7050,Z2668,Z2668⟩,⟨Z3620,Z7534,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z7598,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R Z5196 u87 87) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,Z6402,Z1968,Z1968⟩,⟨Z2707,Z7076,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),Z4143,Z7785,(R u65 Z218 65)⟩,⟨Z1221,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1221,Z1221⟩,⟨Z2162,Z6767,Z2162,Z2162⟩,⟨Z2882,Z7185,Z2882,Z2882⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4411,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1430,Z5691,Z1430,Z1430⟩,⟨(R (R u109 Z2342 109) u125 125),Z6888,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u64 Z3069 64),Z7309,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4719 u63 63) u127 127),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R Z2506 u128 128),Z6978,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3488,Z7439,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7656,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5256 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,Z6578,Z2001,Z2001⟩,⟨(R u117 Z2737 117),Z7103,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,(R (R Z4186 u63 63) u127 127),Z7819,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,Z6788,Z2221,Z2221⟩,⟨(R u57 Z2918 57),Z7211,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4510 u63 63) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,(R (R (R Z5742 u63 63) u103 103) u127 127),Z1487,Z1487⟩,⟨(R u109 Z2376 109),Z6906,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3103 u128 128),Z7350,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z758,(R (R (R Z5072 u63 63) u87 87) u127 127),Z758,Z758⟩,⟨(R u4 Z1831 4),Z6106,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,Z7012,Z2599,Z2599⟩,⟨Z3543,Z7468,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3808,Z7682,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R (R Z5312 u63 63) u87 87) u127 127),Z1088,Z1088⟩,⟨Z2067,Z6722,Z2067,Z2067⟩,⟨(R u53 Z2758 53),Z7138,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4253 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1363,(R Z5538 u103 103),Z1363,Z1363⟩,⟨Z2242,Z6827,Z2242,Z2242⟩,⟨(R (R u121 Z2945 121) u125 125),Z7244,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4572 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2458,Z6926,Z2458,Z2458⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z7388,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨Z869,Z5111,Z869,Z869⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2639,Z7037,Z2639,Z2639⟩,⟨Z3581,Z7490,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,Z7719,(R u68 Z168 68)⟩,⟨Z1125,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1125,Z1125⟩,⟨(R u57 Z2093 57),Z6742,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2805,Z7163,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z415 65),(R Z4332 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5580 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2278,Z6859,Z2278,Z2278⟩,⟨Z2999,Z7281,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z659 14),Z4679,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1715,(R (R Z5851 u63 63) u127 127),Z1715,Z1715⟩,⟨Z2476,Z6944,Z2476,Z2476⟩,⟨Z3373,Z7417,Z3373,Z3373⟩⟩,⟨⟨(R Z916 u90 90),(R Z5152 u106 106),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1946,Z6298,Z1946,Z1946⟩,⟨Z2677,Z7056,Z2677,Z2677⟩,⟨Z3641,Z7542,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7602,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R (R (R Z5207 u63 63) u87 87) u90 90) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,⟨Z2714,Z7080,Z2714,Z2714⟩⟩,⟨⟨(R u14 Z237 14),(R Z4149 u106 106),Z7792,(R u14 Z237 14)⟩,⟨(R u96 Z1226 96),Z5425,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,⟨Z2897,Z7191,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4420 u63 63) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1447,Z5696,Z1447,Z1447⟩,⟨(R (R u109 Z2347 109) u125 125),Z6893,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3076,Z7332,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4727 u63 63) u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1799,Z6013,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6985,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,Z7454,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,Z7661,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R Z5270 u87 87) u106 106),Z1018,Z1018⟩,⟨Z2031,Z6622,Z2031,Z2031⟩,⟨(R u117 Z2742 117),Z7113,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4196 u87 87),Z7827,(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R (R Z5505 u63 63) u127 127),Z1302,Z1302⟩,⟨Z2225,Z6797,Z2225,Z2225⟩,⟨(R u57 Z2928 57),Z7221,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4520 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u94 Z1535 94),(R Z5759 u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6911,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3158,Z7365,Z3158,Z3158⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5077 u90 90) u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1837 4),Z6122,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2603,Z7017,Z2603,Z2603⟩,⟨Z3550,Z7472,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,Z7699,(R u4 Z156 4)⟩,⟨(R Z1101 u30 30),(R Z5328 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2072,Z6728,Z2072,Z2072⟩,⟨(R u53 Z2762 53),Z7142,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4273 u90 90) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1370,(R Z5545 u106 106),Z1370,Z1370⟩,⟨Z2247,Z6834,Z2247,Z2247⟩,⟨(R u57 Z2949 57),Z7260,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z595,(R (R (R Z4587 u63 63) u106 106) u127 127),Z595,Z595⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5806 u63 63) u127 127),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u64 Z2462 64),Z6930,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3331,Z7398,Z3331,Z3331⟩⟩,⟨⟨Z882,(R Z5128 u106 106),Z882,Z882⟩,⟨(R u117 Z1903 117),Z6210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,Z7041,Z2649,Z2649⟩,⟨Z3586,Z7503,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,Z7727,(R u68 Z172 68)⟩,⟨Z1146,(R (R Z5375 u90 90) u106 106),Z1146,Z1146⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6746,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u53 Z2810 53),Z7168,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4365 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5656 u103 103),Z1394,Z1394⟩,⟨(R Z2290 u106 106),Z6871,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3013 57),Z7290,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4685,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1724,(R (R Z5861 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2485,Z6955,Z2485,Z2485⟩,⟨Z3382,Z7423,Z3382,Z3382⟩⟩,⟨⟨Z940,Z5162,Z940,Z940⟩,⟨Z1950,Z6326,Z1950,Z1950⟩,⟨Z2693,Z7062,Z2693,Z2693⟩,⟨Z3651,Z7564,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,Z7634,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5220 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,⟨Z2718,Z7089,Z2718,Z2718⟩⟩,⟨⟨Z257,Z4164,Z7800,Z257⟩,⟨(R u57 Z1239 57),Z5451,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6777,Z2210,Z2210⟩,⟨(R Z2906 u128 128),Z7196,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z529,Z4480,Z529,Z529⟩,⟨(R Z1472 u30 30),(R (R Z5701 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u14 Z2361 14),Z6897,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3092,Z7338,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4732 u63 63) u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1815,Z6034,Z1815,Z1815⟩,⟨Z2560,Z7002,Z2560,Z2560⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,Z7669,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5284 u63 63) u87 87) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2038,Z6682,Z2038,Z2038⟩,⟨(R u117 Z2748 117),Z7119,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R (R Z4216 u87 87) u106 106),Z7837,Z334⟩,⟨(R Z1313 u30 30),(R Z5521 u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2234,Z6814,Z2234,Z2234⟩,⟨(R u121 Z2933 121),Z7232,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4545 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1564,Z1564⟩,⟨(R u15 Z2410 15),Z6915,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u94 Z3203 94),Z7377,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5085 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z6149,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2609,Z7023,Z2609,Z2609⟩,⟨Z3566,Z7477,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3841,Z7706,(R u68 Z160 68)⟩,⟨(R u94 Z1110 94),(R Z5334 u90 90),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2078 u103 103),Z6733,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2782 117),Z7150,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4300 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1378,Z5552,Z1378,Z1378⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,⟨(R u57 Z2953 57),Z7265,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4616,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),Z6935,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3341,Z7404,Z3341,Z3341⟩⟩,⟨⟨Z890,Z5135,Z890,Z890⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6226,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2663,Z7046,Z2663,Z2663⟩,⟨Z3594,Z7518,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3890,Z7771,(R u1 Z180 1)⟩,⟨Z1182,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1182,Z1182⟩,⟨Z2149,Z6755,Z2149,Z2149⟩,⟨(R u117 Z2833 117),Z7176,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4373,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),(R Z5665 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2294 u106 106),Z6876,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),Z7298,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4696,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1735,(R (R Z5868 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2493,Z6965,Z2493,Z2493⟩,⟨Z3451,Z7428,Z3451,Z3451⟩⟩,⟨⟨Z952,(R (R Z5177 u63 63) u127 127),Z952,Z952⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨Z2698,Z7066,Z2698,Z2698⟩,⟨Z3677,Z7575,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7584,(R u1 Z13 1)⟩,⟨(R Z968 u87 87),(R (R Z5192 u63 63) u127 127),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1964,Z6378,Z1964,Z1964⟩,⟨Z2704,Z7073,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z212 65),(R Z4125 u90 90),Z7782,(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2159,Z6761,Z2159,Z2159⟩,⟨(R u64 Z2877 64),Z7182,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4399,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 Z1426 96),(R (R Z5679 u63 63) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u109 Z2330 109),Z6885,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3050 u127 127),Z7303,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u15 Z709 15),Z4716,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1762 u106 106),Z5958,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2503 u128 128),Z6974,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3460,Z7435,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,Z7652,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z5251 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,Z6514,Z1995,Z1995⟩,⟨(R u53 Z2732 53),Z7096,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,Z4176,Z7812,Z277⟩,⟨(R u121 Z1274 121),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z6785,Z2217,Z2217⟩,⟨(R Z2911 u128 128),Z7202,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z544 u79 79),Z4497,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u94 Z1479 94),(R (R (R (R Z5716 u63 63) u103 103) u106 106) u127 127),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u14 Z2366 14),Z6903,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3100 u128 128),Z7347,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z5064 u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1825 4),Z6081,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,Z7007,Z2585,Z2585⟩,⟨Z3534,Z7464,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,Z7675,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z5306 u63 63) u87 87) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R u53 Z2755 53),Z7125,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4249 u63 63) u87 87) u127 127),Z7846,(R u4 Z345 4)⟩,⟨Z1349,Z5529,Z1349,Z1349⟩,⟨Z2239,Z6824,Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z7241,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4556 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z5785 u63 63) u106 106) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2455,Z6923,Z2455,Z2455⟩,⟨(R u64 Z3278 64),Z7384,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5101 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),Z6162,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2634,Z7031,Z2634,Z2634⟩,⟨Z3575,Z7484,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,Z7713,(R u68 Z165 68)⟩,⟨(R u94 Z1119 94),(R Z5356 u90 90),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z7159,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R (R (R Z4310 u63 63) u90 90) u127 127),Z384,Z384⟩,⟨Z1386,(R (R Z5571 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2274,Z6854,Z2274,Z2274⟩,⟨(R u121 Z2974 121),Z7275,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4670 u63 63) u127 127),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1706,(R (R Z5842 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2472,Z6941,Z2472,Z2472⟩,⟨Z3357,Z7411,Z3357,Z3357⟩⟩,⟨⟨Z913,(R (R (R Z5147 u63 63) u103 103) u127 127),Z913,Z913⟩,⟨Z1939,Z6250,Z1939,Z1939⟩,⟨Z2669,Z7051,Z2669,Z2669⟩,⟨Z3632,Z7535,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7599,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5197 u87 87) u90 90) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,Z6414,Z1969,Z1969⟩,⟨Z2709,Z7077,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z219 65),Z4144,Z7787,(R u65 Z219 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,Z6768,Z2189,Z2189⟩,⟨Z2891,Z7186,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4413,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1438 96),(R (R Z5692 u63 63) u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6889,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u64 Z3070 64),Z7311,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4720 u63 63) u127 127),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1782,Z5998,Z1782,Z1782⟩,⟨Z2507,Z6979,Z2507,Z2507⟩,⟨Z3489,Z7440,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,Z7657,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5257 u63 63) u87 87) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2002,Z6582,Z2002,Z2002⟩,⟨(R u117 Z2738 117),Z7107,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4187 u63 63) u127 127),Z7823,(R u15 Z290 15)⟩,⟨(R u121 Z1280 121),Z5495,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6789,Z2222,Z2222⟩,⟨(R u57 Z2920 57),Z7212,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4512 u63 63) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1499 u125 125),(R (R (R Z5749 u63 63) u103 103) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2377 109),Z6908,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3104 u128 128),Z7362,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5073 u90 90),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1833 4),Z6110,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2600,Z7013,Z2600,Z2600⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,Z7683,(R u4 Z147 4)⟩,⟨(R Z1098 u30 30),(R Z5313 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2068,Z6725,Z2068,Z2068⟩,⟨(R u53 Z2759 53),Z7139,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4257 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1364,(R Z5539 u103 103),Z1364,Z1364⟩,⟨Z2243,Z6830,Z2243,Z2243⟩,⟨Z2946,Z7245,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R Z4576 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1640 96),Z5798,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2459,Z6927,Z2459,Z2459⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7389,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨Z873,Z5112,Z873,Z873⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2645,Z7038,Z2645,Z2645⟩,⟨Z3582,Z7492,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,Z7720,(R u68 Z169 68)⟩,⟨Z1134,(R (R (R Z5363 u90 90) u103 103) u106 106),Z1134,Z1134⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6743,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2806,Z7164,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5583 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2285,Z6860,Z2285,Z2285⟩,⟨(R u57 Z3001 57),Z7284,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4680,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1717,(R (R Z5852 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2481,Z6946,Z2481,Z2481⟩,⟨Z3375,Z7418,Z3375,Z3375⟩⟩,⟨⟨Z917,(R Z5154 u106 106),Z917,Z917⟩,⟨Z1947,Z6302,Z1947,Z1947⟩,⟨Z2678,Z7057,Z2678,Z2678⟩,⟨Z3642,Z7546,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7603,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z5211 u87 87) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z6442,Z1973,Z1973⟩,⟨Z2715,Z7084,Z2715,Z2715⟩⟩,⟨⟨(R u14 Z243 14),(R Z4151 u106 106),Z7797,(R u14 Z243 14)⟩,⟨(R u96 Z1228 96),(R (R Z5430 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2204,Z6774,Z2204,Z2204⟩,⟨Z2898,Z7193,Z2898,Z2898⟩⟩,⟨⟨Z517,(R Z4472 u103 103),Z517,Z517⟩,⟨(R Z1469 u30 30),(R (R Z5697 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6894,Z2348,Z2348⟩,⟨Z3086,Z7334,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4728 u63 63) u127 127),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1805,Z6014,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6986,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3496,Z7455,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3782,Z7663,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5271 u87 87) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2032,Z6630,Z2032,Z2032⟩,⟨(R u117 Z2744 117),Z7114,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4197 u87 87),Z7830,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1310 u30 30),Z5506,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2228,Z6802,Z2228,Z2228⟩,⟨(R u57 Z2929 57),Z7223,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4528 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2401,Z6912,Z2401,Z2401⟩,⟨(R u64 Z3170 64),Z7366,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5078 u90 90) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),Z6126,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2606,Z7018,Z2606,Z2606⟩,⟨Z3551,Z7474,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,Z7701,(R u4 Z157 4)⟩,⟨(R Z1102 u30 30),(R (R Z5329 u90 90) u103 103),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2073,Z6729,Z2073,Z2073⟩,⟨(R u53 Z2763 53),Z7143,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4285 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1375,(R Z5547 u106 106),Z1375,Z1375⟩,⟨Z2248,Z6835,Z2248,Z2248⟩,⟨(R u57 Z2950 57),Z7261,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,(R (R (R Z4588 u63 63) u106 106) u127 127),Z599,Z599⟩,⟨(R u96 Z1649 96),Z5807,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2463,Z6932,Z2463,Z2463⟩,⟨Z3333,Z7399,Z3333,Z3333⟩⟩,⟨⟨Z885,Z5129,Z885,Z885⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6214,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2658,Z7042,Z2658,Z2658⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,Z7730,(R u68 Z173 68)⟩,⟨Z1153,(R (R Z5376 u90 90) u106 106),Z1153,Z1153⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6748,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u53 Z2818 53),Z7170,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4366 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,(R Z5660 u103 103),Z1398,Z1398⟩,⟨(R Z2291 u106 106),Z6872,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3014 57),Z7294,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4689 u63 63) u127 127),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1726,(R (R Z5862 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2487,Z6956,Z2487,Z2487⟩,⟨Z3385,Z7425,Z3385,Z3385⟩⟩,⟨⟨Z942,(R (R Z5164 u63 63) u127 127),Z942,Z942⟩,⟨Z1951,Z6330,Z1951,Z1951⟩,⟨Z2694,Z7063,Z2694,Z2694⟩,⟨Z3671,Z7567,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z7637,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5221 u63 63) u87 87) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1978,Z6478,Z1978,Z1978⟩,⟨(R u53 Z2721 53),Z7090,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z264,Z4165,Z7804,Z264⟩,⟨(R u57 Z1242 57),Z5452,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6780,Z2212,Z2212⟩,⟨(R Z2907 u128 128),Z7197,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z535,Z4485,Z535,Z535⟩,⟨Z1473,(R (R Z5704 u63 63) u127 127),Z1473,Z1473⟩,⟨Z2362,Z6898,Z2362,Z2362⟩,⟨Z3093,Z7339,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5057 u87 87) u90 90),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1816 u103 103),Z6038,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2576,Z7003,Z2576,Z2576⟩,⟨Z3527,Z7459,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,Z7670,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5292 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2042,Z6694,Z2042,Z2042⟩,⟨(R u117 Z2751 117),Z7120,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4220 u87 87),Z7838,(R u4 Z335 4)⟩,⟨(R Z1314 u30 30),(R Z5522 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2235,Z6818,Z2235,Z2235⟩,⟨(R u121 Z2934 121),Z7234,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4548 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1565 15),(R Z5775 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),Z6917,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u94 Z3204 94),Z7378,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5087 u63 63) u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z6150,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2610,Z7024,Z2610,Z2610⟩,⟨Z3568,Z7479,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,Z7707,(R u68 Z161 68)⟩,⟨(R u94 Z1113 94),(R Z5336 u90 90),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2079 u103 103),Z6734,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2783 117),Z7152,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4301 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1379,(R (R Z5558 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2264,Z6850,Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z7266,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4617 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1689 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2468 64),Z6937,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3351,Z7405,Z3351,Z3351⟩⟩,⟨⟨Z894,(R (R Z5137 u63 63) u127 127),Z894,Z894⟩,⟨Z1924,Z6234,Z1924,Z1924⟩,⟨Z2665,Z7047,Z2665,Z2665⟩,⟨Z3595,Z7519,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3891,Z7772,(R u65 Z202 65)⟩,⟨Z1186,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1186,Z1186⟩,⟨Z2151,Z6756,Z2151,Z2151⟩,⟨(R (R (R Z2857 u87 87) u103 103) u127 127),Z7177,(R (R (R Z2857 u87 87) u103 103) u127 127),(R (R (R Z2857 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z436,(R Z4381 u106 106),Z436,Z436⟩,⟨Z1418,(R Z5668 u106 106),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6878,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u121 Z3029 121),Z7299,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4705 u63 63) u127 127),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1744,(R (R Z5870 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2495,Z6966,Z2495,Z2495⟩,⟨Z3454,Z7429,Z3454,Z3454⟩⟩,⟨⟨Z958,(R (R Z5182 u63 63) u127 127),Z958,Z958⟩,⟨Z1959,Z6354,Z1959,Z1959⟩,⟨Z2699,Z7068,Z2699,Z2699⟩,⟨Z3683,Z7576,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z7586,(R u1 Z14 1)⟩,⟨(R Z969 u87 87),(R (R Z5193 u87 87) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1965,Z6382,Z1965,Z1965⟩,⟨Z2705,Z7074,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z213 65),Z4133,Z7783,(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2160,Z6764,Z2160,Z2160⟩,⟨Z2878,Z7183,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z459 14),Z4405,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u96 Z1427 96),Z5687,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u109 Z2334 109),Z6886,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3052,Z7304,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4717 u63 63) u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1763 u106 106),Z5966,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2504 u128 128),Z6975,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3462,Z7437,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7654,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5252 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1998,Z6518,Z1998,Z1998⟩,⟨(R u53 Z2735 53),Z7098,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4177,Z7813,(R Z279 u78 78)⟩,⟨(R u121 Z1276 121),Z5474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z6786,Z2219,Z2219⟩,⟨(R u57 Z2916 57),Z7203,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4499,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u94 Z1481 94),(R (R (R Z5724 u63 63) u103 103) u127 127),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u14 Z2367 14),Z6904,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3101 u128 128),Z7348,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5066 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u4 Z1827 4),Z6090,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2597,Z7009,Z2597,Z2597⟩,⟨Z3539,Z7465,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,Z7678,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R (R Z5309 u63 63) u87 87) u127 127),Z1076,Z1076⟩,⟨Z2055,Z6718,Z2055,Z2055⟩,⟨(R u53 Z2756 53),Z7126,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4250 u63 63) u87 87) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1355,(R (R Z5531 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2240,Z6825,Z2240,Z2240⟩,⟨(R u121 Z2943 121),Z7242,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4561 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5786 u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2456,Z6924,Z2456,Z2456⟩,⟨(R u64 Z3281 64),Z7385,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z859,Z5103,Z859,Z859⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2635,Z7032,Z2635,Z2635⟩,⟨Z3577,Z7486,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,Z7715,(R u68 Z166 68)⟩,⟨(R u94 Z1120 94),(R Z5359 u90 90),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u57 Z2086 57),Z6740,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z7160,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,(R (R (R Z4311 u63 63) u90 90) u127 127),Z387,Z387⟩,⟨Z1388,Z5573,Z1388,Z1388⟩,⟨Z2275,Z6856,Z2275,Z2275⟩,⟨(R u121 Z2977 121),Z7279,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4671 u63 63) u127 127),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1712,(R (R Z5846 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u64 Z2473 64),Z6942,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3359,Z7412,Z3359,Z3359⟩⟩,⟨⟨(R Z914 u90 90),(R Z5148 u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1942,Z6286,Z1942,Z1942⟩,⟨Z2671,Z7053,Z2671,Z2671⟩,⟨Z3633,Z7536,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7600,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5198 u87 87) u90 90) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,Z6418,Z1970,Z1970⟩,⟨Z2710,Z7078,Z2710,Z2710⟩⟩,⟨⟨Z225,(R Z4147 u103 103),Z7788,Z225⟩,⟨(R u96 Z1223 96),Z5419,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,Z6770,Z2194,Z2194⟩,⟨Z2892,Z7189,Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4417 u63 63) u127 127),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1439 96),Z5694,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6890,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u64 Z3071 64),Z7321,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4725 u63 63) u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1787,Z6009,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6980,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,Z7441,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,Z7658,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2003,Z6594,Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z7109,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4188 u63 63) u127 127),Z7824,(R u15 Z301 15)⟩,⟨(R Z1282 u90 90),(R (R Z5498 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2223,Z6790,Z2223,Z2223⟩,⟨(R u57 Z2926 57),Z7218,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4513 u103 103) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R (R Z5751 u63 63) u103 103) u127 127),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u109 Z2382 109),Z6909,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7363,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5074 u90 90),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1834 4),Z6114,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,Z7014,Z2601,Z2601⟩,⟨Z3547,Z7470,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3829,Z7685,(R u4 Z151 4)⟩,⟨Z1099,(R (R Z5317 u90 90) u106 106),Z1099,Z1099⟩,⟨Z2070,Z6726,Z2070,Z2070⟩,⟨(R u53 Z2760 53),Z7140,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4265 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1367,(R (R (R Z5541 u63 63) u103 103) u127 127),Z1367,Z1367⟩,⟨Z2244,Z6831,Z2244,Z2244⟩,⟨(R u57 Z2947 57),Z7258,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5801 u63 63) u127 127),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u64 Z2460 64),Z6928,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩,⟨⟨Z875,(R (R Z5114 u63 63) u127 127),Z875,Z875⟩,⟨(R u53 Z1883 53),Z6186,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2646,Z7039,Z2646,Z2646⟩,⟨Z3583,Z7499,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,Z7723,(R u68 Z170 68)⟩,⟨Z1135,(R (R Z5369 u90 90) u103 103),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6744,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2807 53),Z7165,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4356,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5585 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2287,Z6865,Z2287,Z2287⟩,⟨(R u57 Z3002 57),Z7287,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4681,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1718,(R (R Z5856 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2482,Z6950,Z2482,Z2482⟩,⟨Z3378,Z7419,Z3378,Z3378⟩⟩,⟨⟨Z935,(R (R (R Z5156 u63 63) u106 106) u127 127),Z935,Z935⟩,⟨Z1948,Z6306,Z1948,Z1948⟩,⟨Z2679,Z7059,Z2679,Z2679⟩,⟨Z3644,Z7553,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,Z7619,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z5212 u87 87) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z6450,Z1974,Z1974⟩,⟨Z2716,Z7086,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z248 14),(R Z4152 u106 106),Z7798,(R u14 Z248 14)⟩,⟨(R Z1231 u87 87),(R Z5444 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2207,Z6775,Z2207,Z2207⟩,⟨Z2901,Z7194,Z2901,Z2901⟩⟩,⟨⟨Z522,(R Z4473 u106 106),Z522,Z522⟩,⟨(R Z1470 u30 30),Z5698,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2359,Z6895,Z2359,Z2359⟩,⟨Z3087,Z7336,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4729 u63 63) u127 127),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1813 u103 103),Z6022,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6988,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3783,Z7664,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5273 u87 87) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2033,Z6654,Z2033,Z2033⟩,⟨(R u117 Z2745 117),Z7115,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4208 u87 87),Z7833,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1311 u30 30),(R (R Z5507 u63 63) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2232,Z6809,Z2232,Z2232⟩,⟨(R u121 Z2930 121),Z7224,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4537 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u94 (R (R Z1551 u78 78) u90 90) 94),(R Z5770 u106 106),(R u94 (R (R Z1551 u78 78) u90 90) 94),(R u94 (R (R Z1551 u78 78) u90 90) 94)⟩,⟨Z2406,Z6913,Z2406,Z2406⟩,⟨(R u64 Z3172 64),Z7367,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5081 u90 90),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),Z6134,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2607,Z7019,Z2607,Z2607⟩,⟨Z3563,Z7475,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,Z7702,(R u4 Z158 4)⟩,⟨(R u94 Z1104 94),(R (R Z5330 u90 90) u106 106),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2076,Z6731,Z2076,Z2076⟩,⟨(R u117 Z2780 117),Z7146,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4289 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1376,(R Z5548 u106 106),Z1376,Z1376⟩,⟨Z2253,Z6836,Z2253,Z2253⟩,⟨(R u57 Z2951 57),Z7262,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4596,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5810 u63 63) u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2464 64),Z6933,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3337,Z7400,Z3337,Z3337⟩⟩,⟨⟨Z887,Z5131,Z887,Z887⟩,⟨(R u117 Z1907 117),Z6217,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2660,Z7044,Z2660,Z2660⟩,⟨Z3591,Z7508,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,Z7769,(R u68 Z174 68)⟩,⟨Z1154,(R (R Z5377 u90 90) u106 106),Z1154,Z1154⟩,⟨Z2138,Z6749,Z2138,Z2138⟩,⟨(R u53 Z2819 53),Z7173,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4367 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,(R Z5661 u103 103),Z1409,Z1409⟩,⟨(R Z2292 u106 106),Z6874,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3015 57),Z7295,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4690 u63 63) u127 127),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1729,(R (R Z5865 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2489,Z6962,Z2489,Z2489⟩,⟨Z3422,Z7426,Z3422,Z3422⟩⟩,⟨⟨Z945,Z5173,Z945,Z945⟩,⟨Z1952,Z6334,Z1952,Z1952⟩,⟨Z2696,Z7064,Z2696,Z2696⟩,⟨Z3674,Z7573,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,Z7639,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5229 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z6486,Z1982,Z1982⟩,⟨(R u53 Z2722 53),Z7091,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z270,Z4167,Z7805,Z270⟩,⟨(R u57 Z1244 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,Z6781,Z2213,Z2213⟩,⟨Z2908,Z7198,Z2908,Z2908⟩⟩,⟨⟨(R Z540 u79 79),Z4489,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u94 Z1474 94),(R (R Z5706 u63 63) u127 127),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u14 Z2363 14),Z6899,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3094,Z7340,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z722 15),(R Z5059 u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1817 u103 103),Z6042,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2581,Z7004,Z2581,Z2581⟩,⟨Z3530,Z7461,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,Z7671,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5296 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2044,Z6702,Z2044,Z2044⟩,⟨(R (R u117 Z2752 117) u125 125),Z7122,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4232 u87 87),Z7840,(R u4 Z339 4)⟩,⟨Z1341,Z5525,Z1341,Z1341⟩,⟨Z2236,Z6820,Z2236,Z2236⟩,⟨(R u121 Z2936 121),Z7235,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4549 u63 63) u103 103) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1567 15),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u109 Z2428 109),Z6919,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7379,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z5088,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z6151,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2611,Z7025,Z2611,Z2611⟩,⟨Z3569,Z7480,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,Z7708,(R u68 Z162 68)⟩,⟨Z1114,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨(R Z2080 u103 103),Z6735,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2784 117),Z7154,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4305 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1381,Z5566,Z1381,Z1381⟩,⟨Z2267,Z6851,Z2267,Z2267⟩,⟨(R u57 Z2955 57),Z7268,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4620 u63 63) u127 127),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u65 Z1692 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2469,Z6938,Z2469,Z2469⟩,⟨Z3352,Z7406,Z3352,Z3352⟩⟩,⟨⟨Z897,(R (R Z5138 u103 103) u106 106),Z897,Z897⟩,⟨Z1929,Z6238,Z1929,Z1929⟩,⟨Z2666,Z7048,Z2666,Z2666⟩,⟨Z3596,Z7531,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3892,Z7774,(R u65 Z206 65)⟩,⟨Z1195,(R Z5399 u90 90),Z1195,Z1195⟩,⟨Z2154,Z6758,Z2154,Z2154⟩,⟨Z2859,Z7179,Z2859,Z2859⟩⟩,⟨⟨Z440,(R Z4384 u106 106),Z440,Z440⟩,⟨(R Z1419 u32 32),(R (R (R Z5671 u63 63) u106 106) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u109 Z2323 109),Z6879,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u121 Z3039 121),Z7300,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4706 u63 63) u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1750,(R (R Z5871 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2498,Z6967,Z2498,Z2498⟩,⟨Z3455,Z7430,Z3455,Z3455⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5186 u63 63) u127 127),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1961,Z6358,Z1961,Z1961⟩,⟨Z2700,Z7069,Z2700,Z2700⟩,⟨Z3684,Z7579,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37612 ok37612)
