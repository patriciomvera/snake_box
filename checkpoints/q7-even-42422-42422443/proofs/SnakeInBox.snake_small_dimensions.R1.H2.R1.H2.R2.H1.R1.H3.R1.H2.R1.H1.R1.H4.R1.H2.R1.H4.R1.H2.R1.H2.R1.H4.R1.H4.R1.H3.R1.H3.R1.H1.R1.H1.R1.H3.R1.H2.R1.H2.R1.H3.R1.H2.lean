import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s19950 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123154362794036) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 9298113888429124780108) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 1153049057351761932) (lf 1679437) (lf 1679437)) (lf 7584211023)) (node (node (lf 11476885643) (lf 1144001175227154462) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1144030862041350228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 1153018271696814102) (lf 1744981) (lf 1744981)) (lf 139654554501334)) (node (node (lf 954846693886673028) (lf 95665028546606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 1022435872199081998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794701) (lf 1153035865627951152) (lf 794701) (lf 794701)) (lf 3440925)) (node (node (lf 34636831121435) (lf 139646433427508) (lf 34636831121435) (lf 34636831121435)) (node (lf 13624713411) (lf 140752723427366) (lf 13624713411) (lf 13624713411)) (lf 135805189808295) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 116556286296071) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1026932872743518284) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 1153009475066789902) (lf 1695823) (lf 1695823)) (lf 13577312605488510992464)) (node (node (lf 81604190059559036492267526) (lf 94565516607532) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 123152819290202) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 7674638252865355120666) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606975676)) (node (node (lf 2214797333) (lf 8053506100) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1022401787874983958) (lf 4094124077) (lf 4094124077)) (lf 17114456223) (lf 3309873)) (node (node (lf 10805829775) (lf 1026937269984591926) (lf 10805829775) (lf 10805829775)) (node (lf 8412670170696942895236) (lf 1022431477776384068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500738601) (lf 3482023))) (node (node (node (lf 1368199) (lf 126451891093509) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 9298122896727891165262) (lf 3959775243) (lf 3959775243)) (node (lf 13893165199) (lf 6936669407425293664276) (lf 13893165199) (lf 13893165199)) (lf 2023635)) (node (node (lf 5435957261) (lf 1026915281094344748) (lf 5435957261) (lf 5435957261)) (node (lf 97318323159184) (lf 1035951067651424352) (lf 97318323159184) (lf 97318323159184)) (node (lf 135804116066455) (lf 7305703374689027883040) (lf 135804116066455) (lf 135804116066455)) (lf 17249059040)) (node (node (lf 6107389979) (lf 112158239719476) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 1022424877887946778) (lf 1564735) (lf 1564735)) (lf 123709622460577) (lf 3522881)) (node (node (lf 270353) (lf 126451354222646) (lf 270353) (lf 270353)) (node (lf 8486466157489772093574) (lf 1152999579327774732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 109412288176133264657432618) (lf 3408255))) (node (node (node (lf 1253509) (lf 86869472100382) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 9371909876321398472788) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 1153025968144105492) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 7852433461)) (node (node (lf 1812127763) (lf 7896125293534955274286) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 1022407284762116108) (lf 3691307031) (lf 3691307031)) (node (lf 1008925627905540248) (lf 8560081973902582349860) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260681)) (node (node (lf 221197) (lf 117655797940276) (lf 221197) (lf 221197)) (node (lf 105015911243935) (lf 1044959918857977888) (lf 105015911243935) (lf 105015911243935)) (lf 107598678076771388835266596) (lf 3244369)) (node (node (lf 55528894341157) (lf 1035930176930496570) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 6936696424625011425292) (lf 15638012103) (lf 15638012103)) (lf 7584194661) (lf 954849991481524254)))) (node (node (node (node (lf 286739) (lf 8053489671) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 963882478497087564) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167947789) (lf 5903633721598635327502) (lf 5167947789) (lf 5167947789)) (lf 8523735087)) (node (node (lf 5167521805) (lf 1035914783767707678) (lf 5167521805) (lf 5167521805)) (node (lf 91277957943849737030778894) (lf 1144031961552732246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704818709) (lf 8560145016600784257046) (lf 5704818709) (lf 5704818709)) (lf 1040507)) (node (node (lf 47832447049751) (lf 1026916380069101614) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029098) (lf 1022399588717477908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024085) (lf 1153029269363392572) (lf 1024085) (lf 1024085)) (lf 3195173)) (node (node (lf 17044242358287) (lf 1026922976333217846) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 1022435874480783408) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 3408231))) (node (node (node (lf 565253) (lf 1135024762163740677) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 112158240014412) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551566) (lf 7674638246268285353998) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 958515)) (node (node (lf 6420178585566483398790) (lf 927836086473244716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 1135032458745249882) (lf 3288719377) (lf 3288719377)) (node (lf 12618104419557713788998) (lf 7674701303260138422298) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1720444884832141422)) (node (node (lf 729113) (lf 954865381221548084) (lf 729113) (lf 729113)) (node (lf 8389107765) (lf 1022413882503069718) (lf 8389107765) (lf 8389107765)) (lf 1843297) (lf 3178809)) (node (node (lf 105014032031887) (lf 117653784674358) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834057990211) (lf 1022431477910601798) (lf 47834057990211) (lf 47834057990211)) (lf 128108541542568) (lf 3539315))) (node (node (node (lf 335879) (lf 7822194193255813709854) (lf 335879) (lf 335879)) (node (lf 11745452171) (lf 8412724217184495861838) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 1153006176934510612) (lf 62127843434573) (lf 62127843434573)) (lf 1859795)) (node (node (lf 9731956877) (lf 837765192095268910) (lf 9731956877) (lf 9731956877)) (node (lf 3557187619) (lf 9298194966416557129828) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 1153018272367902752) (lf 66526963769431) (lf 66526963769431)) (lf 3195139)) (node (node (lf 837756402512576650) (lf 113255738097716) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 1044959918455324698) (lf 8523341883) (lf 8523341883)) (lf 1859683) (lf 3227973)) (node (node (lf 123156108132504) (lf 138546787582006) (lf 123156108132504) (lf 123156108132504)) (node (lf 5436416071) (lf 6936642381429482881036) (lf 5436416071) (lf 5436416071)) (lf 1941707) (lf 3539327))) (node (node (node (lf 1384601) (lf 7600977379558972555294) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 116556286345300) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 1153049057888632852) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023543)) (node (node (lf 14161191059) (lf 7822347324439237607470) (lf 14161191059) (lf 14161191059)) (node (lf 3691421737) (lf 1022424876948422668) (lf 3691421737) (lf 3691421737)) (node (lf 6510305357) (lf 1153049058962374692) (lf 6510305357) (lf 6510305357)) (lf 3211535)) (node (node (lf 270357) (lf 8053801012) (lf 270357) (lf 270357)) (node (lf 1144019321196232862) (lf 1022420480512458788) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9003074085041039229124) (lf 3211609)) (node (node (lf 125905692565667) (lf 9372080998813587701818) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 8560009903114404757516) (lf 14564335817) (lf 14564335817)) (lf 8389501029) (lf 1035914784774340638)))) (node (node (node (node (lf 1138823) (lf 927853682484691020) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 112158239834188) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 5903651735997144842254) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023)) (node (node (lf 774698310208405636) (lf 7600842279266732589100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 9298185951520720978006) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704738771141) (lf 7010483408616565243930) (lf 134704738771141) (lf 134704738771141)) (lf 2089211)) (node (node (lf 711652314142883974) (lf 1144009971320356910) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227823600260169882) (lf 1022413882368851988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603735) (lf 1153049060572987452) (lf 17114603735) (lf 17114603735)) (lf 3227943)) (node (node (lf 88521357615255) (lf 954875276826345526) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943860034904068) (lf 1022424880169648188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500755045) (lf 3359083))) (node (node (node (lf 1613957) (lf 138547525812314) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 954876378753957966) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1153029266276384782) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 7600842271574514024582) (lf 94566053494828) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703081) (lf 138546787582042) (lf 7583703081) (lf 7583703081)) (node (lf 14564384967) (lf 1153035864151556122) (lf 14564384967) (lf 14564384967)) (lf 14093884496544902529086)) (node (node (lf 10805780629) (lf 102262098051124) (lf 10805780629) (lf 10805780629)) (node (lf 4094074925) (lf 1022435872735952918) (lf 4094074925) (lf 4094074925)) (lf 53332287299617) (lf 3440955)) (node (node (lf 10671546511) (lf 125351037190198) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 1022435876628267088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108407095464) (lf 3449251))) (node (node (node (lf 598033) (lf 837756396002246686) (lf 598033) (lf 598033)) (node (lf 26941055131685) (lf 1144027563506466894) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 7231844334202947633172) (lf 62128917192781) (lf 62128917192781)) (lf 2007157)) (node (node (lf 10805715085) (lf 95663551840302) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1135033558257041510) (lf 12550824083) (lf 12550824083)) (node (lf 103972048106303450790821912) (lf 7674701306558673305632) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3449251)) (node (node (lf 102264984453258) (lf 116554273030196) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341871) (lf 1022408385615937568) (lf 8523341871) (lf 8523341871)) (lf 1876195) (lf 3211591)) (node (node (lf 2617548835) (lf 927843785873408058) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1153002877862707212) (lf 5973286981) (lf 5973286981)) (lf 1958091) (lf 126452897726469))) (node (node (node (lf 1812062219) (lf 7896134291938117009438) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 8486529211176512684116) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 7674539171474529533974) (lf 6107619411) (lf 6107619411)) (lf 8523800663)) (node (node (lf 12013756563) (lf 7896161322331974303790) (lf 12013756563) (lf 12013756563)) (node (lf 991285) (lf 1044959917515800588) (lf 991285) (lf 991285)) (node (lf 8389353557) (lf 1153024869840420902) (lf 8389353557) (lf 8389353557)) (lf 3277077)) (node (node (lf 4093812749) (lf 123153356161076) (lf 4093812749) (lf 4093812749)) (node (lf 516129) (lf 1022435873675477028) (lf 516129) (lf 516129)) (lf 9003074083391570215076) (lf 3359067)) (node (node (lf 1026913085091496068) (lf 9298086866831360507980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 7674638245168773726220) (lf 5302231115) (lf 5302231115)) (lf 15906676941) (lf 1144001175697211422)))) (node (node (node (node (lf 1597579) (lf 112159246712908) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1008918474234003532) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 6493974567954688507918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712428351662)) (node (node (lf 918828891648401540) (lf 94561624293420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 1144031961552912470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109380) (lf 7969714100451206758426) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141304224719037)) (node (node (lf 1677910037) (lf 6040240180) (lf 1677910037) (lf 1677910037)) (node (lf 499771) (lf 1022431474555158548) (lf 499771) (lf 499771)) (lf 17114603679) (lf 3457325)) (node (node (lf 88521357582479) (lf 112158239719478) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840344261) (lf 1022424880303865918) (lf 125907840344261) (lf 125907840344261)) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 319495) (lf 125352379449349) (lf 319495) (lf 319495)) (node (lf 3154468899) (lf 8412679181188222074958) (lf 3154468899) (lf 3154468899)) (node (lf 14027448463) (lf 1153049057485979662) (lf 14027448463) (lf 14027448463)) (lf 2007267)) (node (node (lf 3288473615) (lf 954857687056285740) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 1026943867859796064) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134471) (lf 6493992592248802672672) (lf 14430134471) (lf 14430134471)) (lf 9445881521099734106302)) (node (node (lf 3959676955) (lf 112156226453556) (lf 3959676955) (lf 3959676955)) (node (lf 12685099180) (lf 1022405086678351898) (lf 12685099180) (lf 12685099180)) (lf 17248821457) (lf 3350935)) (node (node (lf 1318945) (lf 139646433181750) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 140752723837016) (lf 127008023109831) (lf 127008023109831)) (lf 909387) (lf 3391869))) (node (node (node (lf 1253511) (lf 918821190502891550) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 8486466160781729382484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573325) (lf 6936768486617095995412) (lf 123709085573325) (lf 123709085573325)) (lf 8121131061)) (node (node (lf 14027071633) (lf 95663551856686) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 1022398488668962828) (lf 3557072917) (lf 3557072917)) (node (lf 119311441764553) (lf 7674728328156437577760) (lf 119311441764553) (lf 119311441764553)) (lf 3383707)) (node (node (lf 270363) (lf 1135023662652096564) (lf 270363) (lf 270363)) (node (lf 69823216705567) (lf 1022424878290599968) (lf 69823216705567) (lf 69823216705567)) (lf 1876069) (lf 3457359)) (node (node (lf 12013854883) (lf 102262098313274) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 6936669403027247153164) (lf 7047159881) (lf 7047159881)) (lf 2056395) (lf 86870478733342))) (node (node (node (lf 13624254603) (lf 9298113863140357341214) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1035944470581657684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 7010483406417541988374) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 5704687637) (lf 954858786567913518) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1024091) (lf 7969849220534656024624) (lf 1024091) (lf 1024091)) (lf 3227927)) (node (node (lf 10478020867438598586380) (lf 126451891093556) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 1441185969645944864) (lf 1022425978204897318) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 108203214782563847118798886) (lf 3490139)) (node (node (lf 88858040197222780681601030) (lf 8412670172889455689804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 7231979437793722482700) (lf 13758980291) (lf 13758980291)) (lf 15906480301) (lf 116553870114821))))) (node (node (node (node (node (lf 155659) (lf 125351036878855) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 9371900864724097204300) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 5903624714399380570126) (lf 44535388921869) (lf 44535388921869)) (lf 7584210991)) (node (node (lf 13624369291) (lf 8486529181489698734110) (lf 13624369291) (lf 13624369291)) (node (lf 91277957880799342247591950) (lf 1026938369496268886) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5973385285) (lf 7674692293861860409366) (lf 5973385285) (lf 5973385285)) (lf 8121032793)) (node (node (lf 116558232961156) (lf 95665565417518) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559987) (lf 1044959917650018318) (lf 105016045559987) (lf 105016045559987)) (node (lf 1024097) (lf 1153040263674527792) (lf 1024097) (lf 1024097)) (lf 3473693)) (node (node (lf 18144022421519) (lf 918836583665713206) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 1022424879364341808) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394310) (lf 3375461))) (node (node (node (lf 106501) (lf 1026938369496236039) (lf 106501) (lf 106501)) (node (lf 860201) (lf 1026932873280389196) (lf 860201) (lf 860201)) (node (lf 44535523106831) (lf 1153011674090078222) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992432)) (node (node (lf 81605370651179753903570950) (lf 94566053478444) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 123153356161114) (lf 1450033) (lf 1450033)) (node (lf 1098997070629994644) (lf 7969786158045244817434) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1153060609606910140)) (node (node (lf 204821) (lf 138546787041332) (lf 204821) (lf 204821)) (node (lf 68723570860077) (lf 1022405086409916438) (lf 68723570860077) (lf 68723570860077)) (lf 139653010866382) (lf 3424565)) (node (node (lf 12819112095) (lf 1035944469373550646) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 1022435875822960708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751456828358694338600) (lf 3391859))) (node (node (node (lf 1630343) (lf 126452897874022) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 113257214591054) (lf 11745468587) (lf 11745468587)) (node (lf 16040714383) (lf 7010456383720266088468) (lf 16040714383) (lf 16040714383)) (lf 2023603)) (node (node (lf 3288604689) (lf 1035922479812231212) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 123153356292192) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 7674638256163890004000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249042656)) (node (node (lf 50031738740763) (lf 1144026463994478644) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 1022425977399590938) (lf 4228341815) (lf 4228341815)) (lf 141302345441441) (lf 3547567)) (node (node (lf 794657) (lf 126451891093558) (lf 794657) (lf 794657)) (node (lf 8486466157489704943750) (lf 5682263784414951669772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958125) (lf 3441023))) (node (node (node (lf 1253521) (lf 8412553054010376405022) (lf 1253521) (lf 1253521)) (node (lf 103915460059277) (lf 1008922871206723668) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 1153029266679037972) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980549861)) (node (node (lf 10134659219) (lf 918829987535618094) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1022408384273760268) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627771322520) (lf 1153018272636338212) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293449)) (node (node (lf 499739) (lf 1144031961552699444) (lf 499739) (lf 499739)) (node (lf 140200551866543) (lf 140752723378208) (lf 140200551866543) (lf 140200551866543)) (lf 130307766132933) (lf 3342673)) (node (node (lf 88253503491431971867082756) (lf 102262635364410) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 7010483400919983849484) (lf 14027399365) (lf 14027399365)) (lf 8389533805) (lf 963857190736281630)))) (node (node (node (node (lf 548883) (lf 9060679732) (lf 548883) (lf 548883)) (node (lf 1035923583082487942) (lf 1008918473160212556) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082829) (lf 6936651389728249266190) (lf 114912724082829) (lf 114912724082829)) (lf 7449731119)) (node (node (lf 5167751181) (lf 1144001175227400222) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510351) (lf 1008923972329013334) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311307530437) (lf 1153035863883120662) (lf 119311307530437) (lf 119311307530437)) (lf 1007707)) (node (node (lf 84022336846697872777953286) (lf 1026916380605972526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029082) (lf 1022401787740766228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1024077) (lf 1153030368875036732) (lf 1024077) (lf 1024077)) (lf 3309861)) (node (node (lf 34636696870935) (lf 102262098051126) (lf 34636696870935) (lf 34636696870935)) (node (lf 55531042021443) (lf 1044959919931719728) (lf 55531042021443) (lf 55531042021443)) (lf 9076870067985174806694) (lf 3424615))) (node (node (node (lf 1155205) (lf 123154362794074) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 1135019264605880396) (lf 11879653541) (lf 11879653541)) (node (lf 12322920480632667160590) (lf 1153018271159943182) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 974947)) (node (node (lf 7600770206283894702214) (lf 963864884029079596) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 126451891093594) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419557713788950) (lf 8560145018799807512602) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 963872580610506804) (lf 10268893333) (lf 10268893333)) (node (lf 499757) (lf 1022424877619511318) (lf 499757) (lf 499757)) (lf 6510288977) (lf 3309881)) (node (node (lf 10671579279) (lf 117655797940278) (lf 10671579279) (lf 10671579279)) (node (lf 56630687948871) (lf 1022435875957178438) (lf 56630687948871) (lf 56630687948871)) (lf 1049465172316979368) (lf 3252619))) (node (node (node (lf 598023) (lf 783713200205316126) (lf 598023) (lf 598023)) (node (lf 12550758563) (lf 9371954909019137376334) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434569) (lf 6493974571253223391252) (lf 62127843434569) (lf 62127843434569)) (lf 1859763)) (node (node (lf 10805715087) (lf 927837185984856110) (lf 10805715087) (lf 10805715087)) (node (lf 3557187603) (lf 1135032458745348196) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 7010609512704666730528) (lf 66526963769429) (lf 66526963769429)) (lf 3219847)) (node (node (lf 86871821664394) (lf 113257214492724) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228309039) (lf 140752723329050) (lf 4228309039) (lf 4228309039)) (lf 827491) (lf 3260741)) (node (node (lf 123156108132496) (lf 139646433427510) (lf 123156108132496) (lf 123156108132496)) (node (lf 5973286983) (lf 7010429357724455305228) (lf 5973286983) (lf 5973286983)) (lf 1941675) (lf 86870478536709))) (node (node (node (lf 1646745) (lf 7822338308443889827870) (lf 1646745) (lf 1646745)) (node (lf 130304812916909) (lf 1135023662652145748) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728595) (lf 5903651740395191353366) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 10403111059) (lf 927837188266770478) (lf 10403111059) (lf 10403111059)) (node (lf 8120623157) (lf 1022425976460066828) (lf 8120623157) (lf 8120623157)) (node (lf 8389402715) (lf 7305703377987562766374) (lf 8389402715) (lf 8389402715)) (lf 3244303)) (node (node (lf 4093911053) (lf 138546787336244) (lf 4093911053) (lf 4093911053)) (node (lf 139650795946142) (lf 1022424878559035428) (lf 139650795946142) (lf 139650795946142)) (lf 9003074085041039229092) (lf 3227993)) (node (node (lf 125905692598437) (lf 927853679464792140) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638077641) (lf 1153009474932572172) (lf 15638077641) (lf 15638077641)) (lf 7315693613) (lf 86870479208478)))) (node (node (node (node (lf 1204359) (lf 963882479503720524) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1135019264605634636) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 6493947546356924235790) (lf 130306155323533) (lf 130306155323533)) (lf 17114718415)) (node (node (lf 918813498284261508) (lf 7895990184446622285868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 1035945570093285462) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307415701) (lf 7231844337501482516506) (lf 119311307415701) (lf 119311307415701)) (lf 2056379)) (node (node (lf 7895918115861830975622) (lf 1144009971320422446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1022420479438716948) (lf 1548349) (lf 1548349)) (node (lf 15101255839) (lf 1153040265016705092) (lf 15101255839) (lf 15101255839)) (lf 3260711)) (node (node (lf 88521357615247) (lf 963882476215304246) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747289283) (lf 1022425979681292348) (lf 117111747289283) (lf 117111747289283)) (lf 57731273498665) (lf 3391851))) (node (node (node (lf 1105927) (lf 1135030260460388448) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 9371900865823608832078) (lf 3154485291) (lf 3154485291)) (node (lf 131405666967751) (lf 1153030365788028942) (lf 131405666967751) (lf 131405666967751)) (lf 679987)) (node (node (lf 1187857) (lf 918828889500385324) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 139646433427546) (lf 7583703057) (lf 7583703057)) (node (lf 16577667287) (lf 8560262112390119358490) (lf 16577667287) (lf 16577667287)) (lf 17249067247)) (node (node (lf 14563877013) (lf 102262634922036) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 1044959918186889238) (lf 68723570810925) (lf 68723570810925)) (lf 15101272273) (lf 3473723)) (node (node (lf 12819095703) (lf 7516930102) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 1044959922079203408) (lf 127007486189767) (lf 127007486189767)) (lf 909421) (lf 3187075))) (node (node (node (lf 598057) (lf 954849988058710046) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 9372081009808703979598) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 7674566191972782178324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389599349)) (node (node (lf 11879456909) (lf 95665565106222) (lf 11879456909) (lf 11879456909)) (node (lf 3557187621) (lf 138546787582064) (lf 3557187621) (lf 3557187621)) (node (lf 103972048137830297584074776) (lf 7969849211738563002400) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3482023)) (node (node (lf 2214813717) (lf 1026937269984591924) (lf 2214813717) (lf 2214813717)) (node (lf 8523341855) (lf 1022413883174158368) (lf 8523341855) (lf 8523341855)) (lf 1892579) (lf 3260743)) (node (node (lf 11208532131) (lf 954865383637680186) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1153003977374351372) (lf 7047028805) (lf 7047028805)) (lf 1958059) (lf 9060614149))) (node (node (node (lf 9597722763) (lf 8265069173412979130398) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1026937270790029396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 8559982887014198624278) (lf 5839151171) (lf 5839151171)) (lf 8523800631)) (node (node (lf 14161240211) (lf 954858784554647598) (lf 14161240211) (lf 14161240211)) (node (lf 991257) (lf 140752723214348) (lf 991257) (lf 991257)) (node (lf 745557) (lf 7674737338654227218470) (lf 745557) (lf 745557)) (lf 3293461)) (node (node (lf 172045) (lf 125351842578484) (lf 172045) (lf 172045)) (node (lf 499761) (lf 1044959919126413348) (lf 499761) (lf 499761)) (lf 1892455) (lf 3391835)) (node (node (lf 1026915284114751620) (lf 9371873843126332932172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107537483) (lf 1153018271025725452) (lf 6107537483) (lf 6107537483)) (lf 15906676909) (lf 1144001175831429150)))) (node (node (node (node (lf 1335443) (lf 963883579015348302) (lf 1335443) (lf 1335443)) (node (lf 335909) (lf 9298167931624653324364) (lf 335909) (lf 335909)) (node (lf 1062963875027697804) (lf 7010483402019495477262) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 62129722695761)) (node (node (lf 1171471) (lf 918828887084269612) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1144031961552978006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 972894631594852500) (lf 8560009910810986151962) (lf 972894631594852500) (lf 972894631594852500)) (lf 141304224653501)) (node (node (lf 2214797335) (lf 123151745204276) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 1022435872601735188) (lf 33539064504365) (lf 33539064504365)) (lf 17114521807) (lf 3408175)) (node (node (lf 105014166282391) (lf 113255738097718) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377247941) (lf 1044959920871243838) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642341) (lf 3408241))) (node (node (node (lf 581639) (lf 125352379449351) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 8486466157483194499150) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 5903633724897170210836) (lf 131405666967695) (lf 131405666967695)) (lf 2007251)) (node (node (lf 5435957263) (lf 963864884297777196) (lf 5435957263) (lf 5435957263)) (node (lf 97318457409704) (lf 1026943868396666976) (lf 97318457409704) (lf 97318457409704)) (node (lf 118211661586583) (lf 6936723457217891975200) (lf 118211661586583) (lf 118211661586583)) (lf 141304359002337)) (node (node (lf 6107160603) (lf 1026932871938015284) (lf 6107160603) (lf 6107160603)) (node (lf 16912982202) (lf 1022407285701640218) (lf 16912982202) (lf 16912982202)) (lf 15101206689) (lf 3375425)) (node (node (lf 270367) (lf 123153356161078) (lf 270367) (lf 270367)) (node (lf 7896134315035445444742) (lf 140753059471464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 909355) (lf 3416479))) (node (node (node (lf 1384583) (lf 954849988058726430) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 963886876006727764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858316945) (lf 7010555462912068419604) (lf 114912858316945) (lf 114912858316945)) (lf 8389566565)) (node (node (lf 14027202705) (lf 837765196256067630) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 1022399588180606988) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441764505) (lf 1153035864554209312) (lf 119311441764505) (lf 119311441764505)) (lf 3178761)) (node (node (lf 1812111373) (lf 1144030862041055284) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672815) (lf 1022425977802244128) (lf 69823216672815) (lf 69823216672815)) (lf 57731139018789) (lf 3490127)) (node (node (lf 8338730055520019054755) (lf 102262635184186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 8559982881516640485388) (lf 13490512069) (lf 13490512069)) (lf 1663147) (lf 837756401169678366))) (node (node (node (lf 10403045515) (lf 8265105202209998159902) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 116556286525524) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7674566193072293806102) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 83418980840614172431630340) (lf 9371900848231422787630) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 1022413881966198798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402709) (lf 1153025970023153712) (lf 8389402709) (lf 8389402709)) (lf 3277079)) (node (node (lf 1302559) (lf 8053981236) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1022431475763118118) (lf 1597507) (lf 1597507)) (lf 108203214782563297027211302) (lf 3539291)) (node (node (lf 88859811084653856798556166) (lf 8486457149184428113996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1153025967607234572) (lf 13758980235) (lf 13758980235)) (lf 1957999) (lf 116553870114823))))) (node (node (node (node (node (lf 286731) (lf 8053489669) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 963882476483821644) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436448837) (lf 1153002877996924942) (lf 5436448837) (lf 5436448837)) (lf 7449927759)) (node (node (lf 7453250302387237781643) (lf 1026907584512950302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 117655797973078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973385237) (lf 1153024868766679062) (lf 5973385237) (lf 5973385237)) (lf 13872496543863466164312)) (node (node (lf 116558434312324) (lf 1144009971320176686) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559963) (lf 140752723230734) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389304397) (lf 1153049059767681072) (lf 8389304397) (lf 8389304397)) (lf 3490077)) (node (node (lf 34636831121431) (lf 954865381221548086) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161600707) (lf 1022425978875985968) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394278) (lf 3391845))) (node (node (node (lf 172037) (lf 1026938371845161046) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 1035940071998275660) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 6494001589552452780046) (lf 43435743043599) (lf 43435743043599)) (lf 13577312605488510795824)) (node (node (lf 81605370723245044590043142) (lf 1144008871808237612) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288719405) (lf 1135030259721961562) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 1153018271965249562) (lf 1761367) (lf 1761367)) (lf 1139548161054703804)) (node (node (lf 270361) (lf 139646432886836) (lf 270361) (lf 270361)) (node (lf 8389107771) (lf 1022407285433204758) (lf 8389107771) (lf 8389107771)) (lf 139653010800798) (lf 3522869)) (node (node (lf 105014032031895) (lf 116556286296118) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412670172896167501956) (lf 1044959921273897028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 128108608659625) (lf 3424627))) (node (node (node (lf 139271) (lf 1135033558995271782) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 113257751461966) (lf 12550774955) (lf 12550774955)) (node (lf 8781587041621250719886) (lf 7674539170375017906196) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056419)) (node (node (lf 5436088337) (lf 1035922480349102124) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1144037459111116896) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 7969786161343779700768) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 102815008776339) (lf 954876376337989684) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 1022431474957811738) (lf 4228341807) (lf 4228341807)) (lf 141302345375905) (lf 3178821)) (node (node (lf 88521290481808) (lf 1144040757645852726) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 5903624713299868942348) (lf 1646665) (lf 1646665)) (lf 1941731) (lf 3473791))) (node (node (node (lf 1384593) (lf 837756400163045406) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 1026937269984641108) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 1153035863748902932) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980549845)) (node (node (lf 10403094675) (lf 918829989012013102) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1022413881831981068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388194831515674) (lf 1153024869706203172) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326217)) (node (node (lf 2214764557) (lf 125351037190196) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866527) (lf 140754333990944) (lf 140200551866527) (lf 140200551866527)) (lf 128108474179749) (lf 3424599)) (node (node (lf 88255274378863047984037892) (lf 1135009369001230394) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 7231844329804901122060) (lf 14564270277) (lf 14564270277)) (lf 7584194637) (lf 86870479028254)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926462006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1026932871938129996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 7010438366023221690382) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439)) (node (node (lf 112711552835723) (lf 783720896652492844) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155303) (lf 8486529212276024311894) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311307530389) (lf 6493974574551758274586) (lf 119311307530389) (lf 119311307530389)) (lf 1007675)) (node (node (lf 84023517438318590189256710) (lf 1035923579323858990) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150619963546) (lf 1022405086275698708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438240485452) (lf 1153035866433257532) (lf 12839492374438240485452) (lf 12839492374438240485452)) (lf 3162407)) (node (node (lf 34636696870927) (lf 102262634922038) (lf 34636696870927) (lf 34636696870927)) (node (lf 55531042086981) (lf 140752723509296) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3457383))) (node (node (node (lf 1220741) (lf 8053800965) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 1144026463994839116) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 1153024868229808142) (lf 114912858300615) (lf 114912858300615)) (lf 974931)) (node (node (lf 7600842263877932630150) (lf 94564040228908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 8053981274) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419007622332438) (lf 8560181047596826542106) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1720444884832141374)) (node (node (lf 10805780631) (lf 102260621656116) (lf 10805780631) (lf 10805780631)) (node (lf 8389107757) (lf 1022425977131155478) (lf 8389107757) (lf 8389107757)) (lf 6510288929) (lf 3359035)) (node (node (lf 12819095707) (lf 1135024762163740726) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1044959921408114758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1049465172316979368) (lf 3375481))) (node (node (node (lf 204817) (lf 6862972508620426952734) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 9371981930616901648462) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 6936696429023057936404) (lf 62128917192783) (lf 62128917192783)) (lf 1728691)) (node (node (lf 11879456911) (lf 954858784151732270) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 1135032458745413732) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 1153024869437767712) (lf 66526426865737) (lf 66526426865737)) (lf 3326211)) (node (node (lf 102265185853586) (lf 113257751363636) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341879) (lf 140754333941786) (lf 8523341879) (lf 8523341879)) (lf 843875) (lf 3342661)) (node (node (lf 1008894837821472912) (lf 1144052852273938486) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047028807) (lf 7674512144379207122956) (lf 7047028807) (lf 7047028807)) (lf 1958115) (lf 113258757996549))) (node (node (node (lf 1646761) (lf 918821191442595870) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 1144030862041104468) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 6493947550754970746902) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 12013723795) (lf 927837188803641390) (lf 12013723795) (lf 12013723795)) (node (lf 450585) (lf 1022431474018287628) (lf 450585) (lf 450585)) (node (lf 794715) (lf 8560081975002093977638) (lf 794715) (lf 794715)) (lf 3260687)) (node (node (lf 270349) (lf 139646433181748) (lf 270349) (lf 270349)) (node (lf 516157) (lf 1022425978070679588) (lf 516157) (lf 516157)) (lf 8707908163813707907236) (lf 3277145)) (node (node (lf 774711505958748292) (lf 8412643151291691417676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638143177) (lf 6936768482219049484300) (lf 15638143177) (lf 15638143177)) (lf 8389500973) (lf 86870479274014)))) (node (node (node (node (lf 1204363) (lf 1026932874287022156) (lf 1204363) (lf 1204363)) (node (lf 335911) (lf 1144026463994593356) (lf 335911) (lf 335911)) (node (lf 1062963875027697860) (lf 7010456380421731205134) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17114718383)) (node (node (lf 7527046280383705464964) (lf 783720899202629676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 9298194958719975735382) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771093) (lf 7305631313796454940698) (lf 134704738771093) (lf 134704738771093)) (lf 2072701)) (node (node (lf 963853893275631750) (lf 102258474139700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124085) (lf 1022424877485293588) (lf 4094124085) (lf 4094124085)) (lf 17114603727) (lf 3309863)) (node (node (lf 105014166282395) (lf 112156226453558) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840311491) (lf 1022431477239513148) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642343) (lf 3457387))) (node (node (node (lf 122887) (lf 1035953267681312868) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 963883575995449422) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 1153035863346249742) (lf 114912858267791) (lf 114912858267791)) (lf 111830139851395718072385586)) (node (node (lf 1140973581) (lf 927836087278747692) (lf 1140973581) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 1144052852273938522) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384919) (lf 1153040262198132762) (lf 14564384919) (lf 14564384919)) (lf 141304358887615)) (node (node (lf 14563942553) (lf 1144016568389681204) (lf 14563942553) (lf 14563942553)) (node (lf 8389107757) (lf 140752723296278) (lf 8389107757) (lf 8389107757)) (lf 17248821465) (lf 3506491)) (node (node (lf 12819095695) (lf 8053801014) (lf 12819095695) (lf 12819095695)) (node (lf 127008023060679) (lf 140752723771472) (lf 127008023060679) (lf 127008023060679)) (lf 892971) (lf 3219847))) (node (node (node (lf 79791760605869320014184452) (lf 86867458818078) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 963886874530332756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 8560009907512451268628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121131109)) (node (node (lf 14026940557) (lf 1144009971319865390) (lf 14026940557) (lf 14026940557)) (node (lf 4094074917) (lf 139646433427568) (lf 4094074917) (lf 4094074917)) (node (lf 103972048137830297449857048) (lf 8560145022098342395936) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3514795)) (node (node (lf 2214813709) (lf 116555749425204) (lf 2214813709) (lf 2214813709)) (node (lf 69823216705591) (lf 1022420480244023328) (lf 69823216705591) (lf 69823216705591)) (lf 1859779) (lf 3342663)) (node (node (lf 12013838499) (lf 963872582892437562) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 5903651734897633214476) (lf 5973352521) (lf 5973352521)) (lf 1859787) (lf 8926461959))) (node (node (node (lf 10403029131) (lf 954849988461625374) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 1026937271326900308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 1153006177068728342) (lf 14430150867) (lf 14430150867)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 8412670156396781273134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308763640348606488) (lf 1022399588314824718) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 8389353549) (lf 1153024870511509552) (lf 8389353549) (lf 8389353549)) (lf 3162391)) (node (node (lf 499733) (lf 125352379449396) (lf 499733) (lf 499733)) (node (lf 499745) (lf 1022413883576811558) (lf 499745) (lf 499745)) (lf 57731273252903) (lf 3440987)) (node (node (lf 1368103) (lf 7896161338824648720460) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 7010609501709550452748) (lf 6107553867) (lf 6107553867)) (lf 16980484301) (lf 783720902222528556)))) (node (node (node (node (lf 1597587) (lf 963886877550231636) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 9371954907919625748556) (lf 7046766629) (lf 7046766629)) (node (lf 1062962225558880396) (lf 7305631307199385174030) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129722499121)) (node (node (lf 43433863553039) (lf 954857684640104492) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 9372081014206750490710) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070630109332) (lf 1153009475872096282) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1153060609606975724)) (node (node (lf 204823) (lf 125351036895284) (lf 204823) (lf 204823)) (node (lf 4094124085) (lf 1044959918052671508) (lf 4094124085) (lf 4094124085)) (lf 14430101663) (lf 3440943)) (node (node (lf 10805829783) (lf 1144027563506122806) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 140754334236734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129454227497) (lf 3441009))) (node (node (node (lf 1171591) (lf 125353386246244) (lf 1171591) (lf 1171591)) (node (lf 3154468875) (lf 963883577471844430) (lf 3154468875) (lf 3154468875)) (node (lf 13893198023) (lf 5903651739295679725588) (lf 13893198023) (lf 13893198023)) (lf 2007219)) (node (node (lf 2214731789) (lf 94566053789740) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 9298185957018279116896) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577650887) (lf 6936768493214165762080) (lf 16577650887) (lf 16577650887)) (lf 17249059068)) (node (node (lf 3959644179) (lf 1035940071326974004) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198956) (lf 1022413882771505178) (lf 138551150198956) (lf 138551150198956)) (lf 17248821409) (lf 3408193)) (node (node (lf 53328528793625) (lf 1035953265466703926) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486430125394151096454) (lf 5903597691702104670220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811051) (lf 3359103))) (node (node (node (lf 1646727) (lf 86867458834462) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 963886876543598676) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556937) (lf 1153018271562596372) (lf 123709085556937) (lf 123709085556937)) (lf 8389566517)) (node (node (lf 1204243) (lf 9371783754641110941742) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1022401787203895308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622493385) (lf 1153049058693939232) (lf 123709622493385) (lf 123709622493385)) (lf 3211529)) (node (node (lf 4093861909) (lf 117653784674356) (lf 4093861909) (lf 4093861909)) (node (lf 69823216672799) (lf 1022431475360464928) (lf 69823216672799) (lf 69823216672799)) (lf 107598678076773038304280644) (lf 3178833)) (node (node (lf 1351717) (lf 1008908579166224442) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1153006176397639692) (lf 14027399367) (lf 14027399367)) (lf 9224444023323630321834) (lf 918821194462494750))) (node (node (node (lf 11476787339) (lf 86869472395294) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1144030862041284692) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 8560009908611962896406) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 117108257235091) (lf 963865985822670894) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550600218) (lf 1022424877082640398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794709) (lf 1153029268558086192) (lf 794709) (lf 794709)) (lf 3293463)) (node (node (lf 18144022454295) (lf 139646433361972) (lf 18144022454295) (lf 18144022454295)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (lf 131407277777095) (lf 3178845)) (node (node (lf 96218610196643) (lf 954875278705459276) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893198019) (lf 1153035863212032012) (lf 13893198019) (lf 13893198019)) (lf 7584211047) (lf 9060433972))))) (node (node (node (node (node (lf 548875) (lf 8926462004) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 8486466156383682871372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448781) (lf 5682272792713718054926) (lf 5436448781) (lf 5436448781)) (lf 8523735119)) (node (node (lf 1155085) (lf 9298185920734395400222) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 1135024762163773526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 7674701301061115166742) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 1237015) (lf 8486529190285791756334) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 140754333843470) (lf 103916399648923) (lf 103916399648923)) (node (lf 696397) (lf 1153025970828460092) (lf 696397) (lf 696397)) (lf 3178789)) (node (node (lf 34636831121423) (lf 102260621656118) (lf 34636831121423) (lf 34636831121423)) (node (lf 8338874188302428700867) (lf 1022431476434206768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8781695141208057757862) (lf 3457381))) (node (node (node (lf 303109) (lf 117656804786262) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 1035940072535146572) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551622) (lf 1153012773601722382) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 958547)) (node (node (lf 113811198828687) (lf 918828887084285996) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688749) (lf 125352379449434) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1153024869035114522) (lf 48934106488855) (lf 48934106488855)) (lf 2089087)) (node (node (lf 5972959257) (lf 927843783054671924) (lf 5972959257) (lf 5972959257)) (node (lf 499765) (lf 1022408384944848918) (lf 499765) (lf 499765)) (lf 139652339712158) (lf 3424567)) (node (node (lf 10671579287) (lf 1144030862041055286) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 140752723673156) (lf 1630279) (lf 1630279)) (lf 128108541542600) (lf 3473779))) (node (node (node (lf 204807) (lf 774706000950558750) (lf 204807) (lf 204807)) (node (lf 12550791339) (lf 1135020364117262414) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 8559982885914686996500) (lf 1712209) (lf 1712209)) (lf 2056371)) (node (node (lf 5436219409) (lf 95661135921198) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1035953266674679908) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 8560081971703559094304) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 102815008776331) (lf 963883575726948404) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341791) (lf 1022435873004388378) (lf 4228341791) (lf 4228341791)) (lf 1153045214162190496) (lf 3195205)) (node (node (lf 1008894837821472912) (lf 8053981238) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4899528773) (lf 6493920523659648335884) (lf 4899528773) (lf 4899528773)) (lf 2056429) (lf 3506559))) (node (node (node (lf 1646737) (lf 9371783745845017919518) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 116555749474388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 1153040261795479572) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16443547861)) (node (node (lf 12013707411) (lf 9371864819434403758126) (lf 12013707411) (lf 12013707411)) (node (lf 450613) (lf 1022421578413490188) (lf 450613) (lf 450613)) (node (lf 6510305365) (lf 1153025969217847332) (lf 6510305365) (lf 6510305365)) (lf 3162383)) (node (node (lf 4093911061) (lf 7516930100) (lf 4093911061) (lf 4093911061)) (node (lf 139650796044446) (lf 1022408385884373028) (lf 139650796044446) (lf 139650796044446)) (lf 134705543946405) (lf 3178841)) (node (node (lf 88255274414891845003001860) (lf 1144016568390189114) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 7674566187574735667212) (lf 15638012101) (lf 15638012101)) (lf 7584194605) (lf 1026907585519583262)))) (node (node (node (node (lf 1204357) (lf 102263642062906) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 112157702963276) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1153003977508569102) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 783720896786710572) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 1026938370838528086) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112149942421) (lf 6936696432321592819738) (lf 117112149942421) (lf 117112149942421)) (lf 2072827)) (node (node (lf 84023517546404981246148614) (lf 1035923579860729902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224218816401005428890) (lf 1022407285298987028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101255887) (lf 1153040264479834172) (lf 15101255887) (lf 15101255887)) (lf 3211559)) (node (node (lf 34636696838159) (lf 1135009369000722486) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926090784102505085681668) (lf 140754334122032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243941) (lf 3260777))) (node (node (node (lf 1351813) (lf 8053800967) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 7896161339924160348238) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 1153025967741452302) (lf 114912858300559) (lf 114912858300559)) (lf 974899)) (node (node (lf 7600842271574581174406) (lf 1026915279751790636) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703085) (lf 139646433362010) (lf 7583703085) (lf 7583703085)) (node (lf 14564384979) (lf 1153030366593335322) (lf 14564384979) (lf 14564384979)) (lf 1720444884832075838)) (node (node (lf 14563877015) (lf 1026922976333217844) (lf 14563877015) (lf 14563877015)) (node (lf 1024061) (lf 1022431474689376278) (lf 1024061) (lf 1024061)) (lf 6510223393) (lf 3391803)) (node (node (lf 105014031999119) (lf 1144031961552699446) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 140752723689542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108541313192) (lf 3424633))) (node (node (node (lf 335889) (lf 86865042898974) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 1144027563506401358) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 7010483405318030360596) (lf 62127843434513) (lf 62127843434513)) (lf 9224480056518695862450)) (node (node (lf 14026940559) (lf 963865983540690990) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 1135033558256975974) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 7305766425083811184672) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3416479)) (node (node (lf 102265185853578) (lf 963886874261880884) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228243487) (lf 1022407286104293408) (lf 4228243487) (lf 4228243487)) (lf 811075) (lf 3162439)) (node (node (lf 123156108083344) (lf 918836586618650682) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436416069) (lf 8559955859918876213260) (lf 5436416069) (lf 5436416069)) (lf 2056431) (lf 125353386082309))) (node (node (node (lf 7379454317793767374980) (lf 8265060166213724373022) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 9298167936022699835476) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 7010456384819777716246) (lf 6107603027) (lf 6107603027)) (lf 8523800679)) (node (node (lf 14161207443) (lf 9371873826633658515502) (lf 14161207443) (lf 14161207443)) (node (lf 991287) (lf 1022435872064864268) (lf 991287) (lf 991287)) (node (lf 6107603021) (lf 1153018272770555942) (lf 6107603021) (lf 6107603021)) (lf 3195157)) (node (node (lf 499745) (lf 1026943867054456884) (lf 499745) (lf 499745)) (node (lf 516145) (lf 1022431475628900388) (lf 516145) (lf 516145)) (lf 9003056068993060733092) (lf 3342681)) (node (node (lf 8412490009117514285188) (lf 927853681478058060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 7010555458514021908492) (lf 1663051) (lf 1663051)) (lf 16980484325) (lf 1134993976576671774)))) (node (node (node (node (lf 1335435) (lf 1035940073541779532) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 8412724216084984234060) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 1153006176531857422) (lf 936861435992506508) (lf 936861435992506508)) (lf 16040714415)) (node (node (lf 918828891447050372) (lf 783720901215895596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 117655798153302) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470204565) (lf 7674566195271317061658) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675347516)) (node (node (lf 1253401) (lf 116553870131252) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1022425976996937748) (lf 4094124077) (lf 4094124077)) (lf 15101190303) (lf 3375405)) (node (node (lf 10805829787) (lf 112157702848566) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 140754334220348) (lf 117111747322053) (lf 117111747322053)) (lf 62129454243881) (lf 3285391))) (node (node (node (lf 188423) (lf 125353386180708) (lf 188423) (lf 188423)) (node (lf 3020251147) (lf 8265105228598277226574) (lf 3020251147) (lf 3020251147)) (node (lf 16040730831) (lf 1153040261392826382) (lf 16040730831) (lf 16040730831)) (lf 2023669)) (node (node (lf 2214731791) (lf 927836089292013612) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526761) (lf 8486529217773582450784) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 1153049058291286042) (lf 119311441649815) (lf 119311441649815)) (lf 17249067199)) (node (node (lf 1269787) (lf 927853678659469364) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 140754333909014) (lf 139100906021037) (lf 139100906021037)) (lf 15101272225) (lf 3522875)) (node (node (lf 7010483411371519295630) (lf 138546787336246) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007486173379) (lf 1044959922616074328) (lf 127007486173379) (lf 127007486173379)) (lf 909411) (lf 3375485))) (node (node (node (lf 1187975) (lf 86869472083998) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 8412679184486756958292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461164236816) (lf 1153009475469443092) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8121131093)) (node (node (lf 11879587985) (lf 954858784151748654) (lf 11879587985) (lf 11879587985)) (node (lf 4094074901) (lf 1022395190134030348) (lf 4094074901) (lf 4094074901)) (node (lf 123709622509781) (lf 1153025968949411872) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 4093911067) (lf 116556286296116) (lf 4093911067) (lf 4093911067)) (node (lf 69823216705583) (lf 1022421579755667488) (lf 69823216705583) (lf 69823216705583)) (lf 1859747) (lf 3440975)) (node (node (lf 11476983971) (lf 9298122885732774887482) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 6493947545257412608012) (lf 7047094345) (lf 7047094345)) (lf 1859755) (lf 783713205641134110))) (node (node (node (lf 11476770955) (lf 954849990474891294) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1035944470044786772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 6493974572352735019030) (lf 14295916739) (lf 14295916739)) (lf 7986798647)) (node (node (lf 1220629) (lf 954858786031042606) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 1022401787338113038) (lf 34638710399003) (lf 34638710399003)) (node (lf 745549) (lf 7674701315354766327856) (lf 745549) (lf 745549)) (lf 3211543)) (node (node (lf 499725) (lf 126451354222644) (lf 499725) (lf 499725)) (node (lf 401441) (lf 1022424878693253158) (lf 401441) (lf 401441)) (lf 108203214782563847118798918) (lf 3473755)) (node (node (lf 56628540203047) (lf 954875277229064268) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 1153024868095590412) (lf 13893214411) (lf 13893214411)) (lf 16980484269) (lf 8925921332)))) (node (node (node (node (lf 1597603) (lf 1026937269984591879) (lf 1597603) (lf 1597603)) (node (lf 401449) (lf 8486529206778466173004) (lf 401449) (lf 401449)) (node (lf 1062963875027648652) (lf 7674566188674247294990) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 62129454063665)) (node (node (lf 43433863667727) (lf 94564040212524) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 1026943867054456922) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9002984002601856041108) (lf 7305703371390492999706) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445872513900345131196)) (node (node (lf 5972893719) (lf 7516635188) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 140752723279892) (lf 68723570860085) (lf 68723570860085)) (lf 17114521759) (lf 3457327)) (node (node (lf 105014166282383) (lf 963886874261880886) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 1022425980218163268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500738633) (lf 3457393))) (node (node (node (lf 1237127) (lf 126452897808486) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 963883578008715342) (lf 3959775267) (lf 3959775267)) (node (lf 13893197967) (lf 6493947549655459119124) (lf 13893197967) (lf 13893197967)) (lf 2023651)) (node (node (lf 3288473613) (lf 1026915280557473836) (lf 3288473613) (lf 3288473613)) (node (lf 97318457376912) (lf 1035951067114553440) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430036119) (lf 7010555469509138186272) (lf 14430036119) (lf 14430036119)) (lf 141304291885280)) (node (node (lf 3959644171) (lf 112157702848564) (lf 3959644171) (lf 3959644171)) (node (lf 16912982188) (lf 1022420479841370138) (lf 16912982188) (lf 16912982188)) (lf 141302345441489) (lf 3506497)) (node (node (lf 6509830175) (lf 125352379449398) (lf 6509830175) (lf 6509830175)) (node (lf 8486466154191170060422) (lf 7674485122781442850828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 614443) (lf 3383707))) (node (node (node (lf 1187973) (lf 1035914782559354910) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 9298122900026426048596) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1153024868632461332) (lf 123709085556881) (lf 123709085556881)) (lf 7852564533)) (node (node (lf 1543675923) (lf 7600977388355065577518) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 1022405085738827788) (lf 4228309031) (lf 4228309031)) (node (lf 977398781112287384) (lf 7010555471708161441828) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227913)) (node (node (lf 221205) (lf 117655261069364) (lf 221205) (lf 221205)) (node (lf 69823216607263) (lf 1022435873407041568) (lf 69823216607263) (lf 69823216607263)) (lf 107598678076773038304280612) (lf 3211601)) (node (node (lf 29140078338083) (lf 1026922977675739194) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270279) (lf 6493974566855176880140) (lf 14564270279) (lf 14564270279)) (lf 1941613) (lf 927828393717252126))) (node (node (node (lf 13624270987) (lf 1134993975838195742) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1135023662652391508) (lf 34637770711055) (lf 34637770711055)) (node (lf 963886882651390098) (lf 1153009475603660822) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577781975)) (node (node (lf 83572884127876) (lf 9371909855430677545006) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178115550791936065562) (lf 1022431474152505358) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402701) (lf 1153030368069730352) (lf 8389402701) (lf 8389402701)) (lf 3375389)) (node (node (lf 18144022454287) (lf 138546787582004) (lf 18144022454287) (lf 18144022454287)) (node (lf 13356277955) (lf 1044959919260631078) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 3318163)) (node (node (lf 127004935774371) (lf 954875279242330188) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893197963) (lf 1153040261258608652) (lf 13893197963) (lf 13893197963)) (lf 8523751535) (lf 123154228576308))))))
set_option maxRecDepth 524288 in
private def p19950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fc344869303fa07d42b687bd0f8a1b6436987b70e3e0a0c4ba85e107660a544a083a7114635c446982470bba17d44bf865b065a1a5a1d3c5f91aa50a562f0854b12d21a4c1a0856d0f8a1b4c38f87c30da21d943e086cf0f261ef436c87990aa617fc34481fd03ea0fcc2e082310bba13d44bf85f7114635c4469829512420abc3128447088a0e9c1dc896108e2042425643b3868215b43e286d30e3e1f043678773041625e41f785c907ee0ffc1fe894112d20ecc2bdc4f512fd0ece27789570cca17fc34486930766228c19b86a487670d042a9869303ea202c4038d7111a6080c010847905a2193c33f896108e204ec27242838d260d042b687bd0db21e6410589790bfe07f440382830b920fdc4a089690bca0d7c2c68623051213d44bf86a5066e0abc451435f8b92154c1af856b076618dc2c14283868215b43e186d10eca1c9c2a981f505060e9c1dc8961124204241728633095915b62ff834b8d121aaa144c6630cce25fc2788956850707f40ff88a30bce0d042ff868903ea0a2435587bd0f8a1b6436987990e3e0a0c469829506950d7e2e483f707fa15ac2b6866707390d2e34985dd03fe11142ef88a3088e0abc312420b8416215c337854d0bfe1a240fa83530d561f0c368878b0af216342c789750aa20a9c309897e854f13e44b442898bfe1a241188245048e228c46982a706be35e2105c20b0ae6202c1448d1f0d260d2c123830903fa0c8c4b484251146179c151866f0ae617fc160833f00ce16bc2bd87bd0db21e64311858f12ea19de2a886138cc617bc2b5457b8d121c743554425866e0d6e27c897e841715cc405828904150d2e1b0820a851319bc2b9854d0bfe1a240fe81f51016201c032822704520a2419188d3041a005c2ab81d70d561f0c3e286d10da61e2c38f85791ae2163c45189750be609d40ff856d081a024a191c0a7048e0d8414e4289844e07f41a0820111a6029c123829c850707f40fa81ff114608cc15386250506111c04d844483ff15442f98d5283fb07fc4c0828903fa234c100c35b124107f66b781ff130235f40fe897f044a08a42fd81f5040225e44bd86a90f861b443c583228513170c2e68d6f045208940fe897f069617a414443659aca1ef21a5c5c30b9a35bc114822503fa25fc1a581ff130235f434382270bf6174c35587bd0db21edc34b831304e60cd4451434b8ca2196c2b58974864717ec2e685c30a9a15e42c7828992ea15ac333895709e225a20ffc1fd12fe35bc112822700ca17ec2e985c303ea202c30986150c1a25344bd88d312f2178c490820d002e02b41a581ff12660a2435a836510ae0aac04f8c2a851325ec30a88d305561acc67d41ff8cee1a1c11d82cd03fe0be418983231ae507fe2a6872f0e661b3c369871b0f121e54144857b084a17020fec80b03fa07fc4c086150c1a08320ffcd7d03fe1c761a6892083ff1a246b78225045235ac4ba854b0bf607d435887c30f8a1b44369878b0e3e07fc469820112f225ec6bf857883ff359c4bd41fd92f635bc0fe88d312420d2c0ff89790cee08941148d6b12ea152c2fd81f51afe359c2bc871d0f621e2a6b3cd6f0bf6174c2e181f51ae2228c6aa83371acd35c611982a7050135be2fd81f51ade074c4b48d7b11a6080c30a897912f626042a6866f1ae225fc6bf8d699ad215e26bfc58d0b1e35ac4ba4d7192f625e4337854d0bf61aa427887c312ae1b443c585790b1e25d43338d709af7202c13d8d7b130218341054d7b92d235bc6be8d7b04f61a2c0e985fb0ba6170c0fa897b12420d6c35887c50da61c7c6bf82810466228c139827901a60afa6bfc5d30b860a8c1538d729afb19cc4904d7b92d21a2c2fd81f51aee228c119897b12420aac1ad8d798d62358c1404d339a661ac26bbc31309f225fc19b8933028234d26bac2cd05f135c62e685c31ae135ce13988a29ad717342e18d6a8d531a243544d718ad634942b84d6f901608126b4c6891ad135b6332869c9ad7198c2b54d698f161b443e186a89acf24cc11d82ab050135963df87b69ac71c7c3d087c4840b081430882088dc31e5c3704d6186fe0ef26afc02f044a074c0f84d5d8082089c1468204812300ac134809081cf03a4073864e9ab715fc1f084bc9ab3010c1c183f70775355e2a88555073d3556113822504e534562f885aa887b2d6c1e48b5c878310f468a83c1077e10c41bf84149a2b0f6c1ee8414887b10f468a4d538d2609142ee4d518c1e353e1fb85dc897b0104104801f077d12e625e84b90c9d35361ee843108cd352e02183e100dd352666e861f19b5351e1378d409a8b039407f4d4381a207126a0c02b012134fe3da87089a7b089402081d304111d3e3d9874e9a7711740374d3981c6040a69bc7bf0e59119636787c088c3118403384649a2f0a9468b4d358d120d5c304823b0d5e34ce69782fc9a4f152c32f85eb1a4d34c62e583088ad315442b4430b86160c3431e85cb0d491d063e483790daf1b5c3a045ed8aa20e6c2b843338cba17b419986969a5f1f04696c7bb0e5d34ae16382f89a531a3c3524d2783c21582692c3e70b5d348e37387b30eb934862e087c10f761e4a68fc2cf04113476345814305f9346e3df87bc9a3319943524d1783860cac1bc41cb8daa1f1a0e4c1c900c6072a68ac383078516a603180690581169e2d3806d0b51) (ReplayFast.packedGroup 6 0x1ed437747b9971e0ddc5b247a581be04323cac12f02211e4e32f87918f621e9431a476b8f561daa3c6c7b30dcd1d9606b806e8e3b34fc36e46e189aa1b6602a86e10ed91b463b587ab0ec1053e01e82a0829b053c00a814c8957047409484aa89470bf436884e48937126c31d84a28da70e141bf849887fb1a4430a83fc8da31cdc3a1877a8d9f1a3c6b646b389da25c2357c0d703991aae3d88764874f17fc33883a68d4b1d0c39b46138f421e322fdc6890d5618bc17c45df8d1a0d0c6ba45c180da0b022bdc197039115e6349869f0c7a0c222a4c57b0d121aca141c3ab0aed06ce2998498814f163c31140a5814e234c123869303660a0c42b8361061a06ac34980a711a6091c184863d12f6029415085c30d490a0e1a981bb12f615242fb88a306560a0a2a4c1b30d2634641f9c957053313cc4b441b386260cdc45181b310ae0d4c0dd897b05071a242ff82af0e8215220d9c33706261a24490834d0c261ef436c87170e761e640d980a711a60d844518247100e25ec05282af05420a641418379035616a407f8159040305a462141b3866e228c18980a711a617ec308897b12f2179c157862306f235fc0ee816d04b5029e0d9885712d2029c18982010c121a240dd84f912fe0cdc45182a50e821aba053c9690af20fcc4bf84f5128217e44bd80a711450fce2bc82010c121a241f987930d9e1f0435745798d2613e4369897e89d70a941bc44e987ee1052212c3e700dd0fce2ef85f50bee17bc4a088a312ea0fcc119854b0b810cd634986a10d4618f469841b38402182434489210ce61ac43e186d10eca1f0436787730f7a1b6439d8693084a25c428b8513129a25a44b0833507ea11c4272813709d213ac122830d034606d40d981630af20b840ac8cba8af3302c2568c85084614e464144eb8d12182410089210ce61ac43e086cf0f7a1b6439d842512e21dcc4b4851312c211c428b894d07ea139445182a506561c72274c6890c12080449086730d621f0436787bd0db21cec21289710ee625a4289896108e2145c4a683f509ca0c4c6bb88a3054a1c72273c6e100a910964b4869309d613a4273897f1282255c2bc84248f1308b42d7472b8efe1caa3bcc6d90e2d1dc62ff86a88e5f1e542e047278d9e1ee238fc4490c491c760ac83788e13091c2ee46d587361052369cd1905c91b2e3df87708d8f1a2435746b580ce01ac0e346b38c262482337c6070d5d0c2e349830a8c2719cc356457b86ba24822bcc3371a2e228a2a4c71d0d5d1196332849c884b17d468c42bd88ee11e401042bb857a019415d435b8d760d6a11cc425128217d411c442589ee25a21ffc5530c1e0ee433f858a87fb0d8c35c43b7845208942b543b38aa6155c10343a79a421aa21afc6d90f22170219ac0a512f50bb636a877885cb13cc4ab428989ee250211ec7bb0ee5029611c80a51abe074c403822503da082e2f98693066e198c352420387f60fe401041ff88ca1dca0fec01d029502960fa80a5048a091c45188d30bfe1a2410086af1ac635c2052c0a50bfe07fc45181fd128211242f2896904161b643cc8625054615ec19b85f704e507f64b481ff114617e434981fd03ea202c40382e50bba0fec1fc842504e609e46aa80d304060764168802084071a4c184828d057d07fe2ff81ff03ea029411e82e512d2029c2ff82891afa080a144c7bd0db21e642f3854b0511080e3de86d90f32029411e894112d2029c34981fd03ea0b942ee83f907f60fd42f385ff04060a264ba82890ad61634143c2af0c45080e2ff87c10d9e1e4c2f386890b8208cc46987c30da21e2c3b9869303ea202c40382ed12f2080c01082d1066a0c441b0828710ad0cd609b80e501e61394237847109da13e44ab896112e225fc196c66509ae1272176c58f0af10b962ff85490aa2154c4ba89790cde163c6b440a79282179c2ff868903fe17d44bf87bd0db21edc19a80a6858715542ab8020814f17d42f8897f014e25d2143c5ff055e07fc1a9832b050306ec3a0423d8bce17fc22482af0c4a1e6436c820a846319c4354420b8f7a07fe6be86a8821317d435140a5929a082c4bc85530bfe1a2434981fd0462234c12389210ce60d3435587bd0db21edc14080a505460abc451823d04e617cc2fb897512fe0dcc053c65b0d2d02960fe8693129a082c4bc85530462234c12382810d1217fc490834d0ce61aac3e186d10e4e1ef436c87990e76080c0ff81f505da188c312858d04460a0c0528309061a0b0c32182e50212160a052c8d307ae25343538809100a0c4c1bc80c500aa1b6c36386e70376215c05280a7185e145c36042838d260b441848311062605141bc81bb10ad0a062ef85e50bba0fdc4a041099016201c1db83b9004225840a3810910ad08f619b8239854e25fa118cd7d06a20aac13d81ff0bfe1a9c34481f51012201435587bd0f8a1b6436987990e3e35c41408287114608c42da82390c4618941eb80bb047a08740f187090d961b7402a82ed124108f666f8ce7044e0afc35e80d30bee0cdc13c41ff929a082c4bc85ff0d1207f40fa8807101220141a0828310ae0d844698921055619cc35587bd0f8a1b6436987990e3e35c41408287114616d411e86230c4a16341eb80bb01461b9c36386db05da01542ce897506be07fa141cd7d05050a5668d879885070d0410589790aa6)) (q (ReplayFast.packedGroup 6 0x172c2ed841a8e430f842bf8d151a9e0ef236ec37d071d0ad636e87210569379606d84689bc70354233447f80d211fa004c10b001207e26ecc1351bb2378603381ce9bbf170c2e8841a9bbb17e46c44ddb8a52073a6ecc13509c12a4e2c78a928dcf01c4373479581d61e526ebc0d114010ca62f1865d06521a5a6eac40b08261772248c21b004e00dc08e84e68917122c248864e9ba701942d740f181e201d418381509ba303c43274dcf896e04526e6c0650b59372e07281009b9315fc2d74dc7886212fc1dd4dc580ea024a6e1c6e50e0d370603980c9015517ee68d8d370bf51cf639e873b1a5a346c2fd47338d1a18ac39787330f8a17ea315c62b0c6236fe1a58d2f05f136f611581f09b77060c08d8db701c21bac37c810c884b00c4212462f8c5e0be26dcc0b9016e330a6dbc071014536d606280bb183136ce0318d409b630f545d9436b85220daa6d7cbab16fa15d45db479f87b61e7a6d6c74d0f8536ae0e881e29b27099c0f742c9848a0b246c94da982661a1a6d3c24506190b2631e830e83bf0b240ef82dc9b4b0b441874da381a202626d0c60f0bb9367e03a814a9b3b032404c4d9b8c120d2a60dc189183536662e5830e9b2f08742734d95858e0c5417d447f80c60afa1c2c38508fd364e2fb83370d3d044e07581129b2308ec251458383ba157a1dcc60f0cfe0ee42c14d8f87da16c26c6c1e10cbe157a6c5c5bf0601362612185dc9b0f0c1c3274d8580e60082142c12b0221027e04f860b0509360e36f86ea94b711c42378a5a9b030b3417d47258e4a18d26bfc58d0ad5247e4e382f1123d35f62df84e49af7018c2344d7982720bea6bbc305029935d609681109ae7018c2714d71862e08d417e4d6f8c2e17726b6c245061135ae27689b29ad301f40584d6780ee35026b2c3530cdd358e262868486cb0d9434b41d583aa07b26b0c37f0775356e306867b0b16160c11485b09aaf11d424c4d55873e12626a2c38f0e7201521ccc5f1073215a269cc07b015134ce00e83bc9a631b7438a81f89907091c184480b81ce03fa374c6c90dd11b5622c83f70be21b523ddc07b01551ed603980aa8f6717c4333839b0ad11ec62f786ce8f5f17d434e47ab81b2071a3d4c4b109c11e9e33185ef0d391e9611785aa8f4308bc2d7479f86fe0efa3cbc4c70d09128e34684a2874f1a241d3478f8aa2320a141c67505050f0602183c08f0b1a344054781806e1e92103c041040d0416015810485fb1a3417e455d8a9615722bbc54d0aed079601381e483cf009c0f341e3804e078a1c7c029071d043e01b810e821b00dc086410b806e042a07dc02501f5028601a80a0814700d405141fb807207ea0fcc03903f10e460148390875f00ec1d743b180760ec21d6c03b07591ab634486ac8eff1eec3c2474b8f2e1d2a389c7970e251d4e3cb878e8ddb1e5c37647498f2e1d4a3a1c7ab0e911c463d587108df31eac37c47258e861c92382c7810e091cbe3d0872e8edf1e843cf474d8f621eba391c7b10e451ce639c874c8ec71ce43b747558e721d8a3a3c7390ea91c863bf87208e2b1dfc38a470b8efe1c2a364c7b50d911c363da87468d631ecc35846e58f661c3231ac7a90c691b8e3d3863480ab1b9402a46dd8dc6015236dc6dd00a91b3636d8054801b1b3400646c98d920032695c3570c121a240a0823b1a651cde39b87430f920d2a690c35902860bec319868905fa16fc31785bb06961dce3e087bb0ee61392337c6890cdd0be634682f886031a3418042fb8d1a0bea17fc68d05fd139634584e48abf152c2af45618a961582216c04308591e5601f8794840b0104102409181a6024268cc68f1a310ede2a883b69a3f010c6b043238c2e0c8a084c68f0211345e303823099cf08a46ad4cdf805a3512104c04104110836020820c877f010c1df43c380860f0a1dec04307790eee02183ba8d731a4435c41ef805e07ba188c69306211a8634786a0812f00ac04b40938056024a0edc55703b50e1e2aa8386820700b408140ff805a03fa056c03d015902c601e80b08b17154c2c5475b805a34e2089c03f0225045601f8114815f00f405740a9807a02a2055c03d015502560158094813300ac04c4101805a0402088c03f02211a1e01681048ad715442b5456f8aa215ba2c4c5530b11161e2a985868b0b154c2c245838aa6160a0f6c02f03d907c601781f083e700bc0f9439f80620e7a1cec03107390e8e01883a2874300c41d043a580620e92184c69306110c36349830c861f1a4c18743338d0e0cca2b8c5510ae11a8e34786a28d3f1a3c34f469d8d1e1a721d9c04107651b160188d568d631b14006447d80fe177223dc47b08fa0082214c5d70baa021416141cb8d12181c21486b103961d6a216c42d07060ef265dc5eb03c2095a641c5570bae07c413a4a01826a073a3bcc779140213cc5094c4397c605cc62747838022004c0a547798a0e13dc535472d9a361e0a32dc7790e5917a632d85e90d2f1a1c34b47198f421c62605cce505b2317a5cec15b1671248629b81cc901708ec695425d84ba1772402cc5717d6056c64e47598f421d623c5c21116fd1d5e3c587b10ead1e1e3d087868dcf00d43d986e701451b7e3d586df00a91c7602a871d03c50a361b88b9c840f0a3410347bf8ece1bd63d986f48f471eec3d186348f7b108c253881a8ddf) (q (ReplayFast.packedGroup 6 0x24c64988bb6927718fc32485530aaa130c21883bc9263192431c849d0aa22e8c5b88b1b0ab60b642448952856b00bc2a885530aae17dc15a806109be28040e7806b00d204c40f885ad0baa19242a885550c7212741d0841512621a0c5d18b7117622c6c202855b091227e2498cbb30a562eda2b3cbbb0d062ee215ac2b503862d8a15ac567005e0cdc2fb81c30569207e2a9855704111b162a885530b4d0ad62a885530b4e207c4018b5b007610f45ae85d50aa215541278b611076088c1d086c50926106c586826f04d20094091858116a61b0430f80c7056a1adc498834516ad20ee5ae85d5082a2d6420282f11041208e35b86c0904315442a9893d0b2224ea40fcb5d0baa15442ab806d07da0f940f88b61082a2d645a7855b080a0bc449d45678a5e159c5af452f8a5e14b45d848098aa2155c11681f08f1f2e9c2438bb880bf017c03280d501b61e3a401c5530aaa12c41df47d587c60e7a3b2c2e1164516ae4b482e71369159e2958b5c83b300b42b3402f8c7217dc0ec86490aa2155c017806109be16ac0e78069026207c424e84fd0aa615442d38a7b14ea255c53c858f0e732dcc16c8b1c80c3017c03081ce805f1ce4017802d100e070c2c047398aa21ce42768765155a163c55347658aa62aaa39cc5530aa2169c398439180aa1ce41c8475387c6035420884688e971f0469682fa8e632d840ac81690ae62d2458e805919bd1b8e0b4816d15b11b661bb8b8a8b57137c50045a38b462b7c0ac816915ba384456c45a382da05840b98b391c222c322b9c1590ae516065a782d9161915ce5a4816902da2c74578856781ca01d416145598aa2154c03580690b55137e03280d701a21e3a25ec065039d07660ec8ac2870b05046ca41d99546154c2a885a715822aec2c7833713ba25c40a08b49029a0764545851f035a2b141a48b9a83b30b1c2a88abb0cbe154c560867508e2163c2fe85e10d1618e42a585f70f221b8c3ce87870abe07741c2833713ba05040ec43858bae17dc6ff827283b31dd439884e50b7e0bfc1898d28825f036c23340ed8cc634a2025c5ff0cd60d2a023c037008e303a024c6d9099d011e5828b070072309c01d8c3303b2160407680ef008e04bc61b4047870a156401c8c27160a2c1c01d8c3303b2160407680ef0afe30e42b9804b00921a0c2d187530eda159c0238114870b00e46138b05160e00ec61981d90b0203b4077857f1872357c6118385186e1a0c4048e2105b203fc60243858072309c5828b07007630cc0ec858101da03bc09740ed807630cc01c8c2703b215fc61c858101da2c1c582863d0cce357c61184df186e122c24a8c31070a301225dc5f30ad1076601c8c27007630cc5838b050e96082400d81d90eca12ec25e81148ecb00ec6198039184e1d2c104801b025e30dc69e8c2301da199c26f8c3907c216b226fc66709be1a0c6188809092e387a097c12f1b9d1d2e01c8c271a7a308c01d8c3300da01a43a58c37096e0efc00e81148e9700e46138229187201a4341880905b230142b7c0e301fd011e0768481008e012c096812f184230dc6e384d48acf03b4240803b1866011c02584a5096e134461b44df8d06156c41d44c186fe0e82076c03b186612fc07643b58e961db2076c039184e00ec6198ce718720ed461b80ed00d60f6c08a8c3101c630142438683104103b61da8c37007630cc01c8c2719ce30e40768115025630143418485104103b600e80e3180a03b434188211012121c16c8c311846159c1d043b5807630cc09783df09bd0e1616c855b100503b601c8c27007630cc5838b0501da04bc25b83df022a00740778581077d03b61c28c21025a30dc01c8c27007630cc01f8b07160a03b42bf8581187203bc08a8111076a066c61784c106de1a0c61587d50ec903b601c8c27007630cc5838b050ade007400d80ed041212ec03683be8adf04b401c8c27007630cc5838b05022a044425d819b03b230bc10484c1844e0dbc61543858072309c01d8c33160e2c1440f84bb0ade160407783850c9d12ee25d84c10c9d207e01c8c2703b20ddc1b88c2b1aba30ba2b7cc370072309c01d8c330f3e30c469e8ce7184615bc61c855b103e208c263883a897b01ac03484bc9c47038c09581149b8f00ec61985290a6230d41ee8dc7097e007408a80631a9938860958e1f85b2301270ec1d303d9386e33287ae9c33034c6a04589844e08bc2c44e17859e092c1844e15826203fa709c571045a15a2708c13319bd157632a855c9c1f034420d4e0d81ae2802705c673069538261b286a8850715341414e0799860dbc66846858b361a126a8c5531aa117b633385ec9c0b0d2c2dd82f884af0abc12b42878bce0a1a701c5ff06921cca700c23505f137fe15186229bfb1aec3674df58bfe19ac2cd8df5069513a622c84e89bf337e43e2479b83760d4c3a0834a8eff1dfc3cd455d8b3615722c1c7870b0537ee09a87aa9bf31dbc311431f8cba0c7c34b4df78736128246bc35511ad37d614a86209be70b640f14da1877e0eec6ac8da081df03bc076864e9be301cc0648d41012637040548ddd87ee185c6ee4def9a9e1b322e4c487083f037c07d4417883e172420b4ded859e092c1874deb826204026f4c57503f5379e2f9856a9a9f1bd4372810b03f205ec13d80a88ac7008c06086cc881f158c207839e9a2b) (ReplayFast.packedGroup 6 0x8a439043b587a20ed20f1c21b03c501e61e38078957f016c55f4779862e1de2329c66b0ca518ae07182848b6f16dc3154e0b8bfe382a721c11f1c8538e61ec8e389b9302ec6e44c238176308a1d7c3d3075d1c2e08f870a9577084455d45c9823e17226f4c2171bd137ce10d8df28acb08b42b2440f87d6103a219c3e10865309e1f38c2699cf08a46734dab842236aa2aec5e10ab92dce0d58b728507181414142c9866e0b226c9c22b1b2536e605d8db89b6b031c6da478182321e02103c227040d0416098810497eb01cc5fa4e4b8262372a03ec0cd00f9011e01a804689830f6c26049e38192278a724c5f51a3135861ed8d60885b0f742164d1f87b6347a39bcd3705f116d61a481410e6e0bf22d9c5b30b6a36fa723c3ed09c538b61f58e2c9c5314ac7144e4581aa026224bc5f51a51123e24784970c9d390e25380e1021d390601b811f0dbd079610b855b03a20792056c0cd015a01f423e4e3f819e10e471ec1ab0f7538ee30b84449c7304a434184d49c6f034c70f4d239a46114a71ac0d9039d356e6ad85a69c6703645004e318266138a040c08301021772717c0d908d110ce2be8433077936ee06a8dba9c5b08bc2d84e2b81b6118a714c3cf090610141dac3b5071d174e1ee83bc853f04c40e24297853e174c14b4a3790e221cc28f8a3690e31464288851510e103b62f780ec9c4f172c6944dd19ba21052712c5550aa20e82710c0d11c3f01d46a04a6f89da29ba70eca631c13142455246538ca638226e8c5f91a82105a537c4f909e629ba269c4e70eda134a4b0c68305b22582079c0f31ba1134634184d09bff169c2f6c5f10bd912f603484bc9beb01a403281c49b9f07440fc400f8026003c09983e900dd37260388c229b8f108425283ba9b7b11040d08dc09b7710440494d9782f607126aec17b038d15962b281f09a7b064c6f84d39802a35021dac3b5099d339e2bf820898730f9c1d04c3781a2024a619c0d11a810e761bf83db073930c60d58df097db01cc06480928fe732f40b68bec8fe31fcc3f8806e985f003c009806e8f2b069c3ca407980760df46a2407780ee01e42ee4c278aca0e7a112c2251c39308e21180a2875f0df42ba83ae835306a469c4c058cca1a825fac0c91a8110ee01580d100dd10be217843b0bb91d461e3837d075a0e3c386875097370c541a287849717194c34b4779869208d42fd42938ef2142427c850b13ed0a2e14582930bb9044e0d381128e17129c086425b80d201ac6e4425584aa16d412d41e383a21c5438581e3054a07e25bac027023e00dc1ec8d9683cf08440e881e696e711043dd407d80fa0a2c0564b4b80e2028258dc66303e12c261ba837117e92bce139827901a6024a562c4a716652b0e03d82c2958302dc6dd4abf807a015c15082be954702dc57f4a718c3e2d72514c59514e11ffe2a98aa30ffe0e345148a278b1e289a551c59b0b2228941c68a7694eb29d45d283cf17651e2e551878b16e52aee16d8daa8243049c0908b1a957315442ab8dbc952f01ac6f04a938aa2154c54b8a93151d2ab61708916955703440e7402f8bee00bc31c8d289547087410b8b6694f300a40138b6a94eb0f5c1e98ba08e3b074438e452d8a5a297252cc02500522c524fdc01100ae024a4f1c073015927864f08b8b04262dfa4f0c221042e2dd2401c3df100525e65ac8153168125de58b84a7161125d60af8b3892e717846fa496f8a8a1a72017c6390bee00bc34e491b825a01860cd81c4805f018429e802e907704c434347ff8aa2154c53d87bf94ea163c53c45a393fe27ec2c889f88adf04343df84ce89930394081406180c213241bb86e304d205a458840618992018401785510aa62d8c586817315be09bc134858116a615bc4bc89750b1e25ea2b7c5510aa61a0c5af853f16ba187c4b9859112ed1326030802f0a520cdc2fb84c916c615bc2d1868316be14fc6d484931075168e59c85510aa616ac0a089e113be163c4f1456f80be2c8c08e8037005a088c66f80e509be0164099810305862b7c5af848100f6008c1ec868309aa2be43b680b509cd1326030802f0a52049426481590ade0ddc0e087ff0b4605b43ff805f15de2b6c56e8ae507b20394132810315c2120424888018eda13523ffc26909be2cf22b7c8010d06137c29a8b4689bf337c02c81d8899318e42fb87af0d9e1a1c0818063002a03940498b4b02aa2bca030c6c514b200b4398405f825615ba017c4c90bee00bc02f87ff00c21b145b040618aa2154c2ab806109be073c0358069026207c42d6873910430bbc48d47ff80be00bc36cc5510aa61b62264c02f0ffe1324400c1b90b4605b43418aee8fff1b1402f802f05e220043ff857289931b1402f802f04d2132236cc6d910422ada36cc5910b2a2ae2264c5530db213242c888218b362afa264c55105e225ba15ac415002a024a02fc5510aa6169c15a84c900be00bc0e18b610b4609bc5a7850109da0bc42a8882108222d642ad89649517156c5ac4a5996c205a458e49dd807600dc596493186ee2c42264c05f005e1b14264805f126124f60b48b1a9263070c5af44c98d061322296c5510aa629642c88a56899314b45b0405f8bee0ad402f802f0c9215442a985570aaa18e450081cf00d601a4096813103e216b424e83a1127624c426484cb14b2253c52b85910e71)))) (q (q (ReplayFast.packedGroup 6 0x29c45a94ecb8baa19242a885c50aaa18e41f183e5083612741d14ac381d62b0a764cd731d8f0fa4233432d88ea0cb2762cec5193a05845f54ec582b205b45ee4e4f9c9e315c0b68bd09c9f05a47274a6b8a0629bc27e8a6a904320844b84e4f82e62faa4e3ce1b09c51c76303871c8cf7183433d858a92f70c9c0e18e4e8b7717dc69445b98ce216e22b2c9c705ce25ea180c4710b72159418087c10b760d2a569c47115a53b0e1ee83be8b6f11b433885b686370c6c6978d8c9d270d2433884710632050427285b91d25382e2a985510b5938061aa8e0a8d2f0d1c700462f8bc61a5a167c2ed0f8e1dec35283490c5d092e167824b0621395603b80909c9b32140c18c2c9b5b1b0470d4d7f8d3635fc3114da58cc203e416e4ab1820613246d249bb8d821a8a4b8c97105ce26ea39bc07500410d962d983650e6e1a5a2afc63309c90d7e346835e84a3157c128862293270bbc4c946858cd61a1253fc2ef13351a16726868490bb0d4c1a6885c94f719ac3b88dad0d0909de0a68dc5048a09da317c6c70d5a16ec3174a7784763952444c58f111128ae2ff86c689df29fc51584ef156113d628489ff09ea29a23cec6070d511d362f0859b0e991dfe1ae898c8c07180430188ee8e9b188c3bf879d09061d343424a7394e629ec2c88a768f7f28a43df4acd8b2a163c5664e1387be0efa69dc6670736105c7098d3a9d830d44727471d8cd61aa2388c2ab06f1195e32b8dad04610846108871c80131be438880089d7f09a471b4ebd8262337a75dc6f101f53ae604b80990b063a1c6d1801500c603fc56a4ead802a018c07f4d6f848e35ba000c56f000201226dfc49b08ee0e7a316c3590c5921ce2a88dbe90e321c443943958be20e5272bc3511cad36363388eac9b131a3c6c445eb8bd636322bcc3370af13ade2a18e0c9bdf00e46f748a580ca16c22dec31d0642229217fc7750ef61e4435285bd05fd3ad6223841a9d67141c27989389d6301ac7584c638906318a6b9c0671ae53ac6031846281df03bc088471f8bca1c7a68cc5f71a31360618c8d809d5f0dfc1cf45659a5a08f42b244bb8cce12ea6c5c4510bca18926b1c6670f660e6c2c68d63093115be08f856e889f113c21345659b1613920e9c1d30ac91a1632a86849a43113422889ec8c2f1a3c30b473587121282316cd211a5e18b22dcc6a50f921cd41768471069616e42724d8182823602265c4cb10413ab6303834a8b0b19fc308858486cb16cc1b246178c2e36221afc23b06bd1dc633587709d5707fc1184ea98bfe08c2753cd2f009536fe2a985a7177530de03a8c368c170d5c304823b1b7d0b4e169855e86bf182c1f8835e9cab0fd472a4ab78b362ada752cd0f0d063442751c67d0c9d1c5e3bc87169c0b181c1f887329b370d446cd47979a5e1e5a2dbc6890b6d21ee3468d2d10f518d62ff85e306c916de2db86350f221a943e18e048b6f16f42db4e099a1e34242438c5e946f12045378e088e131a4430a870890f718c43d14873946e21cc28d887a946f05ec2908a36874b0f8c1d24ea1940204d403384e29adb0cdc6b64e9f826a0732747ce4707da3a3a6c4c5f7005e362274ec3e507493a6e2f785709d330aac301862490430bc4410472f8a9a18141fa872e88bb106c22e841c8c6316f431882f8861b0cfc1864e558c161cba6b8c235055e35c472a82588b170104021858a9d2f07e4389c7130df527262fe89c8939b050418c89cc9d2b050455949cd939a1e5e1a18d80872b007c1ca8e628caf195c3cb4e938b7e0bf2748c38d0ab91e5e33687969d1f01a42d8488182822202746c1bb0276324238dc3f50945100e201862488bb11741d0446f88b20fdc20d409581a6025204fc09f08de08f438d4e8b82ea2d52237c46f15a70fd4272471f8c021c7a4e4c5950c45248e491897f05ce2722567c96b05e22ac2565cad3159616445674ad18b362b425f7c16d17dd3a2619b82450bee0c3c31e8d2895e701dc049427995e601d413c477f8bc2166c2ae877f0c453a1e06980989c4f170c2e8841498870f941d04c3f9c4e0c3a56acc3f02d2310a4bec97d05e22b520fec01903f93a1602a875508a53a0e0338e8180d60712621cc3f02be32325e5cc4302d205b45e54c3f987e05646254e7f89e62a22737ce6f13020b9c4e54e7d81aa387a73dc447082d39e62d48e7781ae071273ac22f058134961b78d249ce7258c17589ae8107020c03a841a9ce339bc2838a2c9cdf0bc417789249cdb036c1604e6b9cd613cc5594e6b85de13cc4dc4e698082053a733ce130b5e15a2692c371198909662f3825892470bbc1788922876f0edc2b5c56b1a4a15c2732c5f304ca15ac2b883e70f41398e2b88e1303d93986335867114b9397e1a68e0a9cbb091c1b083109cb70d4c363458380ea025a139c59b0caa17846fc804b05461f142c182729cb30d344c24e57855637e22efc6731a3634dc1a585bb0bbd39560aa83789a77117c69d4e5386e637e26f6c01b1bd937e62ff85e10096166c6fc465b862a1784729865b0635394e0f0823504ad1cde3db85bb0e6d18b60a186c70d5a16ec2dc862d094539461f083ba814f0aac053401b802e006c0a54e4f8c120aac3a086c68af317dc12285789c9b36b4025436586ca0d2a700c2c7063a35e218dc2c706363802514c59b145116d618c85b48e43) (ReplayFast.packedGroup 6 0x4ae0b98ade8253026c01680310b9a17542a885c50aaa3b6c072812902562d7c5ae819f058607640418adf073e101c1f383db16c211145ad84230d0627ba0cfcb5d16be026c2e685d5007e010c1568b23088a1ef45ad412b8baa15442e285550262065c095839f1a86106a095c131032e019c0e2412981ca067c76d85510aa615541f1839f0822069468f81290a7614e45b14129890215442ab81af16be2b7c5ad80b5079604a466f8069025607c45918b4f094e1244705876d09a22d820d7c131032e1eaa0d2c5510aaa0f8c1cf8edb08b2116c21881a5035e04c40cb81c6835f2d7c5ad8cdf025615645918b61094e1a0c54941a581ca18fc32484c30a3a0a120cfce2500d60402088c4f913d500b60888b41005a069429b8210822304440ac8b58822300b40cf81a4805b06940168b15035e07d40728b4102b204445ac41f58c72192424c802d162a37ac5ac81f50c72192424c802d162a37ac108c21116b106be31c8649093206bc5ac82110c72192424c81af03ea2d620d7c5c50baa10540168b151c9637ac1498b41002a00bc04b81ae855b18fc324803f0086130a13fc03d1b0908460b7816d17222ba475f8377170507e65ba880083cf04cc1f484e0834b079c4b884ed0349079e2a885530b4e2e940d284ed0db106a627c84ed09ee286a0d2c02d162a06940f3882b005a2c542ea86490b8a18e451b8aa514c6142c24c8a0b0266105420e80d503b206a45a041e78baa17140f381f9010e1074106c5010a06284a0fcc02d162a18e432481e714d6126409985d50b8a2ba428085031062284c0ec8415168203540d4c1590351079e0168b15034b00bc0f38b59034a2ba477681f582b22d020d2c1a503cf00b458a81310af6073c5a080d1035f058457441a9839e2d620d2c16d16b1068e0988e34829f00f477740858aa61554761402d805a2e0c13f814f02e62ba406885d50b8a0444042414f805a2e0c0a781a30391053e1b78b98805b154c2ab814f15d205940168b58829f154c2ab81a5005b00b40a78b76834b2d644bc81671d7e2e420cdc5570aaa00ac39b4199844e0a3c1d941118a8a2e9a06bc2910351021620a815f02e62d046e28ae880c314f40e4402d805a035c03082e1165604b408881c480c302143628ba5174e1a0c0304111833606645cc820d15f902160428ba50aa2154c4e18ef3137d021606b802d04f608bc15f402d974e00b4092812916b2018675b8ba2805b018401681f9042a2ae401c8b6b14f20744698402d83f2079c0168215007217542eb85510aae0b8416f8b2b173200fc071862b058604440bd81af034a02145ac8afd1682364c09281f5169629e46c141f98aa2154c1e28ba70f4a2e9453a8b71079a036c29f8d4d173d07d605b80bd15fa2ba40d7829100e602cc05441e783ea2d6455c81e705c22cac58a8b6b05b207440918a59042a00e403082ef03f21b3402a82110dca1d8c12781fb1b9a2e942ba8b9f055a0f741ef8ba1174614c424284d4855b154c2aa84bf077d07e62a88553078a07e43d28ba483f30f145b883cd096e2e7a0facab903ce0b7c5cc82e11656035c48d41e7962a048c52c821503ea00e45b581d105b207e438786e51a7e1ca40f382f500c21b14366859f1749067e2a18ba680c3085405989c116d607440cf8b831df20ab45ac86e51dea07e459582df025a01845cc419f818602e41b780c716b22bf45cc8ba1174e067c2a281c8855b1c1c156872913822dac02682151df22d641888afd016a2ba416a8e19002a044417a82d91c2a2c52088c2e105be2cac5cc812d0336044216ac24f04d236ac16a8b9086233be45ac870713822dac0e880b30bae192c01e8efb049e00bc6d58df305aa2c545c881311dde0cec0e2819f06213bee01e8707055a1ca44e08b6b009a08542eb864b1df62e6416f836d05ea2e4416c8b151dde3bf618883389df70a4415d4e2d84d20aea156c2ad13832ae45c180b9017e0dcc57e8ae9172209bc5fa42ad83ea0bbc1788b6b03ce36ac12782ad170627045d080c115d238b405d8afc9c5b01cc70c49c18aa2154c7168ba50b22166c4e04ef986ea02dc05e8b9115fa2ba477bc07301213bd610a82e103f109fe1bb8b58841b154c2ab827b04fe08345bb4ef38b22163c2b24ef19de205f40bf8af48413154c2ab814f844e08220a3c147008217342eb8361029e051e32581469de32c8c0c48af89ddf00b42ab855500f603940104e75860a0cea440c139110137366e68e74965b154c2ab822904112c9e5938b330aea2cb23b2c76516a13bb60ec80571c3d3bae289862a9dd315442e285550c721b3c3d783a29dcf3b9c5d44ee59dca2d6a6d8cdb107b20f5c5d84db19b622eda773cbb30aea2dea772cb510aea2d82771c49d1c492dc61e983d91745079e5b581e716ed2db65cf855b16d92c3e5b88487161d3b865748aef090e2b620a3c1471cb93b7e29486c095172a2c5b04147828a051c1614ed79dae2e22767c22f1c152c7e2a885571d9d1e3e3c78b1e84a72b7c5a98253169d2bde5908af703062ce276ec411073d12de2a98555096e0efa5b3cb670ab62dda76dc4931da52a2e5458b4e9db3110468f4a4d8bfa18045264ed79622121c5c14ed5833607326e6c5510aa6019c6e64ed387ca3892768c61f171909962a8855704ca3b3e11581ee9d9b032c0e24a7196c2)) (q (ReplayFast.packedGroup 6 0xe7c61c803d006217542e285571db62d7c0d88b5d08360f5406480730042037407180fd16461094404811f041e08a41178b4f16a22d4c01382e103a2031c6f7407b879a01ea0d8c1f5078a2b7a03dcb6104ca2d3c10e802716ba0f5c03d8edb16be06c45a98a71018e094c720805f1645094e06387611db62d7c29584570802101c5f68ade836301ec76d8b5f16ba2d8401e80310aa6155c2aa819916a206c40608adf00e600840718b230d060b844e18ed91dc906c61328b4f03322d440e880cd00f63b6c5af814f16c22d741eb821d004e00f401885570aaa0efc56f8073004203740718b23023e0b846f7407b96c22d741eb8b0d03622b7c0608253024609945a7819916a207445b0821d004e00c45ce819916a2033401e85570aaa01ec5618021164603746f782e301ae2d5a129c1b116c209942eb85510b8a154c538825304ea22fc77988c283632c3401e8031036204641848b22836300f42aa8557006201cc0108b0d16ba2d841328b4f043a10a40638b5303620a4416d8309958625d216dcb57169e06645a881d101ba01cc0648b0d0c92175c3258b2301ea0b8c75f8d4f16aa0c2438382db15760c8448a41b1807a15542ab803100e600840648b0d0c92192c05481b101ea115675f8e8a88532fb45b08265169e08740138b5d07ae10a4273876d0dbe1d8436d86ef007a15542ab803100e6008406e8b0d0802115476984810b0203ea22acb0d07ae19242a885530c722d7c24e852b090a115c51484d4885319242a88639007600dc5ad8b2307b6130425b849c84cb17542e283cd04ca2c3404d841b02ea2fd41378b5484cb2d841e685510aae3b6c5af86830852364c1328adf02ee2d52214ca710ac90f3609483e31c4a07d456f86490c7212741e2c14f077f058459c431181060c445b141299db604a45864311805a0c440d08b0487470e8c1cf4311960a0c4476643a38baa171406c8e0e85ab1b644b841af9766108c5d6419f82620b52088c53b035d040606c818d03122b9c56d853b025a3b5204dc6490aa2155431c83a3033e0e7a041c09b005a020c0808b39058607d45ae80bb02be2c3476d8b5f0a560f540888401077e2d6c21184530eba1e346e4805f1de10efe05d809b0aa6347c3cf842108a612fc3ae8ef10dcd04460fa8b5d013617342ea85510aaa0e7c03383db013211145ad802f02210b0e59c816115bd0406041802d02020b0a1d9cbbb1da22ed2161c09b006217542a885c50aa615541618d1f06220ecc02e83c507c60f9476584290836037407183a31bc214f429484810b8a175420d86390d3a0efc0b08adb15d62bbc0c484a70add0efe5a18b450223108c08843b38baa15442e28555073e106c06c83b30a8228021d9c5c50baa15442aa839f0836036471284810622154c1618d1f0c9200d404d80310c7212741d9805b041e10a406e80e3077e2d1c56e8b4316420f2c01180b5023e129c36680490dea14a46ae870a877f03640b08adb15d62bbc0c484a70796376c2b743b39c4a17142ea85510aaa0e7c20d80d9077d0c462a8855500d601a403181351c4a0efc1cf42c3813617342ea85510aaa0b0c22283e301b20e7c188813509a10c462ea85cd01360b0c22282d58a7638d2161c5d50aa217142aa83db073e10c420d4101805a15442a9855501a2040468f83db0f3e0e7c287851d100613440e34101805a020c16181f506222ea45a182d5017610040b1815f17262c5c76d813102022eac71283d50a560f34229817b0dce1d72188c083005a0344188853714010c462ea81f50b9a026c22282c301a20ecc200831101760f2422a817b033a13440e7852908a61d843ae86f90f1a37246118b471642000c38544d180d601a41df8e2488ab03441e68e811c490f3606886490c720a7c24e43bf8c9218e41cb849d026230bc07f43b381a202640178111876604444f843b389ee142c52342c385860c460fa8b4502be2c640988aab05bf14f45da42c38aa6108468f84231686057c58b8edb175614ac16186c50d062eb2161c9710a7a2eba080cedb17560f9c1cb8bad0202005404882c285ab03442a88555073e02641f383e5175a2eac0b18b9304d20b0e5c2861f0d061592142c6490c7212720fac5510aaa0f8c76e41a58a8238ca095c03f01d6066a094c5510aaa0f8c1cf84110255020e094802d0c9215442aa863901060f8c712839f093a10440d28533032e37ea041c129005a154c04181f51a3e1e7c287857a83eb065c14282c30d6a07d471242c38c9218e429e8537093a389402e8ecb033603ac59a42858baa173404d8445032e18fc32485510aaa041c0fa8e2507463b4c1e286b50802130c294853d1dd22ebc5da80bb0846114c3b0876b1772047c25384cf0a1229020fac1970c9215442aa863903ea0e7c24e85d50b8a14dc09a841b01a2071a0fac6490c72067e1f2849c810704a401a802d0baa15442e285530aaa2c345ae80bb033e0f944018795073e10f45ad8b230802106c0418175084604645aa809116a607d43b084550433169c53841f5804a15442ab86df041e08640f88b4e833f04a404d802d0b9a175432485510c72067c222849d0981067e5ae8b5f0252067c016863f0c9215442a98d1f16b6108c0fa819b01d6130c59184a7147228ec1088b610b2228fa108c6490aa2155431c849d187107d609481a5961a) (q (ReplayFast.packedGroup 6 0x2bec0e08b5301660224098810c811302fc05a8afb03822d4c059802d07122c4476b815b01122cf43a8819308421eea06ec1f50072044409580850202070410480dd038e082401c812b010a2ae40d18126838f154c5af8b611dca1a0c4e140dd841200e409580850eca071c58f802f01ba2cd41708b80838f15442a981e716622ccc59381c703c5079e0f3802d071215441708b7916fe2d9c2538683151d04ae31f86490256130a0f3c2e116f9049e324802d071218e424f85510aa6049c58781f91b5e079c5db41278aa2154c4d089a3122e049c39c41f9805a121c2658977135507d60888101015e02fc05a80c1038202cc01683890c9218e45ae8b2f15fe2e1c5d8819916f60b840868131093e2c6455c848716de0b6448b4111815e03040888bb5018207045ae80bf1d6e2e1a0f3c55b137904460598101140204420e3c02d0712156c5b382e1164904461f48101015e02d40e080b315f210e42334101815e040429980c103822d742a18bb4820302bc06081c10c7e192408084c30a1e048416f8b5c820302bc0e081010222079c0fa81c70a762c8a0fac53b16bd079e0168389039b17542e2841c838f14a405f80b503820134028802d0aa2154c29d8af916a62d6c01c819906fa129c77283b1140e2a343a7838d0ece133a088c101015e030401683890baa171420c8b2f17522ec42538bb1005a0e2432486390932102424189f4820302bc05a80c10aa6155404283c308822bfa057cadb02022bac08881c115be02cc01683890baa19242e28639100614ec577841d09322bb4202848301762b5c0d08b7310d602bc56e411182022bac0e08adf0222200c0d08ad701762bb4042812b87ba24ea088c10115d6154c2aa812b010a04441e1412b82022bac40181c115be154c2aa86b5077a24ec088c44115da02ec56b40af8166062c0c48ae715ae06c42208aed015e031c1488ae482030404016837d15b6070456f804d0712044456b81a102562bb40638ae503322b8c0e681c70a5214dc7708aef080a129c1da41cd95b22b6c01683890c9218e409a8ab91dc2127c57082d91559071e0e08adf0166071a095c1c115be044456b81a10a760722088c10115b6070456f80b3017602e45768ae50a7604440e7803915e22b64035813512762ae4577896115c1044605d8aed01722b940e08adf0a76129c7068aee82032b6c0e08adf020212942538aef0a6e044456b80bb03ce2bb2088c1c115be04c4059810d83420732080c02d06fa040457680bb15ae070456f8131009a02cc01681a11c522484577410183822b7c016837d15b6013402881f515ae02e4572803915e2044456e80e10202043437d8749076215d409541f583822b7c0598131034214ec0e340a980e60a4405441e38d062b1a0d8c4350241049e016838916da15d45b341218aa615542e9403987d63b3a018ce97021500b60938039024200b40188edb126104ae1048ae2824300b40188edb00721b8c0908ebf024e05bc589412782d200e2090c02d00623b6c0908038813715442ab89e11b261e2a041c0cd1c7900c601c81c3007205b43248639005a020c1f18e25093a1204018803915de049c0ac8add029e2b5c01a80b701363b3c1bb8ae481372bbc2a8855315e20f6434182230dc221047798838810700e401685510aaa171401885d508360e7c035809b02da056466f8adc806710842934031807200b40fa8031018a030c0d88b8700e602440b78b94806300b4324863900661274712806700ba154426086c503ea00e40188573010604860ac81691615020e49e81210c9218e424e8db10a5e18fc2a885530256387c26189dd005e020c296850915222a5441485930b22134a041c93d02d225da019c1f90d8a00b40fa80390b9a1754041814f1b9604ac0ec848100860ab44fd8445080200cc58180e3035e206a019c043025608bc6d8852f03c609d401987550ec6115c5d88ba9165e129c26740338066154418485910b321f3c02a4309806615442a988350fa2168402a42758aa2154c2cd85951069078e021812b045e36c429781e30eaa1d8c26a8bb116022eac211845283c717542e68043088a0104019812b045e36c42a9827513c201543e687d30fa2078c7734275825608bc2a885571b263afc3c5805502de009c5b441f382b20c22041c039024a1b140fc802d03ea36c429785510aae1a1c02f8481010609d40f9826f061305bc59f427582b200e20fcc02d03ea1b146d880390a5e19242a885570c7201ac03481171c4a120424e805f09be07c4041c039037200b40188731010605645a38b3b03f22c82041c159010509961ea84530da2133a129c05b1c1508be093811b16610846253804883c7187c57d8423170906c60628aa2815306d405440e3976e2b145d640dd8a8a1b0a041cb470d062d2201cc02d062200e406e80e30106192431c806b026a3b8a06ec0e301b904a6070818b0add038e2a8855500ce0e8a06ec131010714f40e7407b8ab2073a01cc083005a19242a885550c722be403d83e71872038c76780390252127201cc02d01062be4071807b07ce382c5a9821f16ba031c5868123004a15542a88c3909020f9c1cf803d006217542e28557045208b45a88b4f0b0200e40d88b5f083601cc01080dd01f61bc437984e703c610f417084b7164506c6262821081c715442aa807b07ce) (ReplayFast.packedGroup 6 0x29fc522409584ce025226ac2150446087c67644d38aca114422689ee89a319fc26144cb98de32440c18c1484fb09f40c681810316302213ec09d02fe05f4606400384fa000a263cc2b084633fa1c9c393004113060bb8bea897f057c62b44b782861b2c69b8d7d1a390a8605782a0893f0cdc084448d8c223622243c86105ce215a16bc0e51b3d03ee08e80df05ae03ea222c5cf0bb2111223dc5d50b9a11121f5c0db07d6118a22ac2cf1d250b460a082d088a733642048be6889f171434e44419102219a066c0cd00dd10f61fb860f088910d66978a2a88530104114806e884b1c946d24419994a32c430f8cb68807172c2e18e6887e3230417788ae85fb08ec1ab82fc85f30b1c18a82f887cf193c24c838900590f3635086a30c7a36621e2c5ff046a0abc1a483170ef20964399879908050efe33082c70b6d0ef60358d7a8427162c42141a986920d2c6978d94828f032c5b940318352282c200850b028d00262638a7a800b0abc15288e48007084c00486eb0142000c0028030876318cc17d4259846a17fc157871704b10ebe0118027055e09521d6c3e308c5051e0d4820d154902be0578146874702bc69d4321815e15ca188c0af08f5080e0578202857b02bc15e430f815e352a010c0af004101be057806e86131a4c0a64211823e0842180c6490e6a00b217bc6911d450b162a5865f058a1e8a171cb1b0d3d0b7e08f84a70846099216dc35112f50b463388300856b17fc32b42a98d1629da053c5e1014d068e22481a285431a4c6b7420d89da0832148c5ff0c050a1e1908d70814f17f4053427f8c02113a12bc5e704ad08be1a685de80f300a403c422780822afa104c7ff0059081e1a18d8083f7099c71b41f9815e0e6c23c82bd0406023420e41f58ee21cb42ae40a38c6e18ec261400f801e36a2003c6ed0e92028c00383ac83df3914049826d00ed079e0338dd283c719b430083ab0b2a15dc3ab8426838f21d4284887e836300940118bc483470fc430084268337118c1f1849a8333317c0b28bf6829f0ddc1b78cd6824f0b6465c41218d3a17dc19c4111989605cc5ef410d86ae1e12085c31d02030b1c30540f58bfe188a06ec5ff050d0226044841c81af152c3c940af815e201c173880c815f0bbc17887f681531934250409d9922306c63c408987ee119a042ccb518ce056c5ff407b808200f42ed85d10541013e067804e80e30f6c7574051828a0b4472e404f87ba10d4231404d86a60d1c46e402b8d1e1a4c19d400f891a1254327400d801e00ac0e0800d164602cc03d400f801a022401683890baa1714007802b0382003459180b314020034599802b03822c8c04480b3005a0e243248639166204ac24c8483010a01140178e1f164214b40d1815f12ed00ae0e0800d164614ec0068089005a0e242ea85c5001f2cbc05d800f15e90036006802b0a7600340598a01011200ac02680b31a820054006802d071219242a885570c7212640958deb010a073c035806903de207c70581e7024d013600680b3140200b41c486390c921264017804594d629bc70e402b801a0224015802d0712175432485c50c7210542508da3005e0a4a015c00d011202cc01683890baa171415a8e14801b02240e0802d071217542e2800d16ba02ec57c800f882a2fb2006c1c101522ce40708089001a00ac5a982a90382022400780a91672038400686490c9603d405980151a8200ac5a980b915f204445a78045165a2d440e8802d03622d6c1be809308020134028804f0eca3bd46a787150e8a1bf41c78e43090236a45af4045838200b41c48a8b005a19241c485510c72142428184f914ca06cc54f402b802a2ce404880dc801b070459c80890aa2155c0158af9017201c45a98d9300722d3c1048101005a07045ad837d16c20114027802916a23b940e8800d0d921d1c38783af013a07ea054c089038200b41c485510aa6155c0548b5d015e066c015804100862be405c8b531b2600e45458ee5106902be0e0808901ca035c57c80b9015e2d4a06bc1c1015238fc5ae40af88aa2c32054c0890382013402780b30aa2155c05d80c715f22d4c015814f1b26035c16d400f811202cc0078e1f005e070401683890c9218e405480e5161a1284244817516aa09bc2c08958815307042a9819b005601740208043108a2be477280b91d9e2d4a007c0890382013402780b3005a0e242a8855716720384054800f00562be477880b916a6364c01c8b4f151602bc01782bb058209ec1138b510eca042c3898dce815f00e4057810188620482007c0a903822ce404480b3005a0e2400a8d41005e003c0808199021a1b145454199805a2d7c0958483010a297c2538b5a8203070400a80b302223502007c649011202a400a864b01ea07040598d41005e2ce401683890c72120424c800f021a0404088c26f01b904060598089012610046a080e103820134028804f005a0e245a7810104d22d4c05c8af903622d6c1be838f0e8a2a2c114876516a207446a7410d8aa22aa42768533157904060e080dd82c62d52054c1c11672022405985d70c962d7405d80c715f22d4c0cc8bf51dee2d440178b55061e02a45ab82e305ee263a057cb391de215442a98557110e2b240db82071dc900ae01585570aaa09fa044c0af017e040408881f50256021406e8b85165202fc5c484a7016a))))) (q (q (q (ReplayFast.packedGroup 6 0x105c1f2849309c5098e131851d08c1098e25d81cf04c6124c36181a5039a12543dc8729896618ba25dc1cf07d238c2131c3e90d1e38c424a84931c3607343c9862e839f098c2ad84bb00421ca426c8e2f09b6073c03280310f4e1d22394c2630ab612ec23a80210e2a1ca450080650e93363c20c4729834a098a25dcea104c509c606c846684c7008436d4145896a06da010c4bb0ab61ca401086651c361a7413885828043147425d84db19be0082078c4b30b8d008639480311bae12ec26c87291bc61ca403a80f10976136426d855b09620cfc19d826f04c6023c0a280210dcd1ca625d84db0ab6337c3a444d59d1e1b9a25dc4bb0ab635cc02287a71d1e280426a86e6829f053c3948cfa819f033c763479589da140427e89f68f2719f4360478d8d321b0a3b5c51b0d811d563498d868ab7147c36044d58a3a3b220a8c4d5044a156a079c68f01e601d470f833702a11cc63988d408c8f191c325862e83b71e9c1f283f91d3900862f684291b1e076c01047158cce37da30fc21f043632e22fec5fd0ed515b617789b0852b15b414a80f48b4b01c42d2879e88a71d5422945cb991a326c30f8c9683d707ac2e546e585560abc44942b985720adc03745d98bb21c5437281631879176638a86e51899171e2e8862f0b8e176420a478b9c6e18ea38bc405080e2f941b88bf88db71c5c36d8bd502e630f236dc16102be2f1229fc53f0db6314a2e9c4ed0a0226521c8c1110ba6187c1c8853f82d214fa3c4c7311cf90e4e1c985768f0b17842f383f08aaf057c2ab476b944e288a36fc3ed1cce169a20cc6df02c210623a3c3ed0f41071e0e384f309f221e23a2c7450e8e315a3a2c1690e891d960f48570818f02ec0638c2a8ebb167c0af84188bbf17dc6fe45d38bbe174a3abc3e91c5514c629883f08e6f35dc25f40bf817e0304680419983323332090c1210cca0cea0b5c7370dbd0486090833a82cf05ac0b38bd08eab101c2028be48ea3393466646e78dce05a42cf474f9cfa17e46a9814c8e93065c727474782de317a3a2c17519991ce61b88cfa8e6f05cc2cf4735996e056466e471582ea1b940af8c8e8de709a437944bf8e2a12fc0ac8c4887f3105c2fa87a708360fe41d0473382a6059c65347318bf2098c2ee472d87ee38ea394c37119911c967788af68e2f05a40ac816d17851c560b484bf897e32722abc17302ea2f620adc15b02ba2fda0c7c18f0aad008602d80208e2730942118cea8e1f30d4658818919151c2e0ac816d17b51c1e24a862e8dbf2fcc600861f17f9055640285db02aa1b7c624459f8b3e3172376c41902b21b9a2cfcc690c3e31922bbc6ed0b3d060e1348e8682ff15dc0bf8c17030631d237cc6151b1105fe0bf817d181d1bce15d83fd06791bb60b4815918890c36186833c8dcf3524664448b830e122a372c16902de056462046d18da232ac0be8c888317334463d818b192d1b8e3f9816f02ee2f7a001c11d00051a7e76985d08af7381c1bb857a8b17162c6ff46578d3e195c0b1817717a91a7e0b7869e822304440b68169178d1b7e0b28bda8ba317142ea84148b330dbc65e439395aa187c2cc402184060e4c010400385c2000a190c32116c112ee0998dca8113022420b425d84d609720aac15302aa2f3a1bac37706e9083625d898880630834018439187221744088861f0db705cc5f346d996aa058c59c46d18302061463946cd82da2c22265c5c30a06132a364cd21149234842248a1681cb01d407281508d6b195c34fc16d02b22f6232bcbe102c2323a326cdd1012518ee326863b02ea05dc5e2464d82de05a40b68bc88c772f840b98c4c8bfb166c2ca8a1e8b3316640b48159188d16662fe8390824b04942cc448b8916105a317c1331015180e0e184ca8bfb057c64d45df82d205b45e745db83760f7a2e9cbe902e631522e8c39102e62fa22d0c1690b4111f6157847c8b9f17fc52645cb8cce379a269c2af11460bbc44c4387855e0aac44642bd89a625c2010c021057a0e1a2d0c3770b41049e0938c4a8b872b345688ac88b6f1974317458b87da1e220dfc4cb037e0f7a2bac58b0ae91666091811d1875163e28d851f094a16642c7844910e1163e2cc886e86030fb42d88d5b00d20c0210cc5530431162e061858a8aeb162c06380bf17cd12ee2c7859b138502261f4808887bf12ec442859511050c061ef87a8830f18e4180409d830e027225dc59b111102a631e80a884fb089425d8d5e845b16bc2d3822d1d35063e0618574813b027413e8c11031e31aa1c8c39118a5155e2ab857486eb0dd462c45a186e2316a2cfcc5302be325a2abc0c70aad156e10d822319c10e46625861f18a9009e013855b07a60e422b9c0370ae5164e6158ca5031232022b9c0351811132e2b98970819b00f4066418784fa132c0c38185180d162e2c580bd018a2fc22c5cbdf0182330a2c0c5810b26162a2ccc451089a21a22c9c0c101762ef22c5cbe7016a307a2c0c0bd018a02dc5df457b86e233da2bbcc9d1842062463f45759b7236d461445738b2a2ada2aec15f1949156615782ab11290226044846888fb0aac44b429b855e0aac4484249849211f414d45578172307a208c411184d0f6e02183db00dd14fe0b68bcc8a63166c2c788c48a5f037c0874211806e0842296c2af05561fd2270c0d508d1137e0148d4484cf) (ReplayFast.packedGroup 6 0x18e4325864907cd062e03881eb07b505f60be818a830b300c0c68c3c83033494669837719f100ee01d8035183902a60548599199505f60c2818102fa321a0c2cca9030a31c20dec5f30ec906d60b68ccc830f122463340d581aa39146b38dd48307190424c416582de13020aac0d51b89051603388a4825f0d741ac820c81e726bc1778a9a81df17fc75584e4819f0b1c18a887a819b25741788a84815b28141e288ba81530db41b98cbe8113152c2f083a681070564653408185de26e203ec4ed0a02283a03cc02d081210145764039805a0f4c1e38bac80570d241a8884c80430b3416389188037008400d85530aa200b41c480391c1a1d1c015851f0ba2060c03c8b6108a617f203cc5510aa60202015c5510aa61b040158872807300841f4812f0a3600841f4812f1bca006c2ea803901e61b044e34039834a00e42a885530d7e2eec015c60316c5006e010802b0d1e006c03c84750cca383403e8e1b0f4e060c07784b30a3a0ee4317826302a901f63b5801a80f3006c28d8082803700ac34780cf004212bc25980790a3e006c332870704c6383403e81830db501f634785f50432022200dc0790a3e00ac0108da91c1a006c0c181bf066e053436d401b804200ac03c851f0d1e033c2fa82191caa02a468a841b082e1e3435b8381037e089c621801b1cc901e6259802b0d1e033c01084c501061c1c70686c10f4e386c0c1807900f9020e0108da91c1a0884134808280f30af403c8a7b0d91022672a86da81071b04727407d97fa336c0b28c6480570084015807d03b6011426c84db0d860224056803d088610fc04182b9067d02b601580450d86008403e81db019e12cc25884450e0e061c72740898056146c010807d06d600ac02286c3004201f40ed80cf096612c42228d770e0e12fa041c2bb0112097203ec51d0057011436180211c1a00ac25985250d221bcc3838e4e805712c425980211c1a011436184db09b2147c015807d036a020c066830d056e162413580ac805700847068045019e08a40de8145005600c2114c021045209a47168361067908a60d680211c1a1b0c76240ad81121864056402b89b600ac19d8cdf060e12cc2454221837e008210cc6151c5a377a0edc1350d5d06fe2d48d730b82138a03cc07905f611344f941bd9d7e375c0a241879d7e12fa067c02107d204bc6f283f7019e146c07986c107d2271a079c5a90c2e11fa067c02107d204bc28d86bf01e637ec02280cf09b6393c66f8ec481e700841f4851d025d02261468b6480f3114417d407786ee1ce2003c781000e1bea010c0770112154c2a880210b4e0eca010c089005a0e2403b802107d201e407981cd1c5d01e6227802d0aa2154c5c68b6310e608840e082d507be170c0de84fb09fe01e42588bae819f12d425280d51bc6138420980cf08420fdc21b874f045a2d345b28b3715822c1a079c0d11d3d033e21c80ce81e303ac6cf40a99c36076c20b4089811200c4054868f01e636a2044c0a9011201dc0c38493092a03c20c3c0451c3636a2054c0a9006202a40448021039201dc3d384d509b211d4332869d094217dc1cf8019012e393a054c0a908ea1c5403b8021039202240c386e701df363c07785a6830f02a423a871500ee00840448187060214920c3c1c90dcd02a603b80210392022402287a71c361352044c02100ee022401880a907d204cc27184950042061c1848728830f02a41f4813309c61254249802100ee02240e4818708b63b1420981bf0ad20ee42658734837f1b7c21483fe830f0fa401080770392378c76240a980ee00840e4808900620fa405483091c9e102c6f184370f1103be11483fe8153072425f408987d21a3c054818707d2072407787a707d207246b984690bea12fc0fe814d074215e473e808881531a3c1f480a9030f04cc27180f389661c1a077ce1b09c2393a054c1c90e6d01de03b86c3005e02a40c388231c22175c3258efc815301dc361802f0d8200840e485530aa2169c6b9851b1d921a7c10c8099010306fc25d407780421b0433e807708ea02043c6826281031b04010808100ee1adc348867d0e0e136c0e480a907261b6c1808df10cce03ba040c021015203cc360807708ea19f434881c90f1a1b0c31782630d36128436d85770b1e1a442c58715081a18346c78065045901de36080f307da00847238e8f00d201642d7801b8c1a1a4433e8da91ae607243c686c30d3601dc36d801b01020c4203bc07715e608b46a3840d0ae103ce360867d0d2203cc23a8021039202a43c6862f04c60e4a079c02101521b0433e8da91ae607243c686c3072203cc1c940ef81de0272054c021015214ba007c463001d02a623a81c90d821e34348867d05ee18bc13180a90ea61b6a297c76b1d910c46188826288c718f432344618d161cba1e2c5e50789107e08c841e886b046429744198cc635fa000c11f00010f963d7846285f7292c2248a1c839f0d640e742638eaa0532026c34f009908b603b8730839f10d417d402184c6073c11684b304c6008424a84930ab6171c018868f089e18ba116c4d9045900860e78dd70041048e0918c4a84c736a46b98a010043156c01084be845b14746f141cf87ca00c401081cf04c611842ad8493092a1364347844f0c5e19fc1168418897705b4578444f8c72113a230cda9039d0f9613181cf0266)) (q (ReplayFast.packedGroup 6 0x3f2044c5e70caa166c128808883f30bbc0f4c2f1122903f61b986010d521f047248339101e39242fa893304d6277c2f6839b04de07a41d1841d040607e407e871484d70b144c6423f93ce0bc449a423b93aa0bc4495423185e223220e5c4f70396273a0ffc98705ce24b20e5c2ef1305033e4e882f1124d028641085190142033a09fce7114da13dc50140cf819e04fc73f8a60827f39ac0ff40cf819e072c09f84f3019904fe303813e819f033c09e81a389e603ca09ec94512a2042e303810a81e725a41778918819f03cc09e84f3034619c41a480cf1b19068e1788a44827b0b1c1688a6681e704f40798319034507fe4ad8a8114da28cc18e831e827b17fc0ff813d0216033209fc10b14a904f611884f3027a04fc4b442318ce217fc11782f705da1f1c1b6422f94d20bc44a8400992d200244b24207917a2a9c2a581e1084907fe0e5831903fd072e51784f31469033e06787c0827f0c741a483be8143028409f897c83530bbc4d9413f8aca19ac09f860706920d2c3e0823d05e2259c17b895e827f290c51e894b06920bf2050c021014206a419c8e490722020473985bd027d06a668c831301e6068e192833b03460bbc33682fb1249068e17b877b0d4a081c4e5413f89ee0af2085c14107ea0daa056ce030c4a021c1f78eb48143008408585ff02f6028419c8e490632068c09f83d30159068e0d18d170f8a1f043e48719047a34b436b82f703520d241788287113d06a61a4826a834717fc0d181a9028208ea0d4c9eb078a22d20d1c9ef078a22da050c5ff1a320c4c050813f03460f4c19e41a387a62a1209fca35147e251c0a083b28143346418981ff1a2e1f0411e82f7014204f617782f11231028668b87c1047a0bdc69687c50ede1f0c3388d19062617fc240827b0d1a25a4417882d06920b1c0d485b305f204fc09e85bf047e028450881a3154e1ecc2f6839b0b1a09bc73d8620834720b441789690d2a197c18886b10efa1432050cd170f8a1dbc3ac86710892068c38f81cb07520acc37480a083ff17fc1178a7f03fe08c211dc671047613dc1788936847706a44a4422f88aa2912086c66b0ce626aa085c10d045e042c141823b09e6240211dc8e911e623c417b82ed0f8e235c6c6410b845e04340858e6b14f9042e117810d0c1208ec2b2866b02160a44154c4f312cd0a462da8a6684c7141c507422f821a0a4411782630507241427988fa84c70a0c18c814105220b3c33585b50b7e098a141c35f120508be1418319045d0a0e18c835704761cf41e382b902b21c42135ca85148a22f418d8968821b043418c85650506293c4888a99155e0fd41354283863219ac14188eb1202181c1e942838476182408585b512cd09ae1a28282821b0434724831306ba09ac47788ff1226241433682fb11a909ae7248313045f09ac1788345047608bc4b682a912c509ae11d8a5115362acc74a826a86bb3924189835d06be0b3a1e9c14107ea098a1afc34900961f0411e82f1119e3a4c468435d9c920c4c200829104760d5c2fd87ad078e19ac15c810b0c16050431483390cd6093c1af8e5712c9043618c810d07220d7447384f7120909ae23883f504d50c7e33682fa821b0a4418f82cf0cd604341e9814105e223421e9c1a909ee2342086c10d11c10b3e47688fd12060b3c17b431f86ae08ec1e3866b0572042c0a08949063e24e21e3c357145634d43e081411a5a2e6c4b4435d87721794117844906b90ee6178894286bb0d743cc8e98876719ac0d442bd8cda27cc50a82fb1285043615e8d170f8208f469682f711c6043449c43a797f605cc63043938b862b2a168c34905a10e4651684f715650e162858a0e804300841c0c51710410dce335867113a90db61a4834a86d70c64131c2cf0abe098a1b2c56d154d0d7e49c87fd12d2227c2f68d6303d20b4a15ec67113d634ac46f40219042146401042a988e2050438d428388e205046c8427f9c020c643cb42418756181433a854d08e20fd417b87770eea1d6430986ab0856109c13f8283095212b430d844b0b2e390415484610dd60904050402180420af454484f915390af61af8a871482181c4eb89ad06aa19cc15e834a86bf13e4066433d85de26a2010c021067a294c4f48ab505ee1dec35289cc86bb34dc1a2863106bd0cf627c833b81022aca192ca51045f0bbc4ce4021804208bc4f282ef131d08be18c82cf1d262b3a010c021045e178c2ff82310f821c9c19784f91716276a117c4f913b100861928671045e13e41a48021123219741b2431f8bca381217dc47102820bec17b422f8cf20bbc1668325045e0d5427c85b30f6e0c7c4b442d38bf207e206bc6590bc2166c16980d6861b17c418643118a9e11cc3c8430d8736199c73143098176348c6db42a187ee0a82180c59b0bd5033e23680ce85ff056427242fb858e196417d42fd828216e41c242fb8d1a0bfa17bc14115a50b5636983ba857b34bc103418d8c7e063215cc3571d4e0bf215bc3f50ee50a3602880fe84d70d1425140cf8cc2033a0a9cc5f199a054c6534269866e16ea131c3490e961b1a0dac1b517ed097607c859e84b7329c114c159199907fe0ff8e92800702e40014227954213dc50c422198ee0dbc63c4219842a087c6774185830a313a106c3e104b610a20f5c5a90301076e17882e710c106fe6df8464831b) (q (ReplayFast.packedGroup 6 0x3aa43e2876f0bfe070c4688ec105560c4c6c589391c9202ba06dcea90f8a1dbc07780db09da17fc07e83230546362c49c85f5054103f6294852281df03bc17384ed135103be1738d6b05ce174c75487c50ede0b6c2ff82e709da036c2fa852913760cdc46c85f5115a0abc2f382a10c4a11344cd40dd877a38d206dcedf01b6035c3ca40db9c3613b427e822e81af048460240cf89da13f453640af89da13f44a840a98a0613b44b540898a0213b450a405189da257201dcda3057a12fa004c021019a00041c0826b0f4e002470d80af00a200ec05484f7011224fa054c2af1d7202a41fa80cf09ee264c50440cf819e057c0b08bd102a22fca054c0a90d1219c42388ea909ee1f143e189ed13de24dc3c380d6819f11c4077405180a200d413382af1d72080c045844917e62ff40a880db0eae066a057c33b09ee0ee4516408989ee0b9c4cb403b89ee226c27b82e7114d0026066800100420c4c1c0826b007600242798088815328fc1788946811302a43d38e61015e0fd4303879d0f8a1f0c3e087870ede08f406787af0c7a03744ab895312aa02244a740dd9cc203742388a5b14ba0c0452b40dd8d12139417f813703fe397447b88f901ae23d2067ce610f3a1f143b787870c0e0fd427b89f513fe27e404489fc815f28c41788944815313cc02ac8b905e22272004c7a700a208bc13380550f5e194401a80a900122572054c035055e181c0548a85150619ac3a640a9855e179c30386890ce2345c3e287c30f0e1c643b787230d560ebc06e862508960bc407c81df08da2a9c417820703c2349c65d859d059609541c582370d6212ac2b14055845e3acc17885071421014644f82f1117900ee19d84f312b60b9c4d3403583521592000c821004203341c0826b000200d4737853d000b00141b08c830c7a125c2c1863b02a21b3405440058576001472484c9035a02a40b48374800b0aec09b85830dc60a6c07984f7000900d629e826b1cde00d4076830b0bb20d0415e823f0d6900d672485d90a722ac4343824d1b663452000c8210a7a39bc4108021019a0e0434d826b03d6091c1b08001007601445fa8e370b0639f470f8297019e063c143806303ce089466f857b0b42048c60c8cc1024e00d421184f31291014601080cd10420e041358e6f03d6000401d8361048e1a64028805f099238440a8828317be32fc1a68137039603cc045853903560a4406780fc80a304440d985a9069a0dc40d88137021a044c0e580f3024a13dc29a85390356160429f8573123e17fc35487c50f821dbc11e80dd04460f5c74283f509e61394235847108ca267a01dc36100a200ec5fa81b700be04542d48ad480771b6c0a88054800300841c08821019a09ac73781eb06c2091c34d86990546092c0578bf50b0639f470f829d052e033c0c7828700ce01940318e27044a337c2d0857b076e187c01d828d079205ec1028113003e088429a83a1030212042538000851b0dbc66740af80422084066838104d639bc0f5824b060e0d8412380af0d260a3426482a3026e0adc2b28539035615ec14e80cf1bbe1a0424787170573265c175893e856f0abc0e582e709a5072e45688a91156072c458428d86de06ca125c2a306c20144123824b051a2fd414e8297036e08140348114851b0ddc1b78c9102c22f8a0f5c0cd0d36008415d82b7051a0c140f58bf50b0639f470f828700c6337c2bd85a1183232fc6608351084623b417888ca83d7008418280cd10420aec34c811100be132466f8e11090201ac0f58539035615d42bd828317be31dc60c840705be0b54660428d856e033441082bb0d360c4c02a8ad517ea3ae402f8401036e0d0429a8539021a1ab40c782870f921b5c1bc80f302b231b46518c1319420a3464f429b85361b942ac81cb08f90ade18982b70572159215ec0971d5a026215cc66b06ee0bc417781ff118d0ade1c382af05560b9c4474291831e330c63b8cc518323304146c4f305bd0a1e6b0841507f635640338d4082a30aec2d4828c80ab01540b6815917ad0156646816117bd00d60a88c191896331c01a802507ae01543b18e390a6a0602141c37117dd09ae7448337035a16ec31e8d6c800b00144594251899218ea11fc3270656228c4508e5307e108ee193889e83ff366c3e486d706a20de413582ab0aca06f617888a083671b6c1828bca81e708ec079410d8ce20432066c8210a2e208428c80cc81fb1b4c1e140cd924613e4567833b0d7a0084410823f019a0d0419781b30f821c9c0de80fd12cd06f619782830367181c68b82510695033606681ff065e08fc68b87c10e4e17a40d9833f1c2e341c284834d037a25941868950837b1f043938333115906ce1978d170f821c9c2f482870ffa259448c8509069a25446838667073617b40de826f05a606cc20b42879a2e0a0e3e087270b6e0b9c4d9423b85e216aa0ffc23f0476345c3e0872703fd08fe1978949146a290c338865d047d09ae1a884ea84a319cc4d4423f8c6a0d344cd423b8a162812101ca1105e224e20ffc3850652142c49c41cb88e20adc38e40fd8bfe178c194865312d1033e308829c8043208428b80208143393c7088ec48043208428c80a10042033c27989d305de2612067c0a103fd008605080210aca0bbc4c540218142033c0ff81cb047e028411d80a100421a2c410847103f2) (ReplayFast.packedGroup 6 0x10846b08cfd090601b41878d05004e338c014821719de09f441d4029806e047c01483d50d061b820b7c01907061932036c06d041e0eec1bd84de825b001c2ae409b87b6169404d4007800e3af462e4007800e064c065829f18ba2e3c0ec812c800f05cc5f98007032d04b60b98bf2822f3704089c16117e503ee03b8cc881cb10c46b040778372044c0ac8ca502de33d40b68bf300ee0c140724049836e2fca00bc4850091001e003853b1a01001e0348529025a320409a8d030262317408b80d11856031c1ea801719fe131c25380070b2630dc200820c802f340c62e848507aa031c0128c81008e0844671821301f633d46a3826f002d084e1ea86f109ce086411180db1a09084606f849105b23aea0cbc1971a850836242803084130abc2984177893e05da103c3191af1050e69b8143068e0ec425b41f38e321dbc0f94205855e229c173889a81630bc4269407f9ad201fc05841ff869a211a077c6650a6a1a7470d803b0a6e028201dc5f701de00ea0f9c25703ba10620f7c7411cb5033e0678ef3121a166c48740cf9216033c48440e381c60d643bf886480ff01fc0c741ed8aca273c4cc814104fd05de19b8ded0bee0914164827905c60196032822b04ed008609d8176801b003401041eb801a202a06ac00d01a9003e006800e83cf003411641e1801a09220efc00d03dd07660068d3c839b003438441cb801a37720e3c00d085d070e006828a8383003461841b7801a37c20dac00d1b4106c60068720835f00346ea40e7801a039a0d2c00d0971063e00685dc831b003432740cd8a5203320c5c13b088104ae516844914a1038e432835510c103761b3809c8137062c1ce40798a76063a022c337036100e618b8258806302ec16f402f87960842016c78b0bb1006e70d83f8801b00e4017800d005a0e242ea85c50c7200c46948dd71bb2107400d4031801a00e40d2802f005a0e242e88030807300bc0068645031a011454b85510aa612f42d6844f03921b0403c803901ba2edc5d9852b104101e601683890ba207342908de2805f00bc006802d071217442a28541038d00be006802d005e150c2a081eb038500be00686450aa217142a98639031a06d4017896f1b46169c0e0800d15e205cc0b08b1d1c962d22006c00d015100e6410850109fa079a006c12b00f214cc2948645031a06dc0218041007e00b41c4863f0b9a038c10281cd013600340f68275090636bc109400d807200340168029176e2ccc0f08bac80f304ac01683890ba206bc0e589fb00f1072e2a885531032205c2c88814835f00f4021847b005a0e242e881b717662c0c20281af1021038e322818d01c504ae095844f0a7204ac22785350aa615442d38321038319140c6802d071217440f681d90906072a095c12b0a6607020e1c1d910e5070609585530aaa070470984d703850706362802d071217440e08b6116ba10140ecc5530aa217f45108ef3144907060e086c5005a04ac29a81d9090207ac294802d071229d42e885510aa62eec5da85fd03bd07660958535005a0e242e881d910e5077e01685510aa610140ef8a21144a1d8477987430dba2eb20e1c02d0712070a0f3c5510aa6168a0efc40508ad072e2028bb0825704ac29c81ca83b315442a9839303da082428284f11419072e01683890ba206d20e3c645031a00b40f381f2825704ac322818d0baa15442e2855503fe06d422e81d9039506d6322818d052504ae322818d0c7e173409585150d7214646bb81ff0eb6151c0ef81c7036a117c3da41c78c8a063439281c6825714a409580cd8a260332095c5470c8a06340ff875b0256081c0efc645031a15442a985a70ace077a103c02d07121714274852683bf13d427740e3807e010c0db82ad03be038c2a8820504ea082441e4205855a06dc021803f0aa2154c4138837107e3bcc07141ff850a00b41c4878f03e721cc0f6c5510aa61efc2a8855314e507ae2028bb483cf120c5dc41e1890608420efc02d0aa2204c40e838d1049076e7758e22839707cc36c41c38ba20a4a0dac1b5058506de02e8252836b05640b68adc8367272c1a189e68363369c35b82c8835b05fc0d5c1db109e0bbc42b41a98582053a0b2c1650369066e2d4814e832b13247274177828221920a9ce1b02ed0496687852b1a1904560a98125022a315a0c7c43704e1005e00b81ec8303155c5e48161188105de33287a71aa905d6177885882e30f7c0b4c56502cf0bbc48f4163857a17620aec5f508dd055e10d822319d1054604484be827f04fc0bb817517a104de09b816302ea312209fcbf702e6317a09bcca702be317a000c001024f144c05441258e66057464e41238332059c5f5817118ad04560ab8c4882273174088c1691991022615e8e1b0111043626180710931009e10e802681fb31440af8c9281131a1c08180631a710026004808881df17dc2fa858281b708342bf81e6819f16542cd890680fb0f54024401b803601f411340af8c6e1a72054c0051041014649184f901e50086098880a8003000400285191041002617382f11349001627680f28003000406680a900020334173850309da26da000c051000200240848c05027e01440108381000200241358335079a0654002408992ae0bbc48b405180a2022402885291b5a033a028c0ef00a203bc05784ed12cd02be07780db09da)))) (q (q (ReplayFast.packedGroup 6 0x714343804102be05640c2802b189d00fe0ae8459066e023404885f70d1e0fdc04781e70c1e053402181cb06d20c4c2d3853d009a00fc0248045019d0136026802a8093056466a404582b23b02021c0d70f4e169c3ae81050dd901061008c90807f169c64885db195500e619b8496806302a42ff803d006200e40368043093e22e41578056807300c43d38039055e0004178805a807300f4018810906261e9c2ff8039093e012401f403980621e9c294804312521fec3fc8953069237e44b9868505660ac417983d5008a3a12018c03d0d1e01040218031007201544948059119a072c09e40598cd617fc155831900021e6c42940398bea00e44944043807a17d402182f113a600e418a88b900b223e40808b9b1cc21a9428787c90cde28c202cc68f039628c4022c10b045d010e1a48e58808317fc021804500b219ac000805b05ce0c9c020405b92a6214c1a98df880b301142ff803100af0004193887706a606ec3cd83791cc21cec2878d1b1aca28c2022c0430092011401840498bea000402482f110a5012615782ab06a60bc444e88cd12a6090c19b82728087082c02182af00a9010e076831300860124022c2e71349010e2ff866b05de0004020c79b10b500fe45c80010cd61e6c424403d93fe0bbc4c84033868e0b341034011802210ea009c06f002302a40008783002200fc03b805900ae010c020803d00b6017400980010fd61f2c3f187f10cf614543f487e50fbe09041d587db00f6026c3eb87d90fde07dc0228cf3057e14b438940138002004401f8077008600f43f587e30bfe19c400987df0fca00cc3f086a909ee1f143ee876f087a1cb436a87e90fae029c3f3403380ee1f9401984f70fb900ce03b80110fc61fac01f8043007a10f43f687e90b2a0ad2009c0110d4e00ca008c07700260044093807f02961f9401084f30fc100fe054809d0a72021c02b8043007e0174299850f01460f9204ec05900ae00040e28059002603fc04e80010022004c0a580a90db627ec22c8526813b027428c805700ba1484233409d80ee1f9403b87e3015219ec03b87e90fd6111c28a87df07ea078c3f6408780fe033404e80871065027628184f9105501fe03b809b0fdd01de0bd8013002200f401f809f00fe02ac052809f00b2015c009801100ee0272055c14901b9029603f86bd013e05ec01e803f0f0605fa04ece891a8203fc36d407f813e0044009817b029600f401f807f0139027e02c80571b2d026e27c87e4810f13b4418407b86c601ec20181cc80ff1adc0bf407782f61e0a038c2ef05ce01b6153897f006208e434e866507e501260008031047202944c080a902ee228c02488d3015e0ff2024c00110ae25a409d82391bfa255c1a78233054a027c28a894c806325a402489330062228c27c84f712fe250419b8e4905c900c62b2896909da25c44b482af06b62604000832b10ae00c41a98280809325a414482a712fe25a414c89571c920c4c02489810d761aca024c9690c5a000442b40398bfe179c15782350ef20c5c01c8799015900c62a4885680431994054850f01de14446ab8021092e0e6c0b4803100da01242b6406d86262acc43e8a4506a606ec6b287c10f9234b436b8379055e22f419b89db0d2e25a2024c6651aae0e240fa8080806305a4054866500421ebc29e853901de355c1cb839b092e1004347832d0c560e242878529090212940d5813b037631ac64b8c99006e047c024803117aa008c03e820f0b62088c64d4031827618ac0dd8c6b023e1294024826507ea0f54267876d062603dc0438dc102f2027460887030e021bfc382834100621e1c39186cb02861cfc64a84e506f2069431386330922187418182dd0ac224ba024c0bb018230446e08bd4804305a405480210f6214f429c866501de1a3c196862b0a22143c23a80710cfe13440c680e701fe18ac024806300d203b42f7868f0c563a2418185a903aa19dc0d580db0afa01b404e40718152008407683130f6214f429c832d0c5619940778d570a22143c23a8d1f0b9e130c33480491d1206ac73780f309ee08143cd404986ce012419d885d04ce080c2248ca902b23342024c367009201c427b83b880e313dc0ba83531d1901261b3804909ee07b2024c12b02fa222a010c0a9065a18ac33280ef1aae0e24288850f0902129402480710c8619a433f807f02d2008419d836503ea276c43e89b502720b3418c81ce804301dc0c58021028204ec0fa886280ef0d9c2d3809b00ee038c0d940778b4e0d9c04d852905de02ac65b8cad196614f427b83cb00ee05d2055c59502e204bc4e2409b995613dc2fe407f8cca3a2461f831302d20af42d387850b9e39bc0d5879b04121c2c35487c50ede188407a8447054601fc29e8be902c2172a03fcc0102c232da03bc6d118fa326c0948cd480db01fc0f080aa809311d408640278c6e060a003c077199200040e480271902001c0ed8c5c800f057c6528007022100a607581911ae9009e07d853b1a022e3c01380c7017e068402440278a5214ec00385371a0604b462e80271a023294014811309020412014c3d5023e32940708107171e15bc0bd85930052101c024402984ca108408b40279a02329408984a719fe12940988ca5020e03446de8c2b018e164c0138401080a026404d8cfc804f129c67f84a507aa047c09880370612) (q (ReplayFast.packedGroup 6 0xc4c0ee837902da095200cc2ef069208d40b385ff055e012c6fc87c500460064076402586a6214200cc5e7062607ca005c00b026a120441d80011d0605dc3d38027074200640fe8c33004900be01782f113b5003e19b85a9000239e400780ef0d9e386c2a3803b00670014727400f80020cdc73c801700020cdc73c82bb001e3a1c727402f868e196a00dc919000221544b3801512da397c3e08d2d003600cc496401b802a259c00086bd0042006a00ac6bb00a1003e343810300c603a400a84c9007e151c34780011d8a350404981cb08161ebc37c848d0c6e003c2934023923a0bc44df401d89e6002200dc5f71d120cdc105804480230004243400d801a0722005c0011cee3a0c6fa81c50022013400e802301b20004741801b0f4e004c0058145007a05ac15c80368047007402680011d0637d40088e770046001c09f8e750085008e011816102be2f42011cc4902e62f7200ec0010356000474181c9009a1a1c24080ff003a017c75e81c501b2032c0598df5002214a473b804f008e001c3878c7517ba047410f80230a6e32d420383d5005e01f47428dc7195d013e027818902c22f02027c05f02c22f4a026c00100c1010e1b783a6806f159412e806c8053126c23b87d4804f007c633817302be2ffc7108cb4804b02142428bd102c2312200fc48518c5005e00b8ec5002e127c0a840178bea1a8c18281951d7e053a009c0130bee1a7433280428027100400981b9002e004c0dc8e4f002606e400f8ec4800b199434781eb000a0f8c013401f99be018c0348401002606e400f80011aee06a200fcc05003e094432b401f8b0602242ec40178b060542009c4f70a0e100400b801f002608ba00fc017003e337c2648c0502420c140cd401f8802005c2c18e4e802f10043d380171d8a391404c8089012e15dc0338019080a0e7c07e401789ee141c00081c9001a08ba009cebd00021e9c005c1c91d0603bc0df400581fe1a1c00e847902a5000e001800500b23332002c00301662e5c0028c2d017602d405c8d0d17ee33d429d800b152e01e2005c0d503be097c0d740058016317c5cb800503b2057c6534005801604fa001c005009e343c0058029190a2e5c00b84a71a16004c001801f0332070408a401f8016317c6de814700b5004e0278d0f005232142538d0b094a0f541e880128007005c252804f0052007c6168d0f190a129c685805d0016317c08c8025006e2e5c1088ce500060624653813f186e38840fd84010bf2098400383c11aa2087c6b086e11a123a9426f837b1ca1000e0058c5f0052321408c801700ba30b4252804f003e08446728d0f094e342c0128037172e02a429d8137027e034461b8e2103f617e413080070782354410f80031ac21b84678816f1c4e06c47524017809a013c6878029190a002c62f8119004a00dc00b804f1a1e00a4642800b18be046402b8d091c12133c3b387690dea1bbc21a82e90b9101360278d0f005232140058c5f01be046402983d507a20f641e580551a1a34246888d0b009a043c37e86f70e561bbc0328c0b083e133417a4065882204fa026c029190a2e5c170804d19e1004e0098d0c80bb013c687800b090a317a027c01f0a6e02a200fc7450017002c00f819f1a19007e0278ca700160174068801e80bb01740058537009e329c0b08dd717ed01760278ca7003e002c0828447024a208460280cd053e002a027cebd0015007e0b08bf6801702a4005816480270394684400b84b6002c686805d0a8e124c684840509ae13740998ccd009e14a42408029190a046c01b801306f60df468583bb0a2e0b5a009c3cf071e137c386820f0ebe004c22b80d30562001a005cccd0a5201742408029190a046c5cb85331a1e007c0ac8ca7038201d40aa87511b76100468483b507a2002c2b7401f8a66343c666804f00ba12040148c85023600dc25284a71a16039421883dd1a120eec1e8801f06f61b4c3338229194e055466f840100d2137c2d881f102ad0176264825a809f03140278d0c80b302f402c8bf6809f030c05e80b700ba33d45fb8c2d08b2013a02ecb97018602f405b8cf517ee30b45f689e30816104c0e1405b82b6329a014c05d0052016a02ec05b033a18ac09b40578436015c672405b999a016c31581a70105016e08a8123034e03c2027cd9d049e01cc0648b97012a097c1368ce5038e278c1f5827b051e34441d6804f19e2342468581d103ca370c6f44059972e031406180b71a1a33d46168bed17ea17e4205825f038e070c4f14057842a088c67881d31a2101561e583d11a160dfc684404d86fe10cc2078ce70afe075c216818e801b003429e8e1a801b0004741866501de1a3c026800d026203fc320801d0a7a054a026c0011d0603bc0df853d0f4d012603880f309ee2662022c24504f237b403281f08087141c27b822e806308c446d402b8f8a1dc2010ce6f015200c400080431c9200ac0a68020808700240d182e705e2010627989b480730bbc427403180020cdc72482451562100401c806d006203e41938c5f03561b040dd853d189900e601c863d1ada0d0433183371c9209142fb8273001213cc2b6403f81de36a2007c75b001e1a1c08184c300d634ca010c0210a4d00ae34781cb066e01340ae81b7029a0da42fb83f7011e079c307808d012209bc22c80430d3200fc2f6856b00d2) (ReplayFast.packedGroup 4 0x5c19c400b8016005a00dc011006a006c009c0130405006e008810900420ce200cc01310d900563d38011802200547374011803200441a980190aca006c1578023062617fc0dd81ee8037006c00c806d05ce22c2011c01900463924004806d05ce0102011c0190aca00040088353003603b411f8025004614f401685a919bd00960128da302c5009632b8181001a20ea011c5830a7a1b8c10284f701e5006e00c8565002a0084024401985e2006c00c8d1900460aa44aa4019804600640de4023803603b400c802500460d2401b4023804a0bbc00d80ed0bee0d240118e5704e60bc412188c6804b006c07680270bee00942dd863d0bee03b41228d6d068209cc1778022804b000401282f1125d009672b8031048609cc1788024804f000400d80ed003200aa00dc001004e07e4189801905de0bc401c88990c5a006a012c3490049009e34c801904d2009a015c02b006f0fc40588df880570d4c0ff402785de0bc444c401982ce0bbc00c802706a20d4c01582470002212a00cc01903d100ae015802706a20d4c2f382af0bfe1c643b78623139216342cd802301da19dc18981dd04aa19dc33185ef049e1a3c11280010116217c42588590c2216142c38399072a06d2013c5e7055e19ac0258df9052a1f143e480230b1a1c6436b80ed0cee))) (q (ReplayFast.packedGroup 3 0x1c264869d0bee022441d8ec4800f004434e85f70f5e001c2a08e450141001e00a80110f5e00141d280110012007c0c38d12800b00443d7801501de0014014849c800b03bc008869d0bee1a843d7805f000a14ec0348eb11cda145c21c814f1aee06b2001c0170026000400a8007001608bc001808080170044077800d0a8d000e007801100060ce4240800b00320d4c00d804b04c5006e3e2878705e225944b38e911271003e195823a800f005c000801510fa01b445e8aa7066200442b2802f055e000c00780068033004400c40178022000400b401380020044009801782ee006a009c011002614ec00881091c36) (q (ReplayFast.packedGroup 1 0x4400284f30012000428a80ef0bbe002c0068eb11c8a00ca002c0111c360072001c00309e6002400280010015001600180050cca0072002c011000a) (ReplayFast.packedGroup 0 0x14405480f30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19950 : (runProg 6 (evenMask 217) (s19950,get4 s19950 0) p19950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h90 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19950 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4288 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z5670,Z950,Z950⟩,⟨Z1924,(R Z6883 u64 64),Z1924,Z1924⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z218 65),(R Z5035 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R Z5787 u124 124),Z1151,Z1151⟩,⟨Z2136,(R Z7237 u64 64),Z2136,Z2136⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R Z490 u90 90),(R (R Z5288 u109 109) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1473,Z6082,Z1473,Z1473⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z7677 u64 64),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3454⟩,⟨⟨Z708,(R (R Z5416 u90 90) u124 124),Z708,Z708⟩,⟨(R u65 Z1692 65),(R Z6446 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2659,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4579 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5694 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,(R Z6945 u64 64),Z1977,Z1977⟩,(R Z2880 u64 64)⟩,⟨⟨Z302,(R (R Z5084 u90 90) u120 120),Z302,Z302⟩,⟨Z1181,(R (R Z5819 u109 109) u120 120),Z1181,Z1181⟩,⟨(R Z2187 u110 110),Z7337,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u14 Z1508 14),Z6170,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u111 Z2447 111),Z3550⟩,⟨⟨(R u111 Z740 111),(R Z5467 u91 91),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1762,Z6606,Z1762,Z1762⟩,Z2681,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4697 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),Z5723,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u111 Z2021 111),Z7058,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z347 4),(R Z5180 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5844 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2235,Z7427,Z2235,Z2235⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u14 Z609 14),(R (R Z5360 u90 90) u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1553,Z6262,Z1553,Z1553⟩,Z2498,Z3619⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z5499 u91 91) u120 120),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1816,(R Z6730 u64 64),Z1816,Z1816⟩,(R u53 Z2736 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4963 u91 91) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,Z5760,Z1108,Z1108⟩,⟨(R Z2077 u120 120),(R Z7144 u64 64),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z398 1),Z5249,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),Z5974,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2293 u124 124),Z7510,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3355⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z5387 u90 90) u124 124),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1593,Z6342,Z1593,Z1593⟩,Z2585,Z3691⟩,⟨⟨Z882,(R Z5578 u124 124),Z882,Z882⟩,⟨(R u68 Z1854 68),Z6783,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2754 53),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4303 u90 90) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5677 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u46 Z1942 46),Z6902,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u14 Z243 14),(R Z5048 u124 124),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1155,(R Z5795 u109 109),Z1155,Z1155⟩,⟨(R u46 Z2154 46),Z7263,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z512,(R Z5299 u120 120),Z512,Z512⟩,⟨Z1495,Z6102,Z1495,Z1495⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z7747 u64 64),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3489⟩,⟨⟨Z716,(R Z5425 u91 91),Z716,Z716⟩,⟨Z1712,Z6474,Z1712,Z1712⟩,Z2663,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4613,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5702 u120 120) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2001 u47 47),Z6976,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2918 57)⟩,⟨⟨Z328,(R Z5091 u91 91),Z328,Z328⟩,⟨(R u32 Z1190 32),(R Z5826 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2210 u47 47),Z7364,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R Z5330 u90 90),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨(R u32 Z1513 32),Z6186,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2454,Z3581⟩,⟨⟨Z745,(R (R Z5473 u91 91) u109 109),Z745,Z745⟩,⟨Z1776,Z6630,Z1776,Z1776⟩,(R (R Z2714 u120 120) u124 124),Z3841⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4911,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),Z5732,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z7067 u64 64),Z2033,Z2033⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z361 68),(R Z5194 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1244 57),Z5855,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,(R Z7433 u64 64),Z2248,Z2248⟩,Z3319⟩,⟨⟨(R Z646 u78 78),(R (R Z5365 u90 90) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1557 32),Z6286,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2507,Z3635⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5506 u91 91) u124 124),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u4 Z1825 4),Z6738,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2740 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4991,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,(R (R Z5765 u109 109) u124 124),Z1116,Z1116⟩,⟨(R Z2082 u120 120),(R Z7172 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z2999⟩,⟨⟨(R u65 Z422 65),Z5258,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1396 28),Z5998,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u46 Z2350 46),(R Z7566 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3384⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R (R Z5394 u90 90) u109 109) u124 124),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R Z1603 u96 96),Z6362,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2607,Z3726⟩,⟨⟨Z897,Z5586,Z897,Z897⟩,⟨(R u68 Z1862 68),Z6791,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2758 53),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4472,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5684 u109 109) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z6917,Z1963,Z1963⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z275 u78 78),Z5062,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1163,Z5805,Z1163,Z1163⟩,⟨Z2176,Z7298,Z2176,Z2176⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z540 u91 91),(R Z5309 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1499,Z6122,Z1499,Z1499⟩,⟨(R u111 Z2433 111),(R Z7768 u64 64),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3501⟩,⟨⟨Z732,(R Z5444 u91 91),Z732,Z732⟩,⟨Z1738,Z6538,Z1738,Z1738⟩,Z2668,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4644 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5714 u124 124),Z1023,Z1023⟩,⟨(R u111 Z2008 111),(R Z7015 u64 64),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2927 57)⟩,⟨⟨Z333,(R (R Z5099 u91 91) u124 124),Z333,Z333⟩,⟨(R u32 Z1200 32),(R (R Z5835 u109 109) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2220 111),(R Z7387 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z583 68),(R (R Z5336 u90 90) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1517 14),Z6214,(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2472,Z3593⟩,⟨⟨(R u111 Z749 111),(R (R Z5482 u91 91) u109 109),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1789,Z6654,Z1789,Z1789⟩,(R (R Z2718 u120 120) u124 124),Z3861⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4938 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1077,(R Z5751 u124 124),Z1077,Z1077⟩,⟨Z2044,Z7074,Z2044,Z2044⟩,Z2946⟩,⟨⟨(R u68 Z371 68),(R (R Z5200 u90 90) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5866 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2266,Z7455,Z2266,Z2266⟩,Z3333⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5374 u90 90) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),Z6298,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3644⟩,⟨⟨(R u1 Z814 1),(R Z5539 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z6747 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2744 117),Z3954⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5003,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,Z5774,Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z7182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z430 65),Z5268,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6022,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u46 Z2354 46),(R Z7596 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3417⟩,⟨⟨(R u14 Z669 14),(R (R Z5400 u90 90) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6382,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2611,Z3733⟩,⟨⟨(R Z914 u90 90),Z5661,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1874 53),Z6823,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2785 117),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4504 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5689 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,Z6934,Z1973,Z1973⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z280 u78 78),(R (R Z5073 u90 90) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,(R Z5813 u120 120),Z1177,Z1177⟩,⟨(R Z2183 u110 110),Z7302,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3197⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z6146,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,(R u111 Z2437 111),Z3531⟩,⟨⟨Z736,(R (R Z5451 u91 91) u124 124),Z736,Z736⟩,⟨Z1750,Z6570,Z1750,Z1750⟩,Z2675,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4681 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),Z5719,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u111 Z2012 111),(R Z7036 u64 64),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z340 4),(R Z5154 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R Z5839 u120 120),Z1211,Z1211⟩,⟨(R u111 Z2226 111),Z7399,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3259⟩,⟨⟨(R u14 Z602 14),(R (R Z5355 u90 90) u109 109),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6234,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u111 Z2488 111),Z3613⟩,⟨⟨Z758,(R (R Z5487 u91 91) u109 109),Z758,Z758⟩,⟨Z1808,(R Z6686 u64 64),Z1808,Z1808⟩,(R u53 Z2728 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4954 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,Z5756,Z1100,Z1100⟩,⟨Z2058,Z7108,Z2058,Z2058⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5214 u91 91) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u28 Z1302 28),Z5958,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2270,Z7462,Z2270,Z2270⟩,Z3341⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5380 u90 90),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1569,Z6318,Z1569,Z1569⟩,Z2560,Z3684⟩,⟨⟨(R u65 Z851 65),(R (R Z5562 u109 109) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),Z6769,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2749 117),(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5019,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R Z5780 u124 124),Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z7193,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u14 Z459 14),(R Z5274 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨(R u46 (R u14 Z2358 14) 46),Z7655,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3425⟩,⟨⟨(R u14 Z673 14),(R (R Z5409 u90 90) u124 124),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6422,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2635,Z3739⟩,⟨⟨Z938,Z5666,Z938,Z938⟩,⟨(R u117 Z1903 117),Z6848,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2789 117),(R Z4273 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4291 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,Z5671,Z956,Z956⟩,⟨Z1928,Z6886,Z1928,Z1928⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z219 65),Z5042,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1152,(R Z5790 u109 109),Z1152,Z1152⟩,⟨(R u46 Z2147 46),Z7251,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u28 Z3072 28)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5289 u109 109) u124 124),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1474,Z6094,Z1474,Z1474⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z7681 u64 64),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,Z3455⟩,⟨⟨Z710,(R Z5419 u91 91),Z710,Z710⟩,⟨(R u65 Z1698 65),Z6462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2660,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4599,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u28 (R u4 Z990 4) 28),(R Z5695 u124 124),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z1984,(R Z6958 u64 64),Z1984,Z1984⟩,(R Z2881 u64 64)⟩,⟨⟨Z303,(R (R Z5085 u90 90) u124 124),Z303,Z303⟩,⟨Z1182,(R (R Z5820 u109 109) u124 124),Z1182,Z1182⟩,⟨(R Z2188 u110 110),Z7338,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R (R Z5325 u90 90) u91 91),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,(R u111 (R Z2448 u109 109) 111),Z3566⟩,⟨⟨(R u111 Z741 111),(R Z5468 u91 91),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1763,Z6610,Z1763,Z1763⟩,Z2690,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4700 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5728 u109 109) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u111 Z2023 111),Z7059,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z351 4),(R Z5183 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5847 u120 120) u124 124),Z1235,Z1235⟩,⟨Z2239,Z7428,Z2239,Z2239⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z615,(R Z5362 u90 90),Z615,Z615⟩,⟨(R u32 Z1554 32),Z6266,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2499,Z3620⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z5500 u91 91) u124 124),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1817,Z6732,Z1817,Z1817⟩,(R u117 Z2737 117),Z3883⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4973,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1110,(R Z5761 u109 109),Z1110,Z1110⟩,⟨(R Z2079 u120 120),(R Z7151 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z415 65),(R Z5250 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨(R Z2294 u124 124),(R Z7511 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3357⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z5389 u90 90),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1594,(R Z6346 u64 64),Z1594,Z1594⟩,Z2598,Z3696⟩,⟨⟨Z885,(R (R Z5581 u120 120) u124 124),Z885,Z885⟩,⟨(R u68 Z1857 68),Z6784,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2755 53),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4304 u90 90) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R Z5680 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1954,Z6907,Z1954,Z1954⟩,(R u53 Z2822 53)⟩,⟨⟨(R u14 Z248 14),(R Z5055 u124 124),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1158,(R Z5799 u124 124),Z1158,Z1158⟩,⟨Z2164,(R Z7282 u64 64),Z2164,Z2164⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z514,(R Z5300 u124 124),Z514,Z514⟩,⟨Z1496,Z6106,Z1496,Z1496⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z7753 u64 64),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3495⟩,⟨⟨Z717,(R (R Z5427 u91 91) u120 120),Z717,Z717⟩,⟨Z1720,Z6486,Z1720,Z1720⟩,Z2665,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4624 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5705 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2003 u47 47),(R Z6981 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2920 57)⟩,⟨⟨Z329,(R Z5093 u91 91),Z329,Z329⟩,⟨(R u32 Z1191 32),(R (R Z5829 u109 109) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2212 u47 47),Z7368,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z5331 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z6202,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,(R u46 Z2465 46),Z3586⟩,⟨⟨(R u111 Z746 111),(R (R Z5478 u91 91) u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1782,Z6634,Z1782,Z1782⟩,(R Z2715 u120 120),Z3854⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4922 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),Z5737,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2036,Z7070,Z2036,Z2036⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z365 68),(R Z5197 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1245 57),(R Z5858 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,Z7444,Z2254,Z2254⟩,Z3320⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5369 u90 90) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1558 32),(R Z6290 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3637⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5507 u91 91) u124 124),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u4 Z1827 4),Z6739,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2741 117),Z3898⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4992,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1117,(R Z5766 u109 109),Z1117,Z1117⟩,⟨Z2083,Z7173,Z2083,Z2083⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z424 65),(R Z5264 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1398 28),Z6002,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u46 Z2351 46),Z7571,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3385⟩,⟨⟨(R u14 Z666 14),(R (R Z5395 u90 90) u109 109),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6370,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2608,Z3727⟩,⟨⟨Z903,(R Z5655 u109 109),Z903,Z903⟩,⟨(R u68 Z1863 68),(R Z6792 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2760 53),(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4480,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5685 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z6920,Z1966,Z1966⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z276 u78 78),Z5064,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R Z5808 u124 124),Z1165,Z1165⟩,⟨Z2177,Z7299,Z2177,Z2177⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z541,(R Z5311 u124 124),Z541,Z541⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨(R u111 Z2434 111),(R Z7811 u64 64),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3503⟩,⟨⟨Z733,(R Z5445 u91 91),Z733,Z733⟩,⟨Z1743,Z6542,Z1743,Z1743⟩,Z2670,Z3803⟩⟩,⟨⟨⟨Z88,Z4668,Z88,Z88⟩,⟨(R u53 Z1027 53),Z5716,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2009,(R Z7021 u64 64),Z2009,Z2009⟩,(R u57 Z2928 57)⟩,⟨⟨Z334,(R Z5134 u120 120),Z334,Z334⟩,⟨(R u32 Z1202 32),(R (R Z5836 u109 109) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2221 111),Z7390,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u68 Z587 68),(R (R Z5337 u90 90) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,Z6226,Z1518,Z1518⟩,(R u111 Z2485 111),Z3594⟩,⟨⟨(R u111 Z750 111),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1797,Z6666,Z1797,Z1797⟩,(R u53 Z2721 53),Z3866⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4942 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z5752,Z1088,Z1088⟩,⟨Z2052,Z7076,Z2052,Z2052⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5205 u90 90) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u28 Z1290 28),(R (R Z5869 u120 120) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2267,Z7456,Z2267,Z2267⟩,Z3335⟩,⟨⟨(R u14 Z653 14),(R Z5376 u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1563 32),Z6302,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3647⟩,⟨⟨(R u65 Z840 65),(R Z5548 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z6763 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2745 117),(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5005,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R Z5775 u120 120),Z1124,Z1124⟩,⟨(R u57 Z2097 57),Z7186,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z431 65),(R Z5269 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z6026 u64 64),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z7612,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,Z3418⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5404 u90 90) u120 120),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6394,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2613,Z3735⟩,⟨⟨(R Z915 u90 90),Z5662,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1879 53),(R Z6828 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2786 117),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4520,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u4 Z984 4) 28),Z5691,(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R Z1974 u110 110),Z6937,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2871⟩,⟨⟨Z281,(R Z5076 u90 90),Z281,Z281⟩,⟨Z1178,(R Z5815 u124 124),Z1178,Z1178⟩,⟨(R Z2184 u110 110),Z7305,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3199⟩,⟨⟨(R u4 Z551 4),(R (R Z5320 u90 90) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,Z6150,Z1505,Z1505⟩,(R u111 Z2444 111),Z3538⟩,⟨⟨Z737,(R (R Z5456 u91 91) u109 109),Z737,Z737⟩,⟨Z1755,Z6594,Z1755,Z1755⟩,Z2677,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4683 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z5720,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2013,Z7038,Z2013,Z2013⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z341 4),(R Z5157 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5840 u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2230,Z7413,Z2230,Z2230⟩,Z3293⟩,⟨⟨(R u14 Z603 14),(R Z5357 u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6238,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u111 Z2489 111),Z3614⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R (R Z5491 u91 91) u124 124),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1813,(R Z6710 u64 64),Z1813,Z1813⟩,(R u53 Z2729 53),Z3875⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4956 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1102,(R Z5757 u120 120),Z1102,Z1102⟩,⟨Z2060,Z7109,Z2060,Z2060⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z379 68),(R Z5232 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,Z5962,Z1305,Z1305⟩,⟨Z2272,(R Z7478 u64 64),Z2272,Z2272⟩,Z3351⟩,⟨⟨(R u14 Z657 14),(R Z5381 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1571,Z6322,Z1571,Z1571⟩,Z2576,Z3686⟩,⟨⟨Z859,(R (R Z5563 u109 109) u124 124),Z859,Z859⟩,⟨(R u68 Z1848 68),Z6777,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2751 117),Z4068⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5022,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R (R Z5783 u120 120) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z7196,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z464,Z5276,Z464,Z464⟩,⟨Z1470,Z6054,Z1470,Z1470⟩,⟨(R u46 Z2360 46),(R Z7659 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3427⟩,⟨⟨Z705,(R (R (R Z5412 u90 90) u120 120) u124 124),Z705,Z705⟩,⟨Z1659,Z6426,Z1659,Z1659⟩,Z2639,Z3741⟩,⟨⟨Z940,Z5667,Z940,Z940⟩,⟨(R u117 Z1907 117),(R Z6855 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2806,(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4301 u90 90) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z5672 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u46 Z1935 46),(R Z6900 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2818 53)⟩,⟨⟨Z225,(R Z5044 u124 124),Z225,Z225⟩,⟨Z1153,(R (R Z5793 u109 109) u124 124),Z1153,Z1153⟩,⟨(R u46 Z2149 46),(R Z7256 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5291 u109 109),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1476,(R Z6098 u64 64),Z1476,Z1476⟩,⟨(R u46 Z2365 46),(R Z7687 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3456⟩,⟨⟨Z711,(R Z5421 u91 91),Z711,Z711⟩,⟨(R u65 Z1700 65),Z6466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2661,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4600,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5698 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,Z6959,Z1990,Z1990⟩,(R Z2883 u64 64)⟩,⟨⟨Z306,(R Z5087 u90 90),Z306,Z306⟩,⟨(R u32 Z1184 32),(R Z5821 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,(R Z7342 u64 64),Z2189,Z2189⟩,(R Z3209 u110 110)⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R (R Z5326 u90 90) u91 91),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨(R u14 Z1510 14),Z6178,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u111 (R Z2451 u109 109) 111),Z3570⟩,⟨⟨Z743,(R (R Z5470 u91 91) u124 124),Z743,Z743⟩,⟨Z1764,Z6622,Z1764,Z1764⟩,Z2696,Z3837⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4704,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R Z5729 u109 109) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2026,Z7062,Z2026,Z2026⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z352 4),(R Z5184 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z5851 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z7429,Z2242,Z2242⟩,Z3317⟩,⟨⟨Z637,(R Z5363 u90 90),Z637,Z637⟩,⟨(R u32 Z1555 32),Z6270,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2500,Z3632⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5502 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,Z6733,Z1818,Z1818⟩,(R u117 Z2738 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4976 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,(R Z5762 u109 109),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R Z7162 u64 64),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z418 65),(R Z5254 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,Z5982,Z1367,Z1367⟩,⟨(R Z2321 u47 47),(R Z7530 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3359⟩,⟨⟨(R u14 Z663 14),(R (R Z5391 u90 90) u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1595,(R Z6348 u64 64),Z1595,Z1595⟩,Z2602,Z3719⟩,⟨⟨Z887,(R Z5584 u124 124),Z887,Z887⟩,⟨(R u68 Z1859 68),Z6785,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2756 53),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4358 u91 91) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z5681 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z6908,Z1957,Z1957⟩,(R u117 Z2843 117)⟩,⟨⟨Z264,(R Z5057 u90 90),Z264,Z264⟩,⟨Z1160,Z5802,Z1160,Z1160⟩,⟨Z2166,Z7295,Z2166,Z2166⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z515,(R Z5303 u120 120),Z515,Z515⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨(R u46 Z2369 46),(R Z7758 u64 64),(R u46 Z2369 46),(R u46 Z2369 46)⟩,Z3498⟩,⟨⟨Z719,(R (R Z5428 u91 91) u124 124),Z719,Z719⟩,⟨Z1729,(R Z6490 u64 64),Z1729,Z1729⟩,Z2666,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4637 u109 109) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5706 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2004,(R Z7000 u64 64),Z2004,Z2004⟩,(R u57 Z2921 57)⟩,⟨⟨Z330,(R (R Z5094 u91 91) u109 109),Z330,Z330⟩,⟨(R u32 Z1196 32),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2215 u47 47),Z7381,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R Z5332 u90 90) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1515 32),Z6206,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u46 Z2467 46),Z3589⟩,⟨⟨(R u111 Z747 111),(R Z5479 u91 91),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1787,Z6646,Z1787,Z1787⟩,(R Z2716 u124 124),Z3858⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4923,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z5746,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,Z7072,Z2038,Z2038⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z366 68),(R Z5198 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z5860 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z7452 u64 64),Z2256,Z2256⟩,Z3327⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5370 u90 90) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),(R Z6292 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3641⟩,⟨⟨(R Z809 u96 96),(R Z5508 u91 91),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u4 Z1828 4),Z6742,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2742 117),Z3930⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4994 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,(R Z5767 u109 109),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z7176,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z427 65),(R Z5265 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6006,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z7576,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,Z3386⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5396 u90 90) u109 109),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6374,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,Z2609,Z3729⟩,⟨⟨(R Z911 u90 90),Z5657,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1864 68),Z6819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2762 53),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u4 Z978 4) 28),(R Z5686 u109 109),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨(R Z1971 u110 110),Z6923,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2847 117)⟩,⟨⟨Z277,(R Z5065 u109 109),Z277,Z277⟩,⟨Z1172,Z5809,Z1172,Z1172⟩,⟨Z2178,Z7300,Z2178,Z2178⟩,Z3158⟩,⟨⟨(R Z543 u91 91),(R (R Z5313 u90 90) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1501 32),Z6138,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u111 Z2435 111),Z3505⟩,⟨⟨Z734,(R (R Z5446 u91 91) u109 109),Z734,Z734⟩,⟨Z1744,Z6546,Z1744,Z1744⟩,Z2671,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4676,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5717 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2010,(R Z7026 u64 64),Z2010,Z2010⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z335 4),(R Z5140 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1205,(R Z5837 u109 109),Z1205,Z1205⟩,⟨(R u111 Z2222 111),(R Z7391 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3246⟩,⟨⟨(R u68 Z590 68),(R Z5339 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1520 14),(R Z6230 u64 64),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u111 Z2486 111),Z3595⟩,⟨⟨(R u111 Z751 111),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1799,(R Z6670 u64 64),Z1799,Z1799⟩,(R u53 Z2725 53),Z3868⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4944 u90 90) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R Z5753 u109 109),Z1097,Z1097⟩,⟨Z2053,Z7080,Z2053,Z2053⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z373 68),(R Z5207 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u28 Z1299 28),(R (R Z5870 u120 120) u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2268,Z7459,Z2268,Z2268⟩,Z3337⟩,⟨⟨(R u14 Z654 14),(R (R Z5378 u90 90) u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1566,Z6310,Z1566,Z1566⟩,(R u121 (R u117 Z2550 117) 121),Z3651⟩,⟨⟨(R u65 Z845 65),(R Z5556 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),Z6764,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2747 117),(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5013 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R Z5776 u124 124),Z1125,Z1125⟩,⟨(R u121 Z2112 121),(R Z7187 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z436,Z5271,Z436,Z436⟩,⟨(R u28 Z1418 28),Z6034,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u46 Z2356 46),(R Z7651 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3422⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z5405 u90 90) u124 124),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6402,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2623,Z3737⟩,⟨⟨Z917,Z5663,Z917,Z917⟩,⟨(R u53 Z1885 53),Z6839,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2787 117),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4556,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z5692,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1975 u110 110),Z6939,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2875⟩,⟨⟨Z291,(R Z5078 u90 90),Z291,Z291⟩,⟨Z1179,Z5816,Z1179,Z1179⟩,⟨(R Z2185 u110 110),(R Z7306 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R (R Z5321 u90 90) u91 91),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u14 Z1506 14),Z6162,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u111 Z2445 111),Z3539⟩,⟨⟨(R u111 Z738 111),(R Z5463 u91 91),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1760,(R Z6600 u64 64),Z1760,Z1760⟩,Z2679,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4684 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5721 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u111 Z2014 111),Z7053,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5169 u109 109) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5841,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u111 Z2232 111),Z7424,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u14 Z605 14),(R Z5358 u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6246,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u111 Z2490 111),Z3615⟩,⟨⟨Z765,(R Z5494 u91 91),Z765,Z765⟩,⟨Z1814,Z6716,Z1814,Z1814⟩,(R u53 Z2732 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4958 u91 91) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R Z5758 u124 124),Z1104,Z1104⟩,⟨Z2067,(R Z7117 u64 64),Z2067,Z2067⟩,(R u57 Z2953 57)⟩,⟨⟨Z387,Z5234,Z387,Z387⟩,⟨Z1313,Z5966,Z1313,Z1313⟩,⟨Z2279,(R Z7488 u64 64),Z2279,Z2279⟩,Z3352⟩,⟨⟨(R u14 Z658 14),(R (R Z5382 u90 90) u109 109),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1572,Z6326,Z1572,Z1572⟩,Z2581,Z3689⟩,⟨⟨Z864,(R Z5569 u124 124),Z864,Z864⟩,⟨(R u68 Z1851 68),(R Z6778 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2752 117),Z4076⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5033 u109 109) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z5785 u120 120),Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z7200,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z470,(R Z5282 u124 124),Z470,Z470⟩,⟨Z1471,Z6070,Z1471,Z1471⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z7666 u64 64),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,Z3428⟩,⟨⟨Z706,(R (R Z5414 u90 90) u120 120),Z706,Z706⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2645,Z3742⟩,⟨⟨Z944,(R Z5668 u120 120),Z944,Z944⟩,⟨(R u117 Z1909 117),(R Z6873 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2807 53),(R (R Z4284 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4302 u90 90) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,Z5675,Z966,Z966⟩,⟨(R u46 Z1939 46),Z6901,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u53 Z2820 53)⟩,⟨⟨Z228,Z5045,Z228,Z228⟩,⟨Z1154,(R Z5794 u109 109),Z1154,Z1154⟩,⟨Z2151,Z7259,Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z493,Z5298,Z493,Z493⟩,⟨Z1479,(R Z6100 u64 64),Z1479,Z1479⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z7740 u64 64),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3488⟩,⟨⟨Z713,(R (R Z5423 u91 91) u109 109),Z713,Z713⟩,⟨Z1706,Z6470,Z1706,Z1706⟩,Z2662,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4608 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5699 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1998 u47 47),(R Z6970 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2917 57)⟩,⟨⟨Z327,(R Z5090 u91 91),Z327,Z327⟩,⟨Z1186,(R (R Z5825 u109 109) u124 124),Z1186,Z1186⟩,⟨Z2198,(R Z7361 u64 64),Z2198,Z2198⟩,Z3211⟩,⟨⟨(R u4 Z564 4),(R Z5329 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6182,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,(R u111 (R Z2453 u109 109) 111),Z3575⟩,⟨⟨(R u111 Z744 111),(R Z5472 u91 91),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1765,(R Z6626 u64 64),Z1765,Z1765⟩,(R (R Z2713 u120 120) u124 124),Z3839⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4906 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R Z5730 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z7066,Z2030,Z2030⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5193 u90 90) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z5854 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z7432,Z2245,Z2245⟩,Z3318⟩,⟨⟨Z639,(R Z5364 u90 90),Z639,Z639⟩,⟨(R u32 Z1556 32),Z6274,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R Z2506 u110 110),Z3633⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5503 u91 91) u120 120) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1822 4),Z6736,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2739 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4978,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z5764 u109 109) u120 120),Z1114,Z1114⟩,⟨(R Z2081 u120 120),(R Z7166 u64 64),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z421 65),Z5257,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5994,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u46 Z2349 46),(R Z7538 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3382⟩,⟨⟨(R u14 Z664 14),(R (R (R Z5393 u90 90) u109 109) u120 120),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6350,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2606,Z3725⟩,⟨⟨Z888,(R Z5585 u124 124),Z888,Z888⟩,⟨(R u68 Z1860 68),Z6787,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2757 53),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4412 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z5683 u109 109) u120 120),Z970,Z970⟩,⟨Z1962,(R Z6916 u64 64),Z1962,Z1962⟩,(R u117 Z2844 117)⟩,⟨⟨Z270,(R Z5058 u91 91),Z270,Z270⟩,⟨Z1161,(R Z5804 u124 124),Z1161,Z1161⟩,⟨Z2171,Z7297,Z2171,Z2171⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z517,(R Z5304 u124 124),Z517,Z517⟩,⟨Z1498,Z6114,Z1498,Z1498⟩,⟨(R u111 Z2432 111),(R Z7762 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3500⟩,⟨⟨Z722,(R Z5429 u91 91),Z722,Z722⟩,⟨Z1734,(R Z6492 u64 64),Z1734,Z1734⟩,Z2667,Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4639 u109 109) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z5708,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,(R Z7008 u64 64),Z2007,Z2007⟩,(R u57 Z2922 57)⟩,⟨⟨Z332,(R Z5096 u91 91),Z332,Z332⟩,⟨(R u32 Z1197 32),(R (R Z5834 u109 109) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2216 111),(R Z7382 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z5334 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z6210,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,(R u46 Z2469 46),Z3591⟩,⟨⟨Z748,(R Z5480 u91 91),Z748,Z748⟩,⟨Z1788,(R Z6650 u64 64),Z1788,Z1788⟩,(R (R Z2717 u120 120) u124 124),Z3860⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4937 u90 90) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R Z5749 u120 120),Z1076,Z1076⟩,⟨Z2040,Z7073,Z2040,Z2040⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z367 68),(R Z5199 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5864 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,Z7454,Z2264,Z2264⟩,Z3331⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5373 u90 90),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1561 32),Z6294,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u57 (R u53 Z2524 53) 57),Z3642⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5529 u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1831 4),Z6746,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2743 117),Z3950⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4995,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,Z5772,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z7179,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z428 65),Z5267,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6010,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u46 Z2353 46),(R Z7577 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3413⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z5397 u90 90),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6378,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2610,Z3732⟩,⟨⟨Z913,(R Z5660 u124 124),Z913,Z913⟩,⟨Z1871,Z6820,Z1871,Z1871⟩,(R u117 Z2784 117),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5687,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1972 u110 110),(R Z6931 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z279 u78 78),(R Z5070 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R (R Z5811 u120 120) u124 124),Z1176,Z1176⟩,⟨Z2182,Z7301,Z2182,Z2182⟩,(R Z3180 u64 64)⟩,⟨⟨Z546,(R (R Z5317 u90 90) u91 91),Z546,Z546⟩,⟨(R u32 Z1502 32),Z6142,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u111 Z2436 111),Z3527⟩,⟨⟨(R u111 Z735 111),(R (R Z5450 u91 91) u120 120),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1749,(R Z6568 u64 64),Z1749,Z1749⟩,Z2673,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4680 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),Z5718,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u111 Z2011 111),(R Z7030 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z339 4),(R Z5145 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1209,Z5838,Z1209,Z1209⟩,⟨Z2224,(R Z7397 u64 64),Z2224,Z2224⟩,(R u111 Z3247 111)⟩,⟨⟨Z599,(R Z5352 u90 90),Z599,Z599⟩,⟨Z1535,(R Z6232 u64 64),Z1535,Z1535⟩,(R u111 Z2487 111),Z3596⟩,⟨⟨Z752,(R (R Z5486 u91 91) u109 109),Z752,Z752⟩,⟨Z1803,Z6682,Z1803,Z1803⟩,(R u53 Z2726 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4949 u90 90) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,Z5755,Z1098,Z1098⟩,⟨Z2056,(R Z7081 u64 64),Z2056,Z2056⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z377 68),(R Z5212 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u28 Z1300 28),Z5954,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2269,(R Z7460 u64 64),Z2269,Z2269⟩,Z3339⟩,⟨⟨(R u14 Z655 14),(R (R Z5379 u90 90) u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1568,Z6314,Z1568,Z1568⟩,(R u121 (R u117 Z2551 117) 121),Z3683⟩,⟨⟨(R u65 Z849 65),Z5557,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z6767,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2748 117),Z4056⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5018 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R Z5779 u120 120),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z7190,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z440,(R Z5273 u120 120),Z440,Z440⟩,⟨Z1450,Z6038,Z1450,Z1450⟩,⟨(R u46 (R u14 Z2357 14) 46),Z7654,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,Z3424⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z5408 u90 90) u120 120),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6418,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2634,Z3738⟩,⟨⟨Z935,(R Z5664 u109 109),Z935,Z935⟩,⟨(R u117 Z1900 117),(R Z6847 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2788 117),(R (R Z4254 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4567,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u4 Z987 4) 28),Z5693,(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R Z1976 u110 110),Z6940,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2878⟩,⟨⟨Z301,(R (R Z5080 u90 90) u109 109),Z301,Z301⟩,⟨Z1180,(R Z5817 u109 109),Z1180,Z1180⟩,⟨Z2186,Z7336,Z2186,Z2186⟩,Z3206⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z6166 u64 64),Z1507,Z1507⟩,(R u111 Z2446 111),Z3540⟩,⟨⟨Z739,(R Z5464 u91 91),Z739,Z739⟩,⟨Z1761,Z6602,Z1761,Z1761⟩,Z2680,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5722 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u111 Z2018 111),Z7056,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z346 4),(R Z5179 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5843 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2233 111),Z7425,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u14 Z607 14),(R (R Z5359 u90 90) u120 120),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z6254,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,Z2497,Z3618⟩,⟨⟨(R u32 Z768 32),(R (R Z5496 u91 91) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1815,Z6725,Z1815,Z1815⟩,(R u53 Z2735 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4961 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5759,Z1105,Z1105⟩,⟨Z2071,(R Z7136 u64 64),Z2071,Z2071⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z389 1),Z5247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),Z5970,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2292 u124 124),Z7503,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3353⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z5386 u90 90) u120 120),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1573,Z6330,Z1573,Z1573⟩,Z2582,Z3690⟩,⟨⟨Z869,(R Z5574 u124 124),Z869,Z869⟩,⟨(R u68 Z1853 68),Z6781,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2753,Z4080⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5034 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R Z5786 u124 124),Z1146,Z1146⟩,⟨(R Z2131 u109 109),(R Z7201 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5284,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1472,Z6078,Z1472,Z1472⟩,⟨(R u46 Z2362 46),(R Z7672 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3451⟩,⟨⟨Z707,(R (R Z5415 u90 90) u124 124),Z707,Z707⟩,⟨(R u65 Z1689 65),Z6442,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3756⟩,⟨⟨Z947,(R Z5669 u124 124),Z947,Z947⟩,⟨(R u117 Z1913 117),(R Z6877 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2808 53),(R Z4286 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19950 ok19950)
