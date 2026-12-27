import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31866 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 12617236560) (lf 155653)) (node (lf 125905692598437) (lf 7822347323339725979692) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 124804636737558) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 846761402407534614) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 1106010) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 12080332852) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855776895174) (lf 140752723509296) (lf 130855776895174) (lf 130855776895174)) (node (lf 8389566565) (lf 990882088310046746) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1144016568389681180) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 15435874394) (lf 3557187603) (lf 3557187603)) (node (lf 14564384921) (lf 17181728988) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619886) (lf 1044938478381236256) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52229017165851) (lf 7527109338470707314718) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341807) (lf 9298194954321929224270) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 5682272792713718054926) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178801) (lf 882808892869345328) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3359091) (lf 120959030394942) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9372080991117006307372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1022435873004388378) (lf 7047094345) (lf 7047094345)) (node (lf 17114718383) (lf 7305658333195195957270) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 1144030862041055239) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 8412643138097551884340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 124807724630084) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 972880883940524058) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171548823) (lf 1144030862041055260) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170917) (lf 7896134307331279798330) (lf 12148170917) (lf 12148170917)) (node (lf 52232909938767) (lf 5903651734897633214476) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178761) (lf 990910676015448096) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431759) (lf 7896134291938117009438) (lf 52231030431759) (lf 52231030431759)) (node (lf 1144019321196232862) (lf 9298194958719975735382) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257893) (lf 7010483402019495477262) (lf 15638257893) (lf 15638257893)) (node (lf 3408193) (lf 96763332132912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 204817) (lf 3416479) (lf 1153040265016705092) (lf 204817)) (node (lf 11879653543) (lf 7527109347266800336942) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 124805307826208) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 1153022669743390742) (lf 958563) (lf 958563))) (node (node (lf 7600842263877932630150) (lf 11543085084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 12482986042) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449557) (lf 17181925564) (lf 16443449557) (lf 16443449557)) (node (lf 1040507) (lf 120956614590490) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 7822194193255813709854) (lf 12416393367) (lf 12416393367)) (node (lf 12416614568) (lf 9372080998813587701818) (lf 12416614568) (lf 12416614568)) (node (lf 14765719712) (lf 792710505600253964) (lf 14765719712) (lf 14765719712)) (node (lf 3277079) (lf 990910676283883556) (lf 3277079) (lf 3277079))) (node (node (lf 855771350710796430) (lf 1035914782559649822) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 124803965648908) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 1153018271159943182) (lf 614443) (lf 614443)) (node (lf 3440973) (lf 1153025970560024632) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900812294652559494) (lf 116553869918213) (lf 17180639312) (lf 900812294652559494)) (node (lf 11611234443) (lf 9371900848231422787630) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 1022418281623388198) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056439) (lf 82469680971798) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 12482723868) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 124807858077766) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104127525053) (lf 990888685782564896) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008776339) (lf 7527082316872943042590) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 9298194953222417596492) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 990896381021896716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 990896382766727206) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 113261241024556) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649893058) (lf 1022424877082640398) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9224444023323630321834) (lf 855761999895183374) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359063) (lf 140752253812792) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 140751985410136) (lf 155659)) (node (lf 1026915284316102818) (lf 9371873825534146887724) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486466154191170060422) (lf 137998776385558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 693636812295585814) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 16912449543) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 7600896326860307644468) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071970524325265550) (lf 1022421581366280248) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564533) (lf 846773497304055834) (lf 7852564533) (lf 7852564533))) (node (node (lf 12080840850) (lf 1135019264605519900) (lf 12080840850) (lf 12080840850)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (node (lf 52232909905947) (lf 6789041407241773760524) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067261) (lf 1153025968949411872) (lf 17249067261) (lf 17249067261))) (node (node (lf 34636831121423) (lf 837756398149779486) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341871) (lf 9298122900026426048596) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 846759202847375374) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375413) (lf 120958896963632) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3539315) (lf 1153040264614051902) (lf 106501)) (node (lf 1384489) (lf 810743596478529582) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1044959918455324698) (lf 15638012103) (lf 15638012103)) (node (lf 17248936113) (lf 846773497035620374) (lf 17248936113) (lf 17248936113))) (node (node (lf 81605370651179753903570950) (lf 139646433181701) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 9371900851529957670964) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 118759873077336) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114783959) (lf 990896381961420826) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 1144031961552699420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622757) (lf 9371873833230728282170) (lf 12416622757) (lf 12416622757)) (node (lf 52232909873183) (lf 846764700271378444) (lf 52232909873183) (lf 52232909873183)) (node (lf 3293449) (lf 140752253616160) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282395) (lf 9371873817837565493278) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 1135033558256894042) (lf 4228259873) (lf 4228259873)) (node (lf 15638241481) (lf 1153009475066789902) (lf 15638241481) (lf 15638241481)) (node (lf 3195205) (lf 140749300285488) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598041) (lf 3539325) (lf 120959567265862) (lf 598041)) (node (lf 12416524453) (lf 9297996778346138517550) (lf 12416524453) (lf 12416524453)) (node (lf 927853687049044106) (lf 124805307940896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 972880883672088598) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 94564040146972) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 139650460008506) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002018649834406084) (lf 140752723623998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 1153049058291286042) (lf 2089211) (lf 2089211))) (node (node (lf 1777817) (lf 9297933719155262193694) (lf 1777817) (lf 1777817)) (node (lf 101716906541208) (lf 9298086866831360507980) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752254075040) (lf 7231952416195958210572) (lf 140752254075040) (lf 140752254075040)) (node (lf 3277083) (lf 990888686185218086) (lf 3277083) (lf 3277083))) (node (node (lf 2214830097) (lf 9371972897029367824414) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 124803965763596) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 828740402130911246) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 891813886658396216) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 10604306462) (lf 140753058463838) (lf 2885787659)) (node (lf 12550758563) (lf 9371909855430677545006) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464460) (lf 124809335062566) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 120956346155030) (lf 2056419) (lf 2056419))) (node (node (lf 792721505079378060) (lf 14362001436) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11215841098488869093392) (lf 117661971955796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270019068102) (lf 15235514448) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872513899808129212) (lf 7010591498306157215776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102265185853578) (lf 9297969747952281223198) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150619963546) (lf 954876376740692046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644005) (lf 8560172032700990390284) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326245) (lf 120957419782182) (lf 3326245) (lf 3326245))) (node (node (lf 55528894275619) (lf 125355869110316) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 124804099981326) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1153029266276384782) (lf 8389501005) (lf 8389501005)) (node (lf 3211609) (lf 120959031279678) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 127555966140510) (lf 548883)) (node (lf 1368103) (lf 963864884297777196) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1130491477735243802) (lf 4899528773) (lf 4899528773)) (node (lf 1958119) (lf 846764700942467094) (lf 1958119) (lf 1958119))) (node (node (lf 95117487743115) (lf 17046757502) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 7600977391653600460852) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010118275088) (lf 124809335210040) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16980549813) (lf 7010591495007622332442) (lf 16980549813) (lf 16980549813))) (node (node (lf 14228553880) (lf 113255738097692) (lf 14228553880) (lf 14228553880)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 5682272791614206427148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 882793494203629600) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870935) (lf 7600977379558972555294) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216607263) (lf 1144030862041104468) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394278) (lf 5903651735997144842254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 990896383437815856) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3424633) (lf 140750239809598) (lf 188423)) (node (lf 7046766631) (lf 113261375242286) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874296258756) (lf 1022408385615937568) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17248886961) (lf 846777895082197014) (lf 17248886961) (lf 17248886961))) (node (node (lf 113810124972175) (lf 918821190502694940) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 1135006070466101300) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531287650685304900) (lf 16846127292) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7986683961) (lf 990900780007997466) (lf 7986683961) (lf 7986683961))) (node (node (lf 2214797335) (lf 139646433181724) (lf 2214797335) (lf 2214797335)) (node (lf 16443154597) (lf 9371900854828492554298) (lf 16443154597) (lf 16443154597)) (node (lf 69825364418591) (lf 1153009474932572172) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 990888686051000356) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031895) (lf 8486457123895660675102) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021586976) (lf 1022405085738827788) (lf 175926021586976) (lf 175926021586976)) (node (lf 893027) (lf 7969741115451901263886) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 103366441697336) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 3441023) (lf 120959567380550) (lf 1384583)) (node (lf 15637881001) (lf 9298077843139431333934) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 1022413883442593828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 990896381692985366) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 927837185984806940) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 13690945612) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775720983) (lf 1022435875822960708) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 990882088712699936) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 6862972508620426952734) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 9371900864724097204300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811043) (lf 828739303558807564) (lf 811043) (lf 811043)) (node (lf 3473693) (lf 7010591501604692099110) (lf 3473693) (lf 3473693))) (node (node (lf 88521290481808) (lf 7895990184446622285868) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 1022401787338113038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056431) (lf 1153022669206519822) (lf 2056431) (lf 2056431)) (node (lf 3260753) (lf 972878680488017976) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10403029131) (lf 1134993975837704197) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 1144009971320176686) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523106831) (lf 103365904982064) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 6789122479731647971354) (lf 1859763) (lf 1859763))) (node (node (lf 1237139) (lf 16912449564) (lf 1237139) (lf 1237139)) (node (lf 11879702697) (lf 138552693194836) (lf 11879702697) (lf 11879702697)) (node (lf 1108004270018969750) (lf 120960775381080) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529118) (lf 828750298675085344) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 156132798865434) (lf 113260301500446) (lf 156132798865434) (lf 156132798865434)) (node (lf 139100906021045) (lf 8412679181188222074958) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003056068993060733092) (lf 76972122832908) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260711) (lf 140748629196838) (lf 3260711) (lf 3260711))) (node (node (lf 88253503491431971867082756) (lf 7600896322462261133356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1022401787874983958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072813) (lf 140747018469390) (lf 2072813) (lf 2072813)) (node (lf 3359067) (lf 972885284268736580) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1153029269497610302) (lf 1204359)) (node (lf 96218610196643) (lf 1035922479141044268) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416069) (lf 124807187480602) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 1153009475603660822) (lf 17114718439) (lf 17114718439))) (node (node (lf 112159850864778) (lf 112156226453511) (lf 112159850864778) (lf 112159850864778)) (node (lf 103915460010125) (lf 9371864822732938641460) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 140752723574840) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 828747000140202010) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 963886874261880860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1387172460461703204) (lf 8412634134196832010298) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16980353237) (lf 7010438364923710062604) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 972865486348484640) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 8486421095098641645598) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551768223) (lf 1026938369496268886) (lf 140200551768223) (lf 140200551768223)) (node (lf 7047274597) (lf 1153006176531857422) (lf 7047274597) (lf 7047274597)) (node (lf 3506491) (lf 1153029268558086192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8560181070686570725444) (lf 1237127)) (node (lf 3825606697) (lf 125356003328046) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 124807187529760) (lf 6107553867) (lf 6107553867)) (node (lf 140753462198448) (lf 828744800177422358) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 113811198697611) (lf 1026907583170199580) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524510375) (lf 112162668904506) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237829) (lf 127555966140515) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693418338862694456) (lf 140747823775770) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972959257) (lf 1144052852273938460) (lf 5972959257) (lf 5972959257)) (node (lf 3825639465) (lf 1026922976333479994) (lf 3825639465) (lf 3825639465)) (node (lf 14832836769) (lf 6789149493632830849036) (lf 14832836769) (lf 14832836769)) (node (lf 3326223) (lf 140750106165284) (lf 3326223) (lf 3326223))) (node (node (lf 720663361889681550) (lf 8412679154799943008286) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5033730115) (lf 124807187365900) (lf 5033730115) (lf 5033730115)) (node (lf 909387) (lf 846773496498749454) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 140750106329144) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646737) (lf 229383) (lf 140751984590928) (lf 1646737)) (node (lf 3959808043) (lf 927837186790375470) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 124809335046180) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 882787996645490710) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 12080021532) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 139651667968076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 140752723673156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208915598835820) (lf 990883188224344096) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 50029859659795) (lf 783713202621235230) (lf 50029859659795) (lf 50029859659795)) (node (lf 105016045559979) (lf 1026932871938129996) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 972880883000999948) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 972880884745830438) (lf 3178785) (lf 3178785))) (node (node (lf 3422855203) (lf 7822230229749414133804) (lf 3422855203) (lf 3422855203)) (node (lf 117111747322053) (lf 1022418280012775438) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859755) (lf 120958896685070) (lf 1859755) (lf 1859755)) (node (lf 3424597) (lf 990910677626060856) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476787339) (lf 918828887084204039) (lf 11476787339) (lf 11476787339)) (node (lf 11068532859376786292772) (lf 9372080992216517935150) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465414) (lf 124806381568048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1024117) (lf 720660608143589402) (lf 1024117) (lf 1024117))) (node (node (lf 10403111059) (lf 954865381221548060) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 126458199326806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691760790363645214744) (lf 140752723837016) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457101795695841518534718) (lf 103364831084576) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 125354929586206) (lf 1302559) (lf 1302559)) (node (lf 138551150198964) (lf 1026933971449757774) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798918) (lf 120955675066380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457325) (lf 828759094768107568) (lf 3457325) (lf 3457325))) (node (node (lf 99517145063587) (lf 7896125292435443646508) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486189767) (lf 103364160151574) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676941) (lf 140747018584078) (lf 15906676941) (lf 15906676941)) (node (lf 3490139) (lf 108864268386374) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 17181409360) (lf 548869)) (node (lf 125906229469349) (lf 7896134299634698403884) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 1022435872735952918) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 7010456384819777716246) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 15435874309) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 138550545711156) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071970524325265550) (lf 140754334122032) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 6789149501329412243482) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147957907) (lf 927853678659469340) (lf 12147957907) (lf 12147957907)) (node (lf 3959840803) (lf 16912449626) (lf 3959840803) (lf 3959840803)) (node (lf 14564368585) (lf 17181728862) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619838) (lf 140750106132512) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 18144022421519) (lf 7600896314765679738910) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341791) (lf 9371981930616901648462) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 5903633721598635327502) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 891816092124102704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3391859) (lf 104459913527358) (lf 1597587)) (node (lf 1035920284480454790) (lf 98967723868206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 124809334964250) (lf 7047159881) (lf 7047159881)) (node (lf 16040714415) (lf 990883187553255446) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863553039) (lf 1026938369496236039) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 9371873829932193398836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 108864268427334) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 120958896783386) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 117653784674332) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 927843783860142138) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451415) (lf 990876589812301836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 972865486751203360) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 927828390697353246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139650795946142) (lf 9372081014206750490710) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608659625) (lf 720654011073822734) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522881) (lf 140749300170800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 335889) (lf 3441021) (lf 140752253911108) (lf 335889)) (node (lf 12416524455) (lf 7822257252446690033710) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022435873407041568) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 855787293360242710) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581174406) (lf 927836086473162780) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221927) (lf 125356808634426) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804037) (lf 120959030550590) (lf 14832804037) (lf 14832804037)) (node (lf 1007707) (lf 1044956070164627482) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 7895981169550786134046) (lf 14563877015) (lf 14563877015)) (node (lf 12416614552) (lf 7822347340931912024140) (lf 12416614552) (lf 12416614552)) (node (lf 140752254075040) (lf 990888684440387596) (lf 140752254075040) (lf 140752254075040)) (node (lf 3293463) (lf 140752253648932) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1134993975838195742) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1022435872064864268) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 846777894545326094) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457357) (lf 7969876246530466807864) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 116553869918215) (lf 140751984640088) (lf 1138699)) (node (lf 11745452195) (lf 963865983809404974) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097464516) (lf 103365233893414) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 140747555340310) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 13690830876) (lf 10805715085) (lf 10805715085)) (node (lf 3288719405) (lf 126457662455886) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415255) (lf 1044959921408114758) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131228) (lf 792721501656055840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102815008776331) (lf 7600869293167915466782) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 9371981929517390020684) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 1153025967607234572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 855775194974240806) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696404162) (lf 124804099866638) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8389501029) (lf 990896381156114446) (lf 8389501029) (lf 8389501029)) (node (lf 3424599) (lf 140749837156408) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 14765490270) (lf 286731)) (node (lf 1026919682362613922) (lf 7896161321232462676012) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489772093574) (lf 1044959918186889238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735119) (lf 1153006177068728342) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 16912539772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 7896044232040197341236) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 1022425979412856888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 990888685379911706) (lf 7852433461) (lf 7852433461))) (node (node (lf 14228324498) (lf 1144026463994478620) (lf 14228324498) (lf 14228324498)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 846754804666581004) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067261) (lf 882793493264105504) (lf 17249067261) (lf 17249067261))) (node (node (lf 52229017165839) (lf 8412553054010376405022) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 9371909876321398472788) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 990874390923231246) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391797) (lf 103365904941104) (lf 3391797) (lf 3391797)))) (node (node (node (lf 303109) (lf 3252619) (lf 120959030509630) (lf 303109)) (node (lf 2751782949) (lf 9371756733043346669614) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 140752723329050) (lf 14564270277) (lf 14564270277)) (node (lf 17248919785) (lf 990888685111476246) (lf 17248919785) (lf 17248919785))) (node (node (lf 81605370723245044590043142) (lf 139646433181703) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 963869282344288308) (lf 34637904994343) (lf 34637904994343)) (node (lf 1744981) (lf 124809066807384) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 855768597904474138) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 125351037190172) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16443187381) (lf 7896161328929044070458) (lf 16443187381) (lf 16443187381)) (node (lf 69825364451359) (lf 720652911562194956) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326217) (lf 140748226543648) (lf 3326217) (lf 3326217))) (node (node (lf 88521357582479) (lf 7896161313535881281566) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825606689) (lf 1144040757645852762) (lf 3825606689) (lf 3825606689)) (node (lf 15638241449) (lf 990882087504740366) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 1153049059767681072) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 1044943972181082182) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 9371783754641110941742) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1044959918857977888) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 120958896750614) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 1135001672419213340) (lf 2214731791) (lf 2214731791)) (node (lf 96218744414351) (lf 113263388508236) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 140754334236734) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 6125057710773940551712) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 9371720695450234617886) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 9371873843126332932172) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 828739302619283468) (lf 827491) (lf 827491)) (node (lf 3375389) (lf 792724800190939174) (lf 3375389) (lf 3375389))) (node (node (lf 10625473221738958618640) (lf 9298194927933650157598) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505150531) (lf 1044959917515800588) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941707) (lf 7969822180245194080270) (lf 1941707) (lf 1941707)) (node (lf 3178833) (lf 7969885253729721565240) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1812062219) (lf 954849988058529797) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 1026916379263713326) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097415308) (lf 1044959919260631078) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056403) (lf 140752253534230) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 737308) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 14227816532) (lf 97318524526761) (lf 97318524526761)) (node (lf 972895731106496662) (lf 15234482256) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9335178535360133824700) (lf 828750297735561248) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102264984453258) (lf 9371756724247253647390) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 9298113889528636407886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 1153029266142167052) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 140748629082150) (lf 3162407) (lf 3162407))) (node (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 990900779202691086) (lf 8389500973) (lf 8389500973)) (node (lf 3227993) (lf 104466221875262) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 17181409374) (lf 548899)) (node (lf 10846892702916925472774) (lf 9298122878036193493036) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 1022413882771505178) (lf 5436416071) (lf 5436416071)) (node (lf 2089199) (lf 7010483406417541988374) (lf 2089199) (lf 2089199))) (node (node (lf 112711552835723) (lf 927843783054671877) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 7896125296833490157620) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 138003474743352) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 828746999200677914) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 1026933971449659420) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 7600977394952135344186) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 5903633720499123699724) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 8560172043696106668064) (lf 3195139) (lf 3195139))) (node (node (lf 52228882915351) (lf 7896125284738862252062) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911243935) (lf 9371972926716181774420) (lf 105015911243935) (lf 105015911243935)) (node (lf 8781695141208057757862) (lf 7010456380421731205134) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 855780692532379696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3449251) (lf 1153049060707205182) (lf 319495)) (node (lf 3288670245) (lf 116559910174766) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1022413883174158368) (lf 1663051) (lf 1663051)) (node (lf 140753462198504) (lf 7010591492808599076886) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 113811198713999) (lf 927828389891653660) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 1144013269855060020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564368595) (lf 12617277534) (lf 14564368595) (lf 14564368595)) (node (lf 7047159865) (lf 891797394923503642) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410071) (lf 1144039658134208540) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 963872580879171642) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364353055) (lf 7231862344203410636812) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211535) (lf 846777896021721124) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 9298113863140357341214) (lf 105014032031887) (lf 105014032031887)) (node (lf 175925618933792) (lf 1022407284762116108) (lf 175925618933792) (lf 175925618933792)) (node (lf 893003) (lf 990883187016384526) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 972880885953790008) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 3473791) (lf 140750776680518) (lf 1646727)) (node (lf 1400875) (lf 9371864819434403758126) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1022418281489170468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 679987) (lf 855766398881218582) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 963865983540641820) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 125358016593996) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 124809335308356) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598884980) (lf 1153011675298037792) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 32437673631771) (lf 7600842271570151194654) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104749883086422042) (lf 963882476483821644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 1153022669072302092) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 990893084231794726) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 783720899202629676) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1022405085873045518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 855787292823371790) (lf 1958091) (lf 1958091)) (node (lf 3342673) (lf 120958627741752) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11476770955) (lf 1134993975837704199) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 9371972905825460846638) (lf 24741897609229) (lf 24741897609229)) (node (lf 61029271347279) (lf 124807187660848) (lf 61029271347279) (lf 61029271347279)) (node (lf 1728691) (lf 846764701210902554) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 17046683676) (lf 1269907) (lf 1269907)) (node (lf 11879702673) (lf 139652204838996) (lf 11879702673) (lf 11879702673)) (node (lf 1108003719927611542) (lf 124809335472216) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529086) (lf 1153022670414479392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279039888305635340) (lf 116558836432926) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 139100906021037) (lf 8486466157483194499150) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 140746884251660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 846777896827027504) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 837764094731173932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 1022405086409916438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941709) (lf 1153040261392826382) (lf 1941709) (lf 1941709)) (node (lf 3391835) (lf 120959433932868) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3539307) (lf 891817185193279550) (lf 1204363)) (node (lf 127004935774371) (lf 1135001672419590188) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286981) (lf 1022421579353014298) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 990882088041611286) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401546) (lf 1026932871938015239) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812884133) (lf 7822347327737772490804) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107586627) (lf 104466221916222) (lf 6107586627) (lf 6107586627)) (node (lf 1040503) (lf 1153022670011826202) (lf 1040503) (lf 1040503))) (node (node (lf 10256777031044749778950) (lf 1026937269984591900) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1387172460663054372) (lf 9298077849736501100602) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16980353229) (lf 990874390789013516) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 120957017128992) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 9298077834343338311710) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 1135024762163773526) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047274537) (lf 6493974567954688507918) (lf 7047274537) (lf 7047274537)) (node (lf 3522875) (lf 891809489551409200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3219847) (lf 972885277557784644) (lf 1368199)) (node (lf 7046832169) (lf 126455514972206) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 1022421579755667488) (lf 6107521091) (lf 6107521091)) (node (lf 140753462165680) (lf 7969822184643240591382) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 113811198828687) (lf 1035914782559158300) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155307) (lf 113262180548666) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832836821) (lf 127558584074344) (lf 14832836821) (lf 14832836821)) (node (lf 1693418338057388088) (lf 990910675612794906) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5973155865) (lf 94568603549726) (lf 5973155865) (lf 5973155865)) (node (lf 466985) (lf 1135009369000984634) (lf 466985) (lf 466985)) (node (lf 17248788641) (lf 990883186882166796) (lf 17248788641) (lf 17248788641)) (node (lf 3162391) (lf 990896382632509476) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802187414) (lf 9298122870339612098590) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 1022421578413490188) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 792711605111881742) (lf 909355) (lf 909355)) (node (lf 3293511) (lf 855785089639366712) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384601) (lf 1105948) (lf 14764720208) (lf 1384601)) (node (lf 11745468587) (lf 8412643134799017001006) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1044959919126413348) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 1153029266813255702) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 954862082686615580) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 116562057658446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748167) (lf 124807857963078) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 6789194540624220913696) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50031738740763) (lf 9297942726354516951070) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 1135019264605634636) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 120958896668684) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 120958896881702) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 810742496966901804) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 103363623280654) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056395) (lf 103363623239694) (lf 2056395) (lf 2056395)) (node (lf 3473749) (lf 972878680890736696) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13624270987) (lf 11677319173) (lf 13624270987) (lf 13624270987)) (node (lf 11068532859376786292748) (lf 113261777895476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644899552838074382) (lf 124809335144496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958565) (lf 990879889286758426) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 963872580610506780) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 15235514462) (lf 14564384981) (lf 14564384981)) (node (lf 141304358953151) (lf 972880884343177248) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 18144022454295) (lf 126454441230366) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150198956) (lf 1135020364117262414) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798886) (lf 1044956069225103372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 8560118009296671146032) (lf 3522861) (lf 3522861))) (node (node (lf 99517413499043) (lf 918828888023990316) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 124807187447830) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 1153049057485979662) (lf 15906676909) (lf 15906676909)) (node (lf 3539291) (lf 140750777450566) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90119) (lf 3391845) (lf 120960776110168) (lf 90119)) (node (lf 125906229502117) (lf 927836087278747692) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 124809334931478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735143) (lf 693636811356061718) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143932939) (lf 15435874311) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390292621) (lf 139650057355316) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855776895118) (lf 103366441852984) (lf 130855776895118) (lf 130855776895118)) (node (lf 8389566517) (lf 990883187821690906) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670931) (lf 963882476215304220) (lf 14295670931) (lf 14295670931)) (node (lf 3959840787) (lf 17046683738) (lf 3959840787) (lf 3959840787)) (node (lf 14564368537) (lf 140753059471464) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118554302) (lf 990896382364074016) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 34636831121431) (lf 7822257243650597011486) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341883) (lf 9372081009808703979598) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 6124994650483552600078) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309873) (lf 103365904826416) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3424627) (lf 140750239694910) (lf 1597603)) (node (lf 1035923583082487942) (lf 7822230230848925761582) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 138003474497562) (lf 13490512069) (lf 13490512069)) (node (lf 17248936169) (lf 747680007824130070) (lf 17248936169) (lf 17248936169))) (node (node (lf 43433863667727) (lf 1026938371845161046) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 7896161325630509187124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 12617277520) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 103364428546074) (lf 7986798679) (lf 7986798679))) (node (node (lf 711652314142883974) (lf 1026938369496236060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685090997) (lf 8412643141396086767674) (lf 12685090997) (lf 12685090997)) (node (lf 52232909938719) (lf 693631314737446924) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227913) (lf 120957017243680) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 8412643126002923978782) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 1135032458745249882) (lf 4228325425) (lf 4228325425)) (node (lf 15638257865) (lf 990879888481452046) (lf 15638257865) (lf 15638257865)) (node (lf 3547567) (lf 1153040263674527792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3473789) (lf 140750642462788) (lf 598033)) (node (lf 15637749927) (lf 7896044228741662457902) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 124809335013408) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 882808891124514838) (lf 958515) (lf 958515))) (node (node (lf 7600842271574514024582) (lf 954857684640038940) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 126456320278586) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482325) (lf 138003474792510) (lf 16443482325) (lf 16443482325)) (node (lf 1007675) (lf 140752253567002) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 774706003366477854) (lf 1319065) (lf 1319065)) (node (lf 101716906541208) (lf 7896134317226884448332) (lf 101716906541208) (lf 101716906541208)) (node (lf 17181671584) (lf 1153018271025725452) (lf 17181671584) (lf 17181671584)) (node (lf 3326231) (lf 6789194543922755797030) (lf 3326231) (lf 3326231))) (node (node (lf 2214846493) (lf 1144001175227154462) (lf 2214846493) (lf 2214846493)) (node (lf 14161633475) (lf 124809334849548) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 7010591488410552565774) (lf 1958125) (lf 1958125)) (node (lf 3490125) (lf 990899682509619256) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006739467) (lf 10603446277) (lf 17181671518) (lf 1006739467)) (node (lf 12550791339) (lf 8412679163596036030510) (lf 12550791339) (lf 12550791339)) (node (lf 990904631520952460) (lf 124807187578918) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 990910675344359446) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 13825064988) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 138552290541646) (lf 3288703017) (lf 3288703017)) (node (lf 118211661586583) (lf 140752723689542) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 1153018272367902752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86871821664394) (lf 7822230222052832739358) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227824150620029098) (lf 9372081008709192351820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 7969876222341210996748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 1153025969352065062) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 1022435872199081998) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315693645) (lf 855762000834707470) (lf 7315693645) (lf 7315693645)) (node (lf 3473751) (lf 104466221760574) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 127558114312296) (lf 548875)) (node (lf 1026919682631049378) (lf 954857685043019820) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466157489704943750) (lf 140752723296278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735087) (lf 6125039690877872898070) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 17046683653) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 837768492777685044) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 124806918438968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 1153018271965249562) (lf 16980549861) (lf 16980549861))) (node (node (lf 116560313385106) (lf 954876376337989660) (lf 116560313385106) (lf 116560313385106)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (node (lf 12765696389844703002698) (lf 639588118269378572) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105599) (lf 7969876233336327274528) (lf 2105599) (lf 2105599))) (node (node (lf 52231030448159) (lf 9297996769550045495326) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216705583) (lf 1035944469373599828) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 675618015739559950) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424565) (lf 1044938479454978096) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3375481) (lf 1044956072580546622) (lf 565253)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 140754333941786) (lf 15638012101) (lf 15638012101)) (node (lf 15906709681) (lf 792716004097916950) (lf 15906709681) (lf 15906709681))) (node (node (lf 87420906365067) (lf 10603446300) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189316623) (lf 9371909858729212428340) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 14765490275) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139654554501334) (lf 1153025968546758682) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963857191810515078) (lf 126450683035676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058213) (lf 954865381624414266) (lf 12685058213) (lf 12685058213)) (node (lf 69825364418639) (lf 990879888347234316) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 990883188492779556) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282391) (lf 954849988461625374) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021652528) (lf 1144052852273938522) (lf 175926021652528) (lf 175926021652528)) (node (lf 1049465172316979368) (lf 1153011674090078222) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260741) (lf 855787295641944120) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 3383707) (lf 140750776565830) (lf 1187975)) (node (lf 12416589993) (lf 7600977388355065577518) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 140752723378208) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 103364160110614) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 1144008871808172060) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 116561923440716) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775721031) (lf 1022425980218163268) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 6493992592248802672672) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 6641611579735509680158) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909034) (lf 7896161338824648720460) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 7969822179145682452492) (lf 843875) (lf 843875)) (node (lf 3391773) (lf 8560081975002093977638) (lf 3391773) (lf 3391773))) (node (node (lf 10805829785) (lf 9372080983420424912926) (lf 10805829785) (lf 10805829785)) (node (lf 55531042086981) (lf 140752723214348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 990893082621181966) (lf 1941675) (lf 1941675)) (node (lf 3211601) (lf 990900782021263416) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033385995) (lf 954849988058529799) (lf 5033385995) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 1035923578652672046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 140752723427366) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1044917583902130198) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 15301640220) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 125358553464916) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270019068054) (lf 127558583386192) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 7969822190140798730272) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 102265185058846) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 9371900865823608832078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229124) (lf 990900779068473356) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211559) (lf 990910676418101286) (lf 3211559) (lf 3211559))) (node (node (lf 55528894308389) (lf 138550008840236) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 140752723230734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 1153030365788028942) (lf 7315497005) (lf 7315497005)) (node (lf 3277145) (lf 140750240579646) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 140753059151976) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 9371909854331165917228) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022418280818081818) (lf 5973286983) (lf 5973286983)) (node (lf 1958095) (lf 990879889018322966) (lf 1958095) (lf 1958095))) (node (node (lf 112711552868493) (lf 927843783054671879) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 918833286070501428) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 124806918553656) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 7969822186842263846938) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256524826167014998022) (lf 1135020364117164060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11363716797751741530148) (lf 7822338323837052616762) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584825607806998102042) (lf 6789077436038792790028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 990900780410650656) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870927) (lf 918821191442595870) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 9371981933915436531796) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 990876589946519566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 1153025970023153712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3506553) (lf 891820483728162884) (lf 581639)) (node (lf 3825541157) (lf 117659421818926) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 1022418281220735008) (lf 5302231115) (lf 5302231115)) (node (lf 1153052362330144944) (lf 7231952421693516349462) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 96217938911371) (lf 963857187447488540) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 9371972909123995729972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832804051) (lf 15235252318) (lf 14832804051) (lf 14832804051)) (node (lf 1693418338862825560) (lf 120956614475802) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5972893719) (lf 1135033558256893980) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 9298122885732774887482) (lf 1515577) (lf 1515577)) (node (lf 12913288357382309134366) (lf 990882087370522636) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244303) (lf 990893084097576996) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 9371900839435329765406) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 1022418279878557708) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 747675609777618958) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 120958897029176) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253521) (lf 3506559) (lf 118753564754000) (lf 1253521)) (node (lf 3154485291) (lf 7822347324439237607470) (lf 3154485291) (lf 3154485291)) (node (lf 12249124496039062568972) (lf 103365099675684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395718072385586) (lf 1153025968278323222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1035923578652311580) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 126457528238156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 124807723860036) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915598884972) (lf 6494001599448057430048) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 50029859676187) (lf 7822203200455068467230) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124557991190806554) (lf 9298122895628379537484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 855787292689154060) (lf 1892579) (lf 1892579)) (node (lf 3522845) (lf 8560118003799113007142) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 9371729710346070769708) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1022408384407977998) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958059) (lf 103363623125006) (lf 1958059) (lf 1958059)) (node (lf 3375445) (lf 101161378644024) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13624254603) (lf 1144001175226662917) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 9298194936729743179822) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 138001327194160) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224480056518695862450) (lf 7010483408616565243930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1466515) (lf 918836583665713180) (lf 1466515) (lf 1466515)) (node (lf 11879686313) (lf 14362034262) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 124809066037336) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 855787294031331360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 156132597514252) (lf 117658348077086) (lf 156132597514252) (lf 156132597514252)) (node (lf 139100905971885) (lf 9298122896727891165262) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 990910674673270796) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 7010591507102250238000) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 9371783753541599313964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497987) (lf 1022408384944848918) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941677) (lf 120955809284110) (lf 1941677) (lf 1941677)) (node (lf 3440987) (lf 107764756758596) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 891817186132803646) (lf 1335435)) (node (lf 127005338427555) (lf 1144008871808548908) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1022424877887946778) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 738672808569372694) (lf 16040911023) (lf 16040911023))) (node (node (lf 112161729912970) (lf 963883579015348302) (lf 112161729912970) (lf 112161729912970)) (node (lf 130303739076749) (lf 7896134304032744914996) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 124807321976894) (lf 6107586579) (lf 6107586579)) (node (lf 974951) (lf 855787293628678170) (lf 974951) (lf 974951))) (node (node (lf 10256777031044682629126) (lf 1035944469373550620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416622771) (lf 9371864826031473524794) (lf 12416622771) (lf 12416622771)) (node (lf 139103053717709) (lf 675616916227932172) (lf 139103053717709) (lf 139103053717709)) (node (lf 3547567) (lf 87967239110688) (lf 3547567) (lf 3547567))) (node (node (lf 52228882882575) (lf 9371864810638310735902) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650796044462) (lf 1144031961552732246) (lf 139650796044462) (lf 139650796044462)) (node (lf 7047258185) (lf 6789122473134578204686) (lf 7047258185) (lf 7047258185)) (node (lf 3350935) (lf 1153030368069730352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3375485) (lf 1044942872669454404) (lf 1630343)) (node (lf 7046897705) (lf 138550143057966) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 1022424878290599968) (lf 6107521035) (lf 6107521035)) (node (lf 140753327947952) (lf 990893083158052886) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 6420178585566483398790) (lf 1134993975837704220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 116560715481146) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771141) (lf 17181409379) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693417238545760312) (lf 972862188216320026) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1253527) (lf 6862963501421172195358) (lf 1253527) (lf 1253527)) (node (lf 466969) (lf 1144016568389943354) (lf 466969) (lf 466969)) (node (lf 17248755873) (lf 6789194529629104635916) (lf 17248755873) (lf 17248755873)) (node (lf 3211543) (lf 1153025969217847332) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802187406) (lf 9371909846634584522782) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 1022424876948422668) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 990888684574605326) (lf 811083) (lf 811083)) (node (lf 3342663) (lf 990896383974686776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646745) (lf 112155286536197) (lf 127558113624144) (lf 1646745)) (node (lf 11611234467) (lf 9298086850338686091310) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 140752723410980) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 891795195900248086) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 98962086723612) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 117661569302606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748119) (lf 1022435875957178438) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224522429) (lf 846773497706709024) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85231410240267290920763402) (lf 98966650126366) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399648939) (lf 1144026463994593356) (lf 103916399648939) (lf 103916399648939)) (node (lf 59930430971941) (lf 103363489021964) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244321) (lf 1044938478783889446) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 124807187382286) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056363) (lf 140750105985038) (lf 2056363) (lf 2056363)) (node (lf 3490133) (lf 1153040264211398712) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11476885643) (lf 11677319175) (lf 11476885643) (lf 11476885643)) (node (lf 11068532857727317475340) (lf 116560312827956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 113813078204559) (lf 138003474677808) (lf 113813078204559) (lf 113813078204559)) (node (lf 958549) (lf 720660609083113498) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 102260621656092) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (node (lf 119311441764553) (lf 16846127198) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358887615) (lf 120958896832544) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18144022454287) (lf 138549069316126) (lf 18144022454287) (lf 18144022454287)) (node (lf 138551150149804) (lf 1144027563506221134) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214755541699262988326) (lf 140752253452300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408175) (lf 1153022671488221232) (lf 3408175) (lf 3408175))) (node (node (lf 125906229436579) (lf 9298077842039919706156) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 1022424877619511318) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484301) (lf 5903651740395191353366) (lf 16980484301) (lf 16980484301)) (node (lf 3162463) (lf 118759872987216) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 118759873036376) (lf 548871)) (node (lf 810742502202319010) (lf 8486430109994477797420) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486430125394151096454) (lf 124804636852246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 990876590483390486) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143965709) (lf 16912449541) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059301) (lf 7527109350565335220276) (lf 103915460059301) (lf 103915460059301)) (node (lf 130855776862350) (lf 124807187726392) (lf 130855776862350) (lf 130855776862350)) (node (lf 7852564565) (lf 6789194537325686030362) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295670937) (lf 112156226453532) (lf 14295670937) (lf 14295670937)) (node (lf 11289668610479358230546) (lf 126459138850916) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 977398781112287384) (lf 5903597691702104670220) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1148555360443678910) (lf 855771896439357472) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52229017165847) (lf 7896044219945569435678) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228243487) (lf 963886874530332756) (lf 4228243487) (lf 4228243487)) (node (lf 135805324288167) (lf 6789077437138304417806) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195187) (lf 972880885416919088) (lf 3195187) (lf 3195187)))) (node (node (node (lf 873787397950750854) (lf 3506547) (lf 990910678028714046) (lf 873787397950750854)) (node (lf 1035923583015338118) (lf 7896017207143898185774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 124804905287706) (lf 14564270279) (lf 14564270279)) (node (lf 16040927409) (lf 1153012774138593302) (lf 16040927409) (lf 16040927409))) (node (node (lf 81604190059559036492267526) (lf 1035945571099918422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 954862083089530932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 15235252304) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 140750106083354) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 1135024762163740700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859493557) (lf 9298086856935755857978) (lf 134702859493557) (lf 134702859493557)) (node (lf 69825364451407) (lf 6493974566855176880140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 1044956070567280672) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615247) (lf 9298086841542593069086) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325409) (lf 1144039658134208602) (lf 4228325409) (lf 4228325409)) (node (lf 15638257833) (lf 720654012013346830) (lf 15638257833) (lf 15638257833)) (node (lf 3178821) (lf 140752253747248) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335897) (lf 3506557) (lf 972886377069412422) (lf 335897)) (node (lf 11879653541) (lf 837765194242801710) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 138003474546720) (lf 13893197963) (lf 13893197963)) (node (lf 1007735) (lf 103364159995926) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 963864884028997660) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 138550948364346) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416773) (lf 1044959920871243838) (lf 16443416773) (lf 16443416773)) (node (lf 2072827) (lf 140747823890458) (lf 2072827) (lf 2072827))) (node (node (lf 1515673) (lf 8486276979910565527582) (lf 1515673) (lf 1515673)) (node (lf 12416516248) (lf 8486430127586663841868) (lf 12416516248) (lf 12416516248)) (node (lf 17181638816) (lf 846777894411108364) (lf 17181638816) (lf 17181638816)) (node (lf 3162395) (lf 846773498109362214) (lf 3162395) (lf 3162395))) (node (node (lf 2214830105) (lf 9298185920734395400222) (lf 2214830105) (lf 2214830105)) (node (lf 8338874188302428700867) (lf 138003474382860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 7305739393590442262542) (lf 1941731) (lf 1941731)) (node (lf 3539277) (lf 882806688343162936) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1812045835) (lf 10603446279) (lf 140753059414120) (lf 1812045835)) (node (lf 11745452171) (lf 9298122879135705120814) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 1022425978204897318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 1153040261929697302) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 14227767324) (lf 11879587985) (lf 11879587985)) (node (lf 3288702993) (lf 139651802185806) (lf 3288702993) (lf 3288702993)) (node (lf 135804116066455) (lf 124809065988176) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 846777895753285664) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102265185853586) (lf 810734800385507358) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224227824150620029082) (lf 7896161339924160348238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644037) (lf 990899679556829196) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 990899681301659686) (lf 3309861) (lf 3309861))) (node (node (lf 55528357404707) (lf 11543461932) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026937276964864197) (lf 124809334865934) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693613) (lf 1153025967741452302) (lf 7315693613) (lf 7315693613)) (node (lf 3178841) (lf 972881985733853246) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 17181671612) (lf 286739)) (node (lf 1026919682631073957) (lf 9371900847131911159852) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 1022405086678351898) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 6789122477532624715798) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 17046683655) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9371783757939645825076) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 1022435875017654328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16980549845) (lf 846777895350632474) (lf 16980549845) (lf 16980549845))) (node (node (lf 14228553874) (lf 963883575726948380) (lf 14228553874) (lf 14228553874)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 990869992742436876) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105597) (lf 990899680899006496) (lf 2105597) (lf 2105597))) (node (node (lf 17044242358287) (lf 9371783745845017919518) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 1135023662652145748) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394310) (lf 1153003977508569102) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 140750106263600) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3408249) (lf 140752253861950) (lf 122887)) (node (lf 3825541159) (lf 112161863598126) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1022407286104293408) (lf 15638143177) (lf 15638143177)) (node (lf 17248919729) (lf 1153018271696814102) (lf 17248919729) (lf 17248919729))) (node (node (lf 96217938927759) (lf 837756396002066460) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 1026919677798596660) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531287650886656082) (lf 15235514556) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 7986815065) (lf 990899680496353306) (lf 7986815065) (lf 7986815065))) (node (node (lf 1253401) (lf 138546787336220) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 9298113878533520130106) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641437727) (lf 720652912501719052) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244301) (lf 846773497975144484) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 8412670147600688250910) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926021652512) (lf 16845865059) (lf 175926021652512) (lf 175926021652512)) (node (lf 909421) (lf 846767998940528654) (lf 909421) (lf 909421)) (node (lf 3293509) (lf 882808893406216248) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 3408255) (lf 8560262136579375169606) (lf 1253511)) (node (lf 15637815465) (lf 918829987535618094) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162573) (lf 1022408385884373028) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 140750106050582) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 11677319196) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 117661435084876) (lf 105015105872015) (lf 105015105872015)) (node (lf 65427317923927) (lf 124807723745348) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436586065756268) (lf 846766900636844064) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 95668115193886) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909018) (lf 954875277229064268) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811075) (lf 990893082486964236) (lf 811075) (lf 811075)) (node (lf 3440925) (lf 1153018272770555942) (lf 3440925) (lf 3440925))) (node (node (lf 10805829777) (lf 95669054717996) (lf 10805829777) (lf 10805829777)) (node (lf 97926090784102505085681668) (lf 1022399588314824718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958115) (lf 828740403070435342) (lf 1958115) (lf 1958115)) (node (lf 3244369) (lf 891813887597920312) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597722763) (lf 1026907583170199557) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 1135002771931217966) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 1022418282294476848) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859795) (lf 140747555454998) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 15435874332) (lf 3422773267) (lf 3422773267)) (node (lf 11879702701) (lf 126458065109076) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 17181728848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826438225983) (lf 990893083829141536) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305635340) (lf 112160789856286) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399665325) (lf 963883575995449422) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229092) (lf 120955674951692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227943) (lf 140752253665318) (lf 3227943) (lf 3227943))) (node (node (lf 55528894341157) (lf 139649520484396) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 140754333843470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 120955809169422) (lf 1941733) (lf 1941733)) (node (lf 3342681) (lf 107764756643908) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 990899682912272446) (lf 1138823)) (node (lf 10847144907794660253702) (lf 1026915279752085548) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 103364428587034) (lf 7047028807) (lf 7047028807)) (node (lf 1958063) (lf 720658410059857942) (lf 1958063) (lf 1958063))) (node (node (lf 94567664820362) (lf 112156226453509) (lf 94567664820362) (lf 94567664820362)) (node (lf 130304007577741) (lf 8412634130898297126964) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1044959920468590648) (lf 6107603027) (lf 6107603027)) (node (lf 16443416757) (lf 990893083426488346) (lf 16443416757) (lf 16443416757))) (node (node (lf 84023517438318590189256710) (lf 1144027563506122780) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387172460663054386) (lf 918836584605384762) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832804045) (lf 846759202713157644) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 891800693458386976) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 8412634118803669221406) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551866527) (lf 9372081013107238862932) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 693632414249074702) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 990899681972748336) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1171591) (lf 3539321) (lf 990900782826569796) (lf 1171591)) (node (lf 7046766629) (lf 11677679662) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 103364831240224) (lf 6107537483) (lf 6107537483)) (node (lf 130857723297968) (lf 7305739397988488773654) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 113810124955787) (lf 86867458637852) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122137102) (lf 9372080995515052818484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916741) (lf 16845865054) (lf 14295916741) (lf 14295916741)) (node (lf 1693418338862825528) (lf 84668704227354) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825475609) (lf 1144040757645852700) (lf 3825475609) (lf 3825475609)) (node (lf 466997) (lf 9371909862027747311674) (lf 466997) (lf 466997)) (node (lf 17248788697) (lf 738667311011233804) (lf 17248788697) (lf 17248788697)) (node (lf 3260687) (lf 120958896865316) (lf 3260687) (lf 3260687))) (node (node (lf 7010483411371519295630) (lf 963857187716382750) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 103363489062924) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 1153012773601722382) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 103366441812024) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384593) (lf 3539327) (lf 1044953867785797712) (lf 1384593)) (node (lf 3959791659) (lf 7896134300734210031662) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849541) (lf 124807187562532) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 990899680227917846) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 1135002771930857500) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 138552156323916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 1044959921273897028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 6789149504627947126816) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738724379) (lf 7895990176750040891422) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559987) (lf 9371909871923351961676) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 103363488907276) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 103365233737766) (lf 3522847) (lf 3522847))) (node (node (lf 2885984291) (lf 7600869300864496861228) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1022413881966198798) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 972880883135217678) (lf 1859787) (lf 1859787)) (node (lf 3391829) (lf 140749837041720) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10403045515) (lf 1144001175226662919) (lf 10403045515) (lf 10403045515)) (node (lf 11068262641749675245580) (lf 9371981913024715604014) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232104501263) (lf 1022421580829409328) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 7231844337501482516506) (lf 2007157) (lf 2007157))) (node (node (lf 1728659) (lf 927843783054671900) (lf 1728659) (lf 1728659)) (node (lf 11879686289) (lf 125358687682646) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 1044959922616074328) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 882808891795603488) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 156132798865420) (lf 10603937822) (lf 156132798865420) (lf 156132798865420)) (node (lf 103916332548268) (lf 9371909873022863589454) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731273252903) (lf 972854491634925580) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 990893084902883376) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044227608580) (lf 7600977387255553949740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393167559) (lf 1022418280549646358) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 140752253468686) (lf 16980484325) (lf 16980484325)) (node (lf 3473755) (lf 140750643232836) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1153030369009254462) (lf 1597579)) (node (lf 783718705347707014) (lf 9371981911925203976236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 124804905173018) (lf 5973352521) (lf 5973352521)) (node (lf 17114718415) (lf 846767999477399574) (lf 17114718415) (lf 17114718415))) (node (node (lf 112161729937549) (lf 1026937269984591879) (lf 112161729937549) (lf 112161729937549)) (node (lf 130304812884109) (lf 927840485325258804) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 107764756799556) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 103364428431386) (lf 974935) (lf 974935))) (node (node (lf 118207768879251) (lf 1135023662652096540) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058227) (lf 7822347331036307374138) (lf 12685058227) (lf 12685058227)) (node (lf 138553297895628) (lf 1153003977374351372) (lf 138553297895628) (lf 138553297895628)) (node (lf 3383707) (lf 1044923081460154400) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431767) (lf 7822347315643144585246) (lf 52231030431767) (lf 52231030431767)) (node (lf 139650796044446) (lf 9371972927815693402198) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047258153) (lf 846764700405596174) (lf 7047258153) (lf 7047258153)) (node (lf 3375425) (lf 120958090870832) (lf 3375425) (lf 3375425)))) (node (node (node (lf 139271) (lf 3391869) (lf 8560262135479863541828) (lf 139271)) (node (lf 11342766245) (lf 139649654702126) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 1022425977802244128) (lf 13893214411) (lf 13893214411)) (node (lf 974965) (lf 828744801116946454) (lf 974965) (lf 974965))) (node (node (lf 7600770206283894702214) (lf 1144001175226662940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564368581) (lf 17181728956) (lf 14564368581) (lf 14564368581)) (node (lf 1024123) (lf 1153040262198132762) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 7600833264370896437278) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 9371972912422530613306) (lf 101716906541208) (lf 101716906541208)) (node (lf 17181671640) (lf 846773496364531724) (lf 17181671640) (lf 17181671640)) (node (lf 3227927) (lf 990899681167441956) (lf 3227927) (lf 3227927))) (node (node (lf 855771900802154638) (lf 1026907583170691102) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14161584323) (lf 1022425976460066828) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 792711606051405838) (lf 811051) (lf 811051)) (node (lf 3375437) (lf 855785090578890808) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646761) (lf 112155286536199) (lf 17181671504) (lf 1646761)) (node (lf 12550774955) (lf 9371873826633658515502) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 1022413883576811558) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 120956346040342) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 1144013269854748700) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 13825163342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 124809335324742) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664395965) (lf 792721500716531744) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85232590831888008332066826) (lf 6862999530218191224862) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 9371972922318135263308) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 140750105968652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 140750106181670) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 954875284611965122) (lf 1022421578547707918) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1663147) (lf 7305766415188206534670) (lf 1663147) (lf 1663147)) (node (lf 3539285) (lf 120958627856440) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13624369291) (lf 11678048302) (lf 13624369291) (lf 13624369291)) (node (lf 11068532859376786243596) (lf 117659824472116) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405532684431) (lf 1044959919931719728) (lf 131405532684431) (lf 131405532684431)) (node (lf 958517) (lf 1153009475872096282) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 1135009369000722460) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 15301640282) (lf 3557187619) (lf 3557187619)) (node (lf 14564384969) (lf 127558584336488) (lf 14564384969) (lf 14564384969)) (node (lf 140204310388927) (lf 103364831199264) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 34636831121435) (lf 139648580960286) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564735) (lf 9371972923417646891086) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 140746884366348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 855787295105073200) (lf 3457327) (lf 3457327))) (node (node (lf 99517413531813) (lf 9371864818334892130348) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 1022425977131155478) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484269) (lf 6789095455934860443670) (lf 16980484269) (lf 16980484269)) (node (lf 3318163) (lf 14765490256) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p31866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf418a47778d12152c2f382e304aa158c13c880710661dda8e1c5d50c7142968528654a38307bc62b51bf845631aa8d3d1a7009546f615e82c506d946ee30a8632a37318442c851b7a13e1e7a404c81f101146d636486cb058a0e828d9c6050af146c636486cb058a0e72392c82b0e4a012a8d7c48f2327464c0255199809646640f851ad900e20cc42151ab89c206fa8d4c7e70e7720e439d48239082208c32a51a38396468c39f51a7a33e1c8a863c6c9218d43c60a181248e5b43c439648259066209432a478b90821e2a8d2c7350fd720ac3f5473190721cc28d1c82b0eb9463e8d1918f1735468e291852d16f546861c28ac68fcb1a9426b87e50af11f363e6919f90761cb28cec14d01ce01828cdc7d5095d46663b187228e4f012c39387eca32f012c2489193a3261c928cac7eb232720ac3e75191806e0b7a3fcc7350ecb20ac3b241698d46148c24c850f0ff220043cc885506a216ec37c416782d2006c0b3518f8a4e2dd28c6c2ef2317185c16d50b3a0ee1a0c859518986a245fc28a5187846607c28c2c3c3077613228c1c5eb0da94606188830f225145fe3cd87a50ff5440e36391028fc720cc3f150b18d8a055c858517d8f4a1e6a409c81f102545ee17182b49097212c3c886f38d821bcc326834ca2f3427c41e50af8d8a0e0c0ad9179069e17048575179870641d28bbc6a10c0a1bc28bac2e1076144861f58578a16b42d4890517381120f3422a517185c60ec28b7c43f08c545b62168060a2d7165c319474790721d1a8b4c7270095454627d9150a2cf1b2c1ca8704a2cb16242d651638be618ca8b0c71f0de1457e0b6827aa2bb185c31c48199032170a8adc6130e01456630b82d6a20f1aa4380483f8d7e1a8c37a47178e2e20fa38fc6c31096213c38f8717107a1fcc88385b30da9445e36184370bd2445a8abc2650bc1455605d8484a2a70f742315151893e13b23f8c84d0fe1448636185110a1e16e489046f78d821bda8a7c60b0ded45363098704a2971afc2f582e30daa0ec48a4c83f10821e8285ac6bf1096213c38f8717107a1fcc85a514781f205928a2c5f10bc1205e1c48816894712842518026a28702c417c44f1849e0be2275c4f10cca13aa8a0c6150bc144fe30a8488a27b111c22280268d9f1b04367910b22771b0435086050de515fe2a6857ea273155430d84030d56165289bc43f22311b662f486830db144d6122823f0add44ce2aa85590441205638f88150b851b5e36b91318b8620f442688148e371c6c3fc512f8bd2149c360912d0d9e20f438f87f110964252896c5270872182c360863f0c861bc484e850ca25721043f951298886110401351278de2427684e87f2a24b008c0b251238cea0f1603f83c50202009a408c81110a1448632586f0a23f155c2ac8026a23b1a8c29686f08f87207c3e1511b8a3617f437451198c02437a88bc84f0e2e1fcc425871f107a1b3c321850ca22b1b0437951138aa61a342fb856ea22302ec132839305b5443e13282daa21b154c2fd90dea21743fc425481190662042884c25905651f96409881f0fc9441e361850d0c861b4a882c49509ad1bc636086f0a207146434786e2a2031fc487fc84d10791dfe40f877ea1fb00ec10f861d217d43ee87781088e4f207439350f98776101a161c03b0b060b0c11050f7847e076c10550f58076090415f821ea1e70a4c04b50f190761d6a877c0f701ea19d2876c30906c943ae0a38060a1d3162421490cca1cf15542c585e0a1cb076c10450e3807a0f0421f84049e3f090411f82a09e27438c78984191e3d438e210841d1e1543862128462a1bf1b2c12f85e0a1bb053c21790d6a1b7186c86cc43f0bc13b2e11682331d95433601d90cca1af00ec1218060a1ab03cc08450d3873618841cf50d181e6433e0a38108a19b088c0128408a197052c0e850c9807a10a403050c78d960e7a862c0f306520422861c09701321804150476390761d8a860c03b00c142fe11f803b03b6088a85ec2bf217700ec12082248f6720e43d950b78d7e42dc288834f0fe2191485cc71f107a1b5a85bc6bf0f221e6438f871b107a1fe485ac50f0a22190c859c5b30dad42c61a990af8ca6144a856c25f054e0a841b580712157039404c50a983de1c62853c6c70bee1a3437245b18b621b5c41e871f0f2220841a685bf0ca916c62d885b50caa0d34852c82510661e52851c0f1021d1c661e686870112152c2b288070e321ddc3e090a184fa170422a509f909a1e4284ec717109d426e1fe802684fb17b413e50858a961a242f39084a13306ec16281b88adb154c2b650978e7e20ac39a50958d82182c21c86f10c961432849c6c1071e054c3d1c25706a11c7638e87a2a1231b542da834c87af0f5c013508f840a154c1ee8572a11b1a142f586d0a1171b0437a86f70c7e16bc3685083869e19148415089909e1e4e420879284fb022413e508785fa0d32842c1ef0ac9420e1a885b50da1420636087f10fe61c7c38b883d109e1b3c2d786f0a0ff1cc441c87ca902f1b0437a884f0e2e1fcc21b85ed102e193c28648178d82183412a86f30687170c4278841102d0d061a1805b068141f633c85e90da141ee1878222a0f319fc19b86b8a0ef1b0c24b850ca0eb1b0c0ad8350a0e70b8c3068389075a1bcc838c79f20df2134425506d811205ca835c3c10819) (ReplayFast.packedGroup 6 0x19ec24c84f72379498628d9228a4bf127c264525da2fe1fca92dc245043d4966895850ca4af0fa42405255811234ba929c3cf0f3a012a928c84f2256473a927c5f70d1a1b8a926c51708c5492e3f0882ca493099416f522b8bee48aa8dec3cd2379491e03b80bca48b1c5c41746d7886a1b5a921c023080d490633d85990d6d48fe12f836aa47b1ff43fa523b89ae1f8c3fa523984ca0d9291bc077018948d62cc91838bca460a8ded1bd20ed4256427912b20ed41a684a9068a46717ac3684833a2561c5c41952318e261cca08cc119245f1cec38a522d8d2615b2915c68d0ad90f7628b83dd093e13ec34984c8a2a710fc2fc851722a548a62fe86e2a44f01dc05f5225887e1202911c67b0b321582910c621220d487e3108704a43b158490dc4ad24331f7440552178bd21b4290ad1010da5484e2fb9102a42319e4907c5e9240a483688086d0a41745e41a852098c3e441a903c5fd0a3a1b8a902c49923ff10dc28646d78d7e096436b420f848e083a8e3c4390a1946f625691b38fb21fd28c4c0f90249461e21b8510a3070f342b0512184b20d52862c61f0e0142ce3f184d6a163038406150ad84aa1ffa84acfe30d66418a848c3bb0811421e25c8506a10713dc35a5077886e41da839c6c52311213636590ac8b631afc2d848418d7e424241dc03723fd1f962a687e4907310dc85841698d8a05a2419c6bf216520c60a290fa90571afc84148298d8241ca413c6a522411c662f687189043149c84a457b8a9a15ea40fc6cb237920763629086903715348d948198d82471a3d1c6c50f4520360159186900f1afc8c14805828e43122bec54d0af90d4636283508ac3152c2b045798a9a15e20f9c02b03e507d601581f483e300ac0f843d1805a0f421e7c02d079d0f4e01683d2811f00a4047408b8052022a046c029011904660188118822f00c408b411d8062047208dc031023504560188114814f00bc05340a9805e02a2055c02f015508560198214842700cc10941f7805607da10bc033042d0fbe01a83ee87e300d41f843ed806a0fb21f9c03507e51bd636086f48e9b21043a647d790821f5a400c84110091ca642687288fc3213440647d1909a1f823d6c81d0f591dc640e87708e6f207439b47b9903a1f423dbc81d0f711eae41587aa8edf20ac3b7473f90561cfa3d2c82b0f6d1e3e3d2878e8ef71e943bd47578f4a1d5a3aac7a50ea91f7640087dc8f8b20043e2475390021d4a3ffc81f10311ff641988308f1b20cc3c647d990661f623d8c833100d1e763ce87b08fdf1e743f747d38f3a1f4a3dec79d0f791e163ff87848ee71ffc3b947678ffe1d9a183c83b060d1c4e41d87128f5320ec3d4471190721c423c3c8390ff91dae41c876a8cab20a432a472b904e1952394c8210ca9170e40d85c2860f1e1c183404b8e56012a391c72900951c86391804a8e2b1c8402540158e2a0052389c7130029480e1e685e50d0e115404182a703ca15923cdc79b0f4a215c37c47f38a560e3c0ad834f0ca61b041a885c10c9a16ec37c884f10821fcc28a514f8d82453a1a6c6c506990d563628354869f1b141a743538d8a0d4a36ac6bf0da941f635f907c8df31b0437c45118d86144228ac6c30a291436361850c8a1f1b0c28745138d86144a2b1c54b0ac515962a58564a15317b485451f1807a47c28efc55723bd43c601c90f0a37315548dc52018be6472a8c6c25b23194536364914ca2b71b248ad51678c42459a883c6c9220d0b0e12082c2a1fb08fc87e50f381ca43ca89ac553226943e601e90f8a223188c888511b8d8e446a88ec60b223943b636590eca1cb08fc87250e9848a43a210fc03b043d088601d8220844700ec11142278076089a204c03d0811103601e840c880f00f42034405807a1012205c03d081541ae01e906a8e071b2438147058d921c12380c6c90e011c1e3648706844b00ec112507b807641ea1b6c6cb06d91b9e36386e683c715640f143c78aae0f1a060c0370181031601b80c48b2b15542ca41278072049a094c039025104b601c812c825700e409540c3806e030a05ec037017902fe01b80be824b00e4092456f8aa615ba2b8c5530ae1164e2aa85928b2315542c8458f8aaa163a1b2c6cb06c90d9e365836686d31b2c1b4436b8d960daa846c6bf211915ce2a985728dd71b1c37546e98d8e1ba2372c6c70dc91b8e36386e2a3db1afc8f651eb8d7e47aa899c03b22651c463888014a3ff02f403c91fd80f617828fdc4090aae0f0c33a51f98bb209ac134867523ef12942538026a3eb17642eb8081223d47ce011801b089115ee302857aa3e30f0420351ef806e00ec16c51ed8d861b1459d51eb8d861b045d651e9807a13aa5d0c6a10d462e828f3c1af0a8d47966f382ad1ec9478e746816d1a894786306860514e9477e213842b078d0cfe0a7833ea3bb1854811c43f090940766f2902308e240728edce7b1c2a063c6d251d9802e00640b247918d7e1e428ebd06f1005475612c838d0c1a43fe35f90fea3a71a042f186d18d7e1b428e8c38b0d9d1de640f8778a39f10e483b44878c2a121a8e6d071075d1b4e35f86d2a10f09648434283850617828e5c6150c7147263088634a38f1264291850ea1ff1b44425d0ff10951f2640f87c8a173148c3784791a1721e428e2c8490e3a0eb226dc4db0ce91dde0f78776862b)) (q (ReplayFast.packedGroup 6 0x4a2a16c1db040d481e3479206a857039404b5429861e09a41b25427828a0422a12c59524b6163aa11c573049615b2a10c14921a9507e0728466a83b038c234541b81be491a966d2cd10a149de24b852724ed4f3e9e7882ca8331c3488354178e2e1b4aa0ac5550d5618f2a09c5f1260f0dc4978463d893e4c1a31dc63d0b8a18eaa08c38b25b94a063519280904f1534413540fa202144aa06c6d12202471aa05d2450d695026010821ea80f491435c540588061aac27450b98d4642e286dc55521b54a668be88572229203e94c880ea8071c2437253d38bce0cdc0f793d2a8031ad4925d24b0af11e2e3c5882e8dd317c437453ffa22a16ec1a653fd866e0c529fdc6ab0b1d4fe62d086110c654fde0e685010a8d441e3099106a7eb1acc25653f3902a1dd29f8d34722294fbe0e78546a7db20243fb53eb8f8a202a9f4c42d07cd4f9e3879260a7cb0e1412b9374a7c70fac3f253e18e121b8a9efc25706994f763859102a7b709441a3508f8c02423a9ecc66706654f5e1848333028e042a9eac66706d54f4e2b186b71003200441753d1a0de44529e7d06f0de14b4e2fd92d2823f008400d811f269d4f3687793b4a79703f407d8674a79301bc06e809701324dec05e93c7887e188c97340118022002423880a9278b0fb49e1c7bd0e714f06131821d0c3a0b5a9dfc02103564aba9dec0df034e07429ddc4bb27694ee63b5871488d717142e9846688cb11ac2e5846488c3118422d85e0a76f0c3c134836aa76b051408553b385a24b9a9d8c5fb0add0d160a08243068943661f183df0bf243623b5c73b0ed604541098179055202f29d7c02901aa1c522c0c58108fe101a9d6c58509be10229d5c021003a05aa9d4c5ef0b594e9e29b8638a74b1a542b953a38f7a1d1272ec035006239729d0c6190e0d4e7e391878505d14e761c483811591003e08a800f0425023e035808f26bd4e6e214840aa733187c81153978c420e6438253958b8a174c23452e78c024b9a9c9d09f27231e7c1d7414f829e0d1a9c7c0f921e14e3620b8724a71717fc34886eaa71315ac1f140ff81fe19d2190c32102110cc6125802121de0cc42b4c56904154e1e11f821ea70b1384094473381e6042a047c733011d4e0e0388098a70301f40b2537f83aa08529bec06501520234399d19f0e65159e25d810a897b159c25e83e2a6f701bc06e80be8de741bc84f86f2a6f31e843cf879320de1bca3cbc6c526ee1ffc3cb88530de54dde324865126eb44549b9d0890699426e8fb934f09d2048c84d5371830604c49af80ed0e6a1cfc08b536f883e03648d7536d873a02ec1cf536b8a464a6a9b4c5af22294d9e8d68560a6cb19341a6536381da04529b0c0cd01963b7a1a4c147064a0d229afc06b0151366e06c80cf1b354d7620f8ceca36b038416291b510754d6e60084d119d54d6602e805f068d4d5e02b805506914d5624c849517214d4e0a08346a6a319f433f8aa8a69f47dc276526b8d0a49aa408c6a12276204440d534d8cce19cc276534b84b20ad29a4c05d068d42462129090a68f1ff4428534583aa07c29a1c28f04114d0616280e105f14a861b592a106cd4cee12f933b26314cfe0a48110a67b097c1b4533b8cbe0daa99cd10b0da94cde0448176a66b442c369533381c6027a998c13f02554cbe0388164a65b01dc0b2532b81ba027a994c60d0df14c9e3c68316a64b1a441b883090dca17341b553238cf21b4a990c5e525c112a617e834e87870f0c254531f886e115298ec7f10e954c6e34d86f4a63317fc1b986e4a62f035424893158f9a023a989c0f9024d4c462ea836ca61f02240ba530d83ca0c6a985c5ff0dc94c2634d92dca60f1a5c33a52fb8ff61c6c8be885525f54c1602a810aa607022422a53018c361aac201858ea5ff07bc3448562a5fb17041aa52fb871e1bdc37a85bb0c9a0d5297cc39125e94bde24b869b24ed4bd630686f6a5e71a0c36952f18d221b92977c69d10494bb62da86d0a5d7096c15252e984b60b6a973c25b0bc14b963498674a5c7125c28752e1879a159296fd13d0bc14b76368910b0de91f5e3eb884ea3f347e41b5528b887e186c94552db80de009a0b4c15702d14b6634286d089b313dc26c52d789ee12b296ac13d02494b4e102856ea5a30c241b350ad8c1e42b2847c693211d4b3e34286d2a59b1ff435c52cb814a183c15a52c98e5220f2963c6090ffd4b160a1812aa5871d5c3fd51238486089237ec6fd0df6448c86f52c18b82145295fd1010a214af60a58346a5770f5426452b982a60d3a95bceff1e0e39f495ac35b02cd4a262999288a5670e2c89d52b185361782957c13f02494ab610285fb0ae54aae17e8352a553188c2f052a7892a12b2952c25f06c94a8e1848674a54309941d1529f884208f48c9d19309194a7638d88550de94a6e34d9282a5331c5c368529780f2031294ac25f21d94a4e0398096a4fb1a6c93e529183f60a82947c49724ed4a363a98172a517100c24052898716453a943c3bf07bd4a1635386190e014a0e33c9281a10214342d985b924ff1b4488586f0a4ef1a0c41990810a1a213c93b527d87161bd293dc7a50f9d49e6837850d24ef16e437852758b2e0fa42c75273814a379a938c59724df13d435a526da2161b42935c4b124d31b44933c7dd108d49961dd8404a4c71b448bc834ea37b) (ReplayFast.packedGroup 6 0x38c04c54dd81c6025a05fc0bf1b71536e1118f46a9b30eec21283dea9af0354226808ca9ab019c04654998d525262a69c41307d9468e098817b2346045a9bec0c9089a11d49be5313834a4c4aa68c065019202a2a67c4bb1f11533607c8128a99701bc06e8098a99313541f654c781e206d409354c5a6f60e4ca3054c384964322a60c48b0f9e1f2c3d58731079e00340545097a12e528aa5fc61f0e0952f629e8f8ea97708bc1158f7329730ca479754b780e2430aa5ac0f30acd4e3601a938ca96700640304017802e0182a58d0ef021552be1de83e08973117425c83dea95b09442d6410d821a0c741958674a957061ca2350d1864a4342a54c07300ea1782a53c475031602a29c4c42d271150b611f942ca94b11c405454a3831e4d7aa50c1ab2791491e0d99246a86b17d4a1a549f8a321b9e34786e6916722cc45b8527117d527606e8096a62b038c030448d8832033c2268065262a1232a4dc7a90f69526630f8706a92f0e0440e5495870a095c379538b86ea4e2aa49c5ef23750b2623e847f0bc10af615e82c90bc109fe269811684ef09dc2da827ea92310a42c491f0a91b07543b987672919523e0ea80330e421c8c3b18773291b07c41718212a9171dcc10a45678292159aa44c22b03aa07d2124c251049215baa43c05500b2141aa42c7b722d2000c1f6548380f20af4060548180d6029aa3fc6910d1a082aa3ecd47074e355264ec3a7193942ae15090ab054d51be03b911ea6e3032c9b851bf81962f8a66bc4bb28e1316ea378cd7083233b2627cc4f237e316aa3dc0dd00de02f2a3ccc1902da2ee2a3bc2470c6d51d664383ab18e551ce06d80cd17c551c609e80f102154d262aa855304a24d242d643c3876e0f0a627c2370462313aa37c421083a333a8ccc1d5233131362ff865b189a1c3c372546d81a203645e0546b828e0d1aa34c4c308ba0f92a33c329289d51960a39463849a0d1a5eac033005e2f52a30c06f01813c7e78f8222a8bf517c63f822d18d5517e11d823118bd5146068806728a131361ba8341189a0dd42ff870f2206516aa2ec13f035a0742a2dc145022151661a781710ea61e62a2bc13509a246a608b91a909f10f0e26683c2a8ab03cc0874c4d8bfe31342e7870f0c65514e0b69452913f04f444f545381a2019c0bd945181161cb639681ca989b1c3ca2885530aaa16b41278c4ca8a301741ba85ff0e1e440c088544f8aa61564640544d8dba33faa25d09f0f11512600d8098a88f04c408b5445806a00c45ff544399e61acc6484cf99a0a33e43598c98a88310bc2d6543f81621212a1ec5550ab2088aa1dc5c10a2550de2a985590496082a90ec5e5079a4872a1ac2f70c7150ce2a9855709720f8a9e5c14702214e164278793069d4b4e6228c91075631ea640c249041531366268c99075632028dbcce119ea134c603516585de18d287ac0f300e2447a866c4bb267d37ee384915a9bd346dc1d84bef8d2a4b4a3f6c42922c9049601881251b1d1c9e39384f88787107c23783ed24f6122a1a2c5c50b9a0b6a0f0c7b70fd904961e180331b6e0d146e880351bda07842c48dfb024a1acc6f94125806636dc5f68bef006a37b40f0858d024a4f2c6d64125806a37b40198db703c216246fd83c3024a0d146e886b3098237ca451c5fb0ad907860198db7006a37b45f78bed1146088c01081e11bd2139486681289bd300d46f680331b6e228c11180211b5a37cc1e181250d260d146e886b31bf610a42d64dad82864e12451c0351bda017c02d88a31be6138420480230251228e01988a31b6d227e0788108878704940198db7006a37b45f78bed0d2e0f0c27084e51be6078444f8223114709141218de91bf5227e01a8ded078600cc6db84e11be616246fd889f048637a244fc0351bda00cc6db85891bf60f0c44f84e1286a37ca44fcbed17de00d46f681250d2e0f0c272813f114636a21e1c0331b6e00d46f6889f0282050c8668dd1078637ca44fc89f024a1a5c0198db7006a37b45f78bed21e9227e02e81250d2e00d46f68bef17da03c444f8dd1063a36b244fc125006a37b4213805f00ba1a5c44f4125a86e00d46f6943309c237cc09280331b6e428c19586951ba21acc6fd9165848a4592a1cc3bb07c550de01a8ded286613840198db700be0fec1118021276a151a3d6c4f907a61eb43f654358d660d1c6e85433a86637cc01a8ded006636dc8748dfb01e204a40a08de8a86700d46f6814326a7109c2834125806636dc01a8ded17de2fb4092814309c2109c87ac12900464f2c2c68408913f00cc6db80351bda2fbc5f6889f044600840f08dad89ca04a244fcdf3006636dc01a8ded078716243598dfa824b0f0c6d4813f1be600cc6db80351bda2fbc5f68dad0b1216346fd93cb024a06b46f3889f257a37a63598dd09b5b00cc6db80351bda2fbc5f68dad0046008407d822309ca017c2044dad827e00cc6db80351bda2fbc5f68129024a13940d681e11bce088c44fc241048637041d28dd0878700cc6db80351bda2fbc5f688a309ca227c2c693cb078619d2272c4e509ce19d2451c0331b6e228c0f08dad26a637426d6c3ab074e370487a8de6914709041218dc10756374244fcdf3006636dc01a8ded212237a485f90e91b5a15c46fd855f113e13dc45150cd80ba016c86654318486088aa17c0f1027a))) (q (q (ReplayFast.packedGroup 6 0x8d4a46410d828e0432a42c03529094f4e34493d2a6df04e49b751fb807a47eaa28c41f2a314a9e34192a6a34703b48d147ef8d361fba9d6c0ed27594dde0b69450811f03240474011819e004296ac0f125a916de2db9376a94b033ca5254a7819e529a2c1c2450b0509fe09a827ea8a704c4a2952418d3a4902843c42b210d54960a19524898f092c263552188525482a8dc24b2a353e0e1b88f828ad3092c2b454c581ba5312a63c13d298d12e621584b8a68b08ac9a2458188521602413c607104d4fe62f793f8a6770dcc99d5343848e4d0a9b0c0cf26c1366e06d8d9a8af71a842bd481b8d42206a16ec70f05b95276037949caa7b05143994125805e0492a1cc4252871518606e9460a86710aca1953a18d4e4e82956c695255949962129264a1fb076c87e50f9884a43e21a1c54d068644eaa9dc183030e373aa83c30d2a0d54e63cc871b0a254ff633f93fcaa6f4b9c22c82a2a5d70bbc9755535a13e0d32a99c1c5075d4bc61ba92f0aa63149c288552f8b66144294cc38502ae4a641a8552d893241caa95d09d0df154a62d785b526e9549e1238206aa4b138c09440bf87be02fc1f154b9883e036c38a44c7885a52e225bc4b7098e19d20f0c4cd2a4a078427c5525899a11bc1f65523806204d4392548380be016430b82f8a3fb0384060948323f954862c48406aa3f185431b951d8b961212a8dc56b0415546623a848aaa2f04ec39243cf8bea18da003c02d0f561c9400383ceaa2b039471455138192019423a94a72a2341fc245550f80fe01f42f0550b8d26004aa84c07f089144d689a8222aa0f0c2c013538783b64e1aa7dc615087e17cc2f0549785fa525ca258316a9d717a421b8450a5471b2c9515245866e474c9229240a9b70c2c186913ca99f17cc21f91dd29930af4a5ec0e1107514be29789bd135214844e2452f8a5e2ddc2948b9c8a5f14bc2928b7ca97705140e84f8d89921a5c86a42dd8be2440a16ac2dd0baa0b52323c6490c8e170a7c1d0ed0d221bae2e686ea8fcb1f942314f818aae154c1f14f4781be489a797c0e31c5301c404b4c758be6093c8b684628fdf19e493f47e58c02025c232474587d616643f244bd88320edc23794c88657042ca0a810882030f7ca6c83bd0901004e2f7856e8007000c0788e288007004c001805f0996016c19594cf1f0d03fe08080fe865753ac009421780ca085a144c0c91a7d085e064808c8027536c76e8f85002604d4a5e40bf8bf215ba009c0310006015c19580eb0036008c07980f501ee3a2425e8013042e02fc08b87410e7653d49d795071f0102fe0018057003605e40c780be842f004c01180f501ee12f40798e890062000c02b832b01d6006c6398c7508da085c7c0950b022e1d0439d873722d252149d794a300563e0c69f8097013236e4797847f08fa117c11fc2890bc1085e00980f31d1200c419580eb29ea1d04a8481168027008c07a80f7097a000c02b832b01d6006c6398c7501aa033c69f8db92792025ca65817904de112c08b87430e7a1d9c3d482171e8e08fc1228f2f1f1a3e24a718f810abe0f4400981f2842f03ac63a80cf1b72035469f8c73279205e408b87450fde1d043db87430ece1dcc00180570036025c137802301ea03dc25e805b0656085c2368f8929c63e04a698f8308fe52ec79793450626044486684ab09f23e1aa69c3b729a5085e00180570036025c02f832b00465184154825b042e430c2ba824b080e53eaa86c46f29a5542e0bc94db1dba000ca82c05b00ae0742a6dd4db01e63a22a6dd4db1f0953fe0ea8212a9f73e0c2bb8f8ca9b700c409880eb02f6511c3a094db01b2468aa7ac02d083245a2a6dc00300ae0cac00d802302da34fc07a80f72a0a3e040168f8501b212f48b4400380063e12396c72d0119000ea858edd01e238a40798e8901ee03d419580eb0036008c25e93ad1a7e53fc0168f8100060374a824003a9fe000ca7d8f8d004603d407b84bd2a163b7406c80f11c5203cc744817b004236e4a7a8f83294a11c439a87a529b60fbaa7ad4ff005a3e04011842529ea0f7c2618f88a9eb53fc0168f8101d60cac0798e8901e238a4a858edd004603d407b84bd275a53d469f54ff804603d407b84bd2a163b7406c80f11c5204c40798e8902f600c4a7f54fd884e0182a52c06b294953ee01180f501ee12f4a858edd01b203c4714813100620caca7e94fb0e2953f60108023005a00ac7c08f2f271215ac082820aa9f703ac0798e8901e238a4a858edd026205eca7d44bd881e10842098f8d097a3e0a9d6c02901b204c40bd803129f912f66398c750832107c7c08f87097a4eb433a550b9f1214ec7c7550983263e2a3dec7bd0095536e2ba857729b5541e69f9505a9c63e22a81d1692a031d7c0e554ff865603aca7ec71529f71cec08a54cfa99e141aa7cc585080d53de3e78490a9eb11747c454f38996511aa5ed4bd1f0d0cc6214858908110cae1958f73047a3e3411a8f2f045e3d1c114802118e631d4a798330a9770a2423080988b07160c30b8220a97315ac2d6432ba9720d041868229004231cc63a80f7065652ec33a8f4729e7161c11154f1834e4f22a77c5ef0ad952e67c68341046e52e2a76c01b012d526e1f8949b07a553ae2688f8aa9d310b41f154e788521022a72c2071146082aa71c45d013153862178506a9bf) (ReplayFast.packedGroup 6 0x14ecabf911f15ce55bc8ee94fb0d2a52741af83d727ae119c2d084c6aa9b55a457353818d9617cc57386152ade12048ee8553059203cc9c055378d061b4c41e87f1092e054428985b32b32211c3a9884510121b2c255929506de58fc30b839305de54dcaa689332c0a2722b1fc3a303664774573563d84aa0b8cada55c7892e081642187d9096106de6ed870d0d061b3425582052b8e147c3698b0515b220f43f8958506820dfc83b8e93033206dc4bf55c78e1a2b646ed870d09561b3428f8205160a1c345648ddb0d061b4c41e87f11d26054424b85e9108a1de43e1837f0e1a1b3418492952c4e0d9c12985cd04d6099404e89ef11e6589404482e304fa0e9498f8d4f03ca0f241e683270ae629ca102cddb0e1a1b3425582050a3e571c47952e1a9b215b2102cddb0e1a2b2456c83090d061b4c424871d107a1fc44228779101212ac366851f0bd208149708b0511e627bc749815512fe55b451f915f84aa457a970c1512ace3a4c4988a1d0112356c1ad8d60840b12ac2fa825f2b560dbcacf820502a2079474992e0ac7708eca81563984be0df2b19d63311e62c1456c961108720e04573959d147d58de4798b052c6b125c0ab8512a6ef04e49bb5633886e2c12b18c5bf0ca20d32b17c15b02a624c2b16cb05215e25fab15ceff0a76402ab14c3171509589e1b6836906120df2b12cddb0d061b4442187d9108a1de412985cd0bbe56d413d8ad90106588e25883c908cd5886afc8f76a5c34b845d3561f8b2e0f242b6561d861255b2b0dc1512b3158660c78df48daf17a430786d6ac2f183c3ff561583ca09e2b09c1572b31584684f87f1092e055caf250afa13e1fc4857560f807600f42ca560d8bbe0a8a3b8c2130ee21d02b05c1e503c5088602f8220ac1314a48e75607886e114a965c387259557e6afc8f90ac0b07140aa81708e5b019c068816d0e59580e1d283ab1e091e1e01684b08a6b14d43c387caab9f1534ae75601874e05c2ae3d5850682571c0a8945b0222043cad295ff80aa5122afed0ef021d098e1338263004d486690c8564abf7055cafb55f9874e3b82afbc38104b20d42afac69d0af157ce12b95b501121e8c1d48172abe318441e753eba7d64c7aaf7c38104b257b60ab95df2bd745fc1a855e98fe23a4a841c67d2105579e89587932bcb144caf1c5c106a1492e33e924aa5af125496b55e185fa0c5aaefc1571d25577600d810aabb706a40e855d98c461202841c69f2105575e3268316abab03fc0b555d38ef209eaae3d4551d2d06de47984ab28b65154a3895a5299606da855c1571609081610295c7003e42aaae8c1571389573e3528824aa9f0c2caa746198c321a9c2c855cd89ee12baae5c67d264d572621583deab33125c21c8512aa9f0974aa7553784b65664300825b0aa64ab41029536ab33154c2fd92ad2b32571aae2c43920e524be0a9815b125d54e624b815b086e54e483a53a5a74a57142b744d98d3e1362ae3d2ad17de571621683deab8710fc23455bb843a56eaae0cfd3089a353aadfc5cb0c6d56f60c58ee8ab771aac8dc55b7ab6e53eaadccc8d08c2352aadbc5532add56d604485ed04f556ce02d805505f156c62f687fe9bb71c343878b109b3f367c708819d1dfd11261de84489b4b369470a819d1e4936266ed8e4d031636226edc1870306376aa9dd53b1de2383c0ce8d9caa7754ec71f818b1b0d56be7388ef10326383aad6cee70a763ed2ad5c25f06120dbc1b5529586de4a52ad4c4390a29569e865805725793bae34a83d688bf116422f85e09d27125cad14d4b9d26352c0b68eeaab4b3a5c777816d1a9d480e40487c32405568e21b8512ab4352a404c559fa15601c4153559d887e4552acdc4ab0a3d56661de85e0ab2f039404f55958b8a174c2315593877a0f92375c6eb06d50f5e2fc856d07ae15baabbd5752aee0f7a892c01f224956461de83deaabf0e4caaf558f883e464a2b8c56f0ae210941dd85f907bd563602c805d03a1562e19b8ab2a4971a7c27b86b8880300f420080269fb7492c35b4fcb81ce074271dcfdb1c7613547e5558980be088aac3c07f00e211a2ac2c3371509560e24b8512ab030a94a6592e8aaff00e401b81beaafb0154060557b8b46091c2b750f1a1e213caabcc97f070e28faabbd57500be10b4103856e817f008c05f4a83866e2a0a1ebc1fd07ad55d62b99423040d55ce1779110aae30e2c298883eaadf17cc30a843f23ba1204a4e943908cd45563119154aadb09941c9836caad70e2c29586f4aad310fc2f991dd293a11a22e1c4370b861ffc8be87f7107142e685c84990a46496692c884eaacf01c404e556581e64f5c104805b0215558e2fa8638a7b3195c9ec529184ba4a42ab0cabd070a2bcaaafc26521d955760588486aab704f4095555986a219342dd9114aaaf0b8431d55558bc61a042b155538bce457a9b4c69b0cf21e843cf871720de4da4368515f85c6457c8b8554d8c2e0bbcaa652bf886e4afc8e95551a8d60ccaaa7c1fb03c55536aa281e50ac6552e2cb83ceaa93070c2a055478a56055485a55458bea550e12f82a0a89754649db53fd83de4f7ca2593fcaa6b20f42dd9534aa83096c2fa85e0aa7f14ac0ad86f70dea16ec2dc864b20e5546600e802102c949b69369114a5730bf495c53df85fa4f7a8fcc6cb23f10d0e3608342a91b)) (q (ReplayFast.packedGroup 6 0x1be2b14d6910a4e58a22c9c6110b255aae0838060a5e317fc978553f8fe64224a9f56a98a622e6ab53c25b0c2e0bbc16b56a587d2206ab51d17d10ae1e6438d84990a461be42dc8514ad4313b4b4fc6ab21f15a7630b82d8ad2b127cb4a569b893e13ecb44569985de5a5e2f8870f23955a5627d9404a60710dc2f69302ad27055cad156918c16149c37c568f8c1614b437c528d84b60b6231ac5cb0ba618d22c8d28d0f310a46355861d0b210a0614082910bc15a362d286ab0c220fec2c7568b89ea151ab44c6ab09d9029605285331bc9322633e8c88a4171b4c0a9920aad0f097c17c568582aa3a4ab41d52924d94fee30e93faa217442c8e956818d960dac33894faacff1e441a6567d8c2249d2b12c52b02aa58943784ef78cfa3bda993c3fd078d164e2f785a10b254b8699388428b274b842c9567ba9960a8ab3cc5ef0c6559de0a08128a14b0964852543ba8760d52ad8c6c504ae10d4ad852358cfa48d2b3ac245044959cea87816aace313dc2928ebc99131254644566f80e2537ab36c3912229555e4048779230656d42cb9556a3371a7c8cd5375871a183412c9374a33719f424a84f70e52466ab35c60d2cd314ac89351b3895e46cc28656678176188c8aa85df05b5585ea5e8482a14b183c21a88148e5710e4b0b45bd892e19f417e81570e56144c2e085bd214a0d4ab32c0bb037d42ce8598850acc717d415153ffa0de427c9ff457b8b3215ea938d30124e25012b30c5f50549597e302857ea41b48348e7565da4161b4a395c2fd0cfa1fd43fd871b0fb21e348be84af062e0d4c35885bf0e5549d634f84f7092a1f8c3fe84d724ea420a964c2fd25924b62b2dd009202a1acc7dc5659ab2e18e2b2bd4950eea56d2b2ac6a90ce94f862f893e0aca317b41c29650aca70cdc34d8828aca3095cb26564fa0de1dd2b26c60b086a1e5aa12c4030d56186ca12564b871258cab24d56b0a564252893d12720ed591e29191bc860b0c1418187110ec207c297dc15b0a564bec2875645a7d218caae3c3cd2b8d590e12692bcab03096c2fa82ef2b01590684e963f8a4e473ab1cc6150c6d1956360865490471b143c98822ac6f148c94756338c1a4452b16c2552aa558a684e91c6ab970e1434d833705fa572c3cac7952c5119562db8655104a45f4b14c85127fd16de2df85b6ac4b42749715623837e06ec03b80c0ac3f18341c493352229455e30b9156abaf17ac93655418c2e5502aeac24105f1574ea67920084c713b4275866b0cde129c252803d04c5573619b93cb1fc1525e19b9496ab7358e41b64835892a13dc41a4823ac62208aadbc5a10c6d56b61c1835084c7098c2f0557f8be6570aabec43f08cd55e621c815b070614a4839553782b63a4a41ac67d066e12bc3ef87dd0f1e20d4a9b554d8ca612ba917d22f022d54e6a8795d4aa6f575c35c547d8fee1fec3bc875522fa57ca9fac39524714f5e21583e6a7671aa48f753818d1a17dc2b952ef84ae0e0ca9c51ef8c420e643834ef7892a5732694cd291df2113477b4f018d663c028afd5f313dd136624a84d89bb717ac91982e304aa574c42241b79bb61a0c0db86d3107a1c343f8962d2c6658da886d183079a4fd286dc54d25dd322627b90832c3e12b20dbc70d036e2c121ebc617074506de3868ac9036e0f5c6444fbb87563a3a684c43f0c2a17cc24091dd28724e042334c899bb61a0c38686d3107a1fc4365844b0d9a12ac1a095851912185c1328d0906fa56dc7da95ad190e14dc2308ae71f66351cacc960902721cb2684c2650c2e376c341870d0da620f43f886cb05de47bc68495992c1205444bf83932ada463416b867123024eca684c70d2b0a0d0436588f315ce4f1cab98c9112fe14ec0e28c3499131c34ac283411bb61a0c369883d0fe2210c3ec844b0d9a32241be8fb52b5a3ec429b8fb71f6604e46848ae72b32582423a915f0e5a370ca4e947c9a13125c2f9843f27ad322638695850682376c34184970da6210c3ec88490e3a20f43f887fd0f1a1b2c2f984ab04be32247dd846d2b32473cb04897f221a0ebc86d81c311e6174c2eb844302da5534adc846108ea3424abe8110a21b0dfc1b682fb2c51436e23684ab075e070c25883c908ce5184a3881b89f77097c38695850682376c34186d310921c7436585f3095623cc7dd8ae70c2a10fca7d90db0902477488685570ab2198c6438c91007a02dca1c853708ce426c87994e7079d3eeeabc953312fd322638695850682376c34186d3107a1fc4365849702a2144cacc8c89086605840b18ae70c2a53ec240803d223d322638683a32af23eec7de8c890a7653ec7df8ee9246e371423a818b13514e06049809501790f5e6ed86830e1a06dc36983090d960f5cad595370c2e0994ab6938111e605544bf5381907a1fc424b85f30956144cacc8433270154dead58ddb0e1a125c366953722be589c47989ef0bd658941718a3ea2bf376c34186d310921c7442287790e1a0dfc4798a3f13de17ac8af554d8be60ebc1d681c305c2150431b84f50b2e1af2a9bc5f31bb61a0c369883d0fe2125c28984332b3256ac42187d90e1a2b9c9ebd1dd293a588a1ebcddb0d06125c369883d0fe21b2c2f9870d095605442899599086654dc1eb861704ca4e062f085532ade2b9a1ebc70d095658fc9c0816302c217cc365870d2a9a) (q (ReplayFast.packedGroup 6 0xadc2e080a3232e11e2ba1c4f5280a2b948e78b02ae4b1a4434b8af0acfb2c34b3e8afaa4f31fc493c52bf8be61a5434b865b0cb210fc8e594fb0c2a55bc24082852e49475e84e9728a24f475c91a5117a22e1a4434b8af1222e1a6c193869115ae2c0c83b9647224e1fd457d86050c161ff4586927115c9445e484869b064e1a5c32f97432e8e5d3456692bf222e0544b25956d14655d36ba3869715d55d1eba1869b251e2b4434d928f0cee0c9c2f186d925ba211441e837f0f8641bc94a86f10b72279c8b988eaae870c9cba285e30d361a5c33b9743251e2b02ba2c69b2e8d5d0e34d86ed2ac24b72aa9c809246a2b5aa08c5e721592426ba69411064e1a4432d9753092e5d0cba28853109e215c3bc912b0e3a4b8c83b850d02a2170421995ab121225244cd85f322ae22f44ad83892aa52426ba1975328225d14427912b25c60544ad591cf20ee5d3434a86910d2e055448a956f12115d563488b02aea71a44ba68b02ae8b5d3434d86f50d220e2c4be5743ae9a5d0cba24a7594ba299c9458a74aea31bd4ba7c38b11595d3633b832728221a6c94785e325ba5d2e1c58976ae930ff424057438d360c9cba19747a3a620f483783850de95d0e348897d2a7e2c0aa08c6970d222bc4ba1869b064e19dc2f19410ae8b1a4456357438d2e25ca97ac38925e94836294920cae833e246ec82ad1eb55cfe0b3938304be0a92139c5c104e55cf689d8ac49acf02246b3573b8d46592ab9cd1372add5cde2fa95ab21be5cae0a884332b054d9637b86f50b764d92684cd092add5c9e8959608a2b71c348ad5725a8725b42b58c5ad0c7558de24b83cd0961453e293914ea7d70f349f59320ac371f0c3a850f18cba195c87884e8a4c7054c936864d24c550ee35196368a170e34b5891150dee1934285943aa81b586cad55275a30646b43684a658d7e152c395884523a5296e24b85e328190c9e34b8695064e2bb250bc421235d0c9eb95883d20de210c3fe8a172e4a1a6cb9383270d2a49d494792770a46296c938964b14c949c633b865d24e149d6b95883d20de285cb92869b0d2a49d252dd64b14b549d6b258a6a942f5c9434d97270d2a49d450b8ae0a4eb5c9cb9283270d2a5cdc57b92751086214436c957115a656744bc52758cae187493a852315fd5cdeb92869b2e4e0c9c34a86770cba4a2ca02930115a613d42cb940b0db15cd60db9284ae673a4c88086d8ae6318b42f04327864e5c9434d97270cee587a425c60d04b20e3442592f2ae4b1a54b928b0a864f1a541938a38a82f17cc8ab4327864e1a5458586210cae2c2c0db8700864f0c9c1bf9416ae5f4cd489d4327864e505ab96c84f0e2e4bcaa0bd7270d2a19dca0b884f22762c1a193c69b2e4e1a541938a17a4ee2bfa193c3270d2a2b82193c38b2e5a5cbc34a83272b3a26fa193d72d0d2a5cbc193838516710c9eb9386950d221a5c33b865f04ca4a5491c836d064e559c0a886d3108e1d4c50b8b591256147c8368089074e353ab97d7270d2a19dc32f972f04ca0db40a886d3107a1fc47498ad30cb61964a7d572f8d2a0e14561572d8d2a28e2b95d7270cee1b4ab94c60b0a4e1bc2b93c6910d2a2c22a95c5232a562062b92c6570dda06dc8ad4703872e1c0a139c27308a94fb683b93ed26415c8e2138408ae430cdc1c591cd26355c7e19b83acae3b07140aa8e7cae37059c76257198a56055476357179bf2060c7375715886e42e2b89c3370cfe1adab88c523241d4dae24c936aae1f10e430590b8ae1b1a6c378570b8be21b8a2b7c6930add5c2642797078e2e4c8ab82c2e1056920ce37b8833109d5c0e34d9126ae0313ac0d58486adff0fdc24356fd8e164982b7dd6fb15750ae612081df0572087ab7dd301157d5be62438485088a539a8ccc38b12011dbe1159198801f1cfc3b7800eadef0a34a1654bd81c252f430a80c288a710dc2f6808908a6106498f56f5828a4352b79c31106d95bc61d48fc0addf137c24356ed8be618dab75d183079a4faa41bc78f106e492ab74c09d2ace09ac1b556e780365b9602a8108adc718a4a5441e1882a07828c0c5f32ada19c48c09156adc3149490752a98c2a458a850c265255115b604485ef0d2a16842b6856f0792079485051c7893214848e356dfaaaa46b48e9567b8c2e096c177967a800346a40008726acf759ec16c56dd8e1e4bc2b6dc521241d5b662f98638adaf10dc3ff56d5a6de0ebaa9fc38f2a7d455e3659156a8a3033ca2840118826004208fc04f023d56de2f795b6ad1f1a8cb4753218d0e4c82b2fc6a12cbd5b4e3548702ada317ccabe51838d0e460a97fc5e725fd5b3e8648061006e121a9dcc03327711bf636586fca91f00aca4748018bce166497f880124815b364fd92f115295b2e32b8dfaa72b11a42329395088253a48b145bf8fea1fec412917d0b7e0d4ab64c42b0a0d31d62f9863318ea18e2914c6912451434e38090d30e055b1e0ef8226ad8b1a4493056c3857e5752b60c497092a2e72b5fc25906995af650e92f115655aee17783cead73008c08556b787760f8297ec79322564bf2451c693114545962cb85f50c2e4592b5ac3411fc556de30895b6a5bf185496f51a9826a46a2b55c69709920f64b5552fda5fa1452b59c1db2a355ac6362860d04b21ffab57c7fd0f295ab6a6581b8ad230e740de5095a12a) (ReplayFast.packedGroup 6 0x195c280812109d9221e50790ad14c1221607082c12ba91e1e05186911621167e0d38f468b2b0c9c1e680a30d2206dc22586950d2e197428f90432b260f941f391df0a7d142e0518ad90d2e2b3494280a3036d0cbe0db90c48567449c89d40a381461e1c299852b15be142c34d8595110a592c427871710a21ff405187870a6214ac19782b30d2a1a4434b927117361b646848b528a17165444280a30f0e14ac193859f0a15165605187870a561a442ca8b02910b028c3c3852b146d16563c380a30a5614cc56f80a3065e1e1c2958531056619dc34d8885110e0e2c44486051602165457a4889a22a213c38b86d92bae27ea443c0a30f0e14cc2958a5515bd221615980a30f0e14cc29583270cee196c32c8adf0c464f1c17785f50c6e165c2f1927515a11e1e1978977065e0c9c34887870c1a25f41c488888f0f0acc05185230a4e0cbc193869112fa25c44ba894f23a61654422897b1012295491a896e8b3f1a6c88589b08a170cbc051869b064e1a4433b865d0cae270c5d48531072226c42cc89ad17350cbe28588d3110e0c9c2f1832f0d3619dc1c286cf23a649b458088430c161ff49388ade8a17234c4438327065e0acc051852723a620f428583852c222392285c69b05660c9c8e988430ffa142c33b80a30a4e49c4ace8385092e474c42187d90f0e212438e88450f8620242f1972f110a2b541e6927529d64434256859f2da9142e193854b0bc60acc24b91d3108a20f43f8906f213e142c42187fd0d3619dc53a83270a96178c159849723a6211441e87f120de427c28580a30a4e0e14b0888d094eb49c451d83850d9d234e05188d314ea2d842938adc8a1718342854b8d870a49b25b0c8d315ea29d605185230a5a2b7a469c8870566028c19388d30176477453a84f70a462b441e686d924ce4a9a53ac8d308da221c19382b30cee359c57a8a67ab8e1b62469c8d3110e0c9c2f1832f0cee47540518523146d234e443832f05660c9c1c288d31096298a469c88923a616e4306883d0fe2560c0ab88d2910f028c34897550a46221c57d4a518b325002443c0a32eaa149c348832f15ca221c56b959d0d36196c32c94fb2516094c8f0929911e1221e05185270d222b941598497064e2e348788b0c865f221c1979754910f0cbc44380a30d22149c2918a67222e2d8453a8a5096c3028c29185270d222d84ace8ae496c32d245aa8b61232f02ec2018486a22f0cbc05185270d222b9488b82b314ce0cbc24b83270d222e345865117865e028c291869115f5299e443832f222e0acc0518523064e1a442cc919714ce463caaf959d06de2d5450989270bca494604496eaa32f028c29382b3092e1a4457290f10d222b5cace8a3ca1e30c9c2cc82b30cee197432b90f0a22f0acc05185230a4e125c19386910cee197432b8a49164e2cd4ace8b1b171a2b142cc90f1a46a487440184f50fc25a942744b8d8cee197498094050b2e13d490e488194c614b452c432f910e0acc05183270cbe196c197852723a620f43f88881171a55b40a895832e6610cca0b91551595359e56e959d159d2e3619391d310861ff405185230a4e1a6c5c68a3524e228c25c6c327171a166451d4b8d864e0acc8e9883d0fe2211440480a30a4e1a5434b865b230628bc518956f0c2a5cda440ca2d064e474c42288090146149c5c6859911022b125c6c2b3064e460c55c8a551575220605185230a4e165cb7d432f95820c9c44382b30d2a1a4434b865f0cae0cbc56883cd0db2211440492352306165c51b8b010c2e557cab6858f06de50e4ab389e711d6147c6b3432f971a21144098887065e557c51b432f946e0cbc193865f0cb61964ab6826502c2220430b85f30bc244a40f18211043a15ec5804b8da3a60c9a443c69b064e2e3444397550146148c293869b2c9621443fe885305660c9c34a86910d2e196c57d8ae524e2185458697392aa52e363488ac7064e0e24306888893631834b3649ad971a2042159c2b3064e5c9434d869723a620f4837964b146524261c48a32910f442cb2542b3935a5c941598909064e178c34d86970cee26c4443899e936326b405186970a662b6a4d6c2b31212028c34d83270d2e19dc32e8657135a16544d88599102244ec5c6c3e910a213a43fe926e93632e3429589b08b2b188c32e8657280a100c98084ff0a0216548788245296602cc24349ada22e26b429189aaa22f14ac2988b86901f071483642b3ae4a028c19386970cee0acc05d85e3090e0fa488b8aef0b32203c40d511788062ba42918aea8567028c34b82b294ab1a5434b865b0cb24f1cab74a43887e455a484c697071625ca444c69b22164452443c60b24d90ace575852715b5028e34d83270d2a1a5c33b8909222e028c2f182b32e8a474c93f883d0c16183483786f506fe221cace8ada910f290c52a92952add0ade2cf82352aa90ace34d80a305661bc4306860b251e445c4848adf2b3a28da159c3272216028e3488909222e5c940518a3d0d3656745818ae524a25ca2051d7250d360c9c34886770cba195cb25838910a21ff40518b0d0b32204435a908307d213d42748afa81471a6cb25884f225621443fe88530f921dfc34883270712183444388892e4a445c22586770cba195c2ba86112cfa5d0c35a86b90b2e16742cf833d260246e4b76858f15ca084417083e90566))))) (q (q (q (ReplayFast.packedGroup 6 0x5274609962f81be52eab0bc5cf0bb215542ac82d90446015c02d81d1181e581e5f9818f17a5578e2ac855700ee03cc01355d1ac5e574445f55c784ae59fa443c2e10b9e17642a9855914b656e416b82d9073e52740d78886ab7315542ac95a9848a088a95fc6710aa6156432d833326864afaac9c5530b8e155c32d910324c20f92ab3d567187d560e23690f8a6bb4d74211842119cd4d769ae8cf6aacf30c42bb8c4a99cb339468254318aaa1564a184ce598da15dc6725349a69251aaaacd5312ad94d262e785c72692093431b544da89a32eaaa9c325068154d619293caaa6305840b1911ea19f04448678517289154a6217951d849e2d82a7ec5530ab24aaaa75c71723a551d628b809ea823154c2aa8251282151be5dc8ca1089a329aa08c42d0b59304e5d88c3304ea30ba607cc13182a0eac60752458d3a49128bdc77f22f5221e1d58887185d2fc65f88bd10306303aa06c241226550060db8b96a7a331bc62982751769314611a823918a12d8e21c8b62a6e7173c2e38636a6cf15542ab84e108114b2e25f92caa673145c1f0531d8b322e5297ec0b709094bae29b8cfe977f336c666844d177d4b862688bf6860f15542ab8306a59710ac7c052bf81e247d295cd47518710a362a98559051a4aae123820881f303e4a3752a78b32341249bc9330b3224da769c6792c3d34c67698d3104ea3b9294ed5b906cd4a062e2951c820310b4080527fa5c21b4282dd6412e51414682d8df508e24142826cdf108ee413293ad06120a611c46fc52718c2a00f401b843f090549be305970ca28745548a1526d884e12028bdc25522f5499e2f58389267258ca918c039007a13ca8f0c3372a65477e91880a8a3ab18048b751b9899a134c73751498132027c2fa94a8a26300f4a7e4591811216443d15127870a4f7a890c60d14e90d0e30282570bda0d0a88bd5e7109d442e3458316a1ff55641a750f18e2e4b3a856c17d1bc90d5629184992d464bf41aa884f0b761be2852c83d0fe2568a7a3c4992b511e563c687949acf19143684d09892a1a8c32a4bab8d421be25d4d3df21125a3a28ac3850a461a8c24c81570a2a5a8caf14b8382ae4aaa5b1c5290a211e462a585e32262474a1a9c79106a516c632786410c9219442d84b618aaa154c2d64a798bd2581a36cc6d9235a4c8253bc38514eb43fc53a864526e529d688a863f21fd299e1c192b894cb1c6c42a87fb22fa0e149b24a5b8496082252ac30f04d20db250fd4a921e527ee4278717100d26c6306917107f61e7c31f93d0911310dc44448d18fe241bc288850f0b72192c37c48898a224c74836488784ea2ec23ffc4990a464a023cdc4392a611e1e34583188edf17a496c476da53a14423a2c60d07121be234bc6530c960e343cd91208d23194c32586430cef0e14a9496832a6a1b4232cd1792d7d163e30387448afb00cc3b7450b8ca614521fdd233229245c2051c0a3064f195c8ad40a38146163a183c429080d0ade2a5941084db17d497541598d8a4292051c7870d7e196446883fb01460c9c18986770cba195c8e98845108620f440488130ffa1fc48c19555210626742858b5d16ae2d8c24b869d2482436c35a82b703b213d427483e90af215f42dc86090426144c3b6815b02b20c1a0eec1dd04d919661fd80a3064e1a4433b8659175a178c34b80a313f6177c2ea85f3079206dc44486388cb327ec2ef85f307f6028c19386770ffe196444389ad0792119c0db89b0910f028c3488887170926b62f18697a6ce474a32cc7ff13f6177c2ea88d10146287c0db85f30d2a1a5c32d8659135a18e4a1c9616943f1a4432d865904ca4f1c1bd47ff8ffe29544fd85d511a2028c32d8659036e574a3ffc69123d627ec46880a3064e19dc3ff8a5b110f028c34888d1139a17542f98327036e18e44438a1f2e4e1df2443c5f30baa1a4405181b70c7223444e691eb0bbe094c44387f72c11221e2f983fb01460c9c2a586910cee2024395856114f20f2417988868fff10e4129854b0a5227342f191d3108a1ffc23981b7200529560518ae6943f0b842da85e714420bbc9658a7893f71e1c0518b05064e028c46885e30cb61964a7d867715ce48344bf49b18baa17cc03990f30c7126b632d865929f65b44900807321e5234e142942a91a3028c3488b11014606dc4d680a3064e178c46888d3257e1afc2a586770cbe1b4c41e87f1108a2b9cb0984392b322b240a895ab2ada27bc8568a3e935b028c58248d3814623ca468c3270bc60fec051867724ea2b622cac1571591163e051869715e50fee19387870b1e0fec33b8697014616542858a6715e516562cc8b6314ce2e522c7c3270b32028c5d5858f07f61654285458f81461a5c5c843fb864e16642cb80a30d2e0fec5c88bab0c2223421fdc5f3064e16642cb80a30d2a1a5c32b88d3172a18442c794390c6e0fec5b6843f11110fee21c85f30b2e0c9c2cc80a30d2e234c5ca86110c6e1e1c8e98845107a1fc48e38b8b07f626d4294851102aa2482469c3270f0e166405188d30c2a184430b8b8314ee178c8e98a65107a095412c87f1143e503456248d38b2e028c468c1b722c52226a0f88878cb619642f0846729520a1404b43fb81461a5c32b859723720904308960f0b1e0c9c3c385e30d7e152c98083fb16da10e4444806105e60bdc44348898cba) (ReplayFast.packedGroup 6 0x307620a9516981f130ca9e4b7181c652ea2b0c2b30ac22dc25dec5e30d021b3a5b9c5530aae51a25b8c5530aae4b2c6228c391886130ca9a94e9186a1acc6254561977a028415985cf0bae2dc45b9943317fe120c60784c328e22ff43f38560981f2ffca1986630cde13a25ffc5cf0bae15546074b738142175c2a985c70aaa155c60e90f916e6014c207842b23ea11a407580f107ca12ac5fe8c2319e630140c791a896e7171c2eb85530aae2ffa0a6c66f0aa6155c02e805b009e01540a68f8116e60f8260ec5d70b9e028424485d70aa6171c2ab842517fd2dc605082b30b9e175c2aa8b71181f121487c4b71977a2dc25b9d6ab07b20514a59810896e3175c15985cf0142120c60786630cde154c2ab8c1d259651a42748c23187a112c66f82b30aa6155c1f0842d19e6154c2aa84cd16e22dcc2cc8cfe987b19bc33184e918be336c66e8c3d20fe514262fcce9032e529439c87d328a233ca60ec5530aae307261ec0cf26be528c0bc955b18093076a348cfa981f155423690f90fcd2ffe23483e08fcf1f9c675847119c126b634089ac8ac30acc29d95930ac12ff68db8bfd099a13445ff4bfd99ba13546014be1827e4c4a2b0c5cf0aa6171c5b88b750bc61a043688845101245ac2b04bbd85662ef40798be1098633ea5dec2b30bae03cc5f084c30142173c2aa848521f21f9c5de4be19f0201740854bbda59619bc331855521f213a407985530b8e15642ab8cf319be13345b9889d223e561c1f0805f085a33fc2bb822318d11f9e23a847719b50ace1598cd28dbb109c9b342b3987a1b7460e94b519a231fc66786dd183a52d4668924717c203cc8998cd919aa33341598bfd007251c487a84ab177a13e48d28c0e8567491c5f08cd508ea32642e785d7090a33440798ccd0386198c33785530aaa044c27689a116e222745b981bf0fce43d41bf84f9177a06dc15995128fcf1f9c39d811a8dbb44cc9e88cd10dba51c428b803901e2447c0319471095633540c08ccf199a317c06c84f90fce1fac398875d294e072c5f0816d1bb51b7666a93d119a206048998bfd18ee03b48e087410f723364667841f01b246a42558ca10dba147ca26c44b09214f4629b8cd889df198c3378039007a13ba9a4c0ed022d4b6e01b92daa5fb0a8c1be52eb81e2447a969d5dd012d4a9e25d9534a4a3006c9da5247806e578a8e0c0ed18ee045a899c13102722ff466b8cd0999b33542e785d70aaa155c2658c77099a2ff466680392ab6103497e911e9933061c0c58bfd17c203e601c80f8987b326461e4a5b94b618da855c241058244ca6edd4cb1779317e207841f0826317c6684d0580ce034c0454cc9858a491a64ec6dd06f5326629d8cd8990f038c0a595da98ff107c66741418282518a63bc4cb0aaa155c26884d519a25c8c6664c6d806608c43904c5fa6ce333262ec37903a206bc1b64c2b85325272609c06f21e5303e03294a7199d22461178212910f3274643481fac0e05ec0be8bce83cf304c0f3837f0b9e17646079559110e28fc16f889105de27bca7e881f0aa62c2c9a486710cb6470240fc6712bc6207c1bd4c13981e304c318865b181e31344f781e706fe173c2ec9559110e28fc16f88f3293a2f34044926115b1304e609944d1a09304e2aa8b0f0aa616645854c0f8aaa2c3c2a98b0b03ce4d246078599192e0e9463f4c0f83ce0dfc2e785d92b720b5c51f88879122079c1bf85d90ce24e741c3836d2a6225fa0f3c1e7110e223e2e785c70c7122360d781d0910f079c65f88871622171c0f3865b0dc622342cb8553161631344f785e724c214645828ad915e64944479488d83ce15545878553254e2c2a443c1e70aaa2c3c2a98b0b254e079c2cb855316161a042f1828d2ab20b84446888f2692332464c8c5d18da474c677823503aa211442488090e3a15841d88419026e0364391877304260aa41ce835b11e630ac0b68ddb179a0a4c4f741e7a5d618c40f385531616221c58892eb0b2e585c8e98845101255540f288470ea622442ec85c70546020c47990f518260dbc5648c0f215605ba607d349038642ac6074c13912217642e385531616221c58892eb0b2e474c42288092aaa07940f382a321ea23cc9a4889f1826070c0e2897f036e4b4c57985172d59304e2a98b0b110e2c448e988490e3a56141d741e79122154c585888716224bac2cb961723a62114404955503ca4d2433889ef25fe2a142ec85cf0c6256e40f382e3147e0b64af1837b293a55b49e8897f0756304a0f3c5531616221c58892eb0b2e585c8e98845101255549a489ef0d0207ac0f386310bc61584424871d0ef256e4446888f18de31dc62f83b118f2070c09b80d908321c8c479837b0ee60d6c109962d181d221e9758c4d0c62154c2ac8a5b13de585c36e8b0b2692324462c8c7b03de0b8c5428a3f06e2221ab0bd2eb0aa62c2c9a486710ab2196cb0b8b11189a27bc52d91c186664702b0bc5970aa62c2cb6f81e50c62585a975c555161e154c585859925d6513458852eb8aa62c2c8e98845101255544798cff2692325c11a883d0fe2223444781b725d614ec67b8c4b19da4d7409d81c9160a4dbc8e38726ac2f154c58593490bb219c42e3865b05420ccc4f791c1a3822a12aacc5550ab209041115191aab200ec2e785d907264644aacc6712ab1304e19692d52c2e)) (q (ReplayFast.packedGroup 6 0x113443c889b04ea157c716862d1cd9162e2fa807885a301e42fa802f293a3632165ce5904431094b5b4079805e36340198e251cba3024603807901c2088416582d101662eca110c02f1b1a01e407080570066389472e82250b16162431b4079805e36340198e251cba30246038bc100f20b240ef821f1cba00cc71282210b1230240178d8d178201e423f82410c6d088672e80331c4a2f04604802f1b1a01e460396c7059101e6060801f003a01e403d90e70442101a5e0c02f1b1a00cc7128e5d1812301c16582c105a20b245d9c5e1292218da5b9c161062255b24dcc38b0706292a3b8c0cf29e9130699f80a3296102fe02d805f0222042c05180be89671b1c365837887db12cc260867487b3287cb6c4017842e005c5f983d9029a0f242eb85c71802033c5e794cb08c614ec6064045989a147a00bc77107b2031c0a683c90b9e175c33885c70cb6005c022801b0132025c23183ed28b62dcc199829313712dce1ec8771002e0114063801b0b8e175c0a683c90132118c2e785530ab24d0c4dcc53b2db10fb62e385d7029a0f2406380450036493404c4045828a05341e485d70ce2154c2e385590cb60fb49da810917664d0c1998293249a565a00bc77107b217643388017190e01c407990d106ca05aa00bc771028a0f6406386630b9e175c33785550aae26e41f693b516e62ecc1268017090a13b42068bfd008a2f040678ce6802f05341e485d70b8e159c2818463002e02625e0cbe50a7a2fb25d9d47317ae033c63c40458956011406381d102f231725b9cbd1019e307a4dcc7710b8e175c0a683c9018e0f6400d809908c61764a3389b92c86430a4dcc5172a691dc61ec82171882033c06d8bd31866304c61c43ed8ab2155c96d43d987da0f6406a8217188214f467743d98cc619bc276877107da032406a8217029a0f242e785d70b8e119c6208c0119b62f8c67384d3137233ac24083d89373176433881af034e0db460f8abf11d2055c57a43d9808a031c1ec9227183d1dc61f680d5042e198c33886690aaa155c32d94e723f6310402f8ced0b9e171c319853b257a510a1f6c21717622f3429d8bc487b313440a6855301da064c8d489b9079a264a10bd46d042e03641ec8c13194d0c8e0ea804329150ace1db83ec851b1dc408a421781b2035c63c4209882645a20a6c2b325960acc6668ccf029a085c11882092862517ca188c4f051a319210bc14d0412085ca27832319750f960708cc8842f50c4627414d84120acc666935d029a154c2ab821719ce130ca34814717861ccc61093ad28e2300a10bc2b3199a154c2ab82170896130c1f247398e721c863e9848e842f0acc666814d17be3334159935d0412085c60e814d02720cd45b98bb317821c84025919f0fa630bc2618147092233425e0cc1d029a04e419a8bb300961f4c5e04b7396e60aca5e0c491178130be0b694d4976700ac0148bb2983b50c46174bdf818e0f64a36806f29c5085e1598ca1199908261598ccd0aa6155c104821717be51a45e54bdf8566333426182b3199a082410b85530aae0f9422e8bc30d662ed2104c5d90aa6171c2aa855904522f7c11d823d046e08c46378c5318c208241468f1e97bf08a42aa8559192e08bc1118c6a842f0acc666935d042e33dc67684c3192e053406880290566154c2ab83e52872112c6718035183a53da10bc2b3199a085c6468c8f029a03440148bdf26ba32846458035271a1f3c66984ab0e4e133464a4cd38aa6155ca2683e4842f0534068802917be0acc66685530aae1acc2618f8107ca50e402e844b19ba1ccc9c68c210e5e05b410b4cd18e66307a650c5530aae328210bc08d042e019c5f2924718413336aa4814c97672ecca338bb4998f00e49754c77883e122c8ca84f880a301445b04c67827204c46014c3189a61c9a617c0350066319a5efc1390ac304dc64743d981b246fa0a6c2b318ee0f645ef8561185e05346574bff984230c4614414d829a037c33185d70cde154c2e385550aae07440d781ab034e14f4276935d21222ff49b98c1308d20f94a3184ab28862ffa618c6b318292ffe67b8cc718522ffc6054c2f87b214ec63b45618ac231dc1ec853b17cd2ffe076819123512f7e1ec8c770ac20acc2a98557085a53a41f084ab185e30c42618ccd17be05145f281d102f206b40d48be317fe2f3c5e8841f17fa317607691a897bf18c45eb941117b20e945ef4c31a8662f9a617c2b318ee0f6406f8037085a18c42a9855707c253a42eb85d90ce2171c2ac8145248e130c8b68469293a092c0378c4d0542009c0828c5c87b30acc2b08bd30aae154c1ec8cd329d10f669b98c410aa6155c1ec80d5176251a462243d999a230bc8558c3103aa03849658c43189631042108237005600dc2ac855707b22ec4037802701d603c45f9813527710f666188033189631042108c2f046e00ac2a9855707b21c8c3b98cd5010630c462582370bae154c2e38469098650e4ab3937e87b34b2c621813b026a30d45f9824d21d633641ec947099b3154c2ab8cd587ca334e2618c4499a34dcc1468c3884a309448754c99865a50da63bc2b318ee3262667c5530aae10b499c94e8999b175c2e3941c98ef10b463b4ca1884a4ce4a1c4c778b9e171c63b4c998b9e171c3194c7f8b8e173c3198c77aa3a18e262fcced08e2338a61ecce5114d) (ReplayFast.packedGroup 6 0x63c6e854ff819a368a827c413209d53de01e842500c1515e076819328ad47be8f780c0986300c461854a58be645ba9d1c5c70bae119a159c471294a4f0c1594f7b836a4b527aac13b0af93d3625f94709e8b3d147bb82331e693d1611a82391e610fce1f98f45047608b47aa4f4587e63d141188f7a87e708bc11e82391e9909fe269827f27460fca9f1c2c11b1b090410f4009855a00225e0cbb3178205ec0c08d8c97674f8c5e08bb2a7c736446fe819d1cf9410e82f8d7d089a410a6f6d27508ea11bc6f6400588320012960d6dd25824f8c185830d0cce0bec32f82dd0e1e498442d88c111c6239c2f88257069a23ac3cc92ef0e3622b48ad88f32c7e2394b4b8615237644f4a1f848122aa56cc12790c887ab0f5401353e386122384a7b866729fe47bc1c088ce8c0f181c9f154ff870a23caa7bd2c1070622b2960c30911c148ee24c923b238d359e12b85eb1ace0d3283ac15b0fe2427c960907489631a2c25854d5a2524462a67c373223552be24c85250a1d17ee2a985fb0bc129d612b8a74a94703cc99742db8e124bc2161c07700fa0b6a140c1db058600ec216856b21ca0a0489494aea5931afc964467785fa1a1433b5491879a27a228aca650a292f060be8bc0973f2e7c8548b56a91f09140f1435582ae0d52a45c52320ed51fe08991db02f6060c6ca547b8b8e1b8aa39d5d1131d51b635086a315f10ade21a82b6a8d35574b67545f81c20182a26c03b048a0182a19c6870d162ad2a0ec8b30a5614cc488541b8a46149c4874d33805a00ac0148d32a82b055c3cd54119c12060c6cb45c384ae17b42e146eb81460c241b886eaa7d716cc321850ca7a30714b9053b98d365c4a9d2c5972e254e561c2913aa71b49e43ea53758cea13249b9c3c90299234638794128ac714ac1c5960502aa23443a543358cf61ec43fe85630d6e079419a8332a4370f3490d93208c5b13dc3164d098d160bf46844a7784ae29da3c0d0e50f0242fa3c1c60510811e062d094ee814f0c9444f400b819a1e0c3c087650e62203400580a6a6cf17c430987090c654d76199830b043d4ce601480d322d14ca61b593b70ce20c4496f529f81b21ae435a8d9f253d4c9e2e585d308b652a4a6f46478a56143a146c255086e58f42f6877b0c8d003eb00910a801308b40078735014e0024005828ca62711d40555305871a4ca2975c24706654b6e0ab87a2869f194c1a74bab8c0a2eaa96bd5eb2b314b2e8ee947b2afd4a8e0ab965ca4a710dca079216a49b055c8d351458d8e18448a251a7abee45f46468849234d026ea54809a98f3161c85f427d8bd231e413e4d698d865b5a6b2c09d013e006c9824d49805200b46b48d490d663592420c385222a213c3c987170da619144205249872e4532913c1cd039e018290ec393024146b636a9101238d469e32186d28acb178c8e991ad005600b434085649a0b034c11691a71a094836112822700be0094203520b8d96059a618c135186144ce3069132a393113468d43d78c260f5a8e0c6c92ca943063368311061e097c96f41218c2a455405d85df05b60b7c24382f105e60fdc86081cd024206fa8dfd47f0dc946de0998114817f02fc02d805f02160444011820307c542de0ab90b6a34b1a0c905430580560c12104c035041113060a484c08f231afc3c843558d460d522bec02b0af945ce341920c84e716d413951338d4654aa890c5f52cf5428636590a08ee300bc3b8511f8d0a0c5234bc60d0d2d443633e92d6a1d710fca1f50e78dda5cd286cc6872c6d428e2f296eaa10b17949f5507f8d165782159c411056502e622380b8a07308aca7f44a5894a4c9a7cdc0a325450cce051833280f300c403c4f81834e506a2b4c0a30ad13d463439556860b0bf41824f178cf64432736c0a32ac93976119948e9cb317cc9ca4e2d8c2a533a1c8cf8121b102961c880a48b7b1b0c2de472b8d861caa34ac69527493896b0195f89c3b10bc127919c801b0cb4b7b4007834a4b52002c44d000e1cbc0468005001a321a6edc28f2a29082606c8208985f11346174dbd8e2e1e4c17e92d90b6a0d3233bc6a30ced36ce0be8d8a9b3f04e409b86b89b133e6c78b83ab1f9d360e177949c96c34aa4900824f0c2a10fc24095d308522d8214dc29b050e0b22677c0a3098a428a675c5a72391339603794de99c713548d143ed82920fb42604ce182f6045a66ec3b708220f4a66dc02901aa1c8a10ac1d52912166410a4cd98d960c24a0a4cd58176188c1c9924899a714b429989b6985f03446174cd18832108481c4ccf855e0ab47b04ccd9b7a36cc1558de29993007c011816a997732ec78483a51de532ee1d596f0994304d40998fd884cf04d408b40b984ce02e40404c8f9f4e565c6be4c8d8f3245f438d88490a2616cc36a4c8b8782539a2d2c5a50c65321e016844d0832494a63cc779108a1b5260fc5df08cd30766e282ad1ea130362fa90de98131a9c8ad4bed8dc617fc1bb45c38d86170a5efc70f25092f5e17e937497a70e3412c912097a342348d69084979f17b48b94119806204625e6c1ef2dbd15ce2f785729783065c0c78e169767369c0c98d8294a336246cf489b8bd6571a43cc67b14a118b6343921c8b170f3484242d1870a0b2eb96911480f301e42f980791cba17bc1658e61006638942c580790bde439470e82d11a3a))) (q (q (ReplayFast.packedGroup 6 0x5b5eb71942a83bb1784a5481dcadab0e3c56353098cf24c22b64c5cd05b14f3e34d93cf0d6d208e17e8822ad7f572c55556b7930a262c1e68980ad63181453bc5eb14ed2946aad8a509acf1e4c38b8d66a2f745ec42956af84ba009a142d4fb2afe17541429562ad5b0584acf81fb25bd22e645c8599117545062fa9140ad47172c2e98638890718542419200ac73527404e8075090958866128bc7988e05b45e351cd87124734b255617adde585aadfce252b7e3bbab0cd4112d61583634d838505fa5abc83c55eb9cd2586476055d9832a066c70355bf9c4a5834b105587abd6561c0c2817b1d51561e703817f1ca1389e6c782ad1c4d40de2098419206d5126a248ee101a634b2a24c0d701a2350a668ccd12b0d5046217863a94f70cdc53d4483a992120a9f5c037007a121a9d6c2f506f946ce24b91b286bb0c441ae92dea5af055c96b4343886e0d0a17bc2f105e6018217ac2f505ee01829b0c3972da545ce2f1917292a30e141c48950a25b1b549f586d2a1131854adf848099db06fc1ad81b8815f185c05792e898b717ccb1c4c4b87fa5a92410d12d0da620f43f8906f104130a68449304979705341e48c5b189633b45e58c29275a302a8f2c44301810b1e259936106f10aee15d82c70bc136966d296a31cd2060c6fa4da1832e3682091c039024606d48fa4db7a3ca0aac1578db6a35746aca088191032a363aa08cd990336382a8d5cde71caa063c7564411876e10441f84d81883215f25e0d13d2bb12ece5e08bb32822061c6c050cfa93a38a40e04ce181da3382826d1ab090d36a66d4904d2e2d17e62fc95c287db1af41f650c18ce24302002c0d50009051e0a390ce90f31a7443c46bd8cbe1af2891d12328912f060a88bc0865f1bb4197543f8c2a50fa989c0cf262533860988ce099a7149c669537f84564dfa4d8c389136149d60719274a64f176c99351458aaa4512b52c6152449129622284a48adb17b42b646fd86c21bf2000c1350001498e1c79262842b08c410a4c8781aa321a95fc039257d49fe342927ead47061c0c58d8aacdb05b45e249b9870e26e28ccc3832331590e06b80d91f3d0dd61ba949ca8f7196ca3d4cbb9f3e0e947e94bf199762fc47ca5617890e136cae3c5d70b9e121276fc6630cc23b7c04b47e5887e1f92a0dc5df03c644f235ec66d0ce21af28ead0311fc60e947d44fa1a05e3f841d28fa69ef30e245174ef1ab8e3de47df83a91de13b8e771941b122214b44914ee3925224c4290891685a70f240a682d3059a117a176d4cb23aa527214ec29d01b2035c7d0429d9dc6036c78e420184020a72175c2ed05d60182792cd791d8205b47925449a70e089c18583329cff39fcb368181030e381a73fce7b1c2a064c7924d139a42344c0c98d2e9c33512473f8e1903263caaa24d61702f606047374d7d9e5235f40b68ec4a4eb51249da5049ac864122826c18b030e363a6f6cded209a49d275cceb91be15a0e06780db1b814f762ff93dc9b533864795819d1b5159fe8ed921f216159f606980d51f45555e0d7955697db2fb4347837897db2fb41bc5311872e1c0c38286672621590e23b8deeac2f382c0c38ec69efb12fcb644f6b88ca17f4927846908820f8a76fc601051617825f8cee5074e3df240fc81f17e10a9630082a49b37366c76f4df19f463dac7eb8e6328fe37c2004c0cd001151fe06696429ebb08bc7ae4eb99be23ae40c78e62a3b70b148584db3821203d4aee4ccf8526565a666d61728fe36cc8ed4c3f999e333461f8f90acf7589c1bd566d9d8205ec734565daa324764a80c165227a5402223d49d0c3e12149cc8447013959567da83ab1f11590e0998008983f173460f56419dfa356c0b68ea2aba709ac0604edd8b8e175c23143d5874a3b721e3d12907aa0f1aab3cfb5074a3e2261fc2b11e9103fe36480ff2ba654e257cc555189230fc5f9956709aa2be2b1bc1490e6558b602f805b0a0d585ea3f8e06ab0f561c82e560d87523ef2141c2950505317e62f8bea8d7b0fb418f86bcac0f093c6935603887e532aafcc3ab1a8d57ae70a8f05032239ea667cccf1999578e04980950fc9578619682a2abbb435494e8378854f171c2ec82a6852f0a1414b85e0abb7171c2ec82a486430524877832107d9574e1cb8164a5631f9404c4287850e4ac235ec14921f51aee35d863f0d795336a6681beab8f571c1d283ab1e0d571e7c983a71dc54ec64b6838512fd0a7634993b0847f0a7411f55938b9658321e3c02709460f1aac3c41d082e40d2ab2d4e50d26082a686cd0d2ac9383601980311c19343606b8d0caacb343406d80d31a55368e0188da2aaaf121c213952aaa0301dc2424cd1882633428f7c0d9006204c4a7a95009cc3037403791ef26f53816702817b03023982aa4d42d114643da6c2c0311b0936060c58d80aa57187ca8ec4851d6f121c22284089c0b3adc0c38e049c4300c47104fc988ee3f226cdc0d71b353b7e76f8d9aa9ff05ec0c281871d55517e71f81811bfd4d861ab86749dbf036ca7f43bd877a009a710c035006638826c2c033005e36126ddc03b048201826d1c02f1b15350603294a69a4f00dca2f489183aa2242686cd0d01a203646a04d0d9a4e035476f4d079a1a368c06a80cf1a0d368e69580c91b45343606880d9019634326cdd3611b3636eaa8bce411d36) (ReplayFast.packedGroup 6 0x1a346444649954e4bc4506464196fa57bc5b6450f94ae05a452c44d784b22d2c5ae8b5702ae126421c85212e690d4634f9592865f1904324427d8a1e09f432884d70c3e1b243769101165e06dc19790e706a1135e13e86510a1e2d0426b959d16362cd459d84990a4647fc38d8855166a2cec29191a12635135e13e8651166a2d04351850f1492135c59784950e8a5a9459d83e909ee148c859964a8e8b29245a08389166a135c597860d16362cec35185232129135e59a86a31676126429184d70e8a213c89591ff1636145c3f244d79676148c24c86a30c360e243a28851109e1f8c89591ff1636145c811922507d2135c27a8541035e40aa328c83f0a1e187c364913318121c348ad83518ca2198c1a8851ea267143c41f91018c3e302438694bf220206bc242848719165c5a880c70d0ca212ec2a350eb9e06357c0b68ea6907f09f441f50bf8852581a646c6152292532c8ae484ba9860a8a41fcb11160646840b48afa86ab0e141aa4827a17e4a323f2d6a52122529219ac157226509f6287827d0d92187c386915b272e453494286990cc60d44328851f066a19e4369884510861ff43bc8ac50a9a4fac5168ac115721824b1e85e91ad2277412985f5191a45048dd91e71916121a328c70d0b634a148a6853f2aae15121a8d6a5087e4774a7d920121225bc460f43358e1a45348ad8699250a4e5c30f835106fe19441bf93eb0d7e0cd42f4907d0b622114421883d0ef21ff43f895d9146e2c0412c963d0c12279c40a8c8d0866479c24243518c3e4e6428b90eb244a02dc3f29091274206bc25f8540866b28bc12c838106a22b4213ec27d066a2b222b6d2c710890cd613e83350a1d14560db94e521050cd619a959d15fa2b642f4883e866b2c149268a3e84fb09f455f936b158109f628793eb04fa0cd428a91a7146914561c28169146e212c5754335a7d6440413ec0bb2b3a4554243827d159e1a4433c851515e909f635183850cee209c219861510822b4454085bb0b5e181483e94db1602211442187c30ef2454c1bd89e7011209f42b6845515fe157c19a515385de0f3c94695b70fd944068808385250605a48a98aff0bc62f4c51b5283870a209c51b8bd30bd22b428d3c2590c1a212c34d9299170d440685b882b14c542de12c838d0c1a1bcc41e9322991b13d4281850516ea0bd4aa54b758cf21ad241fcb0515b2055c24c90a50da9209e291883e8def0e2451646d789324a0a28ac15724a50d4624c8157191a0d42287c50f0e1a4e5c8a68515158e2bec1bf8a3d04b24aea28ac70d229a0dfc9cb8515157e194651a867904b24a8c57a45158e1a45341bf915b0cc64a149cb86130d9214543288ac51576471c3fb871b1026211c41391d31586165cb3c46518932055c32884390a4242dc2da90728ca3055c8d38a308a2b2b0456f8679146e1b5c56885f32db2458c8fe939b1bd9143e2878b11158e2c0c0ab918f0a2a2dd430584390a17299428586f68a2b463c28a450f8a1e5d9432897632e1e2aea287d1012eb62bf42878ae6aeb72c14880d75b1057055c3488385191a20ac880834eaeb72b7cbad8af4aecb2cf459b9755165119465998b230c9f14b4bae46498c9e192432885bf0a255d8e4108b20907f1c7c41f5761879a3d443ed910caebf0f24a77575dae1249babadc6a32bc95d6634d9632aeaf0bf48cd52bb96062b9424c815725755d568e397478e36211c9914159a13e0e04b1881588a1f148433c850eabcb182c42055c58a423d1aac9c49902ae1484ba38f46aa5f0bbc8c696a72a82532c85f9592a5771484ae24653ada24244b52450fa42a0d4a1a7c34f2bc90d4e0ab952f0da220f43f881570a22143c2e0865306a5128625092baaea70b8462d5511819e54449af574da012393c268901290471254411574785fa19fc2dfc6c50b7d3d1e0ab8f46abb31264b4954e58b2e4aa29b9c6632bb14b2630682592531118634292c888bf027c04b846108be17cc03a84628a3b17c43638ccf21e60a4c28e920700ea5b5c9b984628bf7539410586250bf51b5e2d886d6a81719e4a059322ad0f0994b4357438932494ab9cc07725015cde10e913cae6b0e0483948238d16208a9c2cf1b1d6a05b46b74c298c2e0bbcab1481d871a30a440e51e3a3c63b9240bc01b013235f2146c28d102d003e17e800f09511bde1c293850ded5cbe8888cd500760bdab27c7452c9e58f2b96c3852c515c9e25d8f24add75bac77f4c938756324ab92c4bb201d5336a6681bcae4309a418781e29e970abc1588f4aae2f172c2e986328ba317448aec5db09090d161a2915cabbb5774af0967a9ca739cc0c98e109b2f365c7298f06add73edc1d58f8a9bfb3bd473a819f1bf957e62f891b4a74705341e493a2abb3196c338866f26e90806110820129ed4a1e9438de31ca2063c7545287abb236540c88d8aa15b16ac2d480608bf30f8c2fc92869d57172c2e986369b2f394cb754c078846107c82e418997fa3384603417f831205fc85641899d5606246cb4e539ca653fc704818d1c053eee2e685d50c6d3bd60c981991c250f5677a83d51dcd34feafc8d3e9d133eec7444e5382fe05ec729409b81ca0a5c04d44a389464aec01356fb845a3d6ab7bc1350276383ab78c29729395bbe9b588e8add739f40c88e16adc7199426456df8d4623a2823c417208d)) (q (ReplayFast.packedGroup 6 0x2b72287cb03160a2b7c3278af489b32c448c78ae515f610e424c92592239135e878884e892b06dc5b64355913e435402a962284fb09f40078283050b135c13e800f06aa0a1436382dd092a02ec2f896972376121c9f591552b8e0bc4645842909b112562f8849489af1c3c13e44a981aa464a142c5ff050a2cdc34d870f25e22a2cb4c8a452c9621448dd87fd27490a162ff870f25e2440c26b8285151e20d459842858bfe440c17f96990bfe4bc434d9103189a1b1c8dd82850c2a148c8a4810120c235fc254844d208912a62548b1489af2a3441a8b2c89532a1c52084f71ef258cc9a3907886ab003c13e835505070a0c38593970be20b7424ad69723760bfc27842838e16187c38086570cc61c1494286c70bfe4f74985969723760a0c645848723ce0524a704355801e09f424a83550e1e0b74b4b82e109522e2c28784d7142a142c5ab450f8cfa4bc41778aad292e29a2254c70f2d2e0b8424a84a909ae2b6428589ee89531c3cb4b81e70d8e0bbc25482858a360a12254d2f1092a12a434f85bd153257bc515450b84ae56d43ba87f1213e20e2254c5ff22064bc4554849502ae2d44aec87fb22fa5584254435584fa003c24a81570a1612ac24b85f10e1e5a5c8dd824f05fe0d5428784d705f2455421985130fee1fec56787790eaa45f4af989e48a1f5a5c387869b0b7a4b24287435589561c3c2f8969705fe46ec12793eb092e055c351852310321fd438d83550fc62154982850f05f202ec24383e908524414913968a8a1f4bc417786e88a1709f4007849505ba190457444d7ad8a0ddc88d432f886e0cbc2e14495960a125425586c70be21c3cb4b91bb27d6093c26b82ff05f202ec8aa84872b8e322c1fc84d98b0a489c260854689af1c3c2f891bb0b2e5a5c97882ef2d7e1a8c1c28d09145219f427b86b504b21834379882c892b0b7457543d9a1522e9a17fd48727dd003e13e800f05fe1c2c9428ac515820b7455e8abb157e1a941f5852109ee48ea17fc00f0a160bfc5948b3716622cf41c6c521239e1fd43ec8ef685ff142c007827d071a0f6417f8b21087b149c21dc8232c7d0c06346930d0ae50bfe13e800f0a160e341ec81792e1e148c360889511261c3c33e84f7092a146cb62924f1512396404191b31dee20dc21e843b0faa1f7c17f83010e261f443aa873d09b205dc0988114892b17c429184971626591c8ff8b250ca21fd21ecc38d16565c3c58f438d96662c8c34d86c70a5a2cb424a85f10e1e0e3428d911b249e51ec72c8b3909ee163c562861107b10e3624a8b170cfa13dc88e88510fb21ff425686b507920f342cb922b16710b6e21c84371625003e13e800f0e164e5c16e838d0a1e135c0ab84972c261fec8be8dfb229a1a641bf835525b64b5c12c8a2305b6273a26bc70b250a37ec32b96fd0d8a28dc58084d715a20964307854d05b610d44f385ed0c934fccb1e450f95d6055c8a6837f087228cc57482590a4254b21c6c70b272e2b6c56f838d1bf6195c9f344d78d8a2a0458087e515e90e3651895ef1595003e13e850b001e0e3438792f12d8a135c5798b0502ae584c3fb87fb0ef21d548be915f15b1135e5bb8b7d14122d2c0ab947d2bb10e3600784d715d22b7438792f12d8a1a6c1c68a112ca22d4a26bc00f0d46135c28784952e5a1c3c978860b01460e14b47885310a2213c3ec87fd0f2658c432495b10be2443464494908c931c3cb628ad08a1f14b430583130e1e5b141c2968f10a6213c89587931e8e58c432495b1169d135e1c28696871b125cb9641598be21c3c371400f82b24d440078b7717162e7455696c10b7a584c3fa87d90f1a12bc358907e801f1d1426b838d02ae584c3fa87fb0f1a1d548be800f15090e3655982fd103905660ac838d0a1e5afcb09883f8a4e208e38d885524dd16fe3fd917d0eaa1fd43c6800e8a1f182c287435585fa1a2c2df41598d4605641aa849515025cb4411435595362a9c19ac60b066905660ac95cb06a920de27b919b267e33c21aac2fd106e1c3c1aa852d0c160e1419b867f17524f3c8b28a0c906f0d545b448238c822a7a40ec337106e442a3f2c54d2ead1d165548b9106a22db2287c335170d0e365b38a9d071a2dba285c2dd04f90cd60ab84390a4e142a0acc2dd02b20cd452f8a7114c21c3cb0981570fee1fd43fd87790f1a1d548be800f14564bc4b6289d52be6294a19aca33066a143cb1f852714c91ba65138641870a05a2287c3850a1d0cd65318a59070a1c3c351860b2d1e214c4278793104658c451496c525e2293cad889d282b30b7412c83350dd21c3c0ac851b2452135c1c092d70fca2aca26bcb770e8a2df20acc70f0dd2190426b95ef0fca0564b5e47e58d16525a320c64116951d16551869f0b791ba65b68b8b172257143fd917d2bf62e4219ac2dd066a146c38786e92452493c1bb8e5905265b6431d86112b2a10b42d6962d0a7d0e3634d85bc866b0b74387838d04b20cd43a292d70fca2d4cae5964d155617b49788a1082b358f42f681590ee91f961c686a30a5a5a3c0b4881d109e1e4cb18838d2d1e214c3068ad12b622a0497889e68e8b0cd41c682590e8a1a5e0b48ade866b0e3412c83350fca2d345c3843502ae149c34b90728fcb0e34351852d02d220745a7964f0c911d165b795ed16890cd61c68b69066a2d9a328c7d90ffa) (q (ReplayFast.packedGroup 6 0x14b63518aeb14ae182c2968ef70fae1bc2138c2710d151f7e0b68d3e886b10d41ff47d18d3647323c7c69b066e0bf41c293ff2721170e1c485c320e258ca373cbed0dcd1e2e00e85ad00b2026238cc1e52a151bce30488788dc349c430a825f226e54c49d182932d011b7e54a808913b51b167d484af9ee23f8c6fc947f1cdd11563798a1c86033e24a3f8f5a83df136416e84d914820c0413e86c5112a11540f784af087a1b7cae68a9c8dbf148c83244af95b65c3c5744271895e275a0f7d24f0d162bac0f7827124c2197c72c8a492ada20dc41187d12d1e21443fe924a84e31a2c575827116a62aac18dd0a9173109c6ae68a95155e022438c976104e2323a0f7caeb16f22a7c5b781ef0cf60cdc925878b06351a2e4ed8a05141a2844345869b09ee0cdc29692cd24dd115613e84d90d8a2904180924f112a05e4582838d089617f472c949d144e29241a095851f9a3a5c7e98dcd082611c4a88438d88aa1b7c579838d14a51b7e50a8a0f13fe27a429091bc88ab2dfc5518b4b141242a45b6430189b209f452086c5112a146c28c86e10dbe2914500830108aa149cb87926f109e44acb1f8ae8895f149c305970f13f1115622a84af0f1e1f445b9810e8f1f1a8c27b911d10a621443e187d90ffa322483c8a95155e10d45e744af970e2d3c29680891afd11564ed8a0d106a2842180ca0106022bcc1c68afc86034d4450e8ab3173a2d745c883d909ee0cdc9aa8435011217b425787db0fbe1f0c3c7845507920c02500cae714ae275c5008a65168a2a7404483372796354a532c4970d46148c52fd38d1ded280654d8b4301120cdc4fbc3411aa5275e4fb8a0113ae280c21b867f09ee148c8d94a57953e2da441a8b6e93f327e4b818a0a94a72e7c5564a499c52521c29f4a45813a027c6679659003e007402c80570c761844abb85ac94831c3c26c4a2b813a5b9c04f4a27a4ca118c22190e300b2025a509cee11d1605b46a148819102148c2938a568d8b136413e88d105fd0f6650e8ab316ba0f645c842ff84fa136438788950d8a0bfc0e789fd8be21854b4b84f10c650bfe13e84d90e1e1b1413e84d9112a1c3c2f8861505ba5a5c319854705fe56cc127842f2d9d274e69e8e8702da3b6a44ac70f06e64ceca4f945491274cfc2a04839836e2e4226cc16f09b21dbe13e8649872e145638694be8a1b10dc1ffc5ed0a9a0954304864882df09f426c84d70a2a0c2405193eb0a1a0ffc3b78b11107228f48c88b7301763354ab69155090e0544222913d043a1ab42048f9b00ba124ca6681c313da2b5c044816f0e961fc4ad18b028edf028c9f5850d07fe0e4c588883914790ffe3f18615087e17ccb5295690ca65b449d183ff0a2e0fe41f195b72af61dba41cc60d10721a6c56b88932c9d20e641c8a1a91272c0c2918afa9073284cb8a89fc8fc71854a4e91dd2c711bce0448b5c8dd315343048d688a2b135c26c827d0dd2145434d93eb0a1a1b1437987e3146e4dac51a47e3ac96499c42794eb13d11bce30a8553292617bc9fc85ab0b52472c3b795b32c0e3ada28ac6e909b209f428a86c5817633548aa848721d25c5a28ac27d09b2135c9f5850d0d8a2bf497988430ffa21143bc85150b1d1ba613e84d7061213643f193eb0a1a1bcc8c88b7301763354ab69155090e08440a88433227a0fa410e86ad1f36124c37489e7100e2114409965f16011bce13e84d909ae1f8c34d86f327d6143451b869b24ce279a286d5ab2a6214323f1c27d09ae0c2426c81e7036e4fac3628b7319aa55b48aa8151086644f410e86ad1f36124c58286e9a81e4c8a362c27d03ce4fac28689ef100e21143bc858f0d8a2bca286c6150d96097c1b795ab0bea44dcb5644d789ae136413e850d0dd11d163fe871d2e265c7c2cb82e1079d143634d87e315f62a0c1a08a3d0a1a32542918b028a1b2a0c30a834116061264291964b109e44ac7db850d06fa10cc60646e989ae2c42362c6150be6477428b9137293a570a26bc4d709b209f436286e90fc64dac3a247e3a7d62dcc66a87e30fc91ba61a088371f720df4ab986e90e8920de19b8a808dd355cc37446c589ae136430a932310921c74362476f890a437c8a146c5868256147dc8fe106fa558c17083b3038643342a346a5a14a1dba26bc6c509b209f43f286a509ae51b4379d36b0de5135e54087e509ae208e1c48a3689af2c0426b913a8fcb0e4cab9911119aa0df4178907b24711a9613e84d90d8a079c3f28b050c2a2bf454284992b0a1afc34292cf10861a941bf8b0f2b9e0bec94e8ad9103b054492946a5a59e212438e88430ffa21143bc83ad05c22c3c352858f2a965c4a3f2c61523ba194c89b949c8d8b136413e93eb0d8a2dcc66a87e3ae6e4552362c27d09b21b143a28afc8de719e437947d194c62aacb298a108e8b19e434d86f3ac3e28d2362c6c526d61ba6b84973b146d1b161a093eb2b0a2c14362837d1f6e3ed429b8fb309a2227c71846c58932561430d85550d96097c89b85f52182450456c86790d3e4c8c9298843109205443fe871d253a1adc1bf8597075a0b8475546b18d2e09f226cc27d09b21a5e1cb86518e1a4532327d1d70f3511a62f984688c1f145c2a2458f93de28fcb1e8ad88a1f0bbc30b96d889b3143c2c784d88b870e248b8458f8a1e163c573975515f9163e287882126d6) (ReplayFast.packedGroup 6 0x227c52f945b1522198433183b524be568422c96f087fb07bc26c803f8a7600fa1ecd3d50949047e08f83d8807f07bc21d8207113e42640dd81b90dc2038401b90cd09d618bc3188629099605e48d8839d14be198c35591fd059242f423680b707fa0d64134825f2d0e009cad99527045203ac3eb811114a612ac261841d1a66295c8d4803f1c8e4dbc70846e191265274a6586e1073927e629695849127360ca304785805a00ac79f468b8e7e099a103c70f040d193e24f937509925a7c27544498222043c02a94ec86bf1164224420786be5bd410345fbaace3fa22b5c25f2cc1081e1af820709af50842a0447da4b657c4113435f913e15ac0e781cd0a7a0d7c26b837d04be1b2c10381ef152213aca2d8a5f0212127c264937308fa1aac00d90f929f602622b5c20703de13662a084fb1125135e1af820709ae14f40e6889f03de13ac548803d094a199c33286ab253a0dac0d785d50bbe121487c84c90221135e0f79641113e297c0dc8667247e5272252c4ed152219cc8fc447d913e127c2758a91007a297c26486ab21f21854abf82210bde42b431b43b5952213ac071945b14be127c26486610cc61aac8a491dd21f10d7e1bc82071f120d7c10381ef099610ec7c48ea3076a3fa480583411496599c5088fb4876b05e40d681af073a392c6ec82a901da0334a4087350e7e099c29e900486bf0de4751843b03de132cb208efd113e035c7258ce10e861e140dc81bb293a0e7413782a9059e5bec1744355a31a4a4c8c5429b87563dfa103c70f040d098e2268c76840f098c29d81ef08fa135c68683410a3e12ac29b889f21aa03cc2618a5f09d6016c027812f0cc2199c33186ab040e11b430a84a506aa058c3f28027044a09a40f1835f06fa0a6c676435f83de132c0bc942903661f7c26c841f09f24654247435582d65ce4b39420783de098c44f8a5f0d561a64333866108fa435402d805d0a6e13ac28f84c5098610ec26b8341095614ec0a88a4123e2291432783b51992088c103837d06be17d42fd82a2840f4354097805b113e081c91c8354840f06cc1b18d852cc2081c7998d471f5e3ec47b98233190d135e9c1805521a911f629d889f0ad6135c6868a4904c61c3c0dc843b03764db436580b701764fac315862503de132c0bc851f0a6e5a548a884ab068213ac54896750cc610a41fe847d0592437c1ac8269098655d434580270fae16b469980eb14a608a452b889513f1292626b853b0c5618940f7889f219a06e40dd84eb08520c1c52484ed023f127c08f4a498cc21aac8f884070bc2007c01182cd2dca030226bc53b09ad289e44f90cd284e490c27544d78ad61c3c51385370c2a0d041e7837d09ad289e131851f1f760d0429b856b03de227c52f84c309d61aac52284d706fa17d4151956500be016c20380230211135e3eb84d7149115ae29d82632996227c0dc445b8a5a4e7451f4263954e2a9428b853b0a6e098c44f93a30e1e07bc31285f3037213ac01b845b06fa0de48c09137144e1aac52f445b83de13ac21483411a1a112c52f810f02221aac011802100b604bc20395a90b5a11b4abe856b0fae135c54e8ecf00563834ac78ef884c714dc29d8aa508b607bc21d85f30c4a227c0dc81bb006e01bca4e80dd04c62a8486f94c51dbe156484d426389d60e749b6825b04c60c1c5514aa58a762a9cb7686170c22227c5524aa78a2e5152552c5f318b607bc0dc9461144e14dc2754aa38cc21782550c6cb2a8650dc11f4a9f89d613b43558406953b3b2c76a822b1d99292e1a0852d273a56145828a4b02ae3a5a54dc41f28ad2a4e275803d269d2a4632b865d09d92a3e0678a8d88ea4d7a545c01f080d2a2623291292bc529f619b8a7c800300c4000464f906e56143278a7a9423284441b4a859e0a05b46b04a819aea05b479044db89be136a500ca012091284653d85272b09280623784751bd510765088a0120ae107481d4a718fd61c9427c8033005e36c2534ca691e32106c7854a69883e10647864a11883e284216ad2e921fa0b52513d0f9144e119c02c91f094cb089c112801d00ae030252fd151023d295e8d487270066387a529c1392ded1f5e77d87d71d4129267808ee6948b0094010840700ba0422520d1510d56101c02e90d4944f55f48f2846694231064210903e941b105420d903494134e1c87e910e9403106c211903c8fbf1f7c7c349f988363fba4ebc1b715e509261249438912b107c20c8ff090f300cc0178dae906b51e461c44d99f62391c7c284d91ba91f7e7d98e491bae51fc7ac47d782da3562381cd571d3e05b477c46f793da27844f7882113cd1b7e20f81188d17092c103452d870a1bda26cd47f1ead135e3ef8e88887750640f743019bb20c0472543d9913e433427642ff883e1c9a08fc111021e4cfc08f41ef85fe07bc924827c871b195c381431ba62209f217fc1ef0e161362138c6172b0107be26b8a4103de446ca4f828505fe22548538271071a0f62138ca4103de527c88d90a7050a0bfc44a82710be21b9432f96e9063610ec54e8a93154a182c293970288775c3c2918a91153646f4550431b8dbe357a138ca4103de527c88d90a7050a0bfc44a85f10dca197cb7482710a5a0c6c6af843b0112149c5a2443b9abe02245a2843b16990c6e5a9831b15d514b6351852d2e1e148c24c8a5f15b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc33184ed0aaa155c5b440458cde198c2768a9d162a053401685550aae532c02295c703722ecc255840d288a2ff439389a10fce2f925b4c1b91766571c2068bfd116a26ac55281b696a709341a44b29864a2ca25a7c05d18fd2d362e785c7199e18e20a3c32526ae051a5a1cb43047a08c46304b43992e08bc6354887910e30e2106c5530ab20a64196820c966f03ac0944b359dc6340a596c14d005a32ac60c8b1f1772315c6398c65083609d40198d04965317642e3944f25f92c9610b8c4101b630ca590cc3918322fec0bd814d079230e4a378bb90e5a306258fcc39027232aa58dd47525a52abe5578c510466314a54ecc6715392af633785d7162a053401686630b9e15542ab801709da2a4ca73916909021d0477181888ac32af42b08c42962b053420c841b19cd2c3ea3392b895fb092c1994ae9a5aa54c464e4ae789a60aca55ec13b027230d2553cc49184e05b45e44aa58aae1554ae3840d154a2a9c4d08b6f0a5631220c4cc490312309a557cc5118dd2ab61c593b0954f07144d04045808a3592552c7e719a62fa2538cbd5029a00b410b8a710e4e1cd4551ccf519ce529c5f24aa183ce19bc33184e902de556c5d98bfd137626844db912f13252a76621813517e52a4e019803117e92a2e1d58c90847f000c0e841dd847e077253dc019009e042a52bc5f12805292e030968d0445014e127936680a3014c0284a49988a59b461143bd8c261232174c0a3020a0ef492f400b80160ba2522c37b2cf60c24ab695d294573ab4784816d1ac5289e051970a8c4f189cb984a118bde4392506c41f141927e60b68d3a83bf17340ef4895864a56fa449c6250c5652a235ec6670d7921be00183410e7e30d460a816d1769212e34d8ed28f93044426290fa87fb0ff474a473f866e257237cce131a3205b470146e18d3625fa362cd391dae05b474145bfa05a409c3598fbc8acb104c1f7927b091d12ce2fa8613286a5682252c0c52dce030a246c63b275218e20efc1df043d120e31c863b08f718442d644798842107c827444f90de159443843fd9dda05b46a643d9ada210fc848848286cb310c610816d17850d1634d93f10d71000e1a08002864313fc2754301ad2e17c48dd93f727d6093c18081cf1c3a4324b804301ad2e17c48dd824f27d64fdc904854709fe349ca3482f7209a1384201839d0b5a33b485341ef8b7e566201fc61705ee4e9a001c003007e07bc252945b0a320c0214fcef31d3605b46a941198726023e132918a8007227c00184a501ce07340e181ef007e441c265817914be516cb7a81090cce1a6425584fb003203ac27583e90602130c08c829f06f20df49d68db32ada09bc14a840f08520fdc1fe837f0c66180c1909069068a46a474a8fd11f86372c6a6844d08ea023a1a2ce391c6a34546c3847509190c86ac28837142229ec21c86f92c52214c42786430f9244ac38b874d08f211ec3cd817700d64c5c22786d115050c0627d853e853f1294a2d81ef09f613ac0e6810901d6006452f86ab007e441c0018179053e0fdc913824f2cb50a7ea2d84ab2dea132c513840f053e28447478fb328ae38c214fd00723523932001c89f053e000c1bc81ef06ca0df412f803f096612942fa91cb0546516c3708a5f064213ec32b864e853f227c0f7803f094a0d94001837d053e0de49b08a4123960c040d483451fc10c0601f800306fa558c308861703de0de431d967526c2132c0bc830086cb227c1b284a50a72000c1bc837d04be07bc01f81cf039a13ac2fa884b0c750d9625281cd02310d1650891d4860337c4362968314223a6c720873f1ba1000e44f80028233516c08485170036537a001c003094a07bc01f81190a7e13ec99f41198a72116408c81a902c650a41b2866715250466275803d07b1000e25281ef007e000c0d481a70bf6073c0e681790a7213ac31d8345089243242d38a2a80070c0425281ef007e516c27d853f28b613ec27581cd0212000c0758a5f0d5612ac88381cf099605e426196a30c7610a4a6190c9144e34cc114915502323a3c7188fb31f62107c62e4119873a27e46aa8e431fca034c099889502310c0625281cf039a07bc01f8a41112607bc25281cf039a00fc0bc8fb50a7e18ec27f944d0601224e520853909d618ec22c84492986432421490c30b4e2a2a252c1ef007e12944494a41a93a532c287920128c11cfe076847526be1cd439f82671fba43347f04a2b9c9e37747dc8f8f202651fc53d8f5f08ee48347fd43218cbe199c338832109d9224e9fb81108fcb11d46f946e18cba19ac332866f093e57f226cc60d0569135e6db8f951e9e0ac46e044a589f6151a1fed45b021213f400d84eb07ee030210fc3fd043d11662e691c288931854940863887fb33ac11343b588324102103ca2b240e112201fc341040e5bd401f4207840e135c01f4207913e14dc0f784eb0e1e0ed401f82070c5e18c431484cb28aa4354079811f0956130c02e805b00aa04bc33086630d56352420e96732d0e17848f8846d0fca0b2417c82251a0e33b41378d8507fa10ec39391af1ff910ee11e8f5c87fb3ec46e18faf091a351a1dac03f040e03945539382807f227c1da820707fa14f40f7803f0c62073454884eb01ce297ca2d86610cce497c32794f72afe091c0098220876b07bc103803f07fa14f4073862f0c52) (ReplayFast.packedGroup 6 0x365c0c48dfd29fe380a153cd971bfa53fc0c686f8832b382468e816d1c2d062e0c68dfc82ff062c0bf8199031a06846c8417f831605fc73e81951b4d062e153818b1b4239d20c5c1810316364a153c17f1e0d09fe29689d6843f46641c288ae8257532c0958bb2825b06dc4da412b825657fc09640198832006210bc33714fd08366c6821e8403363423e41e7840253620f0d3eb1781077e15c81de8313060477a40af85de02ba0a6c5f52181051e03a835e82471b2c99440f9882a30c2055d2071ed5029e20a827e8103148491d40518bd629d201dc6872435006622680d529ae1f342484005800a014467f8081007614f400c4081800a19a49b98caf2a6a510a028c005029a0f240408edd00a1020601d853d085e31fa028c005029a33cc20d8051178a33a422680d509221f3c002814d19e6106c3349373007600b49da945b01e23014a918caf2a6a0cb4648823518b10146002803b0cd24dcc93a403b800a05341e48edd007615542ab8c4519d2085c028854519f60204b9184270dba101c27d8c0508da571c0988187014e072ca6596371491029e0a68419042e1d7c3dc848e8103001467d8cff029a33a420c85cf0b8e337c1db846f0e1a18dc247856503ce1f3c3e585770f4a1cc4634950d281a42ac29882a901562f9a028c0050aa61554a94842f18f652b4545403b800a150200ccd01000b006429c8019000a14ec2778051007a00ec01c855517fa30f200cc5cf000a00dc2eb803d091219bc331923100a200e42a98555003214dc5fe88a5114e22742cc8c5e8033001400c85670a8d001600285370b9e171c04095290c6502062e785c7274d001633185cf0cde171c32d80050a32020429d86e50e02223c0738b4f1f960444a38837109da0a14319824f21922ff44744081800a005e3878546800b001400b80a7000e331c2eb85d9010202d60d592d4814f001429d8cbf028a19bc33184ed0b9e1c042eb85550aae223c5a98fcb02de029c24094e719f1005e00b80050a7632fa053c5cf0cc61c0459a4017800a038c29d8145169a145c9698293111d001658a80a7002e051c05a8123000a03e40c44005a8e212ac663814d0bae176441a808103c218c4a7e90ab189e329c5dc8b1f0009078644f85cf0ce2154c2e3855903c2296c19941e1906a519ca188b2c8247331c0319471095604f458a814d005a0f242aa85572bb60a9c31894670ac2048c07c8d072b8e09b417a940d08622f545a1840d09961c920c4c14d079230e46538bb928de2f74a898cb482470a9ca338cc70bae1764338836b01021c341368887298e048c1d04147802e4e8c053814d0792198c33785530aaa155c54e84ed028e491cae3840d17fa0624482890f124a2efc3f383cb079a2f945f181e117d1062605a85570aaa19bc33184ed014e005c0a392472b8e10345fe92470e1a079c0b78aa4828f2a7459040b5814e32fa022d4630665005e05390f5002e51c4663813d113e145c037804528c64afa022ccc700de571c95c80f10cc619bc2ec85c70aaa155ca3382a1013e016420384e92ced005e2a390f5014e2c540a6802d0cc619bc2ec86710cd2154c2e385550ab2196c00b8a9d09da02d40a38631268651941998f1f15262d0c38a80450e76145c088810f00ba03ac8fd8bfd15f20624a558c0317ee1acc6054147814e43d405a85d90b8e2c3c15040b58cde198c27686710bb20dac2aa8557293a207cae381b9081a2ff445a89b7130e055c60c40a78a8e051c1069471198e029c44f84ab00c60cb405a92471a0e0c1c318942f09960d94aac8c4e86cb158458a814d005a0d943ae87258e4e1c94621475d805e2f943598bd88e4b2c540a6802d0e2a1c9c3988aa286cb05340168cf717d600bc3934307865a17642e382a315d102d62b094710956331c33185cf0bae17643388081060e18c48558b4306ca4b540bc81b5016a1c1c1b6967b03ce09bc2968c1b18764ddc5dd4365829a0d94673800517850c1e2ec85c7198e175c040813d0ce23decaee420d8a8e19bc33184ed153a051c9d18b150aaa15642ab820d01e6491c86880272b8e018c2068bfd060e18c4aac8af91686566c53843078ab2155c10680f3004e018c9d185cf0b8e147c25586370aae1554337866309da491cae3840d17fa51148688a9d002e2c540a6802d19322abc39395b914e2310a106ca9d002e4e8c58a814d005a147c255820d0c622d4caac8a931686012c3928bcb0fa61d74183886f117205e40e58c411762113424848b9802e053401685d90aa6155445c8aa108da46bc7028c40954342c48ed82ef2cf521be54e8017029a00b41b28aa70e4e1acc97043078aa615548fa8bb30372041443788b8841b2c542e785c7165218dc337866309da2a7400b814d005a15542ab8c9929ce2abca228bfd0e2a1c9c39d8c431806338461041478a8e43d40a38ccf1826145ca388b68828f051c2b0820d155e2af4a388cc70a2e01bcae38b25162a173c2e392d502f218dc3378663029a00b4adc83070e1a2f542748aa11dc6540c6244abd841a051c5578b25008a145c337866309da2a7455785cf0b8e2da45bb8e6126f651840dd816f0c6e0b3c55e4b77889619bc33184ed153a2abc5928b15029a00b42e786710cd215542ab865b08da4894a7391fb00be50f4549871523262ffc39d8c411802339c9ad8ce096d3)) (q (ReplayFast.packedGroup 6 0x5fe0ca907c82e700140aa80790a3e127c30a94050f9a07ac5b281c5182239cc73c8e77089a05cc690874b2996323466790af090e05fc5d9951f00b2015c5a0835709ce4b942d641eba646065642387532c09053699180f9907a41bc93e40a58d3619e4840954680f301e428f409d836e2e2a03cc09d058601e404e80a501f207ac0a6819505ce09c429189890cee259a0a6c00503d6185423685f504be053486f929d024611141bf829d05ce0a9c17783410e7e0f3c1988d0d07fa274c002873f0682352c26284b52ab60b1c35685850b42161c710844f0d8a294c506822d235d0a9e34d82a70a463b4c4ac42a78d363b4c4ab429d937a27344b5869f2646210c3a2884883d756ac0ca82e703d609c64c3882b136d09b62fa825b05de57841364195937a27344e2899d093219e42ac925281f3065414e837901f20dfc13889b8853b556c1af8bb3065a532c15383a1059e44820cad5ab029a4a741bf80f981f210c4295853115564da48f040f981f204ae5d18525175903e633c86d3108e21243a9871d2c0a562ca9940a5a24a482c05280050a5e54248c7869b0cf25504b0f8880814b00140b3825f241654642fa80f325bd027603c854701f20d4c04e812b0ac2029438a412b825617d41e5955b0c2e11f204ec09d0ac2171c052c69b0cf25d7484082b71345027609580052b561b2c2558307098a12d4aad81951766365c25291db06fe0d5c1638617053a0f3c1a086ad05ca161404e80a486a700142fa8167224a482ca8490df2a821894314800502ce4494a8490df0c060d4c2b0869b081a4584bae89a286a748dca5188a302ce097ca8c8a5105464ad41b78c811de103e603c85470fce03e41a9447d8742365a1a9c00508fa158434d871506a60de4b84962b060e1bd41d38c8d26ae3eda1a9c26f06260d4c4c497450aad11f630a85f502560f2e00283072ab60de45d98d97065a46d41d082cd054503e630a846d0d96053412f95ab06da0dfc07c82e5800a0dfc26284b52ab619d434c86f5109e44ac1729709133626ec90289c285cb00141bf86f5109e1c5c89588510ffa17d45d991b5079e165c99182e52e262ac2172c1550ce103e62b080a50cf21b4c424871d2a6607145348f231e223c7473e83b1027600b40aa80db047222ac8d740a5ae3a2eb204ec5610cf21b4c42388490ea61c74b029533038a3624454833b01f23c8a03cc547095601e40b3837b013a0294297918f19a619e4991883d0fe2427c15b8b23140a424c4d140a586f6059c23687e30e061f5caad835f014a1c54991883d0fe20b9429184d1128a0f2c4ca42e5930e1a4423e40a5931e27144ce894b10ea21dc694850b05ca4dba04ec005200e4004b158ff5060e32dc06c802d013a027cacb87e3003e224c02c8f8b2ab640442028e4d047603e47fc407980f2029422ac1270a5d029623687e3024e0292173c9bb0a46270a093c12712ea07ae2918976824f14ac2988af4814b02945d18bad0a4a2732052c97f2646212438e88470ea620f43f881c50e4a29a40cc81552a660ec450e88ab08aa22a419e82e705ca46bc69540798a8e02940f586690cde213c38b932300f2532c04e809f003601540938bb30b8f269c305840c80f319a4337884f0e2e4c8c3a6912b098a12d403c860b081a171c5ad8a1b038a4cda337c66f013a09acb13837f263519be0028307098a12d41be80791f36182c34c86f08cd315843349323107a1fc42e38b0483d7151c052846d0fc6131425a8079800a556c03c830706fa0cb47cd85731a661a64337866903d61be45ad8a1b038a49520f5c949138e266c0448d2f1a6e35dc6b881eb26dd19a633485608cdf556c991883d20de19bc37886f50c1a0dfcb1382a704ca255c9b589588cdf1d742b08155038a115469740a58d961f9c05282c38a5e334c8c793230cf220f43f882b716de14c44d142b78ffe551c4d040a58cde03cc0b2800502a247ac3af82b72a1e18bc40c80a5134e26ecb8789c2814b01dc0a88a51256a0b0c36e8b7b014a29ba40cc151264620f43f8906f216a20644d1911d136d206603b92f914a24ad41618a59223a298a15bc6030c2e184440c840d17421b743788b5b16f62e9450d8a6f056e214a40cd323107a41bcb86466f8bde19bc312922c8fcf18543e6c0f32a3254023afc75d139a2e8c5d685250cd11d76991883d108e1fc43a98725139227144ce89bd0cf65d0a392c1c502e61154a578a1520da2d5a337c0052a3217bc34995752a1e19ba2b0c56113991c564e189bb0c8226321a9c69b0cf24dac8408353130d1be60aa86dd8ce21a1638d885524f919a63348b648ac315844e246718a22206421b8b548cdf04140b24669975a28840e281551111198e4cf89a5127e42a44b1465b92164dac48245d991f64dac48045d7a42a52ba2e7c8e5280a23ba2e3c155295e2d8c2888437168915de56f94051601047e333811e8acb04ec17f4561933a48444de455982aa51ca2abc967128a4ab44df455591d6148c474455389de24a4292893089df14ac2988922891324e448589291262483c90286850d021c6c46f8933108e4ab440388cc8663188ca658ccf090e0cc416c447d9326261cb4989b6886314acb54440d938626ecb8a899a8797022468b43b7870a23821b2cfe508ea374a1afce530302061c70043079d4a58ac0b68d5c8313) (ReplayFast.packedGroup 6 0x44a2134c2cb107e269a081c0050d9610fcb528615189653ec89b826904d655bc3f180272da225f4001943f020653dc85680be829b145c0bc81550a5607140a681671cf905360e2838b0a5605541af868502990d7e00286cb1cfa3c1c1b194fa86af213c895879306be055c1ab435f965e58fc5934357870a0d3a1a9c98d272a272a19acae52c7e2bc2165c9b32c7e269a13fc6a102ff5ca4572414d96c64b8c5b5411f825605fc13f814d0d362b7c3058841023d05360028001025609fc33c809d02fe053434d93232c3e2114404881312ee000c1848547146e0e4c5b98265282e44a422b82cb15fe0cd41988b00866b15ec2cc82112c165552198d5bb0c624f02165c0a303fa15ca0a6c14d0a662b7a13fc001025605fc28b827f1056047a13fc0a50cf2081499a80050d365ca4991964b107a1fc45188adb23025caca0b42058cf24cd434d972912e105fe095809d00024a2c10286790d3605fc991883d20de0b2cb0f827f2b3a27049ca898884ff291c3c18a6c82ff001430a85f3087e11b436594170bc209a4135932323ee20f4837882302fd081604e812b0002145cb84928b0a8e0814198959d04fe20acb9e4331814a20ac4b64205800a5a941fb8c4b0c2a17cc21f86cb226e1784ab787e304d209ac60f8027040a000ca1f8330840b00142f9843f0c2a1b2c2f091370fc6307c1e48679014a25cc24b820526450cc608190ad017e0182173c38f234a1a0c2da85bb24c50b2e9598b0084e30554323412b8002145c4eb8546813b000428b816f0a8e0274138812b171e2e6c4e184f7038a14c4791412b889604ac4d9869b10e621c44dd82e7092e13dc33e970f24f241541a98f22825704ac19a42718be609c44bb80050cf21a6c1988b870716587c0a682cb14c6334c2dd8b6f234a10fc8508b32866314c40a64271800a029434d867926d609c44d592772c3e26845218956813b05bc096809d28024c8c41e87f1107214941984353905a4a7a19ac155066a2e2434292e2866b1a14a57433182aa4b8ca578b8a865f05544b543078712233a172d09d26350b1e29a848e858722ec295892c854f17342ea8632853b067c70741eb82ae0cba0b9c6172d75000628f84c3000102b60878111004602b2095c431025502b602e83de80030004048c70d0a8d01e60aa892f1675000600088f10a3e01e424f8001012202b447185e90d3619e40b981eb11ca182c2938b8d11f907ae23688e10f06173a056c0ad11c619e434d81eb11d644bc47241eba42e20f4837964b243a233a0b9c49f11c619e490b883d20de49bc8bb85ce815b147c056941d02e6241c29588b082e717a433c849f0c2a50143e681730a56474449641738cf2485c41e906f0bd21a6c45d964b053a1b3a056c6790d3642040b98907116255ac42787172259024600088f280f30004478800100f223cc2aa88eb25361a442ec4079815a23cc0488ee300f10246b6f86790122485c41e906f2c96233c1c9942f2cc902b6056809102e613bc45a8523116d05ce2f4974f261102b645f8553091101e633c807924de213c38b92170123196c48340799222243c9088902800301e4001851f02de041c082849f000202440568173280a2c0c563833515c905ce56b81eb255a05cc51e8b03158e1a6c96441eba3422c0c58689ed06862b1a056c07902de147c24f8003020a041c0008091015a05bc24f94050aea000c082810701221a6c08f8841105605d63058576823f2b044108aba815b000c05692ad02e614b434d86792c3e28e45de8a3a815b4c8c41e906f015a05d4410882b023d05d658089e72d622b0208fcac5157644ec074c37f024102b6991883d20de14b489d869b03d502460b78b110006047c956932302ea1844355968d09d20bd41e785a70fda0184aa78401015a0244074417582e620f484f8b05147e57ec56441738c2e0bbc136825b079e532c16c82450f1656a208fd32313de211c3a98ad9011205d42ca8b048003001403c800302de147c24f811f1f361a64000817316220a9c1c9961d02420544161874b02ea2b5c04489ec85871fc4581879b15c90a9e15b82a715ad0adeb258a3c854f214c3bc89ed2c7a28f20b9c005000605bc24f8f9b0d323364991883d108e41bc3a981732c960a9c1bf82b72c3a04840a886f702ea0224565882115a10ade99188470ea6210c3fe88450f8628ec41189cf10f628bc43e88210cf24cdc0448453032a071c0e491af14f10a9e99188470ea620f483780032276445430581eb072658740908151140e4c3c5a341eba64620f4837964b1475000666c8107020a12ac26581790bea0dbc94a92ad2b562134aaf91230362058c0d981ff03f60ca42758879004e0fd417a85ad1b360fcc3ef841d0002294c393802d1c8905ce0b780032646211442387790ea6163c1c9961d024205440ba86f701122b6203cc17312fa01e40b981eb054e25c44108976854f4c8c41e906f0d3619e4b0f851f093e1854a0287cd054e0a761bf93b1053a09944a742a7a27625ea14ec11f06d907ae0b9897e823f0c2408f41958d3a0cec2cd86b682e705cc03c851f032a07141c58b030a56055495b4195a6460e2c24f883d0fe241bcaa3928902ff44ec2bb40a58a5602920b9cb0502aa05cc0bf8b65170a07142948e7d1e223c740798165089a01c4697417f82aa05fc5a5974716c5))) (q (q (ReplayFast.packedGroup 6 0x3e72046c0a71dca03644268fa7190600dc046949d0586532c06e8017219a1174a5a81492b563e647d48e8d041209f48f78ce3045244c47ce4209814e3e9c04694cb08ba3e640168037002e43340518c830ace05fc075814901ba3b94098884d099613fc26f811729663e743a082290411023601b80a71f4e3514046859b23c5023601b80a71dca0364098884d1f4e072c3ad919f10f2535c0468f990896130ca6c8f9d1f52151c67194b51d1921e60538fa700ce3a342cdd4b5002d029e7d385391f4a3ea426888791d1a03b40c982670e821cdc7d1841f235212ac0a28a7b10f63514b3e80a701be2a346e040a7883e04d401884d104ce1cec9d782290e821ee4248844d1f3253dc8b68f9d1f5611bc2cd80a690f73e9c29c8fa510f23a340768fa909a23e8c20f8193235212ac9da801b04ce1d043dc94df089651445208dc08783007c1e092b090f33e9c43c8c0f1f3121e67d4953d09563e8c43c841910e63704b41819d08ea530243cc44b089a59bc6a2487381e6069c9964871a9960ad4a4e486f81460cc241fd525107d21364268e2f030e3ea2426c1c3109a00e400b8fa6909b050c0bc8fa903024624746483f89ba027241dc0f300e23cbc94a816a907320e46e78fd508e23f3a41cc8391b8e11bc6e4483988ea3f2238bc7171c7520d6b658a56906717c421848318c2e0bdc31c481f87460f5c16c481b8be610fc30a920106a60a5ca1540018002152240cc3e3003e50aa18dc0030a7614e4275827d06364c940b7461d8c46187487c4543802e150a3aec2410eb92046a6785e0867b367c19e83ae8fdb0dcc387911b0bc11f9e01c91e88fbf495c40d47d786e2000a3e6d55b1c950a16142816e8f93234413e479b802e15021fdc38707f51e2e2198534818b06a4ad5407ba52e01ec062409785ba4f9c28d96d90d1a3964aca863b0c2253a4216801f0b5a015c04b448985ba17c436393e72236146cb6c868d091239623c1c31f113d1d7e24c852520e91a5601186948ebb4e1c9ae46ebadbe23ca142c0030dd60a123a6c76f02dd14c621f86fd0c2a17cc364870d0a62472a3a2c27d119d1c9e00188ce8e4b055c751426184c25aba1ccc1b903760e64060471789a613447e747158a4e40c2385d5d11202156459e4703885e5c5c93646fd8c2a1212235c6cd002e1bf4b1694870a3e052499f85670a0e11ac00d80f528224b4c879828f0ded1bf625d801688d7421c283846b085e458a37cd41107790fae11b8f3883171854a8e41899b2e062c0c4408187d6020237bc0a32aa1047e2fa811e808b56cc95580448dbb17bc85686328d071a0c4cf852113551b162d68632894f44f4ba4802683c3129c10e81e08d0b0e1456046838a4a14a45b3407b80f6028233ac4992c5112ce30984b32cb119c638591668cdf4bbc4664625838a1892334c2710e362154295927c802f005c000465b82aa3a4c323c7fb0eaa581231ec8f520ee23e2313c2fd28b118961c185908bc30dcc2f045d986e2512c2ec45e1a89617fc12f933b2b3e46fc02b82472e7d17668538e6d2649173e0f293808b8f05540ab89848b773acc70484d31d79169e1bc826d06f51656295858f8a4e269a2c3c15502ae2632002c0050c4d0f6600283d88b0b00143e444b3800a12ca26dc00509b515ee0028c8c8af3001487d445f800a117a2bac0052a5d158600295f88137001404d4557800a5b5a14bc005052d14d6002914087db00141f64531800a5bc20eec00503b90d76002835c8577001415d40ff800a03fa143c005050d14be002953889df0014a6a4281800a0a02273c005264d139600294f0898b001485044c1800a505a25bc0052381129600284c08913001450f447d800a532222bc0052979114e00292de886300148ab440d800a543a1fec005278d0fd6002954087e7001425b43df800a47f21e5c00529f50d7e0028e2c86af00147cd4353800a52a215ec00505790cd600294a086630014a5842c9800a0b22086c00502190b4600284e48597001431e42c3800a4f2215bc00527990ad600292e684ff001437e4269800a20ea0bfc00521dd04ae0028830823f001486f40a1800a178204ec0050ce902460a8961c800302744758091013a000428b811f1272247c09588ff070a028448a814d8a4e473c84e914e814324e424b92fb117a0e14ace88d704b2183434d861523ba5a94b2580a107d2214c428877f10261ff415a82e12dda165c8418579124e4a2c49a412b8a2e247c49c869b025610f448a412b800a17cc21f861523ba428489b80a1119e232c306838922f6592a08fc09d000204ac0bf8269029a09fc24b811f0c160ada0a6c497029a4774b5280a107d24bdcb77928b0586567434d868305a22b1416588d485a3181446783892c961b3c40888530b6a165c3bf970518b50b0e16188af0d36181416842cb8c1a0b4215bc3b7106509a6000809d025605fc13492f704ff149c4724269800a17cc341843f0c2a428488c88cf0c1a0e2434d95d7118105fe28b88e6829b14ac94d411fa536245a04ec0910139040eba394ae813b047c581811f025602740008517029a151c081826906ae1a6c0bf4269a51609a4ace869b056e213c3c98a3d2bf62b1a134c9b3131a0d4c24b8157070a445a081c10304d21a6c13f884f22560cd213fc0052c965ca413f8a5d17022dcc1c994170662) (ReplayFast.packedGroup 6 0x25523bbc5cf15d61b1c29585270a461c3c3bb88ad12ca267c3f683370fc62d844a08acd011227da3bbc70f00062464180890c8b9f21fc4908aeb000626d40aa81c5155217c436387770a522db438788112d2e18548dd8b61141e0b842cb8101159a41b4044875110121de497f82770b9e2e4a3bbcaa9066e248400189b5038a1ddc7db935721963bfa3bbc921000626d40aa81c515520dcc507888916a21c3c930848911021a3430b8b95172629842cc877690ff456c32b862102b1216ead98fca9063000c49047e7887e1312380c419095118863f3945b002d16ee29285ba862f1c349cb8621062d15862f885610c7118862f887011062132c310816712da216c31c8869828a3f2a42dc621002e4b149d3921f058a2eca380c62127c2195c3804317958e2b0418b88310cf25b844b64831a4422afa417c679280e48ca40dd24b247a522a2dec0030dc225dc4b9895d0b7a25b23f3c2dd267d1e5644f8a5e83df26a44e289b512d607bc4c746878d0e48642564511a5c6144421b8acc8f1f2c64ae58a968b4b07140a995ad070637a22cec9d9118a4f440018940862b18442d241ed8cf61a6c1c282fd066e1e3cb0693fd17ae4ffc18a81390f3e20b40f683ad2e26035c2ce939e8c8b0cdc1c181c52726299a07fc61301fd0c5617e83850f2a0c5231fc6450c7e4f921c7c34b02f20e3c0a981671d5902ae28d870f27ce122404b80ab0cbe1754a8a836c8f3713ec47340b3880602ca3a2c41f0846412a331c8ad0cc6264215ac53b0a6e1c2207fd2952b56028c36485f5081a03fa022c045056900de01b88928a8700dc2a14001806e0002384c0370f351c0e01b883084c300dc13044a7806e129a36ec0370db900fe01b803e88d700dc2354017806e005a174c03705d11b1601b8a4a8d7f00dc5444653806e489a307c0372159128e01b84a286bb00dc1ae42f7806e0bda17ac03705e90bae01b82ea8a6300dca0d43c7806e0f1a277c03709dd048e01b8122898f00dc70e4251806e0942229c0372d550f6601b8c74878b00dc229427f806e3baa106c0372a0d07f601b9314814300dc8b64061806e09fa027c0370789013601b919c808b00dc894403d806e0182013c70d004e0dbc30985f30c7218cc127803d01ce459c17c403da20e00f4013836f229a184c2f98633085e18e41ca95b30c1e141a01ec03728260002013c0270c265b62013c30927ea184c2f98027276e56ac1b5820d2b6601142ef94630a620ccc12382f9283e131c3194027a29a028c2f986130d92103401386a701fd009e01b86c90c2617cc1b180a10882103418493f52246009caa780f309dd009e01b85f32b66518c19980f3048e009c17c81fd00b21b1201cc81b07b100de01c804f009a00dc0e840398072476401bc0370e121b3442d816f0d7e29ea01cc7030e8900de42d803d006e00e4a0c870d090e453400786531b5221a23a2c03700722ecc434465390b6506401e8037090e1c348a68653001f0e5c007470991160b7453d4703807200dc0dc46e9a0c646e4829425584aa1ba235fc4fb0fcd194e027804d03a119263058a768c5b17ac5e988ce8c334b5470c45b1940241422b6c5330a522eb229ad5af28be061c0bd8e9881671aac30d91392602583c122842f0a0201848ad84870902557405980df01c2172c9d3814f074656fa298c5a10c310a5ea0c85310e1a4a1432942538e1a16c20c5cc0903161c348ee843f0c3e1b249548705240248241279341052e194a0c5cc090c3e456c32b86a904a64f8438485f10e0a0e5c28c91bb031609f4475859711da23a447388e3092e18b2129c2530c92456c354827d11e1094e366856d062e19241298744862f1c349cb42cb866e19e434f8dbd0f4220bc19e83ad075e5c4c83c80d7084658ea129c6cd0ada4ecc51b93b30d9a15b43248a2d04a628cc979883d29320dfcb0888ce84a74ecc33c949906fe21fc35486c92646210c41e878d213e0c5c16582fb29b60d3444d82530a6a273a18bc89d14460cdc18b456d85521924386928524121dbc2d8856d03161c0a2b6c6bf0a2e23ac47188e111de17a421b8259264615342b645b1a41216c2381d209229a4a1430f870323ce14fc8ee851e8e07521cb1696190e0616b417c85f52375062e9f585ef2926472c2d585a9244e062c2a181492c0d227617e8a229127028ca83809c84bb180412e80a089531134254488f89d62a4424f96a124bd1176261845d24e9221e1c5838316392206308887d8e1e122243dc68f02b10d4e1c58ac881730d4c05c46598cb21b42286c4751bb904a6361850c811b03c4046812890f3195cb71484d883e4eba391c41f02761c8a411d41d116624c429489168b370ca4a164547859e076c92d4335a78a4d7a104c4d10235043618f809c815304c49b140a790462c12046c4e309ba0432008cfa7002238bc0468cd71f4902360088e2f007213d400b813f011a06948c4408d802238bc01c84f5002e023474680111c5e00e427a80171f46107c7d48c83066a3704b41847500d6065c39c80a8811b02d46a28dc1002238bc01c84f5002e3ea47d18475083e4b54a38800702f2130c7468f99089a5442008cfa304123e9420f808d1b82029c772884d1f4e005c01e8a7b1f3a12ac2698011235108260468dc1014e3b947d394b5097605247d48e8d08ea4dc426584d526a6)) (q (ReplayFast.packedGroup 6 0x4be20c8ca4822b1e9c39d802d005e2fe40188041175e15442a7812f01d603cc3888115182d04be0978ca9277632b209cc7a70e7600bc5fc803100822ebc2a8854f01da1c4408ac06b00ce2f6c5db82c302f20452097ccb30f521fa40178bf90082134427c402f8082153c2a5802f193e03c4a1784cb0282328c6d68ca908361eb40788139025d0506097942f099603c40178c9f0a9a152c20887b50f52337409cc4ab276904be01a8065995a14dc65e4049995a14ec65e402fa5aa32cc6528f4d1952107c0bc802f18e2036c02481ad0356326c5ed82af08ea1ce498940499e9a1c22023c4f5006900be023802f006b005c656402f808e30dc0a08c85194a050c215802f1972093cb0380a117b603945db942f0a9e132c2708cb3194635049e1950c805f050c06c80410aa2153c11e842100923154123803d1a4e03945ed8bb7005e00a49d78065006a2cdc3884049847a00ac01a942e808f0504642812f195210ac263804d009232e421d824718c63154a17802b0a9a011c01a83230f7504be073813f0282321409c803d049e04ba09cc42d025f1acc65c408d81b2072a024c241009900d62708ca3006a010402384170f79011e2a7854d09961384651841707e101060208c3702622fe40788137190a04e46548049025e2ebc2a7854d0a9650bc0468dad099612ac25f8ca32936327a020c049008e153c2a58041000e2fe40998c852a7a0a9425587690f3a0b1a020c0410092153c60b81ef190a04ec0998ca917f24b54a178cb302f206ac26584e117b6328c23b833483df01245d7854f0a9a07bc3da830517f250bc44f84cb01460c741f882d119450c1609a8ca90a7a32f20f7c049008e153c2a587630f5207bc44f93cb17f212ac163c13507a632a425f8c9e83df15442a58313065207ba152c5510a965bd4402831303df07d462a41e99f7e06746e241d78cce0c7c2bc40f981f2201a04ac2eb04b6180415282a1012a07fc01e403b80762e4a00fc357073d001666785fd21e6110c00f80e505264a4c002851d08c6444c1f14087810e24ca0cad319071a2042045c5f50a0a140c17a863680db474c41e909f2bee210c3fe884510121a041c085e30cb209643048599032a1e444d6955500da0ee41824087800224c2042c2ef04b6598a000c08511e6000c0b38559010e0de475182b50001021e04288f30006059c2ac80150a361c3c24486150c2e07bc1d089b91d51021647980150ab6021c042851b0e1e122472c809729062064aca40858ab60054043956f0109021e365801504be0f2c00187ed010b0004001803b280204b48b9849480034cfca2d800080d30e9413c403b955200ec5988921000619144da403b80762aa400a80690d960a345cb8921141e178c96c815517a22f3441e83c90b2e1fc45b18b6d0be65b4462d8557255101a61468b970bc61b2c554801504be248400192d9136a20f40aa87f116c60f2c5b6403b906226d200acaf300760f3424b801500d20214480800309621c2caf487d4810b00ec1e68069010a1fd43ec808a810b124c01d8437092e075c03490771d260214043800311e5021e12f83cd0bca12c493587db139a0dcc2ff9202810b165c2ad817902aa208c2a99301126d00ee24b801509262c74365825f1216000c4ce81550c8e5824289878b169500560eb80690076157c16387d5002a022c5a84015858e1f543df81d70076157c03481e90aba00ac86c8437114224840018157263e021c4da8451010a108453387990e365a4c5b1849b093a1c8400a42c795e601a416387f12bbe23ca163d09f0fe22d444858b830b8258d201dc03b0b820b1c3f8831916a258d44854319858e00ec2da806905fa075c3448af30a961b0c24b83cd0e521abc34342c780d20bf43448789063100ee03481d70076125c24c8acd171610dc490800302ae2e0c4da87990e36461c197931c807701a417e86890a961b0c163803b0e510b1e0348803058e4c84490969322fe2e0a163c78905fa1e1c5a8403b80d2427c5c1890b00d2427c5c187f103ae152c36184370bca205449083cd264242149f695370076202c21184cf0f8a114406a8473058d124e56c8af300d2124c294c58b10161f7486c449380d22bcc46680032152196c4a5421384261dcc66d432f8a52056c5b68513092609ce059940483af01a434481d7159a17941398b970da2210c3fe8921000626d40aa86a50c965c4a139c1d700d20a344908003136a2cc40ab82fd038a0e0ca2c41d780d2075c4858003133a09cc5b2870f2c0a1d443a590af10122c7497f85e113fd09ce34485e30da20cdc421927f0ffa1934b8941d780d2460c40587dd079a022e24b84b080d32a6455480692306200c3f8808a80d32a6455480690fee022e74988df00060cba034c597155217941e6843710121f0c9908451263e08dc06a887f00d209cc0eb87650e5e436404587d500061fc4b42896a90ff2aa42f2855b2866152c6b486030eee2adc93490d890671fd43ec90d88eef1c3c2f8863283af075c13981f08b9f5274a6e81b88b3b0cdc46c428d91a202ae3bb80ab0006236c19b870f2d6902ae47387770b9e17c443f8aeb0e1e1fb41a08a7d0156185c41984892cb22b3414691bb1faa04046a8844d1f8d0a368f9810e81571c3c1d1828d159a122404b948301550a36444859d0c1a0a32444ca2527a2) (q (ReplayFast.packedGroup 6 0x1cec3b9876703de1acc0c88043217e35ea0f7cf4111224dfc379948883231acc4268cbb217e41720c2cd611ca2409c810802901aa03b409986de827304e408a9641064a56940a080ad1c4a060ea3880e10a8213ec0284141822606ea09cc1152c820c94ad2832d018e0394189812f25aa561c05680ed027246dc1d387431c4a1dcc3b382150c623c9a08ac115113e0d04ac380030e7e5692097c12f205d04e66b0816d2c5e3c12097cd7d00820454189832d064a3d0c05a8e6b1fc2051406f80ed032246dc7d087430ee61d9c0e880512da602a49f18f6f20724d1410a82a904de13c48334115828a037c11f40e593f23b62063ced102da34d2056cd1b02da3852054c1ab004229549da845b09f602ec44740a18cca127c198408d885e5132032c58713850146001805125a209f2028c00304fa0a147c195ab0ede2912024c275001500260c78008808f4d5c0e840439a8635841d28d4e8083400c0208043022a3a9c06380df1bba023480480651c9e063c07690132e9a11d484b8266808702340328e4f022a3a9c0768031201204d420f8043008e357c9d7873b20265d340c98266808f010c020900f201201947278135022a3a9c076845d1fee011c6ee818f0ee21d04ba68266808f0454023804100ca3304161949d035e4cf4ba6827d11d1010e8079009008205141148043007a01246af845d1fee028422580a9202a43240288ffa815308f40728fb88143010422e8ff7022a3a9c0328e4f24ea33946ee80a11ff610a480a80a9047a3ee2050c18f15cd01261148041201e0514097844b089a3fdc26180ad0092028419483eb202904be0219009083e019472781151d4e03b424890132e9a1f3c0c9868a822b403c0328e4f008203cc9dd9009026a54f42618ff7095621cc28b90132e9a3774b3781391abd011e02080651c9e132c08a8ff7011a402409a80472a7a12ac0978d5f2006035443982630a1a404a09cc0c908ea098a097c0f32dea4cbc0d4883a808f04547fb808d2012106c0328e4f099601040a28cc11d4e03b480984eb0326099c3a087b928ae12ac097900f0d524ed4a2d90030046011c07184e724ea4b4c22595ab28a2377416181af1fda116c43880950b024d64b2d40478082023480484cb00ca393c75380ed2026064c1338135022a3fdc20d9457200612ac9da873b028a00c46af93af04520d1c023412f8082051466084ab201e21bc2c2408d811a010208ac041011a010408a8d5f08ba14fa08ac065152213ac8099009099601040a28e4f19820454255953d29b23a9c22580ed0326099c3a087b920060cc420f80d509161aacac14115a026402402080651c9e400c29f841f181e515c75340e5847608dc1188f8f1e723d7c147859a8153405411b82311e723d7c194954880c70eac00840418a8605240328e4f1e06404c0c38cc100c6010426584fb021658dc252802301d63a9c26f944723463fec3a0900f21d61edc25c90031fee11bca694041a026150c781806300825c942a14041829201947278f03030e33040859637094a008c0758ea700823fec67184d521d6511c80787410972400c3db84bd1fed010621380412e4501960548065201102a6b459013200602a423a80b51bb902a696a8cc1000e3a9c078808d2012400c20f80a9099605e40d58ddd019e4d7c39a87a50fd6403c9da8cef284e130c2558ff709f2534c09d8ffb1f720c7416840a9a6622f84046901303563a9c8048ddd02f2400c20f80cf08ea1ce49af408d8a72403a023cfb9045e08e411e823500923d7c7c790151e72011c7fb40499f7208d40248f3880cb5c94a38406381b2400a024cfb9198208bc11c823d1ebe3e3c80a828100460122028c3c320250136186833280935acc9c481050501011e263900901ce091c0a280f101e6530c7278ea728123fec80182c1057e134c6ee91ab056500d647788f311821814028402f848e0132016c02d193e2ebc2a68035195210ac0178883029212fc25280418d56141a017c02f006a07bc654402f809230dc652802f17f2305c076817b00822f6c03580468083305c020806300ce2edc06e802d011a327a020c049186e00bc5fc817b01da32940168c9f006201042a8854f0e261d6c0328bb701ba01bc046d4e3195901960b6808c806b00d40248c36808f033c0168c9f005e2fe401880410aa2153c38980470e7a11b423881171946132c93240478aa2153c8ef403589ea070c01a402d8a9e152c01680651952106c1e883d3089612ac6568ca5089a2edc93a8016805b04bc08a8c370f4e1cec3d787670f3a00b40178bf90306011c06381390152305a023c02d0f3a011c654802f17f200c4020804b01ca31c411c822d047608cc6428c631972315486e832926ad03960178bf9006201043ce802d009608a40238ca902921ea465280e517b6349c2178cb918da08dc6318c5505824e1a072c0471952052408a8c370f561cbc3d387b3005a0614651814101ca2edc6178c1703df52d465641858a9e153423883ee830700bc5fc8031008205ec0c18185182e2f6c64d83e518e2035c025822d047608cc6318cb90a8e315209cc5510a96010c06b80d118e22edc7148ddb04de07cc62a4047808e0456016812f022a12ac0a287330272305a0a0c79d0f5e00bc5fc80310082153421391310452012c06d8c711b76091c631832318a9) (ReplayFast.packedGroup 6 0xe7400694cb00f206bca4e80030c020b14166804305420ca4b2a8efc808700340218079035e532c0da80a905a60b141678003293a09bc61580c7016e385471583ab064a38f205bc003062602dc7708f0f1e363b4420c80db0afa04cc1928eee816f000c1899643026202dc7988f9f1b023e5a05bc003062602dc9a2832507563cd205bc7610e7602da063cf2d1e92388c76c8f671ed208cc06b8031026253d43a080b7816e132c67040a9801a01e40d7949d000632c46238293064a324c63e4079a18e0b0a032c07900c9010e006806f01ba532c61282c3035e06d4021804b852e0e62021c00d184a0b0c0d78e7b036a381c0988031293a000cad5817929960e7484c82cf05a63a2cb218e852a9e3abc35f8eb5045a03aca7a80b70e8253ca006c00d008605e4001804b1cf6590419683251d023a5c09b80a91ef6381c05b83ab1d1635f426582350626046c3a187730ece031c74282150c623b0a063c0e127c65b0c0e9826f03e102de0db8182815300340258e7b0086000cb2083251d2e0e9c754404b8086003461280b5035e037c00180a31a4601440258e8b0152526435480bd056d02a606380df016a06bc7548e07006202a422d93e325a20dc4ad58e85065a0c9417c8a451d023a5c30a8229049e02dc25381d502663ad476180eb0ed610849d740c7816a132c7038179055202ec1608e85017a4ed4075811d0e861dcc81c8ea3065a3a0205ec4fb111d012e0068043035e3aa400183a51d460c9474b4043ac5e012c006964100860c9474b8e7b07563a2c07082c1017a00749f1404b801a590402183251d2e0cb474083131a4639ec61292d51c0e04c40188e85018e3aec1f680d908da3ad4025841308323ac475784df0229012e11a80d10052012c2be87d30112122a06cc1d51c0e08d473d80d1026200c475a80d9082610647588eaf09be4992063c235018d03661098e5d055242c474540c79a4639ec7038131006200a475a8ec11cfe06441044043801a4b547608e7f0a82003499f84bf25aa381c73d81310062010c7578d23005213ec75a84650832113425489950a42264a021c00d267e12fc75781491a4608a475a8465089a25842818339007a4d5cad2400d80865904aa9800c815b0efc2fc400d808656945e39641001a036407292d5015a03b4099816d23b6284ca248239270a04e406383ed0282132c26f8f251cfe04bc2378117082652143a0414188aa3c92063cbc7027208e48ed944925aa02b40188a810a921b6c0f780c700561c8c3b98141074507be2e585c5065a0a1c1be416d80862f1cad280d901ca4b54056813308da00c4b2093851cfe15042a2816d0db618bc2f7862b14265124227823907563c4c8d7416d829217342e2842b097e5ae41c8412f9e2a05b46b640e581ca04bc0dbc76f050904be2e580e500865904001831f014617145e3854109b6120206cc0432b4a0364072812e8307003c14240e5808600340da80ad026603b4b208003065a031c1898179178e04e42a0828502920fb426584fb0d56045c085874300361dcc0a08a6501820394070948d1425050615482cf11220392097c043178e5904006812f027315042a286fb07d904be006804301b2569496a80ad026603b4b208f251cfe1154265811707461cfc3a182a9059e0cb43b980e51122031a06cc00d00862f1cad280d92c8215041f6812f25aa02b409980310d7a4e14ae1846d1cfe1cfc1cf83a3065a0d6416282cf098a031c16494491e8a14c4222802b235e0414ae49036825f1bec2a240d9808659040068003036a0cb405680c7026608d412980432c82000c19680c7005600340da80ad01da00c418f80a302f2570c5e382850996045c3a0873b270a15040a484db09f6042c01195c9206e45a49d780d8822b05247be4043801a037c0a2888c801b003405a8115001a227c19295bf03064b52006c115008604bc09c8a8502822a040db95a5001a0e9c69641b784860d220a0c043022a05041928243067d05060978043022a04e45e380ad2b7e0b0444282950282115a006c043022a04bc09c95a5001a02b40769587236e1cec0998031109a4e12006c2350472031c0068a128323107c3a0873b22d2213406cc0d91a5904e606f81450a7a074400180a3063e0c940288139030b198433584ec8273051406f81d10a7a028425b809d0d5604e405d82272cea02a42df4139828a028404e86ab09d6193c9da8023004256242034115ac82037c0a2823f022a010c2fd82c10eb90456021824328d5010e0978115014604e406f814500864b4405a8e4b006203b40c28329219614f40bc827d200a132c2758135022e4f6c3a0873b180e317425593b50ae251aca31935900460f8c1148f891a6652e499c8d6e830b045409c80b500864b4406f812f0a7a06140a284eb04fa07420c2c043200a3ed409c814501be0614a6186b3201906160218139028a037c08a80a3066601349ec8673276a02d48c284c9041a10940e880b709da1012021c139028a037c08a8313025e14f41968325016a07440bc8051099613ac0218f531c463db47968d3b1ed200c40768133023a08d40c240438066010c79a8d4f1c7a3f647e9822b01da328408e81858e762132021c033045e06140218e1b1a36399472f802b03aa04ec20f80d504260bfc1c481b6808708bc0c2803307d203b4099811d0e86))))) (q (q (q (ReplayFast.packedGroup 6 0x20456940db82aa0e2c295876c810308b458482dd0be21c3c57682311616506441a915b17be453457b80db0d322c1c95a84f712f202040aa8ae12ce246ecb169440846308b458482dd15da1c3c21e822b15c225e400183010f9108b633c822d28322c2c0528821109625e45708a39043e0482116c6cd15ee5b84b6d89790e9a2b82115c22d04562c22116caff045a2b8430a82dd15da1a6c43e964915a508b657f82dd15da1a6c305962511d908ae57f80a511d9087e585869b0cf223b410f8ac310562bfa10fc3932c3e28e210ac37f0cf20e5c561825911da4a8c57f40b3880602cca12848709d64efc384421384420f2c87c420f80be015c01e825115f908267a58db5055636fa103d687040b093497541fd89f658da0fbc6170e1e1b720f9c37b008107c61db88f283bb0c1c47941d583aa077430a887c83bb075428d869b00060b74387810f20b657344b141d5800625f40ea800304090756001843f03aa0774415936b1096261c260895683bb000c34d896913760cdc320898d087e18542f98431023e256c414894883ab000c34d86ed251607544b489cb066e19fc30296a507d23f6c2cb859918b6271c1af83dd0d9616f20eac43f000620ac991884b03aa257c260894c83ab212438e88430ffa1a6c19b90792e2613d42cb870903865d4c1d9414b87361c12023c14b008d04965b082b52595044600188d881eb11d42378dde8013002400181d101be5634a8281fd008e3f2cb7a889f02220754092801103ba03d46c78d1f1c82398c01482391cd614e42618e6f1cce396c23a841f027612a207ac4ab01ea3f5c7f085391fc62a6c7ee41dd8e7e3a6a0eac0030012227cb7a81d101be07547058d99033a3b1a0eac89f03aa065c0c98d8e83ab07540c7c18f1bf1075644f8e6e8013000c29d81d101be011c0048fdf2dea227caf5873e8013000c29d853d03aa074406f958d2a0a011c7e581f12dea002207bc1a1033e362a07ac0030e7d0026001800901ee121c44f810901ea4a1c01184090c3612142ef836d03ba4ec47de40f780061152004c89f021203dc010968903ba088c74b8dcd1eee38f47a98ca1001107c6b7a80030a7614f40ea81d101be5634a8281fd1f96227c084811101ea008c01081ef090e07c42048a9124be0e7c1d1822304ca187416c41f18a76541430d84850bbe0e7c43d836b06fa56dc105966283df223c22a41d58e1a07520f4c46d080e16c20eec0030e7e20dcaf5815503b336540ce8e0683af4a14904952a83ab000cac68fcb2a0a074e94283bc836f14ec02041b58b8a5b22023c003008d04ae815819d1bc501c612f807106d6199c365865f2b5604aa038c0710352528c2b541918d062baa038c56b01c6097c365933d252a4a9403884e5296e0c4416a8a0902ca000c46784d70ad64cf436584e501c6097ca5b82d5252a01c4952831102ca000c4678a090a7630fa0c1cee32dd505fe47688f111ce1b6447141778be6119a0b6c0f32cb9005600a8b5e828307a471940db8fae09f2069c0db01a635ca09ec46b0a8904e635186d68263100c059848709d602d400b40398be600e2002c87d041e520c002410f944e000c0558aeb0b8e5c6a02ac1310bfe1b8c347844b144e516ca2a8111021e015440b4131944e081c09881c3026f35f451394550d1e5c2a098cf29144e21eca2d412f80b2015c0738482823b565c04f96590c76016402b847a82374fa431d41158186185413440e581ca033414440e59b72034c68540dd9ec63e4c1568de481b3044c38b40d78d9212ca068c6ed043d031e336835c80df1a4c03740a18cba028205cc65f03ad003e3b7800e816f103405c409587162542041c4150e8901e62f9846280df0f6c30794ee80a34a4c22f404d898e14fa022cfc120521acc8194043a05239548128ead153640c2006c00d008601141618c25198a1b2c3648cfd03324ec2022c00d009a52740228003016a010c1498894809b0034022804301ba06ec03c8ea900a230ac79d949d00de037426582931f2208cc72880ed2056331466181c300064a549c591ed01460c4c0bc826f010607340268095013a1a6419281771f7a1d3c3aa81331092045c3a18767101a07dc0ec867b23a620942848b02812b33140504079801a03740018043037652749c5929500f201449d981c3010605dc3aa884926464684588404d8cce19cc106804d09e501e6021800d293a000c94a80dd28c2025403c8050812b010c0dd800d293a011414594cb0c02037466282c9016d01361dd83c0808b00340228cb105850116006949d00864cf404a8045018e0134364845b1989031e0068095008a518405a949d00864cf406e847f0c3e116c05bc05109d602a629e902e809b532ca30843f293a000c051933d0c0201bc06e825d03ba07348b7922500a253dc253804d020a092204accb10151011630b800d2996527402180dd016a01142ed81cd018d0116a4e94cb0c02000c05b825b01460374022830d028a05fc04a805f00a21aac11186f7051e0b5a063c0030c020254870832100a102a60638003001a5274021933d01523c12063c003001a5274021933d038632c47f480a9815206ea05bd2910582553a054c0a3293a0374a65942f027a51c4050804b012a518403cd49908b5012e02f84fd08a5010e006949d299601bc06e8079000606bc0da95ab0096) (ReplayFast.packedGroup 6 0x25c0028e5882532e9c5598b5d21522872080c70f0bfe440c04e8811012a040488d851b1cb2143c43e888105260e84aca863b085a120ca56950517e10406080870f25e208ea080c70f0bfe440c04e881125e2025408080550251040608089308253225c5ac8b5d152a22640f68b16809b1514b51804d2e2d046eae08fc4813b2c1404e88d1000623aa04ec09d00060b74080c1cb11b9027604e860b0c1a1814301870f144e17c431c88eb04fa2c049fb831502620bdc52c409d8e1e0404513851915d65b14b6e8313013a0e1404a869b0cfa44544298851109e215c40487d90ffa1e4c38e85f102361ad427a801703860ec417086390c22185c09482570b86233c5358f51149d046e33e870f0b2e0a9cb8b863b228a0b841d686b3023604a64f496cd246a286208dc2572a9a0d32080c09d05ba2bacae58110813b027400188fc813b02543878a272dba5b1428c88fd13e62c5c0448aeb16720f3438785f1023a35acb2283e72906046a04ac70f0bee057c9838169158204a438785f702be4c1c04e8aad013a050c24b81290e1e493c9fc85f702be4c1c0b48ac50d42181428d9629012a260cb348b12812b1c3c92780950bee185c319815f0a36429c3469213020206fe1968572812b1c3c92785f702be4c1c04e8143092e04a49fc8169158a1a8485396dd0a36484c04a8a2d2c5207acb4b95b3037d07ae4c1966b162502760a1849702521c3c92793f90bee057c9838169158a1a84360809d2dba146c13e93f703ee14b41808a2d2c520b6c4f883ff162505a60b481290e1e4fe40a1809d02be17dc98396dd070a07ac24b81572bce213c12c825104fa0c044f0869b2c51096692e827084a344ec4a341eb82d2057cb6e89e682d304a4360870f27f202740af85f7260e05a405f81eb04fa4fdc0fb8a3706022c0421a8ade83d702fc12b825103d618142d289c084a30b8417186390c2e0e841c7895883d7095cb2b416982521c3c9278143013a057cb6e83130a362b441c282570e1e493c9fc851b0ab6125c0ab816925b6584496b95e7159e1e643ba877d109e1c6c13896350b6610cc2dc81eb04a244ec4cc42518e1e493c28d93f703ee2934a1f89fc83d70e1412b82e309b2442413d827929a21fe4a4441298e1e493c28d8ad90e1e02742fb815f260e07ac13e93f703ee5b744f793f9025202fc5824129967a2b140948a2c83ef17dc387861703ee0bcc31c41eb8e1e493c0a1809d02be17dc98396dd0626146c0f596bd13ea27fc4a58383215e57bc0e2879f13aa185c8ba863883d71c3c2fb815f260e1c2c0a1809d03d6087610e8b3d0c4a271210ec4972b4602fc3fd898f0eaa203a0f5c70f249e17dc0af93070e16050c04e851b0d1a484c4ce8b1d16ba221c12b90af25ae1e8c3ba8b4b0f325a5c8dd86150e360b8408096350ae616ccb0a41bf82160cb434a4143813a1c3c0af85f7260e5b74927851b24262b345758143166202fc507414393c64fe421b86c3017e2b1430286a107fe28b406d90b90c2e261459586390c664fdc179860e817f142c0f582e10c0618e204ec70f02be17dc98396dd249e146c909809d12422b3447c8aeb118a0e149fc834312390276387815f0bee4c1cb6e924f0d1a484c363821d115a4b040a188cf11820e7417182512b6602fc0e780e10a8653340df84dd09c6027205fd5b305f2183c05f942281631c3c36389fd27de02c4b0b948682871c3c0af821d115a17dc983868d0d8e4fe430b86330b5616a430b848d0ca61c0c2a193f702861ab42979098843b1c3c0af85f7260e5b74927851b043a24040fa890a843b1c3c927851b02be5b742fb9307043a23d4a9f8906843b05e438780d10bee1b1c10e88c911fa4fe42f68257125a18143cb80cb2ca210cc46789110dfa0af4b4b421d8a5641dc3fd871b22fa21543f98bab27f22b120fac66f1261072e57595cb11f905f646383011185057e387823b249d03be14893fb043a1002065c69b222a213c3c9834d06061e8c077912710a61dfc9bc9495105a18fc19e87750b6e0b8c9a588290b8601ac19d80cb02fa072c3ac875b0e621d1c3b1935f02be5944395872d0bce07d413b413786e2000c434837306e2565c11d813684a7094c2b68b7b0b2a2e12129c9c30b1e2732122c63b085216241229521091a00942c14251856a0042126c36f0081092640885d8830f38cc77481871f7d090e99b961b260507ee185954f03f60ccc12186f684130e0c3af84992af220f497640dd84120372123c0030b39036606c8e3b1c7e133471b423f87aa3eb41d48f72847b064c0cb8d8a8477146431041b58c2e18dc1e78a11036903c6078823a821b028c086423b907e50ba11cc1871a2108de283801682a7054c0ab897684673cac9998d7e816f188c05b4231967e2ad41c181530c4d08b659f8b9316be055caf784972d2629cc3fb87fb18521de43aa917d2be627a2115c22d161608ac10fc8ed042a2c2400180a327ce08c210ac2150466087c11b821516162bfc119808115ee20840908ae0846f0854585884b14710856119808115ee184c35493b30e0e085451c422b845625e2119c979045a08ac585422d8102506457b4081845a25e42658aff11da000c040827d004e23440b7422d84562c2c1198b0915fe456c32b96fd045908ce33c88ed15fe05542eb423181022bfa116c8ed0103)) (q (ReplayFast.packedGroup 6 0x44e420181e0812f000405589ef017e025c4f240d18ffe279a065c0010cf227b205fc001016202ac4f789ed13ce19e434d80bf13be44bc90b89e1107a41bc37891150a560dfc090893a817f000405589ef0d3627b44f380b10be621044ee87e710422782058c001015627bc4f6884b139d02ae460809d0d2e24ec00089e713da0554a0c810313c902763868086812f27b49b589e680b7016c178820f0c6d025627f83f72dfe06ac2754087800207ca033c6150e1a30a40a5406187aa08fc1d3829a80ab4ec41c1835280a70984949403fa03a03d46f08477203500ee051929500c256aa00acad526022b2a000c001283200ec02f805d00b200fc00a80010e1e17c4309914d0c721ddc21790c9002e0744a2e939700ce4bc417c403b80021c3c01d861f297e014c2b081d680a70a0c000403b810e1a3438790a70bee000401f8bdf0a32146c3638613229a015402986390ac202541cd803b057656440df4095807e1464000870f032a19c404a4087800200fc28c870f0be2184c8a6863900a6021c1cd8195012b216cad98236810f00045ef870f0c2617c431c82f10b5a4d9a029c0010e1e00fc2f886130c722f7c2058519002a1b1c9cb83df11ca021c97895b30a0e005c0298652810f091c1a0883880cf091c1a080d911d100fe01f800080ab000438785f101ad00560008015007f0c9c0ac4015802a08ea01dc377073602141778826802b17c438780010c2621f406b941905ba289c97888d104fa059c8a68bdf06fe15841cd8019002a00fc4b88add02aa149401d92c30a2100fe13e8015007e2b342e38191230e34943fd80890eae250401d8a0a807f09f401f8acf12ea0c5c97789e4807f09f48e385210ff61d5c8be803b12de0c5c96d893a807705540e281a31cfa044cac68539081616ea00cd6f9237500565688977038a0c5c0a9859113cd00161bb80408003006404b8001002a00ec01f88d90e1e446c04a95cb11c20dcc002403f892e19a40ea403b802a146c16e80010032025438780ab021e00fa00ac0150e1e010200ac2dd0002006404b8095002a00ec566803f000610dc34d80db10da25944c2886b03da26ba01fc8d911f2246c430886303d900ee00a803b0032236400095cb11c100ee01d80190e1e08ec02a403b802a000400c80950f1e00ec00c80030002025c01f8a872a7e258201fc001012e158cae5803e8077236447a885d10be07b200ac01511c6025c16e828d06e6000400c80950e1e000c21e81370ac600ea00ac09705ba0a341b9800100320254387801500061a6cb24843d026e00eeb4b8662802b025c16e828d06e6000400c809511b200544f4869b066e594cb24843d1036233c4568913243a249200ac2dd012e0a34419801905ba236404b828d06e60004387948b20ee58fc29588ad0a5205f2000c019012e025438780150002146437340018002021c00189c9038a08c200ac019012e025438782dd000200ec0438003102227240aa96050e9600143f88e93002900fe00c8003012e07544c040198e1e289c28c96c52dba025c04a809d017e17c406880b10c2e18cc31c96592c8a0bcc178803f002e073408e90c911d2148c8228d7f20c21ba400c8be100ce3b1a01fc42f029200fa058c70f01a24b04b6e88d1017e027451385190146025c467852d0252150c05880cb020205343cd4129812e02fc468852d0e1e0344467809d2dba073c4fe81290195040647486eb0ce9032e30688f71186095c06540d18e1e17c446880bf013a289c28c809704fa034408e852d020204a61ce8714823b4fdc30b86330c720bdc214947109d5040604e870f144e034400b81cf0be25b74b628095023a234405f81790a3214b44fe839d204a358c814841f01aa123c3e5873129a2379c92880c081a31c3c04e8a2711a209f49fb85f101461b9405f853909fe00fc29680d10e1e289c28c963681a30dc4b488375073a28aa05fc8f3013a1c3c51385192d8a5b7404b8095017e034421b85f111a208b408e827d13ea2cc45e793f70112125c3e090a30f621f642cb8f170c76518c6a940d1817e1c3cb629413163902fe38796c515b2025c38796dd0be202fc4f7409d812e1c3c51385190492059cb6296dd012a17c404e80d102025c6449e898b2d6e26044c280892606428c3df87c70b2e1fc43bd8633237658fcb1e861712a5040604b870f2d8a289c28c82492dba17c404e80d10d8e0e140ab8129025e50540988acd02022642098c0bf2bbe2502097c09702ae1fec38d917d10aa43fa094c52b0fe645fc28840d1915a034429581290c7a056c28841298a560b9204ec70f144e146412496c52dba02744568901121607d4490409d8e1e5b745138519012e09242f896c5012a08b404e8a0f13fe252c4fa95ef215e2754401861722d6460a04ec0970e1e289c28c82490e1617c4b6286c7013a2c74566899d04ae0e0c96d92d70f322d2c38d8101ad2e1854b1a843308fa1bf204ec0bf043a2cc204bc70f012e17c404a809d144e1464124897702ce186409794ba812f040404e80950e1e0b7457580050252025c0204129825224c2002c2dd0e1e1b1c00240978d3617c438783770286025c4f4892b2ca604c4535414386ee17c438788dd13b6259c0e285c3145204c630b887d026e18e204bc9e7066e1a6cb2993d31002165c31986110c2e29b2002d11b0a36) (ReplayFast.packedGroup 6 0x19476281030002057c1c28128800301940b38087185a3ab41d083fd00023b1a09ecaeb105602944c241138dda0ad40b38035073e01540898aeb0b8e3aa2089c03502ce1bb415a839f00aa044c979883d1d5200347f4906f02a60524bac918d1459044e0328ea8820f04bc579897f0cf24bcc41e8107159242bc582410791e604bc57992f310921c74423875312fe07141b7809707f628fc08983b105c2185cb6c8ad9020e41b2089c12f11e64bcc423875306de25fc0e2809707f628fc132837f02b205440b8410782aa2c12080c0c50e1103d6464936b118d030e31d82e101860eca065c6510e1a5064924800f0069030eb8387a0816f05241ab80ca815b00648ad409d80324312040c15b0069016eaf5823d03b100d609c802d91c200d434d802d2bca239201ac06d11e600b433c803511c248849cb88e9115a239410488ea805b00d4016805b185201b638688f280b723841c2869b0cf221042d7860525ba155405988ee806b00d4a0c88e900b600b401a870d008203e45f78597250a194430994350c1e0e6c47788eb039a062c24c854311ca13d4290860680b700d402d941911d1016e01a870d119e00b413788e1250a020442c806d11dd00d647988e1216e233a016c09d118217ac0618179010e23840a4802d056a23cc1c286910c9218b46b3884f01ea016c34d88e508c21bd49b687e311b24a0437e85d1090e02dc22280371ffe37646ad803501224df41fc80ad1fe503d615a8fe88187238445680c3119a54fc46440c3915a23848cc8d67109e23cca9f86492ae244ec4748911016624b202dc6990cce195c47088f30d220dfc0a4802d11820e741cf85eb0c92185c23088e511b256749b6928100b6121c37b81e5006a02440b6858d0b2501a68468845108620f43bc878d213e01a49ef40b99b7a213c9b291792115020e0e78083033a052cb0e814281070734365825f267a02e41b6407b8736194202bc30d061608341dd83c6807311e407a808320ad006638686a902ea04f409c86a70e1a19441ca83970d5205d409e86c90dfe015c00c803901b2111c2a28543258a01ec020835b0202040cb9385250226022408340578ca20e5c38686a902ea04f42a183950d4e015c32883970d521c340ba8543258a01041ad8bb301b1015eb3f80c300ae1be20bac651072e1bfc38686a72a0a5634434848c8287116427882a6821f0224087407b8e1a459c354870d02ea0e5c0d186c90dfe1a9c0a189e50bea01ec08f906b1bda2b720d5d675217618d20d1c6c90d521a9c38681750dfe0e5c0a189e5003317d4a1a8269003105d638681430d52199c28a8697034605d40d589d1128649cc50141ab8e1a1aa494a8341042e3f020d1c975070e28d20bac175246e0db20a1c6a903461c349248975028623a451a8679038a0fea0d1c70d22cd06760658040824b48cc17191c4817f1b2c2f987e7024902ce05f80b2832b13d41a2406984ae17ac034911e818b031494a41919cbe472472b418f8b921774151814882ff3b1c0c78e6e808f0c94023417d9c1606746cc417ba9ee088487c85a303cd05d6132929682df10a4a7c409b8c5218bc04d40018002094a0b6c00102fd0196000806482d300042d3415f80025b520adc00102dd0566000967a829b000494e414b8002589a0a4c00106f5050e0008afa827300044784137800228f2098c00115c904be0008b10825300044c6411d80022d22089c00116b5043e0008ad6820f000450d41038002147a080cd130202060411c41019a3a05ec69240f980020de207ac4210846411a074c0010a3e13ec00b40cfa0b2033c6f940db8d521c34869407388b201cc46940d9800225f206bcec7056a3b02068c001136a2bac41089b2819700041be40b1801a3332055c001150502460008097015613ec05882b5002e145c40380870082070c41e837d136241bc66c80cb012223ac46788ef0a4e14ac89d88e501d222b2048c807108e1d4c41e906f1362024489d837f07164cdc4b78ad1145e20840908aca812328ec5808ad50a5641b4048897a8197025c119917711de022456a40b1812e02ac2f580b101961fbc302860b11de5a5447240cb8002025c05580b10196127c27d85eb0006041c08280d110421c7c8058cfd25ea45dc1bd80b9065628ec90e8ae281a31fbc3028174819702ac07c897710421c7c4b891772d2a25ea058c001012e02ac24f84fb0bd602c406580d1104220ac36a852b12e225b441e969520de25ec350913b24ce0dfc4a7862304ca05b4b1340d18bd625dc29985770cf24742065c097015602c427d8003019611b42938649111e2b0434d9267146e587400387088197025c05584fb093e032c56f85770d4218149338a77146e487456040cb812e02ac27d80b10006028c92f83c90bd620ac36a884510121f0c98180cb15962aec1ee8cd9042a488c57140cb812e02ac27d80b10006028c92f83c90bd61b5442287c3260620ac08380972ad21a6c55c854124ce0254b978a2e816313ec04b85eb0dda23ac293852b11ca22b433c88072d2a55a442288ef11c6150412a86cf028a0254467972f03e102ae00086ed0156049c0b785548157000437680ab11d205bc07c89748157000435186ed100e04e441e906f0dea23ac0b7974a812f000405589ef13da02c406580970c0a182c4f589e1017e03444f240bf84e6))) (q (q (ReplayFast.packedGroup 6 0x3e12f86cb2b560dbc876824d0bea01a4b309545252200ec00782c300ca047c1e7804f0032007c63c969c80cb097c1b783d721d9003e12685f506de01a4948803b056a55140ff806504be43b4ad586cb0362058408083c5029e58dc05e800f030501a612695ab0c6218a417780190202022cb1b401984be0dbc8768019074501961b780c510d201c202cc5f50d9630a408a4055831206ec000402d953e1012013c07701ee37d40cd8e68800b13ec92f887901461e52000c00112ba00140568026800b25fc34d800501b219e4369961f10861ff49dc859702e6253a002c055000a00b406c8097100e20f483786e100b225c4032972912ed0196016897e80b3036440388430ffa1b84b898597260225d44bf802701b225dc36586792ca65c444a7896f04ca0f2a02ac00112b900b604b80270002036433c80550ca20dfc1ca802d1299015604b8651066e0364013867906fe0e54092894e805b029409240018002009e016896c800302b445680550612009c000900b00b213ec09492a10c2a0414b2e4059a0161154236812701b24c8c42187fd201619e4020887710ea26f434f80650a82016427a833b0d71019629e900509a21f3202ccfff0a823bf427a81c70392285ca05405586de22b4000897f01220362000c0d9000225fa013c055005a036401382b5010e5064032898e804f016402a80d9002e03a427d80270225016602a80d9283214ec020836f00b202444bf40598a7603640208055283202cc0834055805a036415a8055130e2624043936b131e016455c85e9062e46b403d897080b300b406c936b131e1b2428b898525e620f43f891c712e20ff403d405581b20ad402086cb06de025c403883d0fe2015428b802716c225dc4b88455239e034202ac0d9012e201c42387530bd60ad423581c3115a4cdc06c8995159e46b49b58971013a2672016c08900d20d2c06c895d05fa00b402a897f0d2219dc05c865512ea1a84059897b093e09cc4b8852712ed00b61a5802d01b625d2016c08912ba219443380d9005a25c4328837f12ee0d44165402d805a016404b408980d200b404b80d901121b4c41e87f112ee02ac4ba91c700b225c2055c0890696036a044c08902260362044c02d012e0224456908f01b225bc83e883d0fe2427c4bb882b015625fa044c08901b208ac8e9883d0fe2427c055c977115a055c1a7837f0ca102264bf80d901de25da034c67901b100b6016870d00d100b606c802d12e219244bf402d81b2201c41e909f04de0d2c4bf83850f4605440168149010e1f8c15a957f011101a6137834b010d00164bd8097062602fc002870d01b2423442187fd0d3a5c4c2cb9245107a427c0558069224e25b2034c0d9131e01a44e440ab81560362034c71900d102fe34e80d9012e423441e906f017e25c405689772e5225fa05fc6150d96036404b908d10861ff434e97130b2e0cdc41784f5248a212438e8313017e0d0438481c30766030c17082b50c6e4224a8f8fbb0bde084c995811b132d02ae059812c80bb01742f7860f007a51dc2b740a5814a1c3402080ad01f102960559585048e1cfc2ce80a5106d04de34b8a3f119e04dc0bc8001026e024437688cf000604dc0bc86cb04be03fc2fa824d2b560dbc15a8161036207ec1e2815b017a000207fd2950e4d019ea1492a5062213ba02cc09d00cd012e02c804a8033006407f412d8e1a04b203dc09d00f5031e18780c680df065c547405d80ba01ba050c66b0141003e007815a82bf03541314155886e10e45a5415386120cca0a1c3e50ad50276386809c827b050c0708458821f043c04b412b81c615ea094d2d503dd044e059897e8113356c3928089132903be41588ac8167000445640778256394200ac077228d0006376800102b625dc9b589748003000400a86790da6212438e88430ffa1a6c05986b90d6e13d42cb80ef075e070c38440ef8cf21b4c421884b0d820dfcba5882112e6253c4b8849704ca4c044bd90db05f602fc1b6881d12dd02ce00080150cf21b4c41e906f10961cfc184897712e6253c410826512e202cc1bf836d02a25ccc05f896e816744ec059897a802b19e4369883d20de212c34d80152276445430580ef146202cc51d40ef800658745b993b52c6e1c2200ac0030dda1a6c33c932310861ff400a80a72c3a2dcc0b181290d6e044c2cb80ef160104a6001961d02a24c8c42387532c010056001837f2646210c3fe87d9108a204c1c4830901461a6c33c8821002a2424518928f092e1bbc09480b31476185409e8b752bea1f7c27a83e90bbe1c242438f8106d904f62cb86b30b3212b4baf8a388253028c33c86b90d6e13d42cb93011476490451c80130e12080c04a8652802b000c99188470ea6210c3fe86792c3a2dcc0a881630252580435b859701de2b8c577959d2e660052094c0032c3a054499188470ea6210c3fe86792c02044e001961d02c62dcc35c86b7248213d42cb821f04fe044c27581a50e11044e05194d929dd0006000812902262084415884b145a04f41bf8121157504f633c86d3107a41bc425882b145a208489d8ac5232e2aea089c00102521a6c57592f3107a41bc342913b222a182c08941298dda056a089cadf01662c02000c0350226000409e8087025202941738ac082530194415897680cb212c6148a2c8003044c0b380350dda) (ReplayFast.packedGroup 6 0xc940058021004a016c36580c505f2093c009806b0a7a13ec26d93d719a216c46fb905f1d8a410ca88406b801a051403081cf0016008401280030626028c01e832d063e0c9402d86cb018a02841ab813705f2093c03581ad1b46004c114805f0d56132c0bc84eb04420014699841d276a008c07581e900da328408b922f0e821cdc03894d101aa37ba038cd231a1e35e40378d6e80db381c6c58e5f03225442035c0610d32000c192831f007a070c05181c102b251c407882d10bbe21e489f83c90b6216fc0538097048604749338b4a80b705241ce845b00ce09bc17a8cc51bc63ef46b08f611e7603c420780c91eaa409a012c05b0005008615c8dbb2d1a42f485d918d02b1002e0018325063e0cb40a28061014200f40e1800d01463d14035810d0d56002c0a4956d026e01b40ac837f00e259d411282270026017c012802107c20014085407180e2350c04b914b021d01c604b807104ea343c1568d3a80e336ac1568f2c80db0d64b638c3e8017000c189817904de03141369663073a116cb638f3b1bc63e4461f80cd001501ae365818e8033121c30a801880d33afc74d86b31d91019e1ce845b0029019627d849f153d0186358815a80bb00340dc405bac3a05a201ac13900c2017401a805b001203d2030c26f00ba016c47588e9012250ec473405d91d600d4004805b012e17ac02e869b0daa20f4837964b2e52233c1c9812111c9017602d869b006a002404b805b000214ac4fd975080b700f44794059adea0164073805b0612081c876405b90d20164328808100b614f4020405b90d206940e680e7269a13ac10294f72a7a02840db8f8c80b3039c0d494ba80ab02947da404f8c6240347da853d0d664012021c24b291d00f606580ad0063059c007402b9a62025a00ac055002a003c0e0853909d6073429d817909963ab472a9029008600c4076813504ce1cec255853b204a14e4814945b008254d41968fc1008a3cf42149607005608d4a5c8010803301741104015a056005400081c100aa070c328801902b600d40418ee3017604dc375800900da170c04b4019802a00040e08019001a00d200cc055002a00040e080df0012433c0a585cd0baa09ac13280c12b8602a402a80150002070406f81cd0182025401e822908da2954275934d06ce05342538105065a0c94a6c87851f7a39446b09021202e04cc0188700802b05e4007c05900320164000804f002a064c0cb800f00b63f2c09f8d8e80b701640278001002a06640cb8de7001e5634a8281d300b2000402780150326065c1cf805b1b1d005696a801480b702d4a82813f1f964cc495783a3004203ec07e82652d3a00241b582230d5602da00ac059000200540bf404f81ae4b5402c804f02fa000202cd62f001d013e007962f0033000496a8015856a016a007c00125aa1c2470c85371cfd0026007801500061a5c00c81dd0012016200cc0190012463200cc061002a1a5c004800f00060d0402780b500ca077405d801880cb00240078059868202940358fc0809f005434b800f000600241a080a5009e016409b81dd00ce3f0202cc061002a1a5c004800f00060d04b3280199dc601641778617003101662a184ff0a020bac5f8404f80c2005434b800f000600241a080a504be069c99e836d009e077405d8ee3269a14f429c8fe0809f018400a8697001e000c0048341014a3f042fa80c70a7a4d3477140158012003c1a080a500c2097c365800100ca005402780df00d20164035c2b51f7901a605283410002013c1618199033e37fc7c0859f07fa0214b53857502e6168487b401584be018400780a5068200240328001016a01a40cc818d002a39c2034c25f00c2003c05283410012019405a80011dd20604748938f0e110196000806500d201acade8dc480d706840c68d9c80d3001cb7992ae80cb05040d0819f1b0d013e0c3818d053900260078341014a227c0328001001258bc027853480130194000800f113e0d0405280612a765bd40a2800900d201b4a8b4065801e0d040528061069605e40018393026e019403b81c30352051408480eb00d6000c05287d100d901ae74d8dd100d601c203bc065072604dc0078003113e0dfc0dc942100ce150a032c393026e003c001811106fe0d04052826f036606bc032889f1d363904779854328a64cfc25d84bf1aa60bb4a62407182ba1d2439b806f1fad01a629588ea80cf003c46c80a500cb01b430687090cfe0652030c061056a003c1a080a51fbd01860078341014a3f8a027c35b0d960b0c0a1403b9ee240c41588df8803f1c240d380dc8033003c00182b5014a0d041e7801914aa00ecb90801f2222046405781a70e1202342808ee31de1007e001801e8077097c0ed9159003f07747de4019801e0d0405280030032047c15a825f003e598c01d811916e613bca65403ba4b603fc0ee8f75183a580ca30401f8682029414c951b08ca046c471401984be598400c801f06d2019cb378060803f097cb3095450d960f3c2cb82b5003e076c038870909ea00ec161881e80770dfc0078003072604dc12388f30d3658cc42887fd0d75007e12f96612a8a17d41e7824b001e082cadb801f06d6048c83d94c52d3a207cba08136803f17d4aa283cf0496003c10595b70ad2007c1c981b3026e44d4ba0401f84be59842fa86cb058644d440f40198682)) (q (ReplayFast.packedGroup 5 0x102008c4cb204a3d947e080151ac600cc117947119ae00a406a84ab0aca40a2001c00d0016003c15a80610996000c0518179007a006c00b8011073a116c0339471016a130c6f39019204a332c756804105661e0c168901e8023002c007801b002e073c15a806127ee000c0628b1b0016006c00b800f000603140a581ad063606bc184836b065a011c03082b527ee02841ab86ab001a04dc36581cf0996028c0bc801100420be46c28229049e5c5c009821302ee34cc20e8103095601a400e80251cb6398c68f8e671c82008c09d815e804b009462e80ed019e48ba011ce6308ea363a00ed06318ba39ba008c00b002e003c18d81cf001a018415a93f70142132c0bc863b089259d421490c9005a43e411480231a664ed42558d8500223ae471384af01a6009417f87e50039009609981351fb9007617f83b5235d006e006800b001e018415a80030a72159c66b80e9003606e400e86cb001201041e585cf254e0cb406080e1053e018c015401d8016003c29c8cd70376003401e839c801b002c15a8c29001e000cb0e8086801700340a2803d004a056c05080030016038c017812b24ea532c04f809909f6001405e80c5003a01d429f817b035a13a48c686610402116c04d803f187e28c2017c00d028a00f4012815b0142000c00580e3005e14f401c85db0ba6110421f8443028e00dc0288005018a51c4275806702de05ca01cc00d005e14f42258145007a00940ad80a10006028c0bc800b01c601e40248105009612842298053007255a4a4e80bd035a052c0ac804308b60bdc1aa40439fce3fac6e98fe51d3a107c1b295108073038c00180a30942014c225815b02f2031404982f500ae128caa782190086086c033839d08b6316c05a90f9007e00e475490212a22378a024c00d004a00f40ad80030016038c0a2947125a6061406283f500cd00be0068025007a056c001800b01c6051429f804d07b213ec30b947125a603140334025801a2dc4005400d801a000496a80b0801b1c2401e815b09f651c402e400b8016003c00680028017003c001800b2afe0514232846900c2073c2ed85df0ba6110422180a1009a083401b853d0d5643e4275947105d2114c0fc81e300860904b76400b801e000c005800dac820c7cb10800d014606e4078870880170034001831302f2051403081cf0996002c658802501ca356c6ec900b1f1200bc1949359068e435c79b82292e820122017cea31bb205e47da95671fd206b4725813326921d0439b806f1ffd0096001806100160514a318025009e14fa012c0a309f613fc01793d9056d002e0e78061007a0514006800301460c4c0bc832d063e) (q (ReplayFast.packedGroup 4 0x51408593bd0002003c001800700c2073c05e80050c2a408c00c400f801a00040018145277a5bd418480f30216001c15a80110bbe43b419680610a2e003cb4d96ff2e5e06ac2984011800603cc0a2810b0a2e000c0a293bd0dfa003e0e180032dea00040068697001e52d4003806109d60fa4079814502165a6c25a83570d324ef494a8011000605440b8875510921d2c00993230261004e3f0906f001a149c3059115014e185c13282df042215fc58040118386000c0a88097160a05540b8874b0eaa1fc442485130c8648cc097400f800652d4b7a800d0002001c03084eb028a073c15a93bd252a003ca31801105ee10a48344011801a04dcaea803a801f0034001808f048a007c09b4001800605149de80f30216001c43495052b1a00f495e8165224a01fc37e806508aa000415a91d48003000c0a28007277a009c000400d807a0034001803103fa0182006c003001605149de953d01e6001c018815b19924eac0b581a9039e13ac8a8807f00fa1bf4032816f111e017c9ac82b50d8a011422d861705bd002e0058017296a000a005c003001601840fe85408017000c079932d25aa36940004003801600f415a800f00c24fdc006800300e611640ef94630026005422d8010802b1164153824f00125a1c09e80e70379004e01e839d06b2) (ReplayFast.packedGroup 2 0x6a002c00686cb000600040d4835b06c20d8cad3803d0746001400480070146054c0798145021658bc0da881f18f20fcc3c0400980120032003c003000206a400695a706b6067429d8054800b0034001800106b60162000c00301e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31866 : (runProg 6 (evenMask 217) (s31866,get4 s31866 0) p31866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h60 h64 h74 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s31866 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R (R (R Z7756 u30 30) u104 104) u111 111),(R u1 Z5 1)⟩,⟨Z903,Z5138,Z903,Z903⟩,⟨Z1805,(R Z6210 u104 104),Z1805,Z1805⟩,⟨(R u117 Z2789 117),(R Z7178 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z225,(R (R (R Z4340 u27 27) u91 91) u109 109),Z225,Z225⟩,⟨Z1103,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1103,Z1103⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6490 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2951 57),(R Z7316 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4825 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2275 112),(R (R Z6698 u46 46) u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3258 u111 111),(R Z7451 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z709,Z4967,Z709,Z709⟩,⟨(R u32 Z1555 32),Z5745,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2645,Z6901,Z2645,Z2645⟩,⟨Z3545,(R Z7644 u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R (R Z7783 u46 46) u104 104),(R u65 Z31 65)⟩,⟨Z966,Z5192,Z966,Z966⟩,⟨(R u4 Z1837 4),Z6274,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2847 117),Z7220,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,Z4587,Z281,Z281⟩,⟨Z1124,Z5367,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z6538 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),(R Z7357 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z526,(R Z4867 u78 78),Z526,Z526⟩,⟨(R u74 Z1322 74),Z5533,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2412,Z6764,Z2412,Z2412⟩,⟨Z3351,(R Z7479 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z725,Z5003,Z725,Z725⟩,⟨(R Z1603 u96 96),Z5809,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u120 Z2693 120),Z6937,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3615,(R (R Z7675 u104 104) u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,(R Z7811 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z5223,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z6326 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2916 57),(R Z7247 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z330,(R (R (R Z4753 u27 27) u78 78) u91 91),Z330,Z330⟩,⟨Z1161,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1161,Z1161⟩,⟨(R u74 Z2178 74),(R (R Z6568 u30 30) u64 64),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7392 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4911,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5586,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6823 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3427,(R Z7557 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z757 u111 111),(R Z5031 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1698 65),(R Z6006 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),(R Z6981 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3674,(R Z7704 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z4009 u78 78),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1059 117),Z5276,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,Z6406,Z1970,Z1970⟩,⟨(R u121 Z2935 121),(R (R Z7280 u104 104) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R (R Z5458 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2224,(R Z6642 u111 111),Z2224,Z2224⟩,⟨Z3204,(R Z7430 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z637,Z4940,Z637,Z637⟩,⟨Z1485,Z5700,Z1485,Z1485⟩,⟨Z2581,(R Z6852 u46 46),Z2581,Z2581⟩,⟨Z3488,(R Z7601 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5091 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u66 66),Z6070,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u117 Z2752 117),(R Z7003 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3716,(R (R Z7729 u46 46) u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R (R Z7762 u30 30) u64 64),(R u1 Z12 1)⟩,⟨(R Z913 u66 66),Z5147,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1815,(R Z6224 u111 111),Z1815,Z1815⟩,⟨(R u53 Z2819 53),(R Z7185 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z248,(R (R Z4363 u27 27) u91 91),Z248,Z248⟩,⟨Z1108,Z5329,Z1108,Z1108⟩,⟨(R Z2029 u111 111),Z6498,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2955 57),(R Z7333 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4847 u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z5497 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2308,Z6720,Z2308,Z2308⟩,⟨(R u120 Z3292 120),(R Z7460 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z713,(R Z4971 u109 109),Z713,Z713⟩,⟨(R u32 Z1562 32),Z5759,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,(R Z6907 u30 30),Z2649,Z2649⟩,⟨Z3563,(R (R Z7648 u30 30) u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3841,(R Z7790 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z5200 u109 109),Z970,Z970⟩,⟨(R u68 Z1854 68),Z6286,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2894 120),(R Z7228 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z303,(R Z4645 u109 109),Z303,Z303⟩,⟨Z1129,Z5381,Z1129,Z1129⟩,⟨(R Z2131 u109 109),(R Z6549 u30 30),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3037 121),(R Z7366 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4875 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u74 Z1328 74),Z5541,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2416,(R Z6783 u30 30),Z2416,Z2416⟩,⟨Z3357,(R (R Z7485 u46 46) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z734,Z5011,Z734,Z734⟩,⟨(R u32 Z1614 32),(R Z5830 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 Z2704 120),(R Z6945 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3633,(R (R Z7686 u64 64) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R (R Z7819 u46 46) u104 104),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z5233,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u109 109),(R Z6338 u111 111),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2920 57),(R Z7252 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4760 u78 78) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,(R (R Z5430 u27 27) u91 91),Z1165,Z1165⟩,⟨Z2183,(R Z6598 u64 64),Z2183,Z2183⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4919,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5661,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R Z2506 u104 104) 112),Z6831,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3446,(R Z7574 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z772 32),Z5046,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1712,(R Z6018 u111 111),Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R Z6986 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,(R Z7712 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4064 u27 27) u91 91),(R (R Z7852 u64 64) u111 111),(R u1 Z181 1)⟩,⟨(R u117 Z1067 117),Z5284,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u104 104),(R Z6434 u46 46),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2939 121),(R (R Z7287 u46 46) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1205 u56 56),(R (R Z5464 u27 27) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2236 u111 111),(R (R Z6658 u46 46) u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3208,Z7435,Z3208,Z3208⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4950,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1497,(R Z5709 u109 109),Z1497,Z1497⟩,⟨Z2601,Z6861,Z2601,Z2601⟩,⟨Z3496,(R (R Z7619 u46 46) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z873,(R (R Z5096 u27 27) u91 91),Z873,Z873⟩,⟨Z1765,(R Z6090 u111 111),Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R Z7015 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3726,(R (R Z7737 u30 30) u46 46),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R (R Z7766 u30 30) u111 111),(R u1 Z16 1)⟩,⟨Z917,(R Z5157 u109 109),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6236,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7192 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z257,(R (R Z4368 u27 27) u91 91),Z257,Z257⟩,⟨Z1115,Z5352,Z1115,Z1115⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6518 u46 46),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2979 121),Z7344,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R Z4851 u78 78) u109 109),(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R u74 (R Z492 u66 66) 74) u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5508 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),Z6748,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,(R Z7465 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z717,Z4991,Z717,Z717⟩,⟨Z1573,(R Z5767 u109 109),Z1573,Z1573⟩,⟨Z2661,Z6917,Z2661,Z2661⟩,⟨Z3589,(R Z7656 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3860,(R (R Z7795 u64 64) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5211 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1865 u104 104),Z6298,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2903 120),(R Z7238 u30 30),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z316,(R Z4739 u78 78),Z316,Z316⟩,⟨Z1146,(R Z5395 u109 109),Z1146,Z1146⟩,⟨(R (R Z2161 u10 10) u46 46),(R (R Z6556 u30 30) u46 46),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u60 Z3062 60),(R Z7379 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4882 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u74 Z1334 74),Z5550,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2420,(R Z6792 u64 64),Z2420,Z2420⟩,⟨Z3382,(R Z7508 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z743,Z5016,Z743,Z743⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5970,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2722 53),Z6966,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R (R Z7691 u30 30) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R (R Z7827 u46 46) u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z5256,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),Z6354,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2927 57),(R Z7261 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4773 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1174,Z1174⟩,⟨Z2196,Z6610,Z2196,Z2196⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7407 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z599,Z4923,Z599,Z599⟩,⟨(R Z1471 u30 30),Z5671,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6836 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3455,Z7579,Z3455,Z3455⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5064,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u117 Z2743 117),(R Z6991 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3692,(R Z7718 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4113,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1077,(R Z5291 u109 109),Z1077,Z1077⟩,⟨Z1984,(R Z6453 u30 30),Z1984,Z1984⟩,⟨(R u121 Z2943 121),Z7296,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u120 Z1215 120),(R (R Z5471 u27 27) u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2240 u111 111),(R Z6673 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7441 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z4955 u27 27) u91 91),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1533,Z5719,Z1533,Z1533⟩,⟨Z2610,(R (R Z6871 u104 104) u111 111),Z2610,Z2610⟩,⟨Z3503,(R (R Z7631 u64 64) u111 111),Z3503,Z3503⟩⟩,⟨⟨Z885,Z5104,Z885,Z885⟩,⟨Z1789,Z6170,Z1789,Z1789⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7026 u64 64) u104 104),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3733,(R Z7743 u30 30),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R Z7775 u64 64),(R u65 Z25 65)⟩,⟨Z944,(R Z5167 u109 109),Z944,Z944⟩,⟨(R u4 Z1831 4),(R Z6254 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),(R Z7201 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4483 u109 109),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1119,Z5362,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z6530 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7350 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R Z517 u27 27),(R Z4859 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1313 u10 10) u30 30),Z5526,(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨(R u112 Z2386 112),Z6755,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R Z7474 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z721,Z4997,Z721,Z721⟩,⟨Z1599,(R Z5790 u109 109),Z1599,Z1599⟩,⟨(R u60 Z2668 60),(R Z6931 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3595,(R Z7666 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,Z7801,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5216 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z6310 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7242 u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z323,(R Z4745 u78 78),Z323,Z323⟩,⟨Z1156,(R (R Z5419 u27 27) u91 91),Z1156,Z1156⟩,⟨Z2173,(R Z6561 u30 30),Z2173,Z2173⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7387 u64 64) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4903 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u60 Z1409 60),(R Z5560 u109 109),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u112 Z2493 112),Z6807,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3390,(R (R Z7530 u30 30) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z753 u111 111),Z5023,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1666 1),(R Z5990 u30 30),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2728 53),(R Z6972 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,(R (R Z7696 u30 30) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R Z7836 u64 64) u104 104),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z5260 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R Z6386 u46 46),Z1957,Z1957⟩,⟨(R u121 Z2931 121),(R Z7269 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,(R (R Z5453 u27 27) u91 91),Z1178,Z1178⟩,⟨Z2212,(R Z6626 u64 64),Z2212,Z2212⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7419 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z612,(R Z4929 u109 109),Z612,Z612⟩,⟨Z1475,(R Z5681 u109 109),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6843 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z7592 u30 30),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z819 1),Z5078,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1749,Z6058,Z1749,Z1749⟩,⟨(R u117 Z2748 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3710,(R Z7723 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4143,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1098 u30 30),Z5312,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1998,(R Z6470 u104 104),Z1998,Z1998⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7301 u104 104),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4816 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),(R (R Z5476 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2264 u48 48),(R Z6686 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3237,(R (R Z7447 u30 30) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z705,(R (R Z4960 u27 27) u91 91),Z705,Z705⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5726 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2634,(R (R Z6878 u46 46) u111 111),Z2634,Z2634⟩,⟨Z3531,(R Z7640 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z892,Z5129,Z892,Z892⟩,⟨Z1797,(R Z6193 u30 30),Z1797,Z1797⟩,⟨(R u117 Z2785 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3739,(R (R Z7751 u30 30) u111 111),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R (R (R Z7758 u30 30) u64 64) u104 104),(R u1 Z7 1)⟩,⟨Z905,Z5139,Z905,Z905⟩,⟨Z1808,Z6214,Z1808,Z1808⟩,⟨Z2806,Z7179,Z2806,Z2806⟩⟩,⟨⟨Z228,(R (R Z4349 u27 27) u91 91),Z228,Z228⟩,⟨Z1104,(R (R Z5325 u27 27) u91 91),Z1104,Z1104⟩,⟨(R Z2026 u104 104),(R Z6492 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2952 57),Z7321,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4838 u78 78),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u57 Z1253 57),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2279 112),(R (R Z6706 u64 64) u111 111),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3260 u111 111),(R (R Z7452 u30 30) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z710,Z4968,Z710,Z710⟩,⟨(R u32 Z1556 32),Z5746,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2646,Z6902,Z2646,Z2646⟩,⟨Z3547,(R Z7645 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R (R Z7784 u104 104) u111 111),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R Z5193 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6278 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2848 117),(R Z7223 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z291,Z4599,Z291,Z291⟩,⟨Z1125,Z5372,Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R Z6541 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),(R (R Z7358 u30 30) u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z532,(R (R Z4868 u78 78) u109 109),Z532,Z532⟩,⟨Z1325,(R Z5534 u109 109),Z1325,Z1325⟩,⟨Z2413,(R Z6775 u46 46),Z2413,Z2413⟩,⟨Z3352,(R Z7480 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z728,(R Z5004 u109 109),Z728,Z728⟩,⟨(R (R Z1604 u91 91) u96 96),Z5816,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2696,(R Z6940 u104 104),Z2696,Z2696⟩,⟨Z3619,(R (R Z7677 u64 64) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,(R (R Z7814 u46 46) u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z5225,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6330,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),(R Z7248 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z332,(R Z4757 u78 78),Z332,Z332⟩,⟨Z1162,(R (R Z5425 u27 27) u91 91),Z1162,Z1162⟩,⟨(R u74 Z2180 74),(R Z6585 u46 46),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7393 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4912,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5653,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6825 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3428,(R (R Z7563 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z5034 u109 109),Z758,Z758⟩,⟨(R u65 Z1700 65),Z6010,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z6982 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3675,Z7707,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,(R Z4011 u78 78),(R (R Z7847 u64 64) u111 111),Z175⟩,⟨(R u117 Z1062 117),(R Z5277 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u104 104),(R Z6409 u30 30),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2936 121),(R (R Z7282 u64 64) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1184 32),(R (R Z5459 u27 27) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨Z3205,(R Z7431 u111 111),Z3205,Z3205⟩⟩,⟨⟨Z639,Z4941,Z639,Z639⟩,⟨Z1487,Z5701,Z1487,Z1487⟩,⟨Z2582,(R Z6855 u64 64),Z2582,Z2582⟩,⟨Z3489,(R Z7602 u111 111),Z3489,Z3489⟩⟩,⟨⟨Z859,(R (R Z5092 u27 27) u91 91),Z859,Z859⟩,⟨(R Z1762 u66 66),(R Z6078 u104 104),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u53 Z2758 53),(R Z7005 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3719,(R (R Z7731 u64 64) u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u1 Z13 1)⟩,⟨(R Z914 u66 66),Z5148,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1816,Z6226,Z1816,Z1816⟩,⟨(R u53 Z2820 53),(R Z7187 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z249,(R (R Z4364 u27 27) u91 91),Z249,Z249⟩,⟨Z1110,Z5331,Z1110,Z1110⟩,⟨(R Z2052 u48 48),Z6506,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2956 57),(R Z7339 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),(R Z4848 u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5498 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z6721 u30 30),Z2310,Z2310⟩,⟨(R u112 Z3293 112),(R Z7462 u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z714,Z4973,Z714,Z714⟩,⟨(R u32 Z1563 32),Z5760,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2658,(R Z6913 u46 46),Z2658,Z2658⟩,⟨Z3564,(R (R Z7649 u30 30) u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R (R Z7791 u46 46) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z5207,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z6290 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2896 120),(R Z7234 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z306,(R Z4647 u109 109),Z306,Z306⟩,⟨Z1134,(R Z5382 u109 109),Z1134,Z1134⟩,⟨Z2136,(R Z6550 u30 30),Z2136,Z2136⟩,⟨(R u121 Z3039 121),(R Z7367 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4877 u78 78) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u74 Z1330 74),Z5542,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2417,(R Z6787 u104 104),Z2417,Z2417⟩,⟨Z3359,(R (R Z7487 u64 64) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z736,Z5012,Z736,Z736⟩,⟨(R u32 Z1623 32),(R Z5831 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u120 Z2705 120),(R Z6955 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3635,(R Z7687 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R Z7821 u104 104),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z5234,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6342,Z1924,Z1924⟩,⟨(R u57 Z2921 57),(R (R Z7253 u30 30) u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4766 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1167,(R (R Z5443 u27 27) u91 91),Z1167,Z1167⟩,⟨Z2189,(R Z6600 u64 64),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7398,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4920,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6833 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3451,(R Z7575 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R Z780 u48 48),Z5049,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1718,Z6022,Z1718,Z1718⟩,⟨(R u117 Z2740 117),Z6987,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3689,Z7713,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4081,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5286 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u104 104),Z6442,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2940 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z387,Z387⟩,⟨Z1209,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1209,Z1209⟩,⟨(R Z2237 u111 111),(R (R Z6662 u104 104) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3209,(R Z7438 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4951,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1498,Z5715,Z1498,Z1498⟩,⟨Z2602,(R Z6862 u64 64),Z2602,Z2602⟩,⟨Z3498,(R (R Z7622 u64 64) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z877,(R (R Z5097 u27 27) u91 91),Z877,Z877⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R Z7018 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3727,(R (R Z7738 u30 30) u111 111),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),Z5163,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),Z6246,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7193,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z264,Z4377,Z264,Z264⟩,⟨Z1116,Z5354,Z1116,Z1116⟩,⟨Z2083,(R Z6520 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2980 121),(R Z7347 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z493,(R Z4853 u78 78),Z493,Z493⟩,⟨Z1288,Z5521,Z1288,Z1288⟩,⟨(R Z2320 u46 46),Z6749,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,Z7466,Z3319,Z3319⟩⟩,⟨⟨Z718,Z4993,Z718,Z718⟩,⟨Z1593,Z5778,Z1593,Z1593⟩,⟨Z2662,Z6923,Z2662,Z2662⟩,⟨Z3591,(R Z7657 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R Z7796 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5212 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7239,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z317,(R Z4740 u78 78),Z317,Z317⟩,⟨Z1151,(R Z5396 u109 109),Z1151,Z1151⟩,⟨(R u74 Z2166 74),(R (R Z6557 u30 30) u111 111),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u60 Z3072 60),(R Z7380 u111 111),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4893 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R Z5551 u109 109),Z1336,Z1336⟩,⟨Z2421,Z6798,Z2421,Z2421⟩,⟨Z3384,(R Z7512 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z745,Z5019,Z745,Z745⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5974,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R Z6967 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7692 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R (R Z7831 u64 64) u111 111),(R u68 Z163 68)⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7262 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4775 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1175,(R (R Z5448 u27 27) u91 91),Z1175,Z1175⟩,⟨Z2198,(R Z6614 u46 46),Z2198,Z2198⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7410 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z602,Z4926,Z602,Z602⟩,⟨(R Z1472 u30 30),(R Z5672 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,(R Z7584 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z811,(R Z5065 u109 109),Z811,Z811⟩,⟨Z1736,Z6042,Z1736,Z1736⟩,⟨(R u117 Z2744 117),(R Z6992 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3696,(R (R Z7719 u46 46) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4115,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨Z1985,(R Z6454 u30 30),Z1985,Z1985⟩,⟨(R u121 Z2944 121),(R Z7297 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u120 Z1218 120),(R (R Z5472 u27 27) u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2241 u111 111),(R Z6674 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3233 u64 64),(R Z7443 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4956 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1535,Z5720,Z1535,Z1535⟩,⟨Z2611,(R (R Z6873 u64 64) u104 104),Z2611,Z2611⟩,⟨Z3505,(R Z7633 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z887,(R Z5107 u109 109),Z887,Z887⟩,⟨Z1790,Z6174,Z1790,Z1790⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7030 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3735,(R (R Z7744 u30 30) u46 46),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3809,(R Z7776 u104 104),(R u65 Z28 65)⟩,⟨Z947,(R Z5170 u109 109),Z947,Z947⟩,⟨(R u4 Z1833 4),Z6258,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2844 117),(R Z7211 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z277 u66 66),Z4491,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1120,Z5363,Z1120,Z1120⟩,⟨(R u57 Z2100 57),(R Z6533 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7352 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4862 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1314 u10 10) u30 30),Z5530,(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨(R u112 Z2388 112),(R Z6760 u46 46),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,(R (R Z7475 u46 46) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z722,Z5000,Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5794 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u60 Z2675 60),Z6934,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3596,(R Z7670 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R Z7803 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5217 u27 27) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z6314,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7243,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z327,(R Z4746 u78 78),Z327,Z327⟩,⟨Z1157,(R (R Z5420 u27 27) u91 91),Z1157,Z1157⟩,⟨(R u74 Z2175 74),(R Z6562 u30 30),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7388 u46 46),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4906 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5564 u109 109),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u112 Z2496 112),(R Z6814 u46 46),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3422,(R Z7535 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z754 u111 111),Z5027,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z6976 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3649,(R Z7699 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),Z5262,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6394,Z1959,Z1959⟩,⟨(R u121 Z2932 121),(R Z7271 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4789 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,(R (R Z5454 u27 27) u91 91),Z1179,Z1179⟩,⟨Z2217,(R Z6630 u104 104),Z2217,Z2217⟩,⟨Z3199,Z7423,Z3199,Z3199⟩⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨Z1476,(R Z5685 u109 109),Z1476,Z1476⟩,⟨Z2560,(R (R Z6844 u30 30) u46 46),Z2560,Z2560⟩,⟨Z3470,(R (R Z7593 u30 30) u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z5080 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z6061 u30 30),Z1752,Z1752⟩,⟨(R u117 Z2749 117),(R (R Z6998 u30 30) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3712,(R Z7724 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4193 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1100 u30 30),(R (R Z5316 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2003,(R Z6478 u46 46),Z2003,Z2003⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7303 u46 46),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4817 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5479 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u112 Z2269 112),(R (R Z6690 u46 46) u111 111),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3244,(R Z7448 u30 30),Z3244,Z3244⟩⟩,⟨⟨Z706,(R (R Z4961 u27 27) u91 91),Z706,Z706⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5730 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2635,(R Z6879 u46 46),Z2635,Z2635⟩,⟨Z3534,Z7641,Z3534,Z3534⟩⟩,⟨⟨Z895,(R Z5130 u109 109),Z895,Z895⟩,⟨Z1799,(R Z6194 u30 30),Z1799,Z1799⟩,⟨(R u117 Z2786 117),(R Z7036 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3741,(R (R Z7753 u30 30) u64 64),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R (R Z7759 u30 30) u46 46),(R u1 Z8 1)⟩,⟨Z908,(R Z5140 u109 109),Z908,Z908⟩,⟨Z1813,(R Z6218 u46 46),Z1813,Z1813⟩,⟨(R u53 Z2817 53),(R Z7182 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z237,(R (R Z4351 u27 27) u91 91),Z237,Z237⟩,⟨Z1105,(R (R Z5326 u27 27) u91 91),Z1105,Z1105⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6493 u30 30),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2953 57),(R Z7328 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4840 u78 78),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1254 57),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2281 112),(R Z6710 u64 64),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u111 111),(R Z7457 u46 46),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z711,Z4969,Z711,Z711⟩,⟨(R u32 Z1557 32),Z5752,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,Z6904,Z2647,Z2647⟩,⟨Z3550,(R (R Z7646 u30 30) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R (R Z7786 u64 64) u104 104),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z5198,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6280 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2890 120),(R Z7224 u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z301,Z4600,Z301,Z301⟩,⟨Z1126,Z5373,Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R (R Z6545 u30 30) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R (R Z7359 u30 30) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4870 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u74 Z1326 74),Z5536,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2414,(R Z6776 u111 111),Z2414,Z2414⟩,⟨Z3353,(R (R Z7483 u46 46) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z732,Z5006,Z732,Z732⟩,⟨(R u32 Z1611 32),(R Z5826 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u120 Z2698 120),(R Z6942 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3620,(R Z7681 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R (R Z7816 u64 64) u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z5226,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R Z6334 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2918 57),(R Z7249 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z333,(R Z4758 u78 78),Z333,Z333⟩,⟨Z1163,(R (R Z5426 u27 27) u91 91),Z1163,Z1163⟩,⟨(R u74 Z2181 74),(R Z6588 u46 46),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4913 u109 109),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5654,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6828 u64 64),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3430,Z7567,Z3430,Z3430⟩⟩,⟨⟨(R u32 Z761 32),(R Z5035 u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1703 65),(R Z6014 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),Z6983,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3677,(R Z7708 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4061 u27 27) u91 91),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z5279,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u104 104),(R Z6410 u30 30),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2937 121),(R Z7283 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1193 32),(R (R Z5462 u27 27) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2230,(R Z6650 u64 64),Z2230,Z2230⟩,⟨Z3206,(R Z7433 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4942,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1495,Z5707,Z1495,Z1495⟩,⟨Z2585,Z6858,Z2585,Z2585⟩,⟨Z3491,(R Z7604 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z864,(R (R Z5093 u27 27) u91 91),Z864,Z864⟩,⟨(R Z1763 u66 66),Z6082,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u53 Z2759 53),(R Z7006 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3721,(R (R Z7735 u30 30) u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R (R Z7764 u30 30) u46 46),(R u1 Z14 1)⟩,⟨(R Z915 u66 66),(R Z5149 u109 109),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1817,(R Z6230 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2821 53),Z7189,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,(R (R Z4365 u27 27) u91 91),Z250,Z250⟩,⟨Z1113,(R Z5332 u109 109),Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R Z6510 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2977 121),(R Z7342 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R Z4849 u78 78),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨(R u121 Z1271 121),(R (R Z5501 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2316 u46 46),(R Z6725 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7463,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z715,Z4977,Z715,Z715⟩,⟨Z1568,(R Z5763 u109 109),Z1568,Z1568⟩,⟨Z2659,(R Z6914 u111 111),Z2659,Z2659⟩,⟨Z3566,(R Z7650 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R Z7792 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5208 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z6292 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2898 120),(R Z7235 u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z309,(R (R (R Z4736 u27 27) u78 78) u91 91),Z309,Z309⟩,⟨Z1135,Z5389,Z1135,Z1135⟩,⟨(R Z2157 u46 46),(R (R Z6553 u30 30) u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7369 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4878 u78 78) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u74 Z1331 74),(R Z5543 u109 109),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2418,(R Z6789 u46 46),Z2418,Z2418⟩,⟨Z3373,(R Z7497 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z737,(R Z5013 u109 109),Z737,Z737⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5837 u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2716 u124 124),(R Z6958 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3637,(R Z7688 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R (R Z7822 u64 64) u104 104),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z5247,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z6346 u64 64),Z1937,Z1937⟩,⟨(R u57 Z2922 57),(R (R Z7254 u30 30) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4767 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,(R (R Z5444 u27 27) u91 91),Z1169,Z1169⟩,⟨Z2194,Z6602,Z2194,Z2194⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),Z4921,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1469 u30 30),Z5663,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6834,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3452,Z7576,Z3452,Z3452⟩⟩,⟨⟨(R u112 Z791 112),Z5056,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1729,(R Z6026 u64 64),Z1729,Z1729⟩,⟨(R u117 Z2741 117),(R Z6988 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3690,(R Z7714 u46 46),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4083,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1070,(R Z5287 u109 109),Z1070,Z1070⟩,⟨Z1977,(R Z6446 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2941 121),(R Z7290 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1211,(R (R Z5467 u27 27) u91 91),Z1211,Z1211⟩,⟨(R Z2238 u111 111),(R Z6666 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,Z7439,Z3211,Z3211⟩⟩,⟨⟨Z654,(R (R Z4952 u27 27) u91 91),Z654,Z654⟩,⟨Z1499,Z5716,Z1499,Z1499⟩,⟨Z2607,(R Z6865 u46 46),Z2607,Z2607⟩,⟨Z3500,(R Z7623 u46 46),Z3500,Z3500⟩⟩,⟨⟨Z879,(R (R Z5100 u27 27) u91 91),Z879,Z879⟩,⟨Z1787,(R Z6098 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2763 53),(R Z7021 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3729,(R (R Z7740 u30 30) u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R (R Z7768 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z5164,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z6250,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7198 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨Z1117,(R Z5355 u109 109),Z1117,Z1117⟩,⟨(R u57 Z2086 57),(R Z6522 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),Z7348,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4857 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1310 u30 30),Z5522,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2321,Z6753,Z2321,Z2321⟩,⟨Z3327,(R Z7470 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z719,(R Z4994 u109 109),Z719,Z719⟩,⟨Z1594,Z5782,Z1594,Z1594⟩,⟨Z2665,(R Z6928 u46 46),Z2665,Z2665⟩,⟨Z3593,(R Z7659 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R Z7797 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5213 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z6306,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2907 120),Z7240,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z321,(R Z4742 u78 78),Z321,Z321⟩,⟨Z1153,Z5407,Z1153,Z1153⟩,⟨(R u74 Z2169 74),(R (R Z6558 u30 30) u111 111),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7384 u46 46) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4896 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨(R Z2426 u48 48),(R Z6802 u46 46),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3385,(R Z7518 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z748,Z5020,Z748,Z748⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨(R u53 Z2725 53),(R Z6968 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R (R Z7693 u30 30) u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R (R Z7834 u104 104) u111 111),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),Z5258,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1949 u46 46),(R Z6361 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2929 57),(R Z7264 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4779 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,(R (R Z5449 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2207,(R Z6618 u111 111),Z2207,Z2207⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7411,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z603,Z4927,Z603,Z603⟩,⟨Z1473,Z5678,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6839 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3458,Z7586,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),Z5072,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6050,Z1743,Z1743⟩,⟨(R u117 Z2745 117),(R (R Z6995 u30 30) u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3707,(R (R Z7720 u104 104) u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4117,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨Z1986,(R Z6456 u30 30),Z1986,Z1986⟩,⟨(R u121 Z2945 121),Z7298,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4814 u78 78),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u120 Z1221 120),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2242,(R Z6678 u111 111),Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7444 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z4957 u27 27) u91 91),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1544,Z5723,Z1544,Z1544⟩,⟨Z2613,(R Z6874 u46 46),Z2613,Z2613⟩,⟨Z3527,Z7634,Z3527,Z3527⟩⟩,⟨⟨Z888,Z5114,Z888,Z888⟩,⟨Z1793,Z6182,Z1793,Z1793⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7031 u46 46) u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3737,(R (R Z7745 u30 30) u111 111),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7779 u111 111),(R u65 Z29 65)⟩,⟨Z956,(R Z5171 u109 109),Z956,Z956⟩,⟨(R u4 Z1834 4),Z6262,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2845 117),(R Z7212 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z4520,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1121,Z5364,Z1121,Z1121⟩,⟨(R u57 Z2102 57),(R Z6534 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7353 u30 30),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4863 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u74 Z1317 74),Z5531,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2391,(R Z6761 u111 111),Z2391,Z2391⟩,⟨Z3339,(R (R Z7476 u104 104) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z723,Z5001,Z723,Z723⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5795 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u60 Z2680 60),Z6935,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3613,(R Z7672 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R Z7806 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5220 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),Z6318,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7244 u46 46),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z328,(R Z4749 u78 78),Z328,Z328⟩,⟨Z1158,(R (R Z5421 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2176,(R (R Z6565 u30 30) u64 64),Z2176,Z2176⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7389 u111 111),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z4907,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5565 u109 109),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u112 Z2499 112),Z6818,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3424,(R Z7538 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z755 u111 111),Z5028,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z6978 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3651,(R Z7701 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4001 u78 78),(R (R Z7838 u46 46) u104 104),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),Z5266,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z6398 u64 64),Z1968,Z1968⟩,⟨(R u121 Z2933 121),(R Z7275 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4791 u78 78) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,(R (R Z5455 u27 27) u91 91),Z1180,Z1180⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨Z3200,(R Z7424 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z620,(R (R Z4937 u27 27) u91 91),Z620,Z620⟩,⟨Z1478,(R Z5686 u109 109),Z1478,Z1478⟩,⟨Z2573,(R (R Z6845 u30 30) u111 111),Z2573,Z2573⟩,⟨Z3471,(R Z7595 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5088 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z6062 u30 30),Z1755,Z1755⟩,⟨(R u117 Z2750 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3713,(R Z7726 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4195 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1101 u30 30),(R (R Z5317 u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2016,(R Z6480 u46 46),Z2016,Z2016⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7304 u111 111),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4818 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5480 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2270,(R (R Z6692 u46 46) u111 111),Z2270,Z2270⟩,⟨Z3246,(R (R Z7449 u30 30) u46 46),Z3246,Z3246⟩⟩,⟨⟨Z707,(R (R Z4964 u27 27) u91 91),Z707,Z707⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5731 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2637,(R (R Z6880 u46 46) u64 64),Z2637,Z2637⟩,⟨Z3538,(R Z7642 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z899,Z5136,Z899,Z899⟩,⟨Z1802,Z6202,Z1802,Z1802⟩,⟨(R u117 Z2787 117),Z7173,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3750,(R (R Z7754 u30 30) u104 104),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R (R Z7760 u30 30) u111 111),(R u1 Z11 1)⟩,⟨(R Z911 u66 66),Z5143,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1814,(R Z6222 u111 111),Z1814,Z1814⟩,⟨(R u53 Z2818 53),(R Z7184 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z243,(R (R Z4361 u27 27) u91 91),Z243,Z243⟩,⟨Z1107,Z5328,Z1107,Z1107⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6494 u30 30),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2954 57),Z7332,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4841 u78 78) u109 109),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1256 u27 27),(R (R Z5494 u27 27) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2292 u124 124),Z6716,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3263 u111 111),(R Z7458 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z712,Z4970,Z712,Z712⟩,⟨(R u32 Z1561 32),(R Z5753 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2648,Z6906,Z2648,Z2648⟩,⟨Z3555,(R Z7647 u30 30),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3840,(R Z7787 u46 46),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z969 u91 91),Z5199,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R Z6282 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2892 120),(R Z7226 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z302,Z4604,Z302,Z302⟩,⟨Z1127,(R Z5374 u109 109),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R (R Z6546 u30 30) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3036 121),(R (R Z7361 u30 30) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,(R Z4874 u78 78),Z541,Z541⟩,⟨Z1327,Z5540,Z1327,Z1327⟩,⟨Z2415,Z6781,Z2415,Z2415⟩,⟨Z3355,(R Z7484 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z733,Z5010,Z733,Z733⟩,⟨(R u32 Z1612 32),(R Z5827 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u120 Z2699 120),(R Z6943 u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3632,(R (R Z7684 u46 46) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3878,(R Z7818 u104 104),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z5227 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R Z6336 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2919 57),(R (R Z7251 u30 30) u104 104),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z334,(R Z4759 u78 78),Z334,Z334⟩,⟨Z1164,(R (R Z5429 u27 27) u91 91),Z1164,Z1164⟩,⟨(R u74 Z2182 74),Z6594,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7396 u64 64) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z4916,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5658,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6829 u30 30),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3441,(R Z7568 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u32 Z770 32),Z5045,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1706,(R Z6016 u46 46),Z1706,Z1706⟩,⟨(R u117 Z2738 117),Z6985,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3679,(R Z7709 u111 111),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4063 u27 27) u91 91),(R (R Z7851 u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z5283,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1973 u104 104),Z6422,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2938 121),(R Z7286 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1196 32),(R (R Z5463 u27 27) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2235,(R Z6654 u104 104),Z2235,Z2235⟩,⟨Z3207,(R Z7434 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4944 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1496,Z5708,Z1496,Z1496⟩,⟨Z2600,(R Z6859 u46 46),Z2600,Z2600⟩,⟨Z3495,(R Z7608 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z871,(R (R (R Z5094 u27 27) u91 91) u109 109),Z871,Z871⟩,⟨(R Z1764 u66 66),(R Z6086 u46 46),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R u53 Z2760 53),(R Z7008 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3725,(R Z7736 u30 30),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u1 Z15 1)⟩,⟨(R Z916 u66 66),Z5156,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1818,Z6234,Z1818,Z1818⟩,⟨(R u53 Z2822 53),Z7191,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z251,(R (R Z4367 u27 27) u91 91),Z251,Z251⟩,⟨Z1114,Z5339,Z1114,Z1114⟩,⟨(R (R Z2055 u48 48) u56 56),Z6514,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2978 121),(R Z7343 u30 30),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u78 78),(R Z4850 u78 78),(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R u74 (R Z491 u66 66) 74) u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5502 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),(R Z6727 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7464 u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z716,Z4978,Z716,Z716⟩,⟨Z1569,(R Z5766 u109 109),Z1569,Z1569⟩,⟨Z2660,(R Z6916 u64 64),Z2660,Z2660⟩,⟨Z3570,(R (R Z7651 u30 30) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3859,(R (R Z7793 u46 46) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5210 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z6294,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2900 120),(R Z7237 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z315,(R Z4737 u78 78),Z315,Z315⟩,⟨Z1137,(R Z5391 u109 109),Z1137,Z1137⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z6554 u30 30) u46 46),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u60 Z3060 60),(R Z7373 u46 46),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z546,(R (R Z4881 u78 78) u109 109),Z546,Z546⟩,⟨Z1332,Z5549,Z1332,Z1332⟩,⟨Z2419,(R Z6790 u111 111),Z2419,Z2419⟩,⟨Z3375,(R Z7502 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z739,Z5015,Z739,Z739⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5914 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6961 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3639,(R Z7689 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,Z7825,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R Z5250 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1940,Z6350,Z1940,Z1940⟩,⟨(R u57 Z2926 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,(R (R Z5445 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2195,(R Z6606 u104 104),Z2195,Z2195⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7401 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4922 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u30 30),(R Z5664 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6835 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3454,(R Z7577 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z5058 u27 27) u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1734,Z6034,Z1734,Z1734⟩,⟨(R u117 Z2742 117),(R Z6989 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3691,(R Z7715 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4097,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1076,(R Z5290 u109 109),Z1076,Z1076⟩,⟨Z1982,Z6450,Z1982,Z1982⟩,⟨(R u121 Z2942 121),(R (R Z7291 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1212 120),(R (R Z5468 u27 27) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2239,(R (R Z6670 u64 64) u104 104),Z2239,Z2239⟩,⟨Z3231,(R Z7440 u46 46),Z3231,Z3231⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R (R Z4954 u27 27) u91 91),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1531,(R Z5717 u109 109),Z1531,Z1531⟩,⟨Z2608,(R (R Z6870 u46 46) u104 104),Z2608,Z2608⟩,⟨Z3501,(R (R Z7629 u46 46) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z882,(R (R Z5101 u27 27) u91 91),Z882,Z882⟩,⟨Z1788,(R Z6100 u64 64),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7023 u46 46) u104 104),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3732,(R (R Z7742 u30 30) u104 104),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R Z7772 u46 46),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),(R Z5166 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),(R Z6253 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7199 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z4481 u109 109),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1118,Z5357,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z6526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2982 121),(R Z7349 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z515,(R Z4858 u78 78),Z515,Z515⟩,⟨(R (R Z1311 u10 10) u30 30),(R Z5524 u109 109),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨(R u112 Z2385 112),(R Z6754 u30 30),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,(R Z7471 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z720,Z4996,Z720,Z720⟩,⟨Z1595,Z5788,Z1595,Z1595⟩,⟨Z2666,(R Z6929 u111 111),Z2666,Z2666⟩,⟨Z3594,(R Z7663 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3864,(R Z7799 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z6309 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7241,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z322,(R (R Z4743 u78 78) u109 109),Z322,Z322⟩,⟨Z1154,Z5417,Z1154,Z1154⟩,⟨(R u74 Z2171 74),(R (R Z6560 u30 30) u111 111),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7385 u104 104) u111 111),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4897 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5558,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u112 Z2492 112),(R Z6803 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3386,(R (R Z7527 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨Z752,(R Z5021 u109 109),Z752,Z752⟩,⟨(R u1 Z1663 1),(R Z5989 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),(R Z6970 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,(R (R Z7694 u30 30) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R Z7835 u104 104),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),Z5259,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1955,(R Z6362 u30 30),Z1955,Z1955⟩,⟨(R u121 Z2930 121),(R Z7268 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4782 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,(R (R Z5452 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2210,Z6622,Z2210,Z2210⟩,⟨(R (R Z3183 u30 30) u46 46),Z7412,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z609,Z4928,Z609,Z609⟩,⟨Z1474,Z5679,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6842 u30 30) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,(R (R Z7591 u30 30) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z817 1),Z5077,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6054,Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z6996 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3708,(R (R Z7722 u64 64) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4119,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1097 u30 30),Z5306,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1995,Z6458,Z1995,Z1995⟩,⟨Z2946,Z7299,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4815 u78 78),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u120 Z1224 120),(R (R Z5475 u27 27) u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u60 Z2245 60),Z6682,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3235 u64 64),(R Z7445 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z4958 u27 27) u91 91) u109 109),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5724,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2623,(R Z6875 u111 111),Z2623,Z2623⟩,⟨Z3530,(R Z7639 u46 46),Z3530,Z3530⟩⟩,⟨⟨Z890,Z5127,Z890,Z890⟩,⟨Z1796,Z6190,Z1796,Z1796⟩,⟨(R u117 Z2784 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3738,(R (R Z7747 u30 30) u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7781 u64 64),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z5186,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R Z6270 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2846 117),(R Z7217 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z4567,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1122,(R Z5365 u109 109),Z1122,Z1122⟩,⟨(R u121 Z2112 121),(R Z6537 u30 30),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7356 u30 30) u104 104),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z523,(R Z4866 u78 78),Z523,Z523⟩,⟨(R u74 Z1320 74),Z5532,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6763 u64 64),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3341,(R Z7477 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨(R (R Z1602 u91 91) u96 96),Z5806,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u60 Z2681 60),(R Z6936 u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3614,(R (R Z7674 u46 46) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,Z7810,(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R (R Z5221 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z6322,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2914 57),(R Z7245 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z329,(R Z4750 u78 78),Z329,Z329⟩,⟨Z1160,(R (R Z5422 u27 27) u91 91),Z1160,Z1160⟩,⟨(R u74 Z2177 74),(R (R Z6566 u30 30) u64 64),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4910,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5576,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6819 u30 30),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3425,(R Z7542 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z756 u111 111),(R Z5030 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),(R Z6979 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3671,(R Z7702 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4003 u78 78),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z5267,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,Z6402,Z1969,Z1969⟩,⟨(R u121 Z2934 121),(R (R Z7279 u46 46) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4798 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1181,Z1181⟩,⟨Z2223,(R Z6638 u46 46),Z2223,Z2223⟩,⟨Z3203,(R Z7428 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z621,Z4938,Z621,Z621⟩,⟨Z1481,Z5697,Z1481,Z1481⟩,⟨Z2576,(R (R Z6847 u30 30) u64 64),Z2576,Z2576⟩,⟨Z3472,(R (R Z7596 u30 30) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5090 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u66 66),Z6066,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u117 Z2751 117),Z7002,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3715,(R (R Z7727 u46 46) u111 111),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4196 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1102 u30 30),(R (R Z5318 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2022,Z6486,Z2022,Z2022⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7306 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4824 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2273 112),(R Z6694 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3255,(R (R Z7450 u30 30) u111 111),Z3255,Z3255⟩⟩,⟨⟨Z708,(R (R Z4965 u27 27) u91 91),Z708,Z708⟩,⟨Z1553,Z5742,Z1553,Z1553⟩,⟨Z2639,(R (R Z6882 u64 64) u111 111),Z2639,Z2639⟩,⟨Z3540,(R Z7643 u30 30),Z3540,Z3540⟩⟩,⟨⟨Z901,Z5137,Z901,Z901⟩,⟨Z1803,Z6206,Z1803,Z1803⟩,⟨(R u117 Z2788 117),Z7177,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3756,(R (R (R Z7755 u30 30) u46 46) u104 104),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31866 ok31866)
