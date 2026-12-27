import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s40818 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 7010591488410552565774) (lf 155653)) (node (lf 11342766245) (lf 963882479503720524) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1008926169741606958) (lf 14564335817) (lf 14564335817)) (node (lf 1859683) (lf 131949851967572) (lf 1859683) (lf 1859683))) (node (node (lf 10403029131) (lf 3162439) (lf 846761402407534614) (lf 10403029131)) (node (lf 3288703017) (lf 1008926172358901850) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 9298122882434240004148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909421) (lf 1135032458745413732) (lf 909421) (lf 909421))) (node (node (lf 12013756563) (lf 3391859) (lf 855780696961564720) (lf 12013756563)) (node (lf 12819161239) (lf 8855247897879028072492) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215151174) (lf 1026922977675739194) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 15235252384) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375563287) (lf 8926167086) (lf 999902483181191216) (lf 6375563287)) (node (lf 21475295280) (lf 1035922480751755308) (lf 21475295280) (lf 21475295280)) (node (lf 120410684874907) (lf 113257751412814) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023655) (lf 990874390789013516) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335435) (lf 3260709) (lf 990910674807488526) (lf 1335435)) (node (lf 3959775267) (lf 963883579015348302) (lf 3959775267) (lf 3959775267)) (node (lf 14698537163) (lf 126451891093550) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644037) (lf 9298185951520720978006) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 112711552868493) (lf 3375445) (lf 8191147084731138834454) (lf 112711552868493)) (node (lf 3557187619) (lf 123154228822112) (lf 3557187619) (lf 3557187619)) (node (lf 101553901283135817486237712) (lf 1080962874669400116) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056431) (lf 1022431474018287628) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 3441021) (lf 127555966599272) (lf 5838659603)) (node (lf 8120639513) (lf 8412634126500250615852) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 8855365009061525962828) (lf 122609976533143) (lf 122609976533143)) (node (lf 16174948529) (lf 124809335046180) (lf 16174948529) (lf 16174948529))) (node (node (lf 15033704592) (lf 8926461998) (lf 999920075904106552) (lf 15033704592)) (node (lf 97926681115941660810297348) (lf 1135006070465789998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034767) (lf 981897976920883278) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056379) (lf 846773496364531724) (lf 2056379) (lf 2056379)))) (node (node (node (lf 188423) (lf 3211569) (lf 936836693356052500) (lf 188423)) (node (lf 97318390292645) (lf 123154362794068) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 8855274923874838855732) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407277777063) (lf 9298167939321234718810) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113259362508934) (lf 3318163) (lf 936836693758705690) (lf 113259362508934)) (node (lf 11363716797751741530132) (lf 1135033558995271782) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8265082710607389065360) (lf 8855364999165921312826) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315693613) (lf 1022408384810631188) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 918828887084204039) (lf 972891879459455056) (lf 12416393367)) (node (lf 105015911276699) (lf 1026915279752036396) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 8855401037858544992332) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 15235514556) (lf 2023651) (lf 2023651))) (node (node (lf 88255274414894044227608580) (lf 1008905281637974068) (lf 990906280384790596) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 963882476215304238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523604047) (lf 113258154360910) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544365527102) (lf 990910674673270796) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1646727) (lf 3440955) (lf 882808890990297108) (lf 1646727)) (node (lf 8707709974640019669132) (lf 9060728916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 8855364995867386429492) (lf 52232238784527) (lf 52232238784527)) (node (lf 66527500754985) (lf 1026943868396666976) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 3260777) (lf 8191291202118238208026) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 138547391611004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 963872582892437562) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 124809334931478) (lf 8523751535) (lf 8523751535))) (node (node (lf 6107389979) (lf 1080958476085460999) (lf 8191210142822503530532) (lf 6107389979)) (node (lf 4228341807) (lf 8855419034664868462636) (lf 4228341807) (lf 4228341807)) (node (lf 1008925627905540248) (lf 9298185946023162839116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 1044959922079203408) (lf 8389566517) (lf 8389566517))) (node (node (lf 10847144904496058220550) (lf 1035930175722176517) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 113258154016814) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212065) (lf 1035951066443415636) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 828750301896310798) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 999902480899489806) (lf 548883)) (node (lf 11879653541) (lf 1035940073541779532) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 119854821228590) (lf 5302231115) (lf 5302231115)) (node (lf 1876195) (lf 8265123247394833252438) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3342663) (lf 103364831658006) (lf 11476787339)) (node (lf 7583703057) (lf 119855693889626) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 8486484157588052852788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909411) (lf 9298240003512342544486) (lf 909411) (lf 909411))) (node (node (lf 46730922074131) (lf 3375481) (lf 999895885037682736) (lf 46730922074131)) (node (lf 855785096216887446) (lf 837764094328520748) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441748167) (lf 1035930176930496570) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074449) (lf 124807858618438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228046863) (lf 119855693643822) (lf 990906279042613296) (lf 4228046863)) (node (lf 14161584323) (lf 94566456688684) (lf 14161584323) (lf 14161584323)) (node (lf 9224362949183415074970) (lf 8265105228598277226574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 66528305946681) (lf 828750301762093068) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597603) (lf 3309863) (lf 720658413683654676) (lf 1597603)) (node (lf 12550758563) (lf 1026933973798649934) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 1135039055815114798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 134705543946405) (lf 9298194958719975735382) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828891447050372) (lf 3490133) (lf 8191237156723686408214) (lf 918828891447050372)) (node (lf 1482931) (lf 1080989263955099748) (lf 1482931) (lf 1482931)) (node (lf 132505178595533) (lf 1135006070600597556) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859755) (lf 1022398488803180558) (lf 1859755) (lf 1859755))) (node (node (lf 14429659287) (lf 3359103) (lf 972881983854805054) (lf 14429659287)) (node (lf 101716906541208) (lf 918828890439909420) (lf 101716906541208) (lf 101716906541208)) (node (lf 8191327264458147414166) (lf 963882476215369804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958515) (lf 1022435873809694758) (lf 958515) (lf 958515))) (node (node (lf 2617548835) (lf 8926511150) (lf 120960239239248) (lf 2617548835)) (node (lf 125907840344261) (lf 102260219002926) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 8855464089352839921742) (lf 6510338135) (lf 6510338135)) (node (lf 208915598884980) (lf 990893082486964236) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1237127) (lf 3227955) (lf 1044923084413141012) (lf 1237127)) (node (lf 103915728511141) (lf 126450682986503) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 918833285667848244) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805726941383) (lf 1026940569861783642) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473615) (lf 3514795) (lf 1044923084815794202) (lf 3288473615)) (node (lf 103915996995733) (lf 131950456012912) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609772716176) (lf 963872580610719802) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177957) (lf 1022425976996937748) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563877013) (lf 963864884028997637) (lf 120960775880792) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 94566456393772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769417) (lf 8265123241897275113548) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 1022439173955239998) (lf 2056403) (lf 2056403))) (node (node (lf 99517413531813) (lf 1035926877187244039) (lf 8560262135479863541828) (lf 99517413531813)) (node (lf 118211393167559) (lf 112158239719470) (lf 118211393167559) (lf 118211393167559)) (node (lf 122610245099727) (lf 1026938369496236116) (lf 122610245099727) (lf 122610245099727)) (node (lf 2064608) (lf 990873291411587086) (lf 2064608) (lf 2064608)))) (node (node (node (lf 1646725) (lf 3350935) (lf 990896381558767636) (lf 1646725)) (node (lf 34637904994319) (lf 1026938371845161046) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 963869282075836468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 108807751488355205487591464) (lf 1035951068054077536) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1204243) (lf 3441003) (lf 1044956070164627482) (lf 1204243)) (node (lf 9002857885867424645268) (lf 918828887084220460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 8412697184591615311930) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 1130507970409906202) (lf 7449927759) (lf 7449927759))) (node (node (lf 119857170497674) (lf 1135001673023848492) (lf 8560081975002093977638) (lf 119857170497674)) (node (lf 8523341871) (lf 8412724198492798189612) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844703002650) (lf 9298194953222417596492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549861) (lf 124809469722718) (lf 16980549861) (lf 16980549861))) (node (node (lf 1035920284480454790) (lf 102262634921989) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 125351037141038) (lf 5973286981) (lf 5973286981)) (node (lf 123710025113761) (lf 123153758814292) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 891800696679612430) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7969849201842958352398) (lf 1204357)) (node (lf 15637815465) (lf 112159112495180) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 123153356161070) (lf 6107553867) (lf 6107553867)) (node (lf 1876069) (lf 9298140915524447191126) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3457357) (lf 936836693490270230) (lf 1155085)) (node (lf 97318323159184) (lf 1026943869269082208) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843434573) (lf 8412724202890844700724) (lf 62127843434573) (lf 62127843434573)) (node (lf 614443) (lf 1135033558391292006) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 3473785) (lf 120958628397112) (lf 83418980840614172431630340)) (node (lf 1107989974287171734) (lf 8412553061706957799468) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610110881943) (lf 9298239979323086733370) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057856721) (lf 15235514528) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288063580033433614) (lf 125351036829703) (lf 882808893406216248) (lf 1288063580033433614)) (node (lf 8338874188302428700867) (lf 927840484519739438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139103053766861) (lf 963883578008715342) (lf 139103053766861) (lf 139103053766861)) (node (lf 13872496543863466033208) (lf 936836692819181580) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 303109) (lf 3457325) (lf 990876590349172756) (lf 303109)) (node (lf 26941055131685) (lf 113257751363591) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 138546921832494) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9003056068993060733092) (lf 1080981566769725526) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5301739535) (lf 3293529) (lf 8191291199919214952470) (lf 5301739535)) (node (lf 1532083) (lf 125353252077668) (lf 1532083) (lf 1532083)) (node (lf 123709085573265) (lf 8265060181606887161914) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224444023323630321834) (lf 1130507969604599822) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 3473791) (lf 936856485370658884) (lf 1677910037)) (node (lf 11585104751532957843482) (lf 8412643133699505373228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798001593970114710) (lf 1035940071327039564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 138001327194160) (lf 811059) (lf 811059))) (node (node (lf 12013854883) (lf 837768490630152199) (lf 8191237178713918963774) (lf 12013854883)) (node (lf 1026932878448541828) (lf 1026922976333217838) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69825364451415) (lf 8855473096552094679118) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980549821) (lf 1044938477039058956) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 335897) (lf 3424565) (lf 7231862348601457147924) (lf 335897)) (node (lf 130304007577741) (lf 8053751813) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 8412634130898297126964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076843046387410583718) (lf 1035947769116541018) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 3457381) (lf 990893083426488346) (lf 5436219409)) (node (lf 101716973625493) (lf 138546787581957) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 1080966172667183162) (lf 5704933443) (lf 5704933443)) (node (lf 16980484325) (lf 1022439171136667668) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 1008900883457245228) (lf 127558114082920) (lf 1269787)) (node (lf 139100906021045) (lf 8486466138791496826924) (lf 139100906021045) (lf 139100906021045)) (node (lf 103972048137830297584074776) (lf 9298140910026889052236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9224480056518695862450) (lf 1022431477910601798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6641602578041397330052) (lf 98964099989511) (lf 8560226107782356140102) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 963883575726948398) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610177982670) (lf 117656200593492) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195139) (lf 7305586271203111387150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384601) (lf 3473729) (lf 8560172037099036901396) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 117655797940229) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 1080962874132299828) (lf 122609573945487) (lf 122609573945487)) (node (lf 132506789388489) (lf 123153759010912) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422773267) (lf 3285391) (lf 999889287967916068) (lf 3422773267)) (node (lf 12819308711) (lf 1008900880973807660) (lf 12819308711) (lf 12819308711)) (node (lf 102762974708232082422267924) (lf 9298140900131284402234) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449731119) (lf 124809334964250) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111373) (lf 98959536537605) (lf 990893084902883376) (lf 1812111373)) (node (lf 8523341883) (lf 8486529189186280128556) (lf 8523341883) (lf 8523341883)) (node (lf 122610379350227) (lf 1135019264605880396) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 846754804666581004) (lf 2023543) (lf 2023543))) (node (node (lf 3825541159) (lf 102263507894330) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 8456405038) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961569) (lf 1135032458745249876) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 999887087736700942) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 990899679691046926) (lf 1204359)) (node (lf 3959791659) (lf 112158642372615) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 125352379449390) (lf 13758980291) (lf 13758980291)) (node (lf 107598382910851810972958756) (lf 1008923972731666518) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5167521805) (lf 3211601) (lf 1044923084547358742) (lf 5167521805)) (node (lf 131953274978448) (lf 1080987064931844192) (lf 131953274978448) (lf 131953274978448)) (node (lf 62128917192781) (lf 1026919679543509044) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 138546921832568) (lf 2056429) (lf 2056429))) (node (node (lf 98966046916740) (lf 3219847) (lf 114361827065936) (lf 98966046916740)) (node (lf 3825639449) (lf 918828887621337132) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1135009369135480890) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057660081) (lf 1022408385884373028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613441822734) (lf 126452897726510) (lf 990899682509619256) (lf 10551960982613441822734)) (node (lf 46734412161093) (lf 1008905279020367918) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232520908) (lf 8412697195586731589710) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007707) (lf 1044923083876270092) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1351813) (lf 3408175) (lf 828750302298963988) (lf 1351813)) (node (lf 11068532859376786292772) (lf 113258758389838) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124496039062568972) (lf 8043618184630142189620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108203214782563847118798918) (lf 8412724223781565628506) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723237347941498886) (lf 3440987) (lf 792721505682587674) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 126451891093509) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 9298077849736501100602) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194637) (lf 999877189246369806) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 94566925844524) (lf 1044942876427747396) (lf 5972893717)) (node (lf 105016045559963) (lf 927836089694666796) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603545) (lf 112158642438220) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056437) (lf 124809335210040) (lf 2056437) (lf 2056437))) (node (node (lf 55528894308389) (lf 98964972666932) (lf 8191291221909447508030) (lf 55528894308389)) (node (lf 56630687899719) (lf 1135009369000722478) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523604059) (lf 1080977168320561230) (lf 8523604059) (lf 8523604059)) (node (lf 9335178535360133824700) (lf 990899679556829196) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1106053) (lf 3178809) (lf 990888684977258516) (lf 1106053)) (node (lf 6936768500368374268044) (lf 138547391594580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 8043708256622689763380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755045) (lf 1080983765792981082) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940559) (lf 3408231) (lf 8191210137324945391642) (lf 14026940559)) (node (lf 134702859460773) (lf 8456699909) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 8265105217603160948794) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 1022408384944848918) (lf 16980484269) (lf 16980484269))) (node (node (lf 745499) (lf 1026915282100977708) (lf 7010555471708161441828) (lf 745499)) (node (lf 138551150198964) (lf 963864886713696300) (lf 138551150198964) (lf 138551150198964)) (node (lf 123159866687688) (lf 1008918474770874444) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121131093) (lf 1044959921408114758) (lf 8121131093) (lf 8121131093))) (node (node (lf 8412526040113757855876) (lf 98965107228724) (lf 8560262142076933308496) (lf 8412526040113757855876)) (node (lf 8486466157489772093574) (lf 1035941170838618158) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 193520556818512) (lf 119854821228628) (lf 193520556818512) (lf 193520556818512)) (node (lf 3416479) (lf 846761401870663694) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006739467) (lf 3178821) (lf 990910675210141716) (lf 1006739467)) (node (lf 3288719405) (lf 1135024762163740679) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 8043744285419708792884) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855486620552901755048) (lf 9298194966416557129828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161191059) (lf 3457393) (lf 120957420437542) (lf 14161191059)) (node (lf 16577405095) (lf 94566053429292) (lf 16577405095) (lf 16577405095)) (node (lf 52232775721031) (lf 8855446063959214129210) (lf 52232775721031) (lf 52232775721031)) (node (lf 131957436235982) (lf 124805576917028) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 156132396138508) (lf 112159112134702) (lf 891816092124102704) (lf 156132396138508)) (node (lf 175926021652528) (lf 1026915281496997932) (lf 175926021652528) (lf 175926021652528)) (node (lf 121510733373595) (lf 981897974504915022) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 7046766629) (lf 112155823800325) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1080981565829988398) (lf 15638012103) (lf 15638012103)) (node (lf 15101272273) (lf 1135033558256894036) (lf 15101272273) (lf 15101272273)) (node (lf 3195157) (lf 7305658328797149446158) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 990893082621181966) (lf 548869)) (node (lf 11879653543) (lf 1008918475777507404) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1026940568519524398) (lf 15638077641) (lf 15638077641)) (node (lf 827491) (lf 138546787582036) (lf 827491) (lf 827491))) (node (node (lf 11476770955) (lf 3211591) (lf 990876590483390486) (lf 11476770955)) (node (lf 3288702993) (lf 1035947767908483077) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 963869284760207412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893027) (lf 125352782266468) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 3424627) (lf 882802294725836848) (lf 14161240211)) (node (lf 16577454247) (lf 810742498980167724) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038939215151126) (lf 9298185936127558189114) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510795824) (lf 16845865120) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228079631) (lf 117656670355502) (lf 1044938479454978096) (lf 4228079631)) (node (lf 4765294659) (lf 1080958476622889004) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675210) (lf 1135020364117213262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023639) (lf 8191029985643268849676) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597579) (lf 3309861) (lf 8191327224318187470862) (lf 1597579)) (node (lf 11611234467) (lf 981897977390645326) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1135033558256893998) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 1026938371241181270) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 774698310208405636) (lf 3391829) (lf 990893083158052886) (lf 774698310208405636)) (node (lf 3959840803) (lf 123154363039840) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461298454544) (lf 1080962875072053300) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958091) (lf 1022435872064864268) (lf 1958091) (lf 1958091))) (node (node (lf 10256777027746147745798) (lf 3473789) (lf 882809991307231294) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 8855355984270085161004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 927853681478058060) (lf 135804653068439) (lf 135804653068439)) (node (lf 8892402629997261095088) (lf 1044959919126413348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 123156108083344) (lf 8053440519) (lf 120959031279678) (lf 123156108083344)) (node (lf 97926681115943860034904068) (lf 98964502642734) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825498701915) (lf 8412724217184495861838) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072701) (lf 990888684440387596) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319495) (lf 3244337) (lf 972865490375082004) (lf 319495)) (node (lf 97318390292621) (lf 125353251864660) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 837768494790950964) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288199) (lf 1008926171754922074) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113259295359110) (lf 3375457) (lf 972865490777735194) (lf 113259295359110)) (node (lf 11363716796102272647188) (lf 126452293746693) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8855378520966094717072) (lf 927843785873408058) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389501005) (lf 1022413882368851988) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877015) (lf 927836090164428844) (lf 120960239009872) (lf 14563877015)) (node (lf 105015911211163) (lf 1080958476085788716) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 963882478497087564) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023635) (lf 127558584074344) (lf 2023635) (lf 2023635))) (node (node (lf 99517413499043) (lf 1026919677798285317) (lf 8560226106682844512324) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1008918473160097838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195735) (lf 1135020364251758670) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 999920072951316492) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1187973) (lf 3473723) (lf 972880883537870868) (lf 1187973)) (node (lf 8707709976289488437388) (lf 981902372551442437) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 927840487338524724) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528037642341) (lf 1026943868799320160) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3309929) (lf 990910675612794906) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 138547525828732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 9298122885732774887482) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584211023) (lf 1022439171270885398) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073868947) (lf 1080958477629521964) (lf 990899681167441956) (lf 120409073868947)) (node (lf 516155) (lf 981879284820557868) (lf 516155) (lf 516155)) (node (lf 123159866572952) (lf 1026932873683042380) (lf 123159866572952) (lf 123159866572952)) (node (lf 7852564565) (lf 124809335472216) (lf 7852564565) (lf 7852564565))) (node (node (lf 10847144907794660253702) (lf 1035930175722176519) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 117653516222510) (lf 5973286983) (lf 5973286983)) (node (lf 15101321433) (lf 1080987063388209236) (lf 15101321433) (lf 15101321433)) (node (lf 3383707) (lf 103364831592462) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3440925) (lf 7231979438893234110478) (lf 548899)) (node (lf 12416524453) (lf 1080976068271767559) (lf 12416524453) (lf 12416524453)) (node (lf 5167996995) (lf 1135026961187029038) (lf 5167996995) (lf 5167996995)) (node (lf 1892579) (lf 8412697199984778100822) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3375437) (lf 855771900197453846) (lf 13624270987)) (node (lf 91882494582086001678942224) (lf 1135026961791287386) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092016033906830) (lf 8855419039062914973748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 909387) (lf 1080990362862747750) (lf 909387) (lf 909387))) (node (node (lf 5704425491) (lf 3408249) (lf 103366442352696) (lf 5704425491)) (node (lf 1107989974287270054) (lf 7896044227642150830124) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441748119) (lf 9298194943326812946490) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194321) (lf 124808529707088) (lf 16175194321) (lf 16175194321))) (node (node (lf 6375530511) (lf 123154362794030) (lf 990910677089189936) (lf 6375530511)) (node (lf 13624729795) (lf 1135001672554086444) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956382669815962) (lf 8412679181188222074958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 103364831576076) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 846759203250028564) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1035941170838618117) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 131949851967534) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 1035945570495938646) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891648401540) (lf 3424599) (lf 990900779739562006) (lf 918828891648401540)) (node (lf 12550840499) (lf 125352379449349) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 918836584202731578) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056395) (lf 1130488178395004942) (lf 2056395) (lf 2056395))) (node (node (lf 14429642899) (lf 3383707) (lf 120959031050302) (lf 14429642899)) (node (lf 1531963) (lf 7896134299634698403884) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 981896874993287244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 1044959919260631078) (lf 974947) (lf 974947))) (node (node (lf 3422871587) (lf 9060728878) (lf 120960776110168) (lf 3422871587)) (node (lf 918844288368394372) (lf 963872580610506798) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69825498701903) (lf 1026933972792016974) (lf 69825498701903) (lf 69825498701903)) (node (lf 208915598884972) (lf 972880883000999948) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1368199) (lf 3309875) (lf 6789140490831622602772) (lf 1368199)) (node (lf 97318390243469) (lf 126452897726548) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407143297191) (lf 9298185953719744233562) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957263) (lf 3375461) (lf 990882088310046746) (lf 5435957263)) (node (lf 103916265447589) (lf 1135039056553410672) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 981886979388637242) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 1022431474555158548) (lf 16980517101) (lf 16980517101))) (node (node (lf 12416458905) (lf 963864887183458348) (lf 999917875270238296) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 8043744281021662281772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769369) (lf 8412697194487219961932) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 125905692598437) (lf 1080962875541815348) (lf 999920076709412932) (lf 125905692598437)) (node (lf 118211393151171) (lf 1135019264605519918) (lf 118211393151171) (lf 118211393151171)) (node (lf 123160269373654) (lf 1080981565829988436) (lf 123160269373654) (lf 123160269373654)) (node (lf 1966304) (lf 720658413281001486) (lf 1966304) (lf 1966304)))) (node (node (node (lf 1253521) (lf 3375425) (lf 8560145015501272629268) (lf 1253521)) (node (lf 61026184060943) (lf 1035945568885194757) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300559) (lf 981883680853753908) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807751488355205353373736) (lf 1080987063925211232) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1543675923) (lf 3457387) (lf 103365100175396) (lf 1543675923)) (node (lf 12819308723) (lf 94563637510188) (lf 12819308723) (lf 12819308723)) (node (lf 12544308436063486623812) (lf 8486484160886587736122) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7449927727) (lf 1022425977399590938) (lf 7449927727) (lf 7449927727))) (node (node (lf 119859250946194) (lf 94566926499884) (lf 8560118003799113007142) (lf 119859250946194)) (node (lf 1040447) (lf 8486511174787770613804) (lf 1040447) (lf 1040447)) (node (lf 12765696389844702937114) (lf 1035940072937799756) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549813) (lf 138003609256030) (lf 16980549813) (lf 16980549813))) (node (node (lf 1384489) (lf 102263507845178) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 126450682986542) (lf 7047028805) (lf 7047028805)) (node (lf 15101321377) (lf 1035953265466703956) (lf 15101321377) (lf 15101321377)) (node (lf 3260681) (lf 936836692953399310) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 990896381156114446) (lf 1335429)) (node (lf 15637881001) (lf 1135019265344110668) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 123153758814254) (lf 6107521091) (lf 6107521091)) (node (lf 57731139018789) (lf 981902374967394390) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5167489035) (lf 3490125) (lf 972865490509299734) (lf 5167489035)) (node (lf 131953275011240) (lf 1026943869403299936) (lf 131953275011240) (lf 131953275011240)) (node (lf 44535523155985) (lf 1008905280631341108) (lf 44535523155985) (lf 44535523155985)) (node (lf 109412288176133264657432618) (lf 1135039055815180400) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 3506553) (lf 999900283084193848) (lf 810731505810817156)) (node (lf 1107989973884518550) (lf 8486340038001930223660) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415303) (lf 1080966173606936634) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856689) (lf 16846127264) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288081174635429910) (lf 125353386082350) (lf 972880885953790008) (lf 1288081174635429910)) (node (lf 1613893) (lf 98961684070446) (lf 1613893) (lf 1613893)) (node (lf 139103322218701) (lf 9298122896727891165262) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496542763149099064) (lf 972865489838211084) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 565253) (lf 3506477) (lf 738678309751390228) (lf 565253)) (node (lf 24741897609229) (lf 113258758340686) (lf 24741897609229) (lf 24741897609229)) (node (lf 12248998395249496195084) (lf 7527109350565335220276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9003074083391570215076) (lf 1135024762164019286) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3154239499) (lf 3342681) (lf 990910675344359446) (lf 3154239499)) (node (lf 1466531) (lf 125353386295396) (lf 1466531) (lf 1466531)) (node (lf 132505178595473) (lf 8486421110491804434490) (lf 132505178595473) (lf 132505178595473)) (node (lf 1941613) (lf 1022435872199081998) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 3506559) (lf 972885282389688388) (lf 3825410071)) (node (lf 11585104749883086422042) (lf 8855364991469339918380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777753) (lf 1080976068271833164) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 120958091026480) (lf 679987) (lf 679987))) (node (node (lf 8338730055520019054755) (lf 918833288956182580) (lf 7674737351848366751806) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 1035930175722176558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376087639) (lf 1035941172046774350) (lf 6376087639) (lf 6376087639)) (node (lf 16980484317) (lf 990896381021896716) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 598041) (lf 3473717) (lf 990882087907393556) (lf 598041)) (node (lf 103915460010125) (lf 8926462036) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 8855355988668131672116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870067985174806694) (lf 9298194960918998990938) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731956877) (lf 3506533) (lf 120958896783386) (lf 9731956877)) (node (lf 134702591025317) (lf 138547391594616) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 102262635135034) (lf 5704933395) (lf 5704933395)) (node (lf 15906676941) (lf 1044959918052671508) (lf 15906676941) (lf 15906676941))) (node (node (lf 221203) (lf 1008900883591462956) (lf 1044957170078908510) (lf 221203)) (node (lf 139100906021037) (lf 8855401020266358947884) (lf 139100906021037) (lf 139100906021037)) (node (lf 103972048137830297449857048) (lf 981896877409255500) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007157) (lf 1022435875957178438) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 98965107179572) (lf 990910678565584966) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 981897974504865838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1843297) (lf 1008926169741606996) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 990874390923231246) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646745) (lf 3506497) (lf 990900779605344276) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 117656670634070) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 98964100251700) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789388457) (lf 1135030259856408672) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10134659219) (lf 3375473) (lf 855775199403425830) (lf 10134659219)) (node (lf 12819308695) (lf 1026915279751725100) (lf 12819308695) (lf 12819308695)) (node (lf 12544308434414017740820) (lf 981886981804605498) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194343) (lf 138003474497562) (lf 16175194343) (lf 16175194343))) (node (node (lf 156132396138508) (lf 98964972404782) (lf 8560118009296671146032) (lf 156132396138508)) (node (lf 8523341871) (lf 8855464070661142249516) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350219) (lf 112158642733132) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523817079) (lf 990869992742436876) (lf 8523817079) (lf 8523817079))) (node (node (lf 7046766631) (lf 102263037575175) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 981902372551442478) (lf 13490512069) (lf 13490512069)) (node (lf 15101305041) (lf 125352782102612) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 1044923084010487822) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 990900779202691086) (lf 1335431)) (node (lf 3154468899) (lf 112159246762060) (lf 3154468899) (lf 3154468899)) (node (lf 14698520779) (lf 1135032458745249838) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 8486529212276024311894) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5167751181) (lf 3244369) (lf 8191093041535610290198) (lf 5167751181)) (node (lf 1080961228892078224) (lf 123154228772960) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843418129) (lf 8855473082258443518004) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941707) (lf 124805308317708) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 3375485) (lf 118759873577048) (lf 98966248267908)) (node (lf 8120639541) (lf 7896125292435443646508) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 927853679062138956) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175145169) (lf 1022413883442593828) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805772432) (lf 131950321729582) (lf 8191237175415384080440) (lf 10805772432)) (node (lf 55531042086981) (lf 1026919677798285358) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553297944780) (lf 8855419053356566134862) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007675) (lf 846766899294666764) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1613957) (lf 3440943) (lf 103364831641620) (lf 1613957)) (node (lf 11068532859376786292748) (lf 117653516222471) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531337228) (lf 8264979113515059462196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108203214782563847118798886) (lf 8486511200076538052698) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113809185431691) (lf 3473755) (lf 828750302701617178) (lf 113809185431691)) (node (lf 1482805) (lf 126452763656294) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 918836587021303866) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 1130525561790906382) (lf 7584194605) (lf 7584194605))) (node (node (lf 5973155865) (lf 810742499852582956) (lf 936857584882286662) (lf 5973155865)) (node (lf 103916399648939) (lf 963864884029325356) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 8043744298613848326220) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 124807724630084) (lf 2007267) (lf 2007267))) (node (node (lf 55528894341157) (lf 963869285229969460) (lf 990910678028714046) (lf 55528894341157)) (node (lf 47834057990211) (lf 102263037575214) (lf 47834057990211) (lf 47834057990211)) (node (lf 69825364418639) (lf 9298239990318203011150) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 8560172032700990390284) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1187975) (lf 3277113) (lf 846777894947979284) (lf 1187975)) (node (lf 8707709976289488486564) (lf 138546787287047) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 8265069185507607035956) (lf 1695823) (lf 1695823)) (node (lf 57731273498665) (lf 1135026961187274842) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715085) (lf 3424615) (lf 990899680496353306) (lf 10805715085)) (node (lf 134702859460757) (lf 8926511224) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134467) (lf 8412679170193105797178) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 1130507970141470742) (lf 15906480301) (lf 15906480301))) (node (node (lf 3959644179) (lf 1035922479140667397) (lf 990888686051000356) (lf 3959644179)) (node (lf 138551150198956) (lf 8265123224305089069100) (lf 138551150198956) (lf 138551150198956)) (node (lf 1008925627905540248) (lf 1008918475173527628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131061) (lf 1022435876628267088) (lf 8121131061) (lf 8121131061))) (node (node (lf 1368103) (lf 102263507550266) (lf 999920077514719312) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1080977167783411758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 193520556769360) (lf 1135026961187029076) (lf 193520556769360) (lf 193520556769360)) (node (lf 3449251) (lf 990876589946519566) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1812045835) (lf 3195205) (lf 999920073488187412) (lf 1812045835)) (node (lf 62125695688749) (lf 1135024762902249558) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439662223) (lf 8265105214304626065460) (lf 122609439662223) (lf 122609439662223)) (node (lf 1049465172316979368) (lf 1035953267077333092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403111059) (lf 3482023) (lf 999890387479543846) (lf 10403111059)) (node (lf 16577405079) (lf 94566456082476) (lf 16577405079) (lf 16577405079)) (node (lf 52232775720983) (lf 1008908579166224442) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 124805711134758) (lf 1974385) (lf 1974385))) (node (node (lf 19059081228) (lf 113258623778862) (lf 936852088397889584) (lf 19059081228)) (node (lf 21475344440) (lf 8855473077860397006892) (lf 21475344440) (lf 21475344440)) (node (lf 122610245066955) (lf 1008919572671791182) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800663) (lf 990873291277369356) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825606697) (lf 112159112200268) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 117655797940270) (lf 14027399365) (lf 14027399365)) (node (lf 15101272225) (lf 126452293746772) (lf 15101272225) (lf 15101272225)) (node (lf 3277077) (lf 846773496498749454) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286727) (lf 3326231) (lf 891816089842401294) (lf 286727)) (node (lf 12416524455) (lf 1026932871938015239) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1035947767908483118) (lf 15638143177) (lf 15638143177)) (node (lf 843875) (lf 8456699988) (lf 843875) (lf 843875))) (node (node (lf 13624254603) (lf 3227975) (lf 792721505414152214) (lf 13624254603)) (node (lf 7583703085) (lf 1035947767908483079) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 8265123228703135580212) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 893003) (lf 1135032458879664228) (lf 893003) (lf 893003))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 936845490254381104) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 810742499382820908) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038389123694614) (lf 1026922978078392378) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312604388730732592) (lf 124807321747518) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6375563279) (lf 117653515911175) (lf 990896383437815856) (lf 6375563279)) (node (lf 13356277955) (lf 1080958477025542188) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675162) (lf 113258154065998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440295513) (lf 990876589812301836) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1335443) (lf 3162407) (lf 999920073085534222) (lf 1335443)) (node (lf 12550774955) (lf 981897977524863054) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 126452293746734) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 8855473100950141190230) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918813498284261508) (lf 3424597) (lf 120958896750614) (lf 918813498284261508)) (node (lf 3959840787) (lf 1035953265466703877) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461164236816) (lf 1135006070466347060) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958059) (lf 124809334849548) (lf 1958059) (lf 1958059))) (node (node (lf 10268893331) (lf 3506557) (lf 891817190561988670) (lf 10268893331)) (node (lf 12416622761) (lf 918828890037256236) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 9298086866831360507980) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 1022425978204897318) (lf 974965) (lf 974965))) (node (node (lf 123156108083344) (lf 138547391594542) (lf 936856487249707076) (lf 123156108083344)) (node (lf 125907571876035) (lf 918836583665713198) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338139) (lf 1008919574282502222) (lf 6510338139) (lf 6510338139)) (node (lf 1711436586065756268) (lf 846777894411108364) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 581639) (lf 3309873) (lf 120957017686036) (lf 581639)) (node (lf 95119232770189) (lf 126450682986501) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9297996781644673400884) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805324288167) (lf 8486529214475047567450) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3408225) (lf 120957017735194) (lf 1187857)) (node (lf 11363716797751741415444) (lf 126452897923174) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8855446076609906966672) (lf 9298086856935755857978) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389500973) (lf 1022421578950361108) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780629) (lf 94566926155820) (lf 999913477223727184) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 94566053740588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 9298122895628379537484) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023603) (lf 1022424880303865918) (lf 2023603) (lf 2023603))) (node (node (lf 125905692565667) (lf 1026919680013271092) (lf 990910678431367236) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1026932871938015278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025195727) (lf 981902372551442516) (lf 123710025195727) (lf 123710025195727)) (node (lf 16980517089) (lf 1044956069225103372) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1253509) (lf 3506491) (lf 120958896734228) (lf 1253509)) (node (lf 34637904994343) (lf 981902375571374166) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 9298086853637220974644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500738633) (lf 8855473106447699329120) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 3359083) (lf 8191327230915257237530) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 810742494416715820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 963872583295090746) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 1130525562327777302) (lf 7584210991) (lf 7584210991))) (node (node (lf 120409073868939) (lf 94566053412869) (lf 6789194543922755797030) (lf 120409073868939)) (node (lf 8523341883) (lf 9298140892434703007788) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 8855473095452583051340) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 1022439175700070488) (lf 7852564533) (lf 7852564533))) (node (node (lf 15503532199) (lf 1080966174076698682) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 119852807913518) (lf 7047028807) (lf 7047028807)) (node (lf 123710025179297) (lf 123153356161108) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 855771899660582926) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 7305766415188206534670) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1080976069815566412) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 119855223881774) (lf 6107537483) (lf 6107537483)) (node (lf 1859779) (lf 8855419057754612645974) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3391821) (lf 882793497961725974) (lf 11476885643)) (node (lf 132503030833321) (lf 1135026961925505114) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 981883682867068980) (lf 1712209) (lf 1712209)) (node (lf 909355) (lf 1135033558257041510) (lf 909355) (lf 909355))) (node (node (lf 5704458261) (lf 3424633) (lf 936849888300892216) (lf 5704458261)) (node (lf 1107989974287270038) (lf 8043618180232095678508) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610110881991) (lf 1035930177333149754) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194289) (lf 118757994029144) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375858199) (lf 125351036829701) (lf 999920075367235632) (lf 6375858199)) (node (lf 14161600707) (lf 837768490630152238) (lf 14161600707) (lf 14161600707)) (node (lf 123709890977997) (lf 8486466157483194499150) (lf 123709890977997) (lf 123709890977997)) (node (lf 13872496543863466164312) (lf 855771899526365196) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 106501) (lf 3391789) (lf 990874391325884436) (lf 106501)) (node (lf 837764100167843978) (lf 113257751363589) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 138546787581998) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074085041039229092) (lf 1080981566367072342) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3473751) (lf 8191246163922941165590) (lf 1171471)) (node (lf 12148170915) (lf 125353252028516) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595529) (lf 7896125300132025040954) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056363) (lf 124805308334094) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 3408255) (lf 999903581619077182) (lf 963853893275631750)) (node (lf 11585104751532957909034) (lf 8043708252224643252268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076770979996205891734) (lf 1008918473160163404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974931) (lf 1022418282294476848) (lf 974931) (lf 974931))) (node (node (lf 11208532131) (lf 837768490630152197) (lf 122060556173406) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 981886979388424238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338127) (lf 9298185947122674466894) (lf 6510338127) (lf 6510338127)) (node (lf 1711436586065756268) (lf 120958896668684) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1630343) (lf 3375413) (lf 846766899831537684) (lf 1630343)) (node (lf 130304007577765) (lf 131950321729620) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 8043699249423435006004) (lf 130306960629901) (lf 130306960629901)) (node (lf 9076870068535266394310) (lf 1026940570264436826) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3391845) (lf 846773497304055834) (lf 3288473613)) (node (lf 103916265447573) (lf 131950321844336) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1008908577555513402) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 1022435872601735188) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563942553) (lf 963864884028997639) (lf 1044953871544025176) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 8265105209906579554348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103971162662587912732344344) (lf 8855419052257054507084) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 124809335308356) (lf 1859763) (lf 1859763))) (node (node (lf 125906229469349) (lf 98964099989509) (lf 7969930297422576746566) (lf 125906229469349)) (node (lf 127007486173379) (lf 112158642372654) (lf 127007486173379) (lf 127007486173379)) (node (lf 123160269373646) (lf 117655797940308) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162371) (lf 6124994650483552600078) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384593) (lf 3408193) (lf 990899680093700116) (lf 1384593)) (node (lf 25841409253391) (lf 1035945571099918422) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945543) (lf 1008905279020630068) (lf 122609573945543) (lf 122609573945543)) (node (lf 132506789404901) (lf 1080987064327864416) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3506539) (lf 855774099891798052) (lf 1812111379)) (node (lf 12416606375) (lf 963864884029014060) (lf 12416606375) (lf 12416606375)) (node (lf 12544182333624451366932) (lf 8855419042361449857082) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523735119) (lf 1022431474957811738) (lf 8523735119) (lf 8523735119))) (node (node (lf 119859250946186) (lf 94566456066055) (lf 990906278371524646) (lf 119859250946186)) (node (lf 4228341807) (lf 1008900882584829996) (lf 4228341807) (lf 4228341807)) (node (lf 12765696388194831515674) (lf 1080976068808933452) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16443547829) (lf 127558584336488) (lf 16443547829) (lf 16443547829))) (node (node (lf 2751782949) (lf 102263642062906) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 8053751854) (lf 5973352521) (lf 5973352521)) (node (lf 123709890961617) (lf 1080989262411497556) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 972865489972428814) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8191210130727875624974) (lf 1597573)) (node (lf 1400875) (lf 112158642372613) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 1035953265466703918) (lf 6107521035) (lf 6107521035)) (node (lf 107598678076773038304280644) (lf 8855446079352376918102) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217674763) (lf 3457359) (lf 120957017702422) (lf 42334217674763)) (node (lf 1080961228892078224) (lf 1035951066443415557) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192783) (lf 1008905281033994292) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958125) (lf 131949852033136) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 3539321) (lf 104466222415934) (lf 83572884127876)) (node (lf 1515577) (lf 8855274919476792344620) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1135009369001230394) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177937) (lf 124809469231198) (lf 16175177937) (lf 16175177937))) (node (node (lf 1288081174635429902) (lf 126452763508782) (lf 120958897029176) (lf 1288081174635429902)) (node (lf 46734412128323) (lf 963869282075574318) (lf 46734412128323) (lf 46734412128323)) (node (lf 123160135155916) (lf 963883578411368526) (lf 123160135155916) (lf 123160135155916)) (node (lf 1024123) (lf 120957017620492) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3522861) (lf 747685509006147604) (lf 1155205)) (node (lf 26941055082509) (lf 1135020364117164039) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 7600896326860307644468) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 117656200872022) (lf 1892455) (lf 1892455))) (node (node (lf 5301723147) (lf 3359067) (lf 999920073622405142) (lf 5301723147)) (node (lf 1466515) (lf 1080990361923141637) (lf 1466515) (lf 1466515)) (node (lf 123709085556937) (lf 8855355991966666555450) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194661) (lf 124809334865934) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3539327) (lf 120959433703492) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 927836089292013612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 112158239785036) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 124809335144496) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 927840488210939956) (lf 8191246185913173721150) (lf 1351717)) (node (lf 1630279) (lf 1080966172666970158) (lf 1630279) (lf 1630279)) (node (lf 69825364451407) (lf 9298194954321929224270) (lf 69825364451407) (lf 69825364451407)) (node (lf 16980484285) (lf 8191210129628363997196) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 598057) (lf 3506485) (lf 846773496901402644) (lf 598057)) (node (lf 130303739076749) (lf 8053751815) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 918833288083767348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908841) (lf 1035947769519194202) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 3539301) (lf 1044938477978583066) (lf 10805715087)) (node (lf 134702591025301) (lf 138546787581959) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107619411) (lf 1135009369000935482) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 1130488178931875862) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 1026915281966759980) (lf 8560036937906308562980) (lf 221195)) (node (lf 139100905971885) (lf 963864886311043116) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622509769) (lf 8412724216084984234060) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389599349) (lf 124809335324742) (lf 8389599349) (lf 8389599349))) (node (node (lf 8412526037914533249156) (lf 1135006071070359604) (lf 8560262136579375169606) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1008919572671741998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332690018385) (lf 1026940568519524436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3285391) (lf 8191029986742780477454) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646761) (lf 3522881) (lf 8560181044298291658772) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 117656804851798) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439695047) (lf 1135006070466052148) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080992019110461640) (lf 8855473108646722584676) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403094675) (lf 3408241) (lf 936839992696242214) (lf 10403094675)) (node (lf 16577454265) (lf 1035922479140683820) (lf 16577454265) (lf 16577454265)) (node (lf 12544308436063486509076) (lf 8412724206189379584058) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175194319) (lf 1022439171539320858) (lf 16175194319) (lf 16175194319))) (node (node (lf 19059130388) (lf 98959536537607) (lf 855787295105073200) (lf 19059130388)) (node (lf 1564858) (lf 1026915281094344748) (lf 1564858) (lf 1564858)) (node (lf 122610379350171) (lf 1135019264740130892) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147495) (lf 720657313635139596) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288670245) (lf 102263642112058) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1008923970718318638) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 1080990361923141716) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162383) (lf 990882087504740366) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 8191246159524894654478) (lf 1597575)) (node (lf 3959808043) (lf 113255335444487) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 125352782102574) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132933) (lf 8855464093750886432854) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 8191102048734865047574) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 123154362990688) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 1035926878395613236) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941675) (lf 124807187365900) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3391869) (lf 14765490336) (lf 1237015)) (node (lf 66524279119913) (lf 8043699245025388494892) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 7896134317226884448332) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175145137) (lf 1022418281489170468) (lf 16175145137) (lf 16175145137))) (node (node (lf 123156108083344) (lf 131950455947310) (lf 990906279579484216) (lf 123156108083344)) (node (lf 97926090784102505085681668) (lf 1080962874132037678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138553499295948) (lf 981897976518230094) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 7231862344203410636812) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3457327) (lf 855771900063236116) (lf 1105927)) (node (lf 11068532857727317475340) (lf 117656804573268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 8412553066105004310580) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563297027211302) (lf 8855446081551400173658) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 79174434898054) (lf 3490139) (lf 103364831690778) (lf 79174434898054)) (node (lf 31339638464533) (lf 126451891093511) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 8043708259921224646714) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501029) (lf 1044959917650018318) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893333) (lf 837764097616855084) (lf 120959567921222) (lf 10268893333)) (node (lf 103916399648923) (lf 981879282807242796) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 8265105227498765598796) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007251) (lf 118759873077336) (lf 2007251) (lf 2007251))) (node (node (lf 88253503491431971867082756) (lf 981883683739484212) (lf 999920076306759742) (lf 88253503491431971867082756)) (node (lf 56630687883331) (lf 927853678659469358) (lf 56630687883331) (lf 56630687883331)) (node (lf 6376054863) (lf 1080977168723214414) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902529086) (lf 990900779068473356) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253511) (lf 3359035) (lf 7010591491709087449108) (lf 1253511)) (node (lf 8707655931444491223180) (lf 138547525812308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 8412643138097551884340) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528037642343) (lf 119855224127578) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3457383) (lf 990900780007997466) (lf 11879456909)) (node (lf 134702322458773) (lf 8456699911) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 8486466146488078221370) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1022425977131155478) (lf 1957999) (lf 1957999))) (node (node (lf 3959644171) (lf 1080958476085460997) (lf 990893084097576996) (lf 3959644171)) (node (lf 138551150149804) (lf 8412697176895033917484) (lf 138551150149804) (lf 138551150149804)) (node (lf 123159866687640) (lf 8855464088253328293964) (lf 123159866687640) (lf 123159866687640)) (node (lf 8389566565) (lf 124809335406672) (lf 8389566565) (lf 8389566565))) (node (node (lf 56628003282983) (lf 1008908580172857402) (lf 999920078051590232) (lf 56628003282983)) (node (lf 1646665) (lf 113257751363630) (lf 1646665) (lf 1646665)) (node (lf 123710025212121) (lf 119855223881812) (lf 123710025212121) (lf 123710025212121)) (node (lf 3482023) (lf 747685508603494414) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1812062219) (lf 3260741) (lf 1044956069761974292) (lf 1812062219)) (node (lf 3288719377) (lf 117656804900950) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 8855401024664405458996) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080992019110232232) (lf 1080989262948466788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013723795) (lf 3539313) (lf 1044926383753330726) (lf 12013723795)) (node (lf 12819259543) (lf 8264952087519248678956) (lf 12819259543) (lf 12819259543)) (node (lf 48934106488855) (lf 1008908579568877626) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 124806382223408) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127759) (lf 113254932529159) (lf 972880885416919088) (lf 1812127759)) (node (lf 21475344432) (lf 1035922480349102124) (lf 21475344432) (lf 21475344432)) (node (lf 122610245066907) (lf 1026933971449708622) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798679) (lf 720658413146783756) (lf 7986798679) (lf 7986798679))) (node (node (lf 7046832169) (lf 112155823800327) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1135024762163740718) (lf 14564270277) (lf 14564270277)) (node (lf 15101206689) (lf 131949449314388) (lf 15101206689) (lf 15101206689)) (node (lf 3326229) (lf 7674638246268285353998) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286739) (lf 3375389) (lf 120958896685070) (lf 286739)) (node (lf 15637749927) (lf 1035940071326973957) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1080983764853276718) (lf 1663051) (lf 1663051)) (node (lf 811075) (lf 138546921832532) (lf 811075) (lf 811075))) (node (node (lf 10403045515) (lf 3260743) (lf 828750302433181718) (lf 10403045515)) (node (lf 7583703081) (lf 119854821228549) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 8412697181293080428596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 892971) (lf 1080990362460094566) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 3252619) (lf 120958091526192) (lf 1220629)) (node (lf 16577257623) (lf 7600896322462261133356) (lf 16577257623) (lf 16577257623)) (node (lf 122610110882003) (lf 8855473085556978401338) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175194345) (lf 124807724400708) (lf 16175194345) (lf 16175194345))) (node (node (lf 6375858203) (lf 117656804573230) (lf 990899681972748336) (lf 6375858203)) (node (lf 13624713411) (lf 1135001672419835948) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029609626) (lf 8043744299713359953998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440164409) (lf 792721504743063564) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1044956069359321102) (lf 1597587)) (node (lf 11611234443) (lf 1008919575289135182) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 131949449314350) (lf 14698504331) (lf 14698504331)) (node (lf 134706081079461) (lf 1035945570093285462) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 990896381692985366) (lf 7527046280383705464964)) (node (lf 11289668610479358230546) (lf 1080989262411497479) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085573325) (lf 98964503199796) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859787) (lf 1022439170599796748) (lf 1859787) (lf 1859787))) (node (node (lf 118207768879251) (lf 3539325) (lf 936853186835775550) (lf 118207768879251)) (node (lf 12416622745) (lf 9298077842039919706156) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 927853681880711244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 1022431475763118118) (lf 958547) (lf 958547))) (node (node (lf 1335331) (lf 8456093701) (lf 120959433932868) (lf 1335331)) (node (lf 125907840311491) (lf 927843783054671918) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825498701911) (lf 1008919574685155406) (lf 69825498701911) (lf 69825498701911)) (node (lf 1711436586065756268) (lf 7231952416195958210572) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1171591) (lf 3195187) (lf 999887088139354132) (lf 1171591)) (node (lf 103915460059277) (lf 126452763508820) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 837768495193604148) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608413863) (lf 8855464095949909688410) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3490145) (lf 999887088542007322) (lf 1140973581)) (node (lf 101716973740197) (lf 131950321795184) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906933904) (lf 927843786276061242) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7315497005) (lf 1022424877485293588) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 94563637493767) (lf 1044949473497514064) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 1135001672419541036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426865689) (lf 963882478899740748) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056419) (lf 1022435875420307518) (lf 2056419) (lf 2056419))) (node (node (lf 125906229436579) (lf 1035926877187244037) (lf 8191327254005001420868) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1035940071326973998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 1008923970718318676) (lf 123710025162959) (lf 123710025162959)) (node (lf 2064624) (lf 720657313769357326) (lf 2064624) (lf 2064624)))) (node (node (node (lf 1384581) (lf 3522875) (lf 999902481302142996) (lf 1384581)) (node (lf 26941189316623) (lf 1008923973335646294) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 927840487741177908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500738601) (lf 1035951067651424352) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7674638256168252850316) (lf 3391851) (lf 999920073890840602) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 837764092583591980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 8265123232001670463546) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523735143) (lf 124805308432410) (lf 8523735143) (lf 8523735143))) (node (node (lf 102264984453258) (lf 94566926450732) (lf 846773498109362214) (lf 102264984453258)) (node (lf 516143) (lf 981879285223211052) (lf 516143) (lf 516143)) (node (lf 12765696389844703002698) (lf 1035940072535146572) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 7852433461) (lf 1044959922616074328) (lf 7852433461) (lf 7852433461))) (node (node (lf 15503515811) (lf 1080966174210916410) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 123151745450030) (lf 5436416069) (lf 5436416069)) (node (lf 15101321425) (lf 1135030259721961556) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 882793497424855054) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 7674701296663068655630) (lf 1138821)) (node (lf 12416589993) (lf 112158239719429) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 1026943867054456878) (lf 5167996939) (lf 5167996939)) (node (lf 1859747) (lf 981902374564741206) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3440973) (lf 891800697216483350) (lf 13624369291)) (node (lf 132503030833297) (lf 119855828156506) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 981883683269722164) (lf 53331750412365) (lf 53331750412365)) (node (lf 811051) (lf 126452293894246) (lf 811051) (lf 811051))) (node (node (lf 5704687637) (lf 3449251) (lf 972878685319921720) (lf 5704687637)) (node (lf 1107986675349635222) (lf 8264979109117012951084) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653084887) (lf 1080966173204283450) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177961) (lf 124809066578008) (lf 16175177961) (lf 16175177961))) (node (node (lf 6375858191) (lf 125353251864622) (lf 1044956071641022512) (lf 6375858191)) (node (lf 14161633475) (lf 918833285130780718) (lf 14161633475) (lf 14161633475)) (node (lf 139103322218715) (lf 8855401038958056620110) (lf 139103322218715) (lf 139103322218715)) (node (lf 13872496543863466164280) (lf 882793497290637324) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 172037) (lf 3440941) (lf 720660612706942996) (lf 172037)) (node (lf 1417261) (lf 113258624122958) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8456699950) (lf 44535388872717) (lf 44535388872717)) (node (lf 8707908163813707907236) (lf 9298239994716249522262) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3154255887) (lf 3277145) (lf 990906277297782806) (lf 3154255887)) (node (lf 12148170899) (lf 125352782102533) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 8043699252721969889338) (lf 132506252353743) (lf 132506252353743)) (node (lf 1663147) (lf 1022408384407977998) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 3441023) (lf 1044939577892864062) (lf 1253401)) (node (lf 11585104751532957909018) (lf 8265069181109560524844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002144061472918) (lf 1026932871938080844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974899) (lf 124807187660848) (lf 974899) (lf 974899))) (node (node (lf 11476967587) (lf 837768495663366196) (lf 990899682912272446) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1008908577555300398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523620447) (lf 1026933973194670158) (lf 8523620447) (lf 8523620447)) (node (lf 16980549853) (lf 999902480765272076) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 204817) (lf 3391797) (lf 7010501419716539875348) (lf 204817)) (node (lf 103915728511117) (lf 131950455947348) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266394278) (lf 8855473103149164445786) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3424613) (lf 990888685379911706) (lf 5435957261)) (node (lf 134702859493557) (lf 131950456062064) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107603027) (lf 1035930175722389562) (lf 6107603027) (lf 6107603027)) (node (lf 16175177901) (lf 124809334915092) (lf 16175177901) (lf 16175177901))) (node (node (lf 14564139161) (lf 981879285692973100) (lf 122060555944030) (lf 14564139161)) (node (lf 103916399665325) (lf 8412679162496524402732) (lf 103916399665325) (lf 103916399665325)) (node (lf 103972048106303450790821912) (lf 981896877006602316) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1728691) (lf 1044959921273897028) (lf 1728691) (lf 1728691))) (node (node (lf 125906229502117) (lf 98964972961844) (lf 990906280519008326) (lf 125906229502117)) (node (lf 127008023044291) (lf 113255335444526) (lf 127008023044291) (lf 127008023044291)) (node (lf 123160269340878) (lf 1135024762163740756) (lf 123160269340878) (lf 123160269340878)) (node (lf 3187075) (lf 846759202847375374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646737) (lf 3440961) (lf 8191237155624174780436) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1080981567373705302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1026919677798547508) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789404841) (lf 1135030259722158176) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812127763) (lf 3539307) (lf 120957286219812) (lf 1812127763)) (node (lf 12416606359) (lf 981879282806931500) (lf 12416606359) (lf 12416606359)) (node (lf 12544308436063486623764) (lf 981886981401952314) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523735087) (lf 1022435873004388378) (lf 8523735087) (lf 8523735087))) (node (node (lf 981886983751221386) (lf 94567060717612) (lf 846777896827027504) (lf 981886983751221386)) (node (lf 69823216705583) (lf 1008900882987483180) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825607806998102042) (lf 1080976069211586636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 138554908639412) (lf 720654015100207116) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3288670247) (lf 1135009369605242938) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 138546787287086) (lf 7047094345) (lf 7047094345)) (node (lf 15101305049) (lf 125352379449428) (lf 15101305049) (lf 15101305049)) (node (lf 3326217) (lf 120957017636878) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560145012202737745934) (lf 1138823)) (node (lf 3154485291) (lf 112159112544332) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 1080989262411497518) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280612) (lf 1008923972329013334) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3020038157) (lf 3178833) (lf 999887088273571862) (lf 3020038157)) (node (lf 131953275011216) (lf 1035951068658057312) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843434513) (lf 1026919679140855860) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941731) (lf 1135039055949430896) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 3187075) (lf 107764757299268) (lf 810731505810817156)) (node (lf 3825639465) (lf 837764097147093036) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 102263038083130) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175177905) (lf 127558583844968) (lf 16175177905) (lf 16175177905))) (node (node (lf 1288081174635397134) (lf 126450682675207) (lf 990896383974686776) (lf 1288081174635397134)) (node (lf 55531042021443) (lf 981883680853491758) (lf 55531042021443) (lf 55531042021443)) (node (lf 138553499295962) (lf 8265123242996786741326) (lf 138553499295962) (lf 138553499295962)) (node (lf 1040507) (lf 999887087602483212) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1220741) (lf 3359023) (lf 792721505279934484) (lf 1220741)) (node (lf 11068262641749675245580) (lf 1135020364855738446) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386380) (lf 7896044232040197341236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 57731273252903) (lf 1135024762298269782) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5301985295) (lf 3391835) (lf 8560289131788860375062) (lf 5301985295)) (node (lf 12550824099) (lf 1080990363332509798) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 918836586618650682) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389533805) (lf 138003474399246) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410069) (lf 9060728837) (lf 999906880153960516) (lf 3825410069)) (node (lf 105016045559979) (lf 9298086849239174463532) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882133) (lf 1135019264605585484) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 1044959919931719728) (lf 2023669) (lf 2023669))) (node (node (lf 55528357404707) (lf 927840488345157684) (lf 990906279982137406) (lf 55528357404707)) (node (lf 47834058006599) (lf 102262634922030) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087631) (lf 1035941172449427534) (lf 6376087631) (lf 6376087631)) (node (lf 16980353213) (lf 7969876222341210996748) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 7674638249566820237332) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 138546787287045) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 918833288486420532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243941) (lf 1080983765390327898) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456911) (lf 3359079) (lf 990896381961420826) (lf 11879456911)) (node (lf 103915996881045) (lf 138547525812344) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586627) (lf 102263037788218) (lf 6107586627) (lf 6107586627)) (node (lf 16980484301) (lf 124805308399638) (lf 16980484301) (lf 16980484301))) (node (node (lf 483355) (lf 1026915279751708679) (lf 846773497975144484) (lf 483355)) (node (lf 103916332548268) (lf 9298122878036193493036) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709622509721) (lf 8486511192379956658252) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131109) (lf 1022439174492110918) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412526040113556504708) (lf 98964973010996) (lf 999920076843630662) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1026933971449659438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 193520556818520) (lf 1080983764853276756) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293443) (lf 720660612304289806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379454317793767374980) (lf 3547567) (lf 990906277163565076) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1135024762163740677) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 98964502904884) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080992019110461608) (lf 1035953266674679908) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013707411) (lf 3441009) (lf 972868789715271718) (lf 12013707411)) (node (lf 12416508055) (lf 1080958476085477420) (lf 12416508055) (lf 12416508055)) (node (lf 1761367) (lf 8486511182484352008250) (lf 1761367) (lf 1761367)) (node (lf 16040911055) (lf 1130525562596212762) (lf 16040911055) (lf 16040911055))) (node (node (lf 19059130380) (lf 102263507337262) (lf 882808892869345328) (lf 19059130380)) (node (lf 4228325425) (lf 9298185928430976794668) (lf 4228325425) (lf 4228325425)) (node (lf 121510733439131) (lf 963883575726997582) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147479) (lf 846758103201513484) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825541157) (lf 927853682484691020) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1026938369496236078) (lf 14564270279) (lf 14564270279)) (node (lf 15101304993) (lf 126451891093588) (lf 15101304993) (lf 15101304993)) (node (lf 3178773) (lf 846767998940528654) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 990906276760911886) (lf 1204363)) (node (lf 3154468875) (lf 113258758045774) (lf 3154468875) (lf 3154468875)) (node (lf 13893198019) (lf 1080990361923141678) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132901) (lf 1026938370838528086) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552835723) (lf 3342673) (lf 846773497035620374) (lf 112711552835723)) (node (lf 3959857203) (lf 1135030260460388448) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1035926878798266420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958115) (lf 1022425976460066828) (lf 1958115) (lf 1958115))) (node (node (lf 5838675991) (lf 3416479) (lf 122058408460382) (lf 5838675991)) (node (lf 8120639529) (lf 8265060173910305767468) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 8265069198701746569292) (lf 135804653068487) (lf 135804653068487)) (node (lf 132506789224625) (lf 1022435873675477028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15033704600) (lf 8053440517) (lf 990910677626060856) (lf 15033704600)) (node (lf 97926681079912863791333380) (lf 98964099989550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 9298140911126400680014) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 990883186882166796) (lf 2056411) (lf 2056411)))) (node (node (node (lf 122887) (lf 3522863) (lf 891800697082265620) (lf 122887)) (node (lf 11068532859376786243596) (lf 123154228576340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849485) (lf 8486340042399976734772) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407277777095) (lf 1008926171352268890) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927820697673220230) (lf 3539291) (lf 855771900465889306) (lf 927820697673220230)) (node (lf 11363716797751741530148) (lf 1135033558256893957) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8855446076609906966728) (lf 8486430117691059191866) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7315693645) (lf 124805308383252) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 918828890909671468) (lf 999907979665588294) (lf 10805780631)) (node (lf 103916399583387) (lf 1008900880974118956) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 8412679180088710447180) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007219) (lf 124809066807384) (lf 2007219) (lf 2007219))) (node (node (lf 88255274414891845003001860) (lf 1008905281503756340) (lf 7969930296323065118788) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 112155823800366) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523604055) (lf 1135020364117508174) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 990906276626694156) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1384583) (lf 3391803) (lf 990893083023835156) (lf 1384583)) (node (lf 8707709976289488486540) (lf 8926511188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 8486430114392524308532) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500755017) (lf 1135026961321525338) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 3228009) (lf 990906277566218266) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 9060728952) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 8855401027962940342330) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 1022435872735952918) (lf 7584211047) (lf 7584211047))) (node (node (lf 6107389979) (lf 1080958477495304236) (lf 120958896865316) (lf 6107389979)) (node (lf 1564735) (lf 8486484153190006341676) (lf 1564735) (lf 1564735)) (node (lf 119311374549144) (lf 1026932873280389196) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389566549) (lf 1022439175163199568) (lf 8389566549) (lf 8389566549))) (node (node (lf 56628003266595) (lf 1026922978548154426) (lf 1044956074325377112) (lf 56628003266595)) (node (lf 4899528773) (lf 1135020364117164078) (lf 4899528773) (lf 4899528773)) (node (lf 15101321437) (lf 1026943867054456916) (lf 15101321437) (lf 15101321437)) (node (lf 3514795) (lf 792721504877281294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 3342661) (lf 720660612841160726) (lf 9597722763)) (node (lf 7583703087) (lf 1008926172224684122) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 963869284357554228) (lf 131406606491791) (lf 131406606491791)) (node (lf 1080992018976014504) (lf 1080989263351119972) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161207443) (lf 3359091) (lf 103365905481776) (lf 14161207443)) (node (lf 12013854871) (lf 8412526040109193527340) (lf 12013854871) (lf 12013854871)) (node (lf 52232641372183) (lf 8486529196882861523002) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992464) (lf 124806919094328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228079639) (lf 113258757996590) (lf 120958896963632) (lf 4228079639)) (node (lf 175926021652528) (lf 9298194935630231552044) (lf 175926021652528) (lf 175926021652528)) (node (lf 122610245001371) (lf 1080977167783460942) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781975) (lf 846759202713157644) (lf 16577781975) (lf 16577781975))) (node (node (lf 7046897705) (lf 112159246417996) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 117656200593454) (lf 15638012101) (lf 15638012101)) (node (lf 8302034753247350751392) (lf 1135039055815114836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162391) (lf 990888684574605326) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p40818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b3e3e187cf04dd4b3634988bb11f623aa42cc6f3193a1de436e86a50d2a4b3412d827706d202dc42c52cd8ef21044964c7bb125224b43f187d9123622dc95e8ca506a6310c0af9236a57b1e642b387270f514ae622d83230df6079c37c41b1864606c495bc1e7193906c60d88779194d06c60d892b719421bd424b8ca6a56f4ae46528635064606b437d92c9257a1d4c3ae92b7192d4b2695c8ca50f2a1b7448d87e31252329c3de92c786e62e7a95ed2b92586329295bc69f0d2a4af20d8d2b9194a18d43028323035a1b7434f869503b606c465092c9192e4adc32a867d0c760ffc46b86330fc61d4c96352c9a57232940d88ca10c0a1b740ed86570eba4b2431d52cb84b62c0a95bc1b119424ae46528323035a1a7c34a92b70c594b2646b87e3258f246c96152c5899a1402961c6b725831e543d252b7a56e329a901c5c5192506c695c8ca50f2a181419181b10dba1a8434f81db0dea2e7c6538c6306e61f0c494892f12621f8c3ed87dd1236236c41e863d077e31fc3c184d90ea21d4c05b920304e94ae63028323035a1b740ed92b90c7619549588c970cae328495f92c1194d4ac634f869525614b063cb81db0dba0c8c0d686a50d2a1bd45cf8c6306e61f0c49887dd107a02dc3ea885904ea310c13b821716060d4c12d52b98dba235c46d87e30fb624bc63992b919422e7c6538797257e0dcc3e152bf8dea318c65386a30d42167c2d585bb2577324c63f858f09b2160a3ddc7970f754ae637d86350d3e1a5495d92b9192e4af631692010c654ae647988cb0c0a1b7435186950ec64ae295dc8f31196181436e86a30d2a1d4c3b48c972573195c35a861507260e6c62a8591089e123437f52b78ea61de43cb86dd0d6e1eec92cd25912514ad68fa8c728c971e5c32552b3899e31ca958c7690c59222e494892b1115402e0a783288c97236c3ed892f0f75125e2e08c628647274c0f4864b0f021bdc6318ca70646125c2cf85b50b76323463f84d90a61125e65387970dee318c3798ca1173e1b740ed80b706e6125c36e827f04e5216e3e189310fba20f48054323994e1bdc63186f31942192c3208635173e076c17b830105fe0c8c63f877b0b7602dc42d50179886404610e900b84fe09ba800c8b5110324ac48d485b8dba09fc1b488598f2e1f0c3e782728fd723ec41e47d58f2e08741b782750f861f3e41e88fb12610c8e3cb8c63173e1b7435286a113a6273c4e889cd025202dc1b985c10646030c043834d1886087413a8497907a1f7449887c0864713dc8069001202e40541f281ff0a22404409d832310b2216c3e787d511021fac1e280570706031424b900b00ee0fec80752af91e21faa956c2b50ea203fc18652ab870a0f52174c039040206b40ea42df85be1cfc17452a981c20692051c035049e028a953c4d90b094a9607c80f70ea14a8e1558344a5431e0c096529f85520c32089c03705520ad4089529d8e8a1d3c29345078a0e143c3a8514da53a45341f79140a53b0fc41f69146a5370f8c1f6913aa53300dc0a38076a52f182c32586b0a52b1db41715293835a074a948c2e305be1db4106867aa51f01341c5841707a54a36025822303d105be93f86b10f3e05ba943c2030402096a89cd28722720f9c8a3528b9e120f84785528988ea0e2c1e9528787de0fac8985285a3c24a0c1ec83d708da0e14227528387e60fd422751e188ea4782940c1670f4249da93fc7a1044a1ac293ec6f724f7105c35850fd83de07f487e527981ea044a93bc16702d20d0c93ac57f0d6149ce07a8147022549c620d86b08a33147c28c8750a4df052c0cd526d8e361322935c04d07f201da934c24f0535499e93080a50db6096a932c33902cd498e06d819aa4c300d4051481d9232207292fc14b0345497648b8880a4b712d403b485f90be247c40a52598fc6495e48d87aca4ab15a42b5872724a71a143d6525186da493e05b8194a49b0ccc925c7330ad94926112826104b60d2c04080dd0149491e0dd888ea48b240c4878860a48703cc08c521b8f3e171490d520d8f2e0dc491592110f85223e1cd87630136180c30d88cf0fb620bc447920d0d2210e2476c8930d261f7c47652419256217291fc92b118513163ec892c897f12fc03784c4a47b1d3c2c541a18342162a91dc48f0bb148e613c837ca41b1b1c90652378f2e0dbc377821d0f824844198523585560b9a315c6090c5548ce3c18750a4631e7c20d8588a45f1e7c8fe522d8f3a1b5c20d87b90e7a1622915c79706e2055c914c2190661489e49a922586fa21d63f08874a447058419a522185621d4290fd1ed118548763cf84d90b92486e2108582a4331e7c26c85c90842162a90bc7610d8a1e9a90ac7a105620d12909c7970f7e1f0439286810f4d4846496920f923e217a906c09b0479482e14f832ca4130c6c1bd52078ba61f2a902c39b234d480e34387a6a4030ffc33e51ff8f2e22d445b87e30fb2246c49687a50d021eea8fec42109b2162a8fdc7970dde085c3de88e78d2624b448f88e6a3f31d5436187a6a3ef1d6c18d8790a3eb1e642678566a3e71e640b08330a3e309e4377836906f21ef48f7c86b23db24ac49451eb8d8a1eaa8f4c09b1f15479e2c4874f0695479604d8176a3c716240d0c4df09c200aa0cfc19f00d606828f0c38b07b519de0358071053519d633a80750ced) (ReplayFast.packedGroup 6 0x67298ac7d9118a1762989c4990bb14c4637687c0a61f02dc7f8530d8f2a1b1413c87ab06fa4c2e48e891f10d94c1e37a927ea4ab1e54494892d0fc61f6448d88b724a9231e3ef88c6a5eb067c88f455d8f32156649684978fb222dc9598568852f1564039855c8363329c0d88b9f045608a435786a50b3e1e844e989cf06d20a5c64681a106860cfc2df85c102c631fc631802b09b216bc1e58583192644542fa8480852f16e46534293852e01b414941b1994e1e842df8c7f0b82318c97a81b10dee32745cf859f0b7216bc1b98c8d192613642c1858f0b1a31cc6528c550ebe1b0c98441b1a5ea125c3d082b1069a170463185bf18fe167c4e989cf0b7216bc6468c9302ca058c26c858325ca163c35881b10916120425880bc8363273c4e992e50f420f2c01581b1246514be2dc8c8c8a5314bc3a18528a6071bd43584497892e4c0a92cc423083e00aa24bc5bf18fe125c1af859f0f42274c2dc85af191a324c210816509b231cc2c1858f0b1a329462a875f0d8649649838c9d26131e5c3d28627907e4c120d8c76f0d92189c65081b103654c1e1e8848b0902036405e53058f2e1de437387bca4b31e5c37b86f5193a32843bc9259257518f6302863ca6071e842cf85c10b7216fc6318c8d23fb47f463f53018c161bdc1e8877f0ca54bfe20b883ca5fb1ea497dc75f18e54be641f87aaa5ef081c100862ca58f182c30781e891cb1f8c4728692917b026c7da47ad8f5a1a4c48d892b11c91f6e3ef88bc8c97247c45b41b18c9606b44e7820103a21f6c65286b703620ba413986e10f2e1eac48d87e312524b1c97ac5b9191a108424b52f3884e4bba978c08f02c64bbe212802a8fb7192c17481ad139e08040e881b104e6089430489d306a61da43ed4419883a106401544c5898a22da976c02702d11f6e3d081e90f020ac41a58751071f023c1c781030055192e0ed87db0c9608945818b9f0dc21e5c2e083690f821f3c42d52e386a61b6412d464b8fb6170432547dd81220972325d2ed18aa1ae49718b030dc206c40ed864b0fba09cc93f8c970db232943ae87970f4e247426292c68fbb076c32592ed18aa1ae43ed849125c62c0c37087970d364b1c49487e311e6246c37f87030caa09dc12d83530fba3292976d2e316061f6c3d081b103b61b6c2e0864b25da1ac420d8c8ca5db1f6c20885c125c62c0c36d86e10df64b1c494892d0fc61f6448d88b725da096c130928725954bb61a992bd19494b8e3ed85c125c54bae14287008c971b8430086090c16325c64e87790cae192a974d2b7125d4b9e39687baa5cb1834307802aa5c71b8414292c706d6489a970cc730dae32943af87a6a58f1e5c96387c0a5bf1dec2dd87baa5bb23ec44852db8d761244204809b086d1f863bd8c7e8fb71f6c5cf47dd8fc21e9a3edc7dd18c61f6c64e860b0dc21e5c3d081b103b609fc1b492d70e4a1dc43bd8c7f07a20ac43268655256a2c0c112834506a6329435b87a70e024b6648e891f11e94b5e1b4827f0dc24b563cb92270f794afe435837c8fbb318c1af87db193a182c37086fb0f2e06c40ed87dd0ee21dec63f83d10c9a2e7c32a827f256a2c0c95f84170842315464686b90b721c043e092d1a3da23ca95fd27f0db21f1a95ac6bb10b61c0441b892b11e51f763ed8c9d25a2325c95a87dc907b1b6c93f47dd86be4aec49887dd107a24a43f1891b0c1606c495f8b03044a1ad43cb87a10d621b64652875d0f494afe1af86e103b64afa969c40d0f2e4b4a95ac35f257624b43ec88b725694b461af92bb125a1f6445b92d1256b101c2108c8d0b724ad2969c92d0fb222dc49487e312361e943938566a5a30d7c95d89310fba20f437081b103b609cc58192bf90b62e7a95dc6e1202f1e5c3de48db850a1c0a3edc7790c0a1b843cb81db06d61ef4494892f0fc61f6c48d88db0c76195432b8c970c124aec80b8ca4a5771adc3d552b98c12405e3b486d10c5909ce30486d524fd06c665392c70d2a1a7c0d88207040209cc65287e1194e4ae43ca86dd0f7a1ea441fc88112511f863a9875d0c5a325a350c7e1107d09ce65386950d4a06c480b8b03257e310c3cd86dd03b64b1c95c92bb193a2e7c10e86a118c61bd4650827f259e167c13946a18dba1a8405b87d4a57707940d850178362405c65392b98ef2079464e5017a02e329a350c59f0d461a842da85bb0b564aec6465017a5a24ae465087970dba4b1c3de89310fba20f480b8b9ea5a31b740ed8b9f25931e5c96852bf86a64a1a95cc6f518c6329c2da92bf19194ade48788daa02f06c436e86a50d2a076c42d8b03250e0d4c80b48ad843a09ba42dc21704f609ba0d8c1b1173d192e325863a836306c46534859877e18f2191c8dd11f622b20d8c1b1191a1e6419181db256e21642cf85b518c61bdc37a8c9d194209fc1b482738c0a1b7435187bd125224bc49887e30fb61f7447988db107a18f41378273076a1a1c0568483091a1c0a42cc323256e06c46468799035a1b740ed885918c61bd465092c925721a441b4885aa593328436e86a50d2a4b241b487bb12621f7441e826f042e2c0c12d82612597037414c52c98d4a1a5413b827b25954ade3bc92b6a5731b740d88c8d25922c0c0ed87990dba4b4242cc1b1191a1e6419181ad0dba076c95c8ca10de632743bc885916064b4610b836904f2)) (q (ReplayFast.packedGroup 6 0x19c148504d806e00e4087835d20994d9e379864ea6cb4904435426f842e09ba9b1c8fb11a14d863d08374a6bf1b9c31c47e9920e1fa402b535d89464b4e9698056a6b71d7435e860305ca06d430b87a726b3233c48789208fff245c3ff535182964d42480c91f12021cd23fcc9190ff14d5e25e8076a6ab012402583129207243c4818734909f247c42747f5922e1fd244cc7790dce121c242859f076a1f0c974863886471df428083230c711fc644c89190fe14d4e1ba830aa6a3038403b534f8092012c187534d81c601da9a5c39309d52a465488a9300ed4d162fa81a48aa7154c957c057255e22ba970c057094a4b4e3f4890711352ace3d0835a903f241c40f4ab195622acc03b525381b201da926c30f023a064a91fc1db061d310e8f7837882db1e7c3d0816b82da007c0b54b03a3ea1d7c92948dd866223742b749d189b20e341e9492986260c2c07d8141025923ae0fa81bc91bf493c2c486b109c2137c1138223005523764338877117d22d691f88b48443086411081bc9157243c45548918f36057c92647c190ee219a297c8fb11b906c613c8270812b329c0d88c43012a32342978ca10d9e1b2c5818ca504324d1448d892b10ba0dc48f945598d361a543e0452f994e156404a852e8f8312042fc85288ab3329c37081b118861e5c2ac83650f81156665387970d6624a4495891b0ab24b8462a4559926223ec4758ca70dc2025464681b118861e5c359840d25a6329436886d9192e2c0c30182190d25025604a86cb19421b4436b87b50f66156234cc4d918fd156664b8c5518e60e6c34d8699139e469c1d883b309be0fec2c191a9093212442ac4095994e06c462186b30d2e1a546529345124623ec4688891012a2c0c36a86cf0db6325c6508c550c061d74370934d18fe31cc1cd934b0c2a1a4432a865708623274248877f18c60f4432647d7925221743dec7970f7a1cbc1964095994e06c46218219268a248448788a5124623ec44888d10d6627444e68c730ebe4d2c34586890dc21b9c3768ca10d9a1b2462a8c97073610c430a861b0872033c1f781f9036e025433488df11c6241c460889b0fda1f5c25180570a8613ac26884d300194d2e48d892b10ba329c0d88c430f2e4d2c397837106594d2e4948ca70362310c3cb934aa69b246c4958929194e06c462187970ef64d2e1b287bca6931e6c0ab8330a68f490448d531d9236492e495885d116a1e6c1b18161263a0cbc348924aa68b1e6c35987aaa6831e6c0b085a50ad54cfe03a829aa63b0d8c8f95315a5ca1ac246dc6bb11b54bf648f88c4a5cf4c5448e48598c0a2162959c7790dce1eea927c6a70e961622901c723111b09dc1be47e3877e18e23f0d25525cd1f7e32b8700836306c45cf47d98cee1e961078328892f026c1cd843883631e5c0d886ef06d24d0424b8ca5123a1e5c97e4497a63a24a43f1886b092e0da41a99239160515669018c62892f125c3ec8558892f4acc24b8c8d02a20da4377879703622054496933f0fc21f0a2acd2b3092e32340b285590aea273c446891d0fbe493c65287a50eba325c36986d518aa02a4581928181363eb2927c6b30ab21b5c36586d90da231cc62a8ca11606325c1cd92db013610ec631849924051f7e4e789d32566125c646816302ca4b942ac857506d2493c94092b306d21bbc3cb81b1268a1bcc40b8c9d0fbe1de449987c2a49f0da437787970362493c40b87df12661f02940d2812345493e0d883692566054424b8c8d0ab21f2c2e2924ea68b05440d886f5249d1e963cb86b30f494cfe2ac81b10b92493e9278c62892f4acc0a887970362125c1b486ef0f2e06c499f5343895212129a0c7d9267f24b43e0533d882e113a99bc3ff00ed4ace0d883690dde1e5c3e0892d0fb222dc99e8c8d25664cda99ec3690dde1e5c0d8933d194a1f0449487e312361eac3d086c516060894158834aa67b273c4e992f30b1e16446498c7318aa0da437787970ab206c43e089290fc6230c2ec85d7091e14d463185c918fd4bce3d091e30696479c15b82b925e54cee36587caa6734abc02b51e38f421abc114822b23c54c76377879726394cde0ac8568a66b191c33d53338fc620aa998c6e124ad4cbe95e87baa65b1b843dd532b91d61a4a992c6cf25f3108498152f58f2a1dec3df52ef8f421d3c15b82b925de162a2acd2f5264a17dc2ac81b125f244b2994c4df00554c962ac81b1237a4be61b38b9ea3fb1e842c2874f069915662ac833925ea06c48fe85f7223d47f62ac8339036246b22acc35f194e15646469325194a4bd40d887a10f2e4be42c68c7318aa1d7c36187a512361f8c49493110f7e318c3bd91fca5f31e5c2ac8c8d264a32940d887a10b0e108420d8c6318aa4c4436192f8a64f1f6448e5325a5ea06c43d089cf0b1e161c2c2869b084e106c39e8c550f720d4c58180a901363f0a991c4910e0515660ac8558a57b1e64494892d0fc61f6448d88b7257a1a143d553218d9e12dc22a52578f32495497388b50f761f8c3929256a63f24ac45a45598362156465292550f32329c97388b50fc6246c98e86810f554b9e3cc856b0ad21a2c97345598f324bd40d887c5194e32843708559263b06c41b587c0a5eb06c497a87c90362067c3db914ea47b1e840b28427247a4c6298dc7970f814c663d0822b02ca0d2a98bc06f00e6) (q (ReplayFast.packedGroup 6 0x4f4e496864b24d14f4636292c0a78f05649e34b038c964c9c58153cf82461ffc3e953cd8ed218aa9e5c087017d4f26253841709014f1e2b488b5916a175a9e2c61509d64f0e45488d2a7831b0c96053bfa0021ea29d9c6c32766400496053bd8842163c2c153bba68e0cc29dcc0d901814ede071819ca76713542068566a7630ed431c53af8b1a160a3d6c795043a1eb29d6c20903b14e9627588a511714e7e3ac85410f194e662e184d90b054e5e1cd8614a6bf087419a5005877e02dc802535b81ae03029a8c21711c54cae05792b489071a8c24152cf870a0f5a964c11f02424ad63e687d2a50b14dc3c65269881a47d244cc7971131499e02293b0a4cb01149d752498f424e7a914c79526b5413615d904c91bf1e7c46f48dd8f362372911c797259d482e3d09248a3e3011c9d651eb8c124e5a191c60506452246206889092534d544944b038f2a2c0a8f3c27b256906863cf81a0925700d4933491f8f2e47c23f1c77d0fc515662e3855892331bbc96447d58dde1f5248bc04d2509243e3d091e6911f1b1c447490d8f36488a483c7972765241630293a491ff1e5c9cc48fb8f36482a47cc60526bd23c6107935091031e5c440422180620882477c79b245123ae01888ea91d31e548f5485b8dca216a470c08124c9235e06e926886631e6c19846158c06185231cc6050c7106fe01881be837b00c40de439f80660e7a1cec03307390e8601983a0813b00b404e41238082048a088c02f022102e601f80b883c3010c0f043a380660e8a0e0c0310381078e02181e2878701141e143c5808a0f121e0c04507810f1e02283c68f7f1e5c3df463b8c0a18ea416c91f1059202648f88089147247c45148cd923e2332424c92b1091232649588d6902724ac409487d91e221f2410c8f11041221e47888e0910b23c444347ef920e1fba006c9070019209e483882690ef241c442485790ee215a41ac8771069206643b8818902321dc40848a9919222a2449c8c91125205e4648816901f232440748e391f64caa467c8fb11f12306487890c90a3243c42848a5921e229243fc90f119d21a6434887e916721a4459489f90d2227a444c86911110a9e46082a690f72304471484591822112414c8c11051208e46088228fdb24643f647d192321f42425c91910f51f3648b87cc904b245c4124735920a1cd2424c8ff0e691a4e4778692908f23a434942a790960a9a3f7c849054d1fb642382a680af1fbc02b47e78fda015a3f2c7e700ad1f4e3f28056801b1f4c00647d18fa200329dac39b0d7e1d8c21c809104c206d430d486790ce21dc49a87c2916f16e41b88161065e1ccc3cb83310d221cbc34687c3125a247c45b856ea6231e5c988432d8f360cb219ac79b06690cbe3cd832e86671e6c19947ab8f2a1eaa8fcc79523f11f0e3cb87c28ad71e642b5456f8f3215ba2b3c7990acd15a63cc85688adb1e642b646178c06185a30cc6030c31186e301861aa48f1b1c92353a3809a4e8a9b3c60b26cd4e46254939093a301344e852a180924a82051c0dd01454bde30492f6a557013495552e3844a4b8a96fc6ed25bd4a9e3cf92a6a5471e8495151e1809a4782944c04d25114a4e1009292a4e700dc9395279806e49e20f4c04b03d10f5e02683d687b701341ed43d5809a0f521e9c04d07a50f6602683d883a700e40e945878f3e161a2c2c79f0b090d363d0834c8b171e7c2c545838f3e160a2c4c79f0b1148b62c8922c815300d405440a5806a02920d9c60f03650e463068390823300dc08c4115806e0452061c0470185194e3058652a48700dc921412d809204b2060c047018102f602380bc817f011c05f40a7806a029a055c0350155045e01b8116823700dc08d462d8c1218b2318c6090c61194630586508c9f182c327464d8c1619320e8c03903a1076601c81d883ab00e40ea41d78072075a1d6c03b07590eae01d83aa876300ec1d843af80760eba1d9c03b07650d163d08344868f1e841a343498f420d221a5c7a10695485e3ca92168c5f182431746338c1218ca3dcc79d0f71493e3cf924ea58f012c96353b386e616fc9cc47cd8f9a00329d8c0d1275f0f849ae53ad817a022404586b0a75715d40b5438d87ae18341c68750a7531aa411582290ea24e9e26d84dd00554e96373863aa7470e2c1ea53a18b8216fc6c9539f8836162c1a186b0a73b1b040dd82389c8316bc2dc8e40a737013429453998dd61de43e153978c1e1aa40ea825ca72b180c3028e78a72705340d253918dea105c24351b9a1e2411c15e9112a08341047e3845f207d46d680a91b908be46d2892d1251fca117c893538f9fae3dbc0b88fc6a71b431484a817d1fdd4e2e00b801902d1436e83690db02e23ee29c4d1ed11954cce3ae821d25fb0dbc999491da5fa2472999c6ef0f4f1e543d3485da66621729c3c75d0d7a4b02418c8fb10614e1620891f4a7073afc74d938182e23b9a9bfc6f5095e12229bed1ef06f51ea63ca87a8a4170874905488189aa16c42b447a78f4e1f5e44087d6912b23ec44a537b86d20d944bb537986d64c229bbc5b10f754dd67c5817121794dce493887506f114262848750a6db06ec9b65371853e0afa9b7c2bf11a3234447d8852a6db1d9430186c104f2085c30b8239119e243c417426f84f209ba922d2450e6920de4958836a6d707b4795536980c6) (ReplayFast.packedGroup 6 0x113c9f595398f9254de2c885caaa6b105c36684a90dea01bc03680d301ba121c3919533aa3619eaa98c06d00d60ca2a89c7af0f913b1e3af92c084e312a437a86cd1d8e1c8c20b863507f2084c33d8609009a542c17a82eb04e21e743b495130d624ea41ba552faa5a329c3b38e04aa5b1d643ad8c7684e318d410983f90cf60bcc17a835f076a195441d84172a36121c304950b062a09c4a97952d0d6154be3a4852b1c6a1d543ba878f27c61ea2a96c6ad06e954969d3852a8d5b022435682eb05ea0134a8580bd00d6034c19484530eda4ea496754078ec2501a138c35f076a20ec056804d1c6e14ac3a486b1042a02249d38c31044609c413c8b8a90771de498292e911f109c6375827110761fac95b89310c724c143ba8e98aa37182420b93eb0f921da4a8cc79d05ea0bac28c95129d8f18d425486cd082e542c37a871d1d8e01bc06b80dd05ea121c22982eb27d64b3c1c287c92a2e1e74a8c83ae9d8f1c7431a84170d9a12a437a8ec727d6121ca92936105ea546aa92c635082e5492a95c755261154a610e8270aa4f546ca92d2cf08a601fc05e52cf87e64b3aa8dc20f009a105ca8583cb079201dc0a0852b0e7a1d3c3a595192a36548e1d78452aa43230449753eb8bbe171c48b4ec78f921e74107871d009a12a436684172a161bd41758ec7064e1dac03b83f32506114c3db93eb0d62090c14853eb8d9a12a420b950b009a01dc1f9845327d6183c354951d05ce045407a834b06e9547e0d481bcaa3b092c0e94ec785d60bd43e4879d0c6a083c38e84a90d9a105ca8586f5065201cc0a595130796545ca8887b72a320ebc2298f012a353aa67608ea91d8e3b2c02180cb00664b4aa8dc5190d62121c121950eaa330134304862d0a321ac43a881af090e02249d3551187961e7420b8455089e1ee4127950f090e544428c55178f5e1da4a8ac3af089d544e3ce804d071a4b3c3d7844eaa2318241d7550f81ae0a42a86c75d2611542e01d803508a5217e1b6821d24a2217c1985509a636487c2ec483f907e5192a83c7a1056248caa82d3752075540e0a4811aaa031cfc1a554ff907e1eaaa7ec09b02f553ee05b8f6ea9f30dac98854f785720d2aa7ac83f0f5153ce06d80aaa9e3035406054ef8dee079c32954ed8bbe1f2aa75c37d02ee53a613b809104bd539e37b86b0a9cb02040b454e3810e05a2a70c851058120b6416886ca9bf043c16054dd816e3f92a6dcc8b248e2d82a6cc7550f51535e29a85d6a9ab1afca4954d3853e0cbaa68c06b05311fb63f687e4a99f103421c54cda63e201aa65c7730f7d53261b594baa98f033c25287f18fe20272a62c6c30f55530e07d812ca9831cb43458566a97f0d9c98654bd86ce085ca3154bb9266249490954b98ee6520aa54c8bf0fb61f0449994a8a96f01ac08a52238dde488aa5ac107062a0b8aa59c1b50c2d523e155948ea9631bdc3bf83d10c9952be202867ea95b06ec3b28616a9570dcc3df54a986e24c6c3df868d0e5e0cd2a53c373294b1bbc98d54a38ebe1ea2a50c6872581527e3b68750a93b0584199549b877e11a2a34c6c328d1526635e86c516e5525e0ac9495899e15a2a49c39b0c3552460e782e6a91f073c905548d85564ea4951548b867a1d42a44c4c50ad5521e92c86b0a90b02dc20482750d431a8434953d58eda4f52a41d2c1290320fc3df547fa7520d2aa3ec77f0ea151ee253841728431bdca1054798eda18aaa3bc1590ad151d603f802aa8e71d843af8c70a8e31bbc60f546f8ec24b02a36c53709d547fe3b091ff0fc151ae0e7862ca8d31b145915255a4aa1efa9a8c6f126a1519e32a864ea8cb1d843d45463816e1bc413854618eaa1d7c6fe545f80ea01c42b1545d8d5e097aa2dc8570e69516603680710339515e32a862ca62b05940b183432629515603783aca8a709e41bc545189fa475aa27c157065d513615582e2a897447c89690c728930ce40b554478bfa17e48a553f3899a4fca91dc5af247551163fc87e4a887073c36a8632a8831b4c1d7543f86a21ee2a1ec4cd09d550ee3bd853528731efc90f85d6a86f08941a2543585561d42a19c75f0a6a1ea448ec91d0bad4b4e96984a0a86322041b5942f8fb624cc3df542d8ee61d54a0e542b8112030aa14c2252545509e0419260a84b133ca0953af88364ebaa11c925101e05daa10c3d10901231646285d6a83f0e241d5541da3fe159c342868b28374b0441f87baa8271d7c58191ff0ace24b4a095419a4221efaa0bc53b0bad21de43b889a918b2314461932723da4b0434087baa82b47b42b394138d161eeaa08c655076a1932a07c7db0ad1503632a940b8a661e32a04c83f2581501e08784f3258222a44925405870a0f4aa01d2c1268e0cba9f6d2dd114d4f6e3aa877727b614dc8fa83b511724fb432654018ca61934103867ea45f01cc26c922f07921554293852927ff03ec95053fd8c96159a9fdc3b509014fe63af93c0a7ef026c7cb53f5873a21a402b53f38a6e14029f8c7e30f1a4fbe4648908a7db230432a878ca7d71b4c1d4862aa7d30c5417053e78da24f329d2c39b27494f9604380bca7c74c9c48547ad88121eb29f0c14f0ac54f7e3ab86590f1d4f76109867ca7b7135429b91f50a0222ac45c486786e2219c45b53d9810e030a9ebc659272f1afc9cb53a5a74a49a29eac1cf05c1)))) (q (q (ReplayFast.packedGroup 6 0xdac98d55f583ce00aa93ec60b24f957ce1c98614a4431e8491055f18f8224d480b55ef8b864a9aaf6c1e9061557ae2d792b2abd3108424055af8d820c6c0dd95aeabcf195c36f92eaabcb082414855e38b864ebaaf0c2a92bbf1e0c18655ddab561e32aedc2af254a0b9aaecc5a50bad575e80b868d0659575642888c112060b042728790aba7230447b55d1850a08e29b8c31b26e1573e1af9214a5d71aec97555cd8f1613aaae5d521202d57269b188baab8f10e4ae2c89311a5570e37083652a4d57061df92df0b7624c444a8464ab7f4d941bc55bd8dc21ae424c86feab77086419655b98f021d42acfc6e10ee6198cacf9016a67b129c99e53e9926224bc9b188c10c2e1e3c0da93e8ab6f568c49855b58b86149a96ac36b25a956ce155923505c2051c08a48f58d6e1eaa466c8cd11e95466a8c892eab63198cad7c6172b561e3aad6c6630c2956ae466890aa9674d8ca5955a9a3da405aad3c26304be070c113802aab4b195c30a55a3919e1c0290fd21f0f75568696887baa8d71b54a35548d8f425232acfd2d10dfd39969038e64aacb55941d54127804a007c0939524ab3b0f5c1e9928f29cd566e07f80fd0ea1544603f9510ab3303540cd555982865562acbc4e901d60442acac6950d46114a22cc4590d361142ac9c44d087e1ac2ac8c2b704520d2aac7c1450229563636a862ca4f70ebc1d586d324f5562e01680cf0fa55626321851307ad561e34e86af08a91c2620184c90e221c2435841b983720e82ac2c76d0c65122627483830739120e2418488ab0717dc0cf50ad808a010485648458fce21141455581888e1322a68c07129a155fe1fc83d8aafb1a543518454aaf755ec2a0853b167555ee5a2853516a955e632b8e26aaef174c0cf5575a48255ce435837aaae301d403684c6aadf03cc08a556d8d6e51baab5c3810e02233c43844498db21dac3dc4311887a1124358430986221d1418454af842652baab4c13901d613f4091556788de02faab2c55b094e0f4aab1c1010ea15586154875085bb083401292a505ba557e31181d4aabb189433f555baa8a422aaacc5150259555e07a8114aaab0bec1778750aaa7191c33e42ff85fe1d42aa8c7b72229553e31283aeaa9b0204052554b811a05a20f0c7f7104a0782aa4c7ff024555160c58fe4aa830ad401540b980f202e2a9fc621075d54e603f80d3017d1ef68f692410f7954de436886b241e47b43de55338e9a1d0418755278f36548c471886312621ef2a91c72b0e62547680b951ba4220cb2a89c08301be029299bc20903a93c7e92c94e69113082c0e9482780764cda004d33900ae200c444812300120f02138d36104e11ab6451890a84e31bd425486cd082e209c24084871e3e1c8c10983f904e21ac4a89867b0d5a0dd2a8cc8c10f1d1ab620b86acaa271bd42548417104e121c36682710d6202242408f1f0e460fe41e6866d2a46544606980bcaa1f1d8c3b2875718e54fae3409016a0a31e643cb8e5c905b20b41bc4f678e5e0cb278fc6f50952105c41384870d9a09c4a9e482784e21b3425486f5104e1c8ca9e84a90dea105c24284a90dea1b34413872304e23c7c7a7c2f505e24d9a78fc20f082e4fac3e4879d0d623d3ca8d8f1e9e9f01bc1f982910486114a78fc41727d61f2478f95132a313c7e20b8917089e0f2c1d74827882e1b3425486f50426209c24283f92a6612a420b86f5104e12141fc827107a20f343368f1e9e5703248824f2981963f7a793c02f006600c48284f1f8952105c37a86cd06ea1e84358833706860ebc22785df0f9248b42e548278dea11ec41382f11d671e04329482784e212a436684170dea54fa138c4170d9a12a437a860b0c121d2c3a08271042619ec1fc9539090109c613884a90d9a1bd437d88270e453aa6377821d0f4d209e304860d082e543caa0845b082e0bc4a8795271d52209a44ec87b11393aa63078609041e547406e860b082e549c24393eb009a0bc4a85842b08b61f2478f88f100ee04bc7548f191e4e3cac757803103f20fb401f8eb29d531cec107860b082e549c24393eb0f921d3478f80dd009a1d043a3838d2a22112ca858077025e183c304951d0856116c0218ea91d7a3d3c7b08f23019600cc1f481ed25a53aa602184172a16083c02680dd090e182c9f587c91e3e01dc1f881f31d513c7e20b83c92a6e4a0a754c20f082e121c30593eb0f92013417887410e9a1d1c39d842b08b601cc097814702960e34a88844b1d5200bc7858eb3a5a6032c7564827841e1824307842b1eb63ca47b381f307de3acc06584a11136209caa2951d1e3e551e0d481e0aa8b1824306954188a60fcc1d755278e821d1c305841708f6035ca93550f841e1aa43a68417090a120406b950f017a0dd49f2807f069611541a985df0f9109c625486cd082e1bd431a8271090a1204aa086090e961d04a9c872305e2035c05e807f08aa177c92f95439e2e3bec31b8f08aa73084c33d82f307fe14b422785df2a71550625484170dea09c424284810c6a1b34a9e87232a7f4d8410980472a161ac404480bd06ea01bc03580d305ea0bac19b83430cf60ca422a876d0bbe51fc3a885710b9554f606b936123e154ee3f3953590f619aa138c6cd0952105c31a827109ee4b3c22986f52a76121c03f9535017954ee36684a9082e18d413884f7259e) (q (ReplayFast.packedGroup 6 0x553c8bb916f0576415409290ff03e2459c99a917903d65bec00c801100ee19fc25080d501c61bec7d08ffb22f6117c2394489adfa460c24481eb1e5e3cc417b878122ce5bdc0f69156891312248c196fd83e607fc8b382f722dd122615d80f320aa015402881eb01d2007c7978f312dfa566c3b684890cf55bfe05f8ffaadfb03cc07e873705f60b8ab7dc05500a203a400f848980de0fe4201840507fe45e48bd917d22ee13a408887fb10fa1224b7cc42b085e02947d056f781fe0094acd82c72abd5bd627483ab22ed527e154949eade70e141f983aaade30f841e056efab3604b217ec2fd060a1d42b76d5111ff5034e03f80d301495bae079812c85d70bd41758750add3084c19456e7810224aab72c011003201dab71d2a502290b1e16982c70ea15b86035806f0ac55b7e22583aaadbb01141c193f4a4db100c2f9926cadb7084c33d56d9870a4b3c1e996d78dee193a939c2cd24e558f604180850d61553e1ff954e87870804b1e409d870618dc1e1407980f210bc04e56d58286530a3f8c0d324c1128601a80db00ed11ce1f380cb085e01e43f884a088d711ac23986b0ada70f7c1c183c1073a212c44148fb86c223eab68c75525815b3e1b282190f7911261aa8448ad9b0e241d8447788ee11f435856cb87ba01bc43c848908560292aa9c235013908fe03880732aa508de11b8687047d55761ff955cad9317840ce56c78c460ba2b62c06f00da0ebcb61c02903a95b0628d80ff02595afe2fb87b70f915af623d83d2ad7707b40d481bead73084c105862cad6f11ec9e556b5910a4ce400183c0ad671b3422b56b180660fa499c56af85aa5992b56c76b0ed20752b55c25b04c2037405256a78d52182430796a7014a01b406e81d504b55aa604392e4ad4f1aa4b53559f8b2a1ee2954d59f25520b8ab53c2612d3e097ab52c6fd1e154daeab78ed69e473afc09c8f0e9bd719746f54f199e324dac79156a38e3a19d2b50c039006a0982b48c6a90e9a1824307873b04be096cb299690ad3f18243079336ad3b0454171569185c60752abcc6090c1638b4abc8e1eaadf04f4ab752a9ad220514954825e8c031b6439d86012d321ee2b4dc14503495a66ac18f00ad2317dc0a280db034956062f99580aceb111c05256698c121834a874f1983f207cc78c5659828e555aacfc14b0bee069407080db04bd543e22583b0a3d7035c14c4ed3802e016c0524ec18d3e1a9c2408ec11da135de3a0874b0a4e1a7c35384811d7e3c2c7848f0f2cea35dc78a4eaf808600fc7574ec39e1e3c542ea8f0a9d83182c7698ecb1d863b0437e8ec908ba18dc6d8505180e601d419446018c0259ea70dc6090c16386c71386631c493b1635a959e8c0318041aa86d902963b140cd4d7788ba13e46bb4601acd259ec2fd86009e8b04fc0cd4ec580c647aa64ecec509d23d12300d6912cf659a41a983550d4e1d2c3db87c50bd6160c7b1860b0c1219d43008f6c992f051408d46018c02182c3c59699192e543c8288d09193a3a3c728829f02be043c1b29245865e05d44078864a0a3414432b8e571942343c74a84cf053e0d943bc89032cb1325e82886010c12182c6808e77192e3924741829f02be1d9c26783650ef2491419756998c12182c6fe96979bde195c6fb56959a6a34c432c8d2e90ef13e443b569381ea0462b48c7b71e715a3e1fd9672ad1b182430582130cf601cc194565b8c12183cb2d568ba4822132b44c31b2a324c12b43c01f01495a1643e8802ad0701140208edcad033d8c3c58f38acff101433d567d8e461f2ab3dc7b71e2159e619986910ad959de304860f041a07529e2c6bf07364f12b3acf0709d23c3ab39c6090c1a0eba43dc87b0fcd59c61338844acd31edcb34566f88820fec1d6566d840e0c2ab35c15719dd59a60cf8f10a69f1d043a6934eaca700dcb29566787f60ebab32c1470235598e496920f065d5986304860d2cbf0ff41d7558181be5602b2ec77925a9596e10581d4acb324bc98256579dfe3be415e8ebe9ecb3d5c7b284fd1dc5595610181e8a4cf117c933565381ea020497251eb80da038406d91eaaca3055ca69564f8ed21ee2b26d36506f9592e3708773202d51ae3b6946aa66b0fe499a52afa55e153243bc3ed0baa11741e08877093d59261f1838309d20f142a78885115d591e36a862aac8b050c28a964387ee157a99ac207266959061c283aeac7f21f445745258842121a28ec51d0a4a1d4217fd2a105fd58f60d681d0ac770374930563984060844328563785621e041865635856e08a41a256338c66083431556318da60e9c319562f8db60982ad6c7572b5958b606e80e508a5487e2a08773243e175ab15cff1212e0624896562981aa4f92b13c5c10b5e2f52994c6af04524ca42c15625852e452ab11c41b0b1a161a977c74f25dd5886357822904560682b0fc14b0651504e26785b52825587648d91ed29f31704a7c561b8b821eeab0cc41709525082b0bc20b03b1585648491ed2c270daca6556118cb24fa2b07c6050fc558369308454ac1706247f15609827e04b2b03d3272ad958169e892d925d54ec69d88480ac074b049f1878ca5cf4b9c9605601a5ca4882886d105224e0ddc88653f18dc6181432e93f0a5df162c21392eeabff136429355fd87a21dfc29353778ef64ddaafdc36b202d57e6331878cabef) (ReplayFast.packedGroup 6 0x45fc20281eb8be2158a0f1cf2f1e6204e409b917d22de5bdc28b96fc83733fecb869180824b01e484f802707ba07ac8bc81b922ee0fa41f3917d22f6050c28a96e507a612c42ad4079824a45e41fc81b922ee01e41f483e722fa45ec87f814f829a038cb724079824a45e40dc917707f241540988041005e014400c802503c60c7403580c50fd21fcc0a790ff0942038c06a8fa122f63fec03c822f03a2074c1579294863b0044b5b926a83c704948bc81b922ee0fe482a802522fa078c308831d03a20e8430f861109d20fe40988041005e0144074801f004e3cbc79883c5074621e442587ff0fca11cc12280a52b3a13dc09144739f42033c063917b2ace3fea1e2c01f085602947d0842f22fe49b48bd43a189d204c4020802f00a20064062805710d20e8c87f806b0942038c7d0842f22f50c760f1862320aa04948bc81b922ee04c4020802f00a2004415d82af2b2e0b8c3fd831d2671078e0929179037245dc1fc90550262010408e802f00a203a401281d505760abcacb87f70ff61ffc4129339018a0e8494882e30c6a191c39e9167020a048c0f184fb015e0f148c043a180220c76062847324d50b5627e8131008200bc028801f004a0e0c27482dd2b2e0aec0ea8611074221e4425925d05aa1f9216ec4fd0082014400f87f70ff6497499c82d58782031422d80b12dfd049609281eb87be06e48bb4125a0aa04c4017812522fa0b740f5840500820144074801900220b5216ec405008201440748019002213dc16ac12310064ce406296b700ed053e202804100a203a40a796e52dfa031427b93ce83d713fc14b85e3230106e6013954e824b0094013970f2ad220043fc81312c7e565c30882bb03a90156098804100a2007c20183ff22f645dcac596cb1f41014601281eb00aa049484f81b922de07dc0ff915723060c741fc840507fe45e48be917700a2415416a82bb03aa1844b1f4051824a427c0dc916f03fe460c18e83f922f210148be84fd07fe45dc1c1806f03ee455c0f8916700aa0144074801f1e5e3cc416e8303024645d44018189110a3fec1e0845b017d0c760dc916f03fe460c0fb915703e2459c092909f1e5e3cc418e80f505ba4334181817f22e90c760dc916f03e2459c0f58025063a07a2b24c17d1ff558fe27483832ad25a141d0431d804e06e48b781f722ae07fc8c1954f22ee41540f89167024a427c02886350c8e45e4b1f917d05aa13f418e9648ac7f5c0cb7481b922de07fc8c181f722ae00940f581d50c3e557c0e881f122ce007c00c80111e5e3cc49d3963f04be43fcb82c14d09415c0e01381b922de07dc8ab81ff2306553c8bb905503e2459c092909f05760abc17192910e6e1cf43b58647020a45e416a917d2dd214c48bf85ef05a15ba62af96b7829a43faadcc02503d20ad4adc563fa51a191415a87508c8319040f4487d8c4a19ea16ac38300aa014416a959709d218443fd887d07410b5627e805500a2565c27487f70ff61ff492e887d11660b542a655dbac7e15321e2d6b71ff50b462ba85968373007c00c8011004a009c7978f3105a2455c0f681f922ce460c17c81b90c8e5c1c9d39335293e0f140a796e8878b3cc479782d122ae07b48b382f9056a007c01280110032009c0fc91830372191cb8393a70ea24cd431091770ed218440748125213e014427b9705024506e68bc82d122ae07b48b382f903f2460c15a8125213e015402881eb01d2007c00c8011004a009c7978f310372053c20296fd09ee4e9c0918751100654fc442917707060f1431a867b293e5ba20dcd179037245f216ac05503d60e0c1e083c5073a18d4247867b080645ea0dcc0e9024a427c02884fd0246200442587f905a2455c0f6916705e245d417c81f923060ad416a95db22ee0e0cb84805500a2565c27481b8abb7049484f80271e5e3cc41ff83af0c425c0c3a842d585a2455c0f6916705f207e48c18125213e01440138f2f1e620aecaed876d05aa4154acb9177060f0ffc1d742d1824a427c02880e9004e0c1c3c082f90f06459c0f991832dfa45f4b83917909fa048c40087f910965c2c15d82d120aa565cb87d54f22ed5c2e02a81eb004a0754308862522ee0e0c1d084e92e13599482a570787f20f5ab82d70922f90c1e7988f2f056a0c1cb828751004a07ac16381d50c5245dc308918303e6459c1789175024a427c02a805101d2007c805917d2e0e45e4b85812309f606248c090ff1ff60354b86c47b017d5c2e01281eb03aa18a48bb86112d5a5c268bf8805116620044258125213e015402896af20aa041427483a30856166c2ce85750ba6460427d854cae0f0e0c27e81231002212c1d084e92d5e4152b82d18303e6459c1789175024a427cb81c10302fe4332b23c1d12c8e0752b80c1711f42036cb7dc44b01490c1eb7d8306adfb053cb7e56fb9e5e3cc416e9055004e0aec163832709ba040caa790cd22ee5bec8be96fd880a157ab7dc125213e014407480272b2e1fdc3ff81232ad213ec8bc817d23020fe4b5e8ffa860f0c1c239c14b21fd0c1e0f58328824b07ac7978f31024a45bc17b82fb22ce07cc0f691832dee455a092c1251e5e3cc40f881f703fe459c8ab9183060e11ca9a6c01900220fec9a656c78856122606d80a488e75b1cacd412583d603cc24482df004a03f4171876d03a608bc01396fd2306))) (q (ReplayFast.packedGroup 6 0x3a400f888324ba1f443e983830196031c8bb8511a2f61fdc7d0444d80aa427c079905501f64334027807100da01d400f813922fa157c2889181017a06147fd405580aa013c03a84f700e21134412c55f22f9201615a810490030f4cb6b83d68be3040cab1444d80aa13ec1fbd181009e01c403683f721fd11060638fa080ab015487f80f78bfa03da1e2c04f00ea009c27496f5078a45da07bd459009d01568bd80f7026a45f4027807500e204c482a813322de157c87f80f5219a03e408e806d003e1e0c02a925f0bca14c216ac6d30c5903de16a905501ea433407b804f00da007c0be96fe81ef113401382d520aa03dc07c80530881153e12286b08883116c07a90cd0082013c036805101d2007c02a91792d6a0e8a16ac02f0082013c02880270882208422682d5267245dc1f79183040e0834109916722ae45bc0d482bd037e18441834473857a547c11792608883200c074812287ef5b248bf43a39006048a1d0c31101490b5601983e72671013e02790fe83730fdc03b405387ba0fbc1f0918322f23cbc79883e707da45dc16a917c809f013c0a2805303725b9216ad53f2b121d420dcc0f5219a03cc84f80d52c91014e037804f028a069402985fb22f9014e037804f01e6427c07a90cd003e014c8bc8055830205f40dc4053809e01548bd82d522ee03cc84f84fd026a0f74037804100a2007c029958b0c890b56079909f09fa0f74037801f07060b5492e81e307810b5601980f3213e04d4020805108e50156027814501c64d148bf4053809e03cc84f80e92a91013e00f905505aa03ec86690ff00a645f402784e922ee5c048bf404fa1fe110416a80fb219a01548c1805322fa0fc40279055005e0144074801f004a0e840b8806f1f4245fc24495112df610ac7fd9177007e4ce43f287fb10960e8c088444185aa41541d08073018a066c87f439f8a420e7c1fa917b019e032c7d08ffb08f654e21e2c44122fd0b5684f804100aa460c029917d07e2013c82a802f00a203a41e2917909fa43fc16a91770a9e03149e742d580a645f402a918307e2415416a91570c2658fa2a7c0552306014c8be83f1009e415402880270be245ec9a683fb029645bc3c5917f0bea1104b7a84c9075a153c37d86112a6a22c23fbc445014917c600f85f10c8b3e84b7d917e8be301548c1805322fa01041f8804f00a203a4aa4958a878b427c00f83c500de0fd41f9917b22ee5be4226805322fa4154274804100aa460c1f8804f005e014401293390fca1fec425959707470e8c15d86110c2607548ab450d8ba60672226c0cf08990f16029801f0032004401283c521fe17c43c19524878b427c1e2850d230243fc2f8d17f0a2f17840cf450d80a645f402780e909f6048a1e2c02707a6010402a918300a645f41f8804f20aa00bc028801f003200444018805267222cc0628077073e460427d83c522f611bc7fd80c71f420294223917e878b0fc42ea90ff0aa2052c3c5916e873f0f4c23696bd22f6032c7fd405380a643fa18ec0df2ce9014e02991810bca067a029c39f22f20c7484f804100aa460c029917b07de05340279055005e014427f845d078a0ff48bb838307824974239c7d32b16113606596ed1f410f1600c801100ee03540c58ffa873f0c7484f814d003200441fb807701aa3fec1cf818b23010e7e1fb814d0a1a17942ad431da0aa053e07d90cd013a053406d917f0be20672027d0550262427c07d90cd009e02760b88fa080a710040a7404fa0aa04c484f80fd026e45bc09c917d21fe013c029812f00aa460c00f8019004a036c25083f707fa10048bc917722f60e0c0f196c7013a220c92e884b112e0e7c24f86110c26174c8ab917f03aa074c244844d05a60914954409d813a0bdc8b342dd8e2219fa04bc4e922ee45fc1ff96de80f3566c28b855e80ab01e48ab9055012e043408790ff05ba3e840b890cd22fe03ec0818101213e015418e917d0be205342b1431d80aa01040178051004e3cbc79884e92dea45dc22083af22f6184431080cf07da1d4499c87e510062074b5d91670c8a1e0cab4970722f10b7600f801901b6029416e917d09d245dc225917e85bb1014b8241eb81be111ca89892a838313a4b7a844b22ed025e87f9055063a0e8484f807922ae45fc04b96e5038207ac8be41c181c645ec0628131008200bc02880e907da4ce43fd811105760af4b0f916e812f415403c831d0742427c1e28fa122fe04c40209157005e0144074814d029645f48b782df057a04443fd8821012e06f40e0951f001618448b382dd266a45e216ec3e305b9025e028809701364ce4b5883ed22ee45ec22085f5189e152462a425984b21a7413143c58262455c02880e9003e006425080db24c205340a5892b045e45f48b782bd02221fdc3fd87ff1042547c8b3928d0c8e55a48bc43a1803203ec866817121fe3e8409f84a0863b01bc1ee83f9080610141ff917922f645f48bb813900aa049484f4055880a45f41ff917707f245e41c1840322f60f74037801f09fa015492e96f103c7116c22f96fe824b00bc028801f01f643340b88fa12a2202947fd842b074101e682a802f00a2007c00c8079213e03ec866812521fe04fc0f1831d02e23e848bf84a101b6544405284472e020fe47fd842b22f645dc8bc83a181965b7218ec13f004e553c8bb84e922fa) (q (ReplayFast.packedGroup 6 0x55a696395b8813b1dcc04e55678d2e5a9a093c065024d559637695c0aa471a24a9148678b72219a9d2c7632749479e37291e6801304d40045553819a554aa4fc609293d19061038640aac70fccb6c555f8bd6067a0d4c4250351511e2f39446a7bf1dd49ef522f8b8a48ba3f1c6e90fc51c7e06e871e874708341d1555d88e24ee28b3c20d22cd11ce1a88472aa930834aaf413d827a5baaa8fc20d2ab907b60f6951eaa7f1ad4ad655358dd2583aa77c78129dd02e606380b89e57032c7954f2981a23ca2a34c6b728d1526635b9498a77b17149de49058ef2241247cc77911f1235e10788d68fe301fc3f8548f828a555aa2cc3f32c81510e3b69442a80b0fcca0252ab87e64aaa949c039252522ce13f93f0855f0abc459408381061f2aa20c8650fb615b29b8c75b26e14b6696c9310a7e30d84adf88faa51b076c1854a3f924e1ea23ded2410659020e6f493f10d021a1c51f8ccd01064a34397829f268a31b46e987bd1bce164422447bd86ca1a1c340928d0e521ef4a1ac91b0f514a361b2928c810728fc6668365010631b414f928da51a4a52131d6f30c99020e69686c31bce1afc6ef8769147e33341b293f10d6611241aa946b039e510c33686710e3a098c1d58de104b6020cb7d80270ef201ac94a8115053a0b9a51fd3f10d021acc51f8225286a34b436186bf1bce377c1a995cf1bca1dcc80b893510ea4824a478c6ca86b37943d093f1044a50d46f386bd1bbe18244588d7b0d021d543b994f52c3550d69f882250f421a1434083530c0222c46bd8de52b9e1dcc80b892d126a192c43a9435241231b2a1ac353044a112415585910696374c0a885b50ad54fc63408b3f1bca37a43b98be7269b09e496a534586ca057caf88330a5b324c43f59462a55313143e152958d021a1ca8e5291816e1bc41b985c10f8624c43f5889504ea1a442344405880a158a946c7731bc91c7e104824b0535084610481d0828f100c38f82110cfd048e0a3812285ab0eac16a83aea4db0fb406887d2a4d7037c055487d8dae1ee2236c3f508da0f621d1c3ff10f9048eb5796e2801313f407781228003011427e80092d6a00041d15181808204d43f4517b83a251e40e95179809657d28bbc0d908e24f2a8bac6f50e4645be34d8486a2cf18940ea50cd8d9e1c8a84fc0dd01ed3e8606b93e49e631a94357848a9e5f1a54352825a9257023c04686b091670ab401548b18dea105c36686b0912f0a7c47d968b058122160d0888382c600aa1ced5db073921e63d0943490d31b349c8884b81ae47c2412c4090861208614293d125b21c0a3fec27f0e011fee3fd8d950b6e384a3fdc5bd0b6636823fbc1450335113622683aa8c8b181436f88e48aa31cf43dc45118da2593a239d2a30ed6114634e87b8889b561c93d44458b0e162426c85ce812f025c22743f78f0614b21e3c1c503650f16a208454873f114422a86d32c810c8e9b1861a83c307840ca42058d6a56920f5c0d52795078eb6094c30b11078640b89328383051408a955701f216220d4c023004e137c0b38588829f1cfc186412581b603de0409260814f1df429b93f0813b1d54a0d40978db6498422c407da3da4b7a03cc1bb22ad01561df86590645014e99c8051915e1542027c3ab2de60e1c240400b809e01d4038800b09ee209402a909f01e6415407d90cd009e01d4013805122fe070404e4051801601448bc84f907ed0146005802700a2013c03a84f707ae07940278075004e002c27b83d70f022002028c02700aa427c0278075001613dc1eb8635089a03cc82a805101d2081c106821322ce455c8b781a9057a0784088400b889a015484f80f320aa00bc027807500a203a4013800b22f2014c03e9183040e0834109807922ce455c8b7917d00860af404b81110ff61ff499c88b3073e15348c085d30baa45ec8bf871b2b0255c47d0846f018e3fea04bc07d2306002c8bc807922fa015484f80f320aa03ec8668027012e027203ec07d22ee015484f80f320aa03ec866804f00da007c0b8864480fb015484f812b00fa45f402a909f01e6415427483930caa002c8bc804f00ea009c05388010e6e37343c5916f0416455c31886131b91029e03e917d00aa427c0799055009e0814100916f22ae0b7c3c582bd18fd01f6005807922f1014e02a909f01fa03fc027807100ea009c029917b00fa460c1f883eb22fa45dc28a956480fb009c02a909f01fe03f4029917b089a03cc82a80fb219a013c036805101d2007c103820d0426459c8ab916f057a01e48be83c502221fec410951f045e05c41f48fa122ee1114053407980aa591484f400b80aa427c027807100ea009c7978f3100160f8c1ef83e522fa45dc8c1953f00f1002e2268055213e03cc82a80fb219a013c036801f0016459c100817121fe45fc7d0970103d645dc8bd812509d2053c8be400b80163fec02a909f01e6415407d90cd02e254447d0400b809e01b400f800b03c6118c8bd918121fe013c2f494588017015484f8045089a03cc82a802f00a201f400583c124ba1f4c06590ff01ee45ea03ec045089a015484f80f320aa00bc07d90cd009e01b4028801f00fa0f1c1e086370706460c8bb820d0426455c8b785110fce208c239809c8a23013c036801f0196031c288407d80aa427c07d90cd00fa011422680f320aa00bc027806d00a2) (ReplayFast.packedGroup 6 0xa4cb9597250636029c3c1830d0616142c0ed95072e32182cb1940a7852614cc158952f2e221ddc3c889110a5e029c1a696d52c6e2e0418440a7aa061a9435486af255a58cc05386df0cba4ec2956c7a10f0258dc9569667828604b28cfd52f2e3a467c158835f0f060c2c0ed830d0256490c9aa82932e565c9418d907d2cce5164b91852702d24cfcb66572586ce2e8ab33d7192c66182ca8384db2cce41f2b91c34d275200ec83e57218cee5c7e070819aae3b0ac43d085eb06be467c3c1830d0616146c094812b1e220bfa97bc67725ee157a053c0a70eea58ca5c0c1db1701467e14997110a6e467c1bb918a9cf70a1413c8c2a97035c6464f8b811cf656063319580ae2338c47118c8316b22ffc331936ca4b7496c2c1533f811e020422a52f780de4cfa83ed19f20be13a48cc423f847e1f1a33ed6f30c560fe433e46ad8d5a1e32053c0a72e22329a053d71d2a5e197405392f7190641449ee810f20f94bde0538c8325ee2d62b88d711171147f68fe86af0b0d5c767458b81193e5c46087828520b159b613f8afaac673a2c5c08c9f25ef0a1418d9170814f1b7c32e8537014e1e34b888b38847f1b443b4823f0a2221f42ef858f0be618241af87a12e525cac1589215068e1a94357822b2a96009c08185f12a0e1e04b8f8929090e01bc05e52b18fe24f2c06c957ca543008c05f4641856e56ec1a6423f85620d4c1a887b70da21da41af87a12e3a08fcb579721067e058c32087430f024ebc494807300ea4144950830907865c4a494c3ab0cfb58cc33e862a8c831b443b486090ea213642c089290d620f0c958966d2d6a190211fd72b2e520d7cb8e835305620d443db86d10ed218243d0823f069a56ec9c5970b2e5a1e0c3c092f72e3e5c8c3589725061203ec096807103a24804958572d8da21da4b85803b0c121d442f8838f07121ac4271972d06160f0c32092b0ae5b1da436896b903a20ca495881290c820c4a11fd72b2e521a943578229045608fcb8587830f024b3cb8f84811e6212c405e572b86ce30aab8fc367184a2ffc0538be0a88f5c2c03a83ff2e3d08fe114970b007608ac3529729056218241af87a10ea24d549d483890056566c956831320a254c4b5c83c3075601dc8f892610c5a08fcac38f310ff6511ab94c367185d511e1b394470a6e2ffab8ec2b106a60d443db86d10ed218243d085e72e3a1714b90833f0afa15fc3a886b12e4f1e0437c572185620d34357822904561624b85874309c2137c01d935500555c7615886d10ed218243d0971d069a56ec9c5970b2e421e0c3c085d12e461ac4b9292f7061203ec096816900e6008c040957d07554bde97b81e8ae4b1b443b490512d724f740e892b0ae4700ec20b841f24b20eac07d807520a207a4184572180764e2cadd87510be20e3c1c481690d62138c040851b2afa0c34828941eae3b0ac430487a10d4a1abc114822b2e165c743c187810ba24b3c24280bd00de01b433e971f83a218b2b8ec03b0ea24d549d383890ba200ac95690512a624984226571b86ce30c2b8cc7750dbe197431d93ef0f1d5c5e35d823aae2b4bdcb89c62d240218cab36c62d0c660ffc90093dd2cd90a6e06b829a814f1d640535711aba64baab87c10f117e20440ba570dac424bbc1a6570b8c6658cc0e857098b6e15a2b82c4e9230d5c0e3b9877b1b995c061b585bf25e95bfe36686f5082e4e4424087f128b2114ab7cc36b0b721efab7bc4170d9a4e443f8845491230dac2dc931a8d27103434988e30f8222ec44853fda6ee13542d893fd12595bd6add8888ade30204054487d8b2621f2b76c6630d6a4d8c41888cf2a7e08ec2178704a967198c3ab86b52b6e592c13b89312966096a444c2ab11115bae3b59635055650a41a38889ad3a03d491a888905c55a7615595b303a601c4105969c8427084c1fc867eadd3050409656e584fe56dab6fd3d9018602241a546a18de209e410b86a08ffb198c3fe56dd88361b3498a5403a70e246c92091ed0eba1af4a0183310e5e1a3480b56d99a6a026c5a256d78836161ab65c7730eaa21b4435932723da4fae9f592c0ad8f185c30a878f0f1a0c7c19083e9037a2074b5dc7e504fa0df23fec6e50ff95ade213802aad6b079c0d956af89be10942c156a7883620f2b48c1c30365496e3a586b0897312e492d5685a41e0cd23f0c5b902b21f82b3ac6f50b8a121a350c4110d42518ab27c6cf044a096ab24d5bb2b21590633195192c9558fe828962f842619faadbc6e10d6a592c33195b6ac3f06ecac5968b26e157d635a95f510ba562ab07c279042e4e72afac1bb043257423dec91b0d1a1ef2af8c225242923762dc816126361efc346868b0e5a2372af1c3f907a51f7e13f87dea60f1b3c210930683c31bbc2e080b703c21f0aaedc4d92bc55706158834aa66f1b6cb17933704bd56ee010802502d156e6377827f244e4c6a7cdc09b1f3556be10b827b242e4e7441a8926ab5b193432882e91e5d5696a049016a6af12ec9ab55978b72375aac5c29f2b7537ae3318deaa90b1bc4a4252c980824b2278fc60b1e3d51fe3d0947ea62b1e8498a48998c0a2262000c3e300010e761f4839ca65308ac99455898d2e5a42ac0c7652b5d545e36b9516a877169ca1d53a98f424ea21c6c04d071955c60359556a87b1d7ca1e48218d6e20823fec6b70ff9))))) (q (q (q (ReplayFast.packedGroup 6 0x2304ad682f505e60c9c192935728c6370cb9e82cf059640dc38b871d0c5a3d3c74293df1d2140de37a87c5217217ec2f585f724de09c40379037009e5cfe3649584a173441c84290b90bbe0604884573d8f420d2cb9186a9045658ecb8f81232a0956b603c87c5058e2e2c618827906720bcc19397231f425c7cb9b85df2239498e88490b90302421241cd4632e12192c41c42c786be0c5403c87c51d32498c2ef85eb05ea5cf4b98834f0d9e08945718ae10f42593c12f81c305a60b1c04095aca4c701e43e2835f062a3a6417a82f3064e498cb9ec2770e3a0dfca358f4f10de3a1474888c127bd498e3e29731069e1b3c1128ae315c21e84b27825f24c6070c16982c70102397c0b485f11e2a3c442d985ef2a4a38dab9dc1c304c13f9e7f3818b21195ce6849818b1fd95cde7f190890316447a8cfc767021e467ab9acfef212a062c8a74fe1a226421c0c58fe0ae6740a4823818b1f8d5cc611282ab069e0d2aa14c34f28515c262679708a6471b8c991572f894e121a447d62125de0d2a191d059219e05c47d1407980f2223c19187c6ae4306d40e7906b1d0956c67428d7507665a72ad6c1691e2217c2835c763073641acad142c78f4205940b192e50056137c16355a3899e568a9d6cca92d26043c832510390de0dea191c22506a61b64b5091031d2a1d64ad685930b1e35bc72c84cf081a4eb4155834b241605440da81cf0ada39fc45d839b0d7e0c8a9d6c2b1275956b611283530db211243dc873f275b0d2c74a8ca306365a4c087905b2a6249bc81d51038c021b641a991030ed6112443e858f27594ec635a95b0a75b0894155834b2c2e073cad681b502a250a43d093ad2aae0b8c18a82f5244217c426581690102097c13b93b0ab5b1d643b18e82a76356b47418e5d1ae61ad41cd840d276156b61bf887110da4d8c32595ad0d6a198c30b55ad9c9a358cad1c40d0ad94eb603594d12a9a097a8c8d63d0149440e11283530db25a8430091030bde164c3d7858f250e0544b0b9693275a09dca6887a504120a64037805b2b764bb40ea83ab125218ac32a91912cda56043c092210d721034267838f0ada09cc45d86dd2b45464682d919309d246429d6c2252c2e1e8412f80812a9a01bc03695bb25da05a40ea85f10f0224a2943c2252b81440e88194d10f4a0d4c11286d90f721cfc1a587370a224eb4ad6826101ba020414c9287061e03ec09696c5abb605a2b0bd6ab010209829d6c3530a2253443d282250db21ee439f834b2d264eb4b0b81652d56082414c96c501c24654b36969d873644d2b0bd693275a4bb41d89195234e0e6cb3655ad84121c7c14c96c501ca1162a97c6b50cc654bca9f53ad9d06326418d93acaa5f23343805103a5c606d411283530db21ee439f834b0a2254bcb4996170d6a440c13f8c2f1746198c087831b0c2e2344162510386a6144411286d90f721cfc1a596932c2e097c04092e30e7a1cdc300910301425a7420d93af277a5a9c2f386f9012e5164a8f95acad3b0ba4add816903aa03ec105830ea2070294b62953101b6440c1cd966d22e1585e64c8c1d021e09fc82a53b18ada41aeae4861a911f223c3e3504f81ba02aa81bcb8b1d0a35d41cd809b1f46461c05480230761223e9d880790526223a1c3c387076139ee36b933c911f413c73d81512c2e164c3d7858f0bee58fc8358e7f206e35bc444888f004a06d4ad9563f96f22e145c48b67165258ce3b186b50cc6133c1cd840d2c661852b0bd04f2c2d58ceae4856cac2f08fc8bf53ad821e416a73dd04f2b2239ec2c987af0bee4eb4b4e823f00154eb681b972120d70a1487f4e7ba09e39ec155876b08a311441a5504f8f6e0d441498e7b06725a4c83593ad194639fc74a810f03760c6c827961720b94eb6142971ca0d72de45c28b051712198c087831b20d658fc82e4e7baa5e5cbc9d68ca31cfe3a5408781bb063639ec16253adae5e0a14b1993acae5f2de45c28b0517121ad4331831b06f621c411f8afb119e5cb63728700ae4354bc5bc8b0517122ca435a8663021e0c6c1cd861511a62354454885709e61ccc16053b1a7625c843e3572b821e40eab94c1c700555c8e87f85f722fd5c8628885f7052608fc87f5447ae16511c1d552ed80464bb29d8d3b106a21f1ab8ed1010bee4612b8cc4070d61127e02b889f093d4ec603c835d0f6e4ec4b1983392e325c8489557198f6e4ec4b198339047e4612b88c06f2dd701cc0cd5633852608fcb199581219e441c2f5918d0b0e0614210842701863ffab36cd730636315ab19c159219d5606647831b1cb94ec63db8293047e4eb68b8953124de441a956c7770a6e1e428cfc2c11cf70dec427886c847f39ecb368b84814f417c86881711f5101e6053835f2be2029c11f80790f8d40de6518b851cfe491c6b743cf809a0f3c015407986be58d4b7581d705265c94b95836715f6307414280789703037c07b47d98a6e4522053c0a70f8d142eab782e4814f08fc3d887b706a20d4c05397290fb2142cb9547d98b8613642c186a72a0d029e1a983510f6e029c6538e9517123a0c14281bb021e1f6433b811b275a414a3ecd05922b6046401281d6814f0d441a987b70f6a1ec405395312cca1f64937972b2e4a0d9c57d8285021e40da285d7252e221ddc1b38afb2b023072053d19f0bc617e4158952f06be) (q (ReplayFast.packedGroup 6 0x331c21093bd243a171426f84e119ca161c015853701023f0497b8fa28d5b467434586acab8f2c5c65d809b05520a1435d86fb081a1ab468283892b8e5d6c16b94910046009c05481150cee3e8abadd059209e3deaae3c09b050a041c17281b5046e5d7c415438985965244ac2862d074a0e249ee8781293d1ab61cd95c72a7d13c635684f0aa5f198c3c6891126c6233ca9f87050726123422753b190ea0e0282ac07920be2c5c14286fb0f8e1d64a978c4706364dbc682876910fa32ec087809b20aa046c08c867700154dbe35d81bb0cc64ec430b872f26dd54be03c905f162e0a1437d87c70ed60aa443e8cbb013654bc2c78cf32eb60c54171810729995d6e65d8b1701360aa4142975b299b0564a66576785ea048a82ad055209e3ddaa66d5a3299a05e2badc09b020e0b9c0da8237106221c41c0552fa2fe413c7d6505f8df61f1c03c975b188e0c6ca9787b7021e5d9c82f8c9722215d9ea98966524de4112bb2c6b50cc61bfa9e1c759073654fc9e184f2ae1f124437f552f8df61f1c36c80792e1e33cc2c785110f72341439e93bd198e1b8cbb18cbb08364ebc2f3844f07262eec13f952eaec71b8c33186b507361244a9f9761919a1bfab87c0792eb6311c18d86fb0f8e043cbae970f0b2632eab87cc4702b25c3cad1575fa63e0564ad1575da32a5994832575b8df61f1c36c879d00f21dac224835510fa163c65d8cf32eb234140ac9632aeb30aa4a21946b2b7e4f54b5c878124015d5e2fc85fd22915d561b1815f2ea95936b2688eeaeab23bc142964caea70a1410c837910e221b4418920f2e2e0cc40b89058a1a34344b49905eaea3073cad680232d55519e0b884f290b71b943f588cf10b6519c975574f91f618143ba95d510c1519e0ed9466ad235914241484783b61cae18a830a866b1afc1cd86590812185443f8846855b0ab4b48420f899e1b9410e879b0d72568c107872b0e620cd2ba6c21511c50cd63cd88b9117e240c3e0868f066957563ac95d4ae970ff41d557498f360584107c40d041d5d1e372919cae8b454c7f9818b21315a461119690ae871a6c3578260ae5f105cb9757418bd642fab91c157217d5c86142837cae3700e401a8258a883055cb8d51f3899e0584206944123e510b62168702a9235614a48862cae3b008c0138166ae370cc4920886b05bd56fea21946b293e0e24a4855b1ab7e0cc225ac4b5075d56b6a21946b29230ffc1d553ad894e49c620b8454a33f1db4a48519d873654ba7d4d19d085e3ea282ec6cd24e13d3e8ca85f722150b3e404817681c32024436407980f2038416787c51952043c1ae8c31171609e474c831b2e4640dc08d87a52e3e40e23eec6550cda3d3a167c0790f8a3a640708ca9063630c43ac82250d9e043c15887dd04ee1c74167834b069a09241af919f05be1ccc397886f114a214446082c50f1e13cc1c986130c5e3a12167c0790fba0a3c3e280e11952043c74c831b18625a4c9d68339059e0d9c82e53ad81c25a4c03c87dd051e1f1474c8ca9021e0c6caf893ad20b64f9417985df0bee5cda3eec0790f8a3a6461880e11952043c367822506361d643ee55898efe4d9a3eec36706f621bc436885110120b143ee817a9f6354c49374fa5858a05e43eec1b50fb90b3e93783672079038603c87c518620384b988b8b059e40dc7d28fb11ae94b3645886092dfd3ec6390871d0e1a1c5c3e28b8b042e09e474c87a12e3e0d9c16f88710fd6518c6e18fb10d5208ac434963b0bbe561a7d8c4170d6249f43048f171d2219647424fa5842e09e4163883110e20b7e1b3837c859f01e43e28b8b04f25c8c03c87c51716085c13c87a106ce0df443888310fd6518c6e186f5058e35d4366841705be1ac419b82ce85bf12bc3048efd0bd65bfa163c09b0d8e08ea070c0790f8a038461882c70e2e1c3416f8b8b213e40dc7d2833918623e84b8f95ac9f4b01e43e28c3101c20b1c16f8b8b042e427c38e8e991f4a3ec46ba503780e201ac1484fb18e421c5c13b87c518625c6c7d0837d10e21faca318dc32722105c2ef84549f4b026c7d68fa51f6217bc3c58faa85bf01e43e28c3101c20b1c386871705562b8c570834f28524f5474290372dba1f1472f828f27ca1c8438e870d0e2e30c416f85df0bee4e446e180b70b6e3fc216fd5bb27aa4cfc0b480fb01ea0b7c171824b0e6e116418794590c9a595281bd429069e08940a88ae315c235d4b0b86bf03865c8472f92f126290b1e03c87c5058e0d3c19c9036858f01e43e28e99058e2e2c13c9722858f0aac3ac8ae30f42089436793d52c9e097c74281c92b120b1c4588dc30de24b3472f96a72bb61bcc71b8e91099a14dc2de8054a59b50a41af8151099e10442b688bf103242e605b85b703290b1e04881b51d0a05446ba80d32a9a1afc1cd806f097a036cb90861b2b62397c46985792cea224c6e184090871083e96695a281c30aac03c87c518620b1ca14971d069a0d1c11582cd2172083c148963b01c25cf61b390bf207a05c47c6571d80f21f141639429171630c485c87170e1a427c107829101c2035cad6c7a106ce3c1488a8f8d1fca0cfc04d80b70d6235d420b8dc2a17301e43e29429206f2e2c13c82ce9e9f1e3c3ba8e90859f0d9cb8e42c7862a0aac03c87c518623a645718ae106be0b1c5c58279042e0de4438886f0fd6) (ReplayFast.packedGroup 6 0x417e3e28d6f08922e1404d829313ea3e8a82cc2ef00f2051c0e09055914630c2799c361043a47ca177c079028e07043ac82ef041e0c6c14f8f330f3a1f145678acd1ade043c160975d109a215c3d88357263e245430084f10f26396471881a90f061364af785c30ea217c42c182b32d6d2346363875903760e6c9b888d10c353cce03c814705de083c4f8c31b06b223f6087975c85df0bbc3e288d5889208fa177cc3100f2051c0e08d7506c2087413c8b8b05de3a14ad681a923e6397a177c079028e070410e83611aea1d641cd86bf05de18544659363263e490448884f10662071c46a8e5e85df09e45c587c704ee0bba478c4d90ea123560a895ef1c6d0bbe6ba865528d63a141cd86591d221bcc3c090cd0c9a17f4b799134841f32a43e28ca2838334643e28d12828f1d6437d87c7028e070417785930b1e083c18d88b311a9083e3ac8c57191e057c1078ba291ab0a7c5e68c0d09e2043ca7088b885df051c17787591066051c0e082ef1746228e10e83612881071e3ac81c690ab21bc1c0483386360a7c08782c110a221bc1b1837885df07040a3827f10660bba429c64b241e15b4348833090671d645d1831b053e043c160885510ae203c48a879317fe576c606815f02e91e4e3ac92ac8e0b0e4c349c4cd28d90bbe14281c1028e1bec3e3807905de0d5c38242ef828e070417746778dc65c3a312c8d7109912e614f94de85df1bec3e386010db209fc3ce875917462f3418d829f021e5d7416087b110a6213442b936325ba4c7c48a84f1181a0e2460e84b90f261e3c29985370ee22ffcaf785c309b205443a8852b05de434225ccbcd0d72195432e86fd0c5630941c996f30f02209432686f717c10e261cd953e8383051c37d87c7097218940e085f70f6e1bec14990fe83831bec3e3876b071221f436b81470972189414988331146463c0e082d72a3e41648c384e90d59070625c86fb028e189414983890d2620cc3e3876b0dae21f44518677055256141728393020e55bcbaa88d50836070488348d58eb230341b086e523ce4bac0ed88f7061e22943c184f50a6e384a33bc6fb0f8e1dac33b887c9147195431682cb13e245c2419c6930df6051c25c862505261f1c3b583890dae0aa43ce875910665da48c7905911462354172951f2eaa073472648a3ac5e52bc1ff9705231520ce37d81470972189414980790cc623c460e469389721bec0a38625052601e44788afa8cef0d8c4514389828e12e431286fb0f8e01e441986770df61f1c3ce876b0f6a0e2414991710d261aec4f889f51f46026c5e683610dca23f24fad4f3220d27c63c586ada31617ec88346938df60a4c799879b16522bec35c8361043a1b943498b6703521ab447ec701244a23f2356c6550f1618acba5918a8cef1bec14986770d5a23c61b083752309235615486fb0cc620d4bb481b505c9228e18a82cd2ea51ab635d8bcd183a026c35648358cc62352419c6fb052645fa312c2a90df61f1c3b5879d0db2180422483550b26163cbac883505c60b840e4862511461bec3ac815f1066198c8c190d529a2555a41ac6fb2eb20c5441a48d7a63e4904b3c4835906a228e6068d532e8e393241ac75902be20ccb198bcd06c20874ad84833983a358c107c361041d12e637d8147097208fa33bcb290df619da382cb290df6144433bcb7907365d8ca9f8b3911a622a433b8b6702be58fa33bc759277a4874265946d16b112e637d84b90f8d189633a867f0f0201ccb7144b98ed60aa413f86d906aa11242c9858f0df61e74bac84b9036a189413f8c1c8c4b09fc3ac86b50cc6185c465931f179a3034278c15f2b4512e61738107179a307460684cf278511363ac862d05ca195408384f0839b106c22b844f0bce037c07b9622838f1ddc942414780f2417c82a83570df61f1c82a87b70f6a1ec403c905f162e0a1435d879d0eb220cc0a38cf30836576c67284cd0eee14dca978d05039a071c04884550bf223c20e6c759062a0b2c3c8958512160e4c45184ea828f01e437d87c720be41543d887b50f6e20cc58b82850d761e743ac8565099e051c30488d7038e02440e6810705ae58c4ac2862d07260ea432a84f3114e233c3828701091a1b74371844d198d073637d829320b205c40b590ce838f0aa458b86bb0eb2071cac2862d05ca0e4c32a810709e6229c41888cf2eb65c5a0e3cb170d7627d44f886fb0eb206d40e381cd046e20bc41a88a511fa1894315839309d614dc6728783293e137420c90e90cee1c7c25c8454a1d343a48b846258caa1894380933d2b8d43a63ac862b231e0e4cae648d7855227d44f88325064e0b2c25c95850c5a0ea49ee8781293e235c04884552b0e1074b5a93a719ca5bf429b88f18526462a46bd0e911ae23c47ca50e99f46128488341478df61f1c15487b70f6a1ec458b82850f3a341433188d5036a4bdc17297690cee555c08a8027003e028c8748147060e1162874c66302b243a2bb4cf35231e19d43c096e300e601c433f48d58d76185c46a887f106a23dc11c975b8d1a1c0297bcb17050a1aec4fa89f1062a0c9419384b925ee024422a956b082e571e3718cc6a5ef0c5414286bb070255ac438868d25b720c411d4833962e0a1435d879d1976026cae38cf30d5a341441981a9292120ce58b809b13ea27c437d81b5038e08dc419889325b6))) (q (ReplayFast.packedGroup 6 0x1b34357950b0d521a9415587a110d25bfc24093910e461db402687f10cda114c96797798f064ea2bbac04f0ebe1ea4493887512364c7c3d08f470f460d241af92cd244a5dd2966c6cd096e1bd420b927d259a177c2e38917275a59363f88484a96b013c3af87a912364c7c0a89495099e15b420397091e8e52d4bbc833f06861aa4352859f0f421b3425b92ed2a96040cbbd964d2dfe1204434876d293e1c8ca8387812e0d5dee8d185f722295de60a894b51e8e12dc027875f0f52246c98f94950b3e5c2449388750f424b34bbbd64d2eeb2f8491c8b38aee71cec3048888a96b013c3af87a912364c7c267856d080e249c43a8925101e0aac7a39429069e0d7cbb8873b29695dc611286cd24fe1c34baec2ef04bd533e04f80a10179524e5c49239185d349e5d1831b185d2c16582831b1711315e7a3804f0ebe1e8c69394931ae6354c62b966d099e1ea449088a510a223042cd810f058a0b04bae84f3036a1cbc1ae83930f1e1b3c32a86130c5e358aa49cd27009e3d1c3af87a30d864b0449088511182533c72e9581191e166c08782c505825d740da87330e5e0d74a03878f0d9e0e4c1cd8655217318bc7264d27809e3d1c3d1859b292632ec6a9875f0f52246c98f88131a4e2ca485c976f86ce2f3285cc75f0f52249c43a92391799349e26787a10d9e0894a149731069e0d7c0a88f41179a42e42b694951a4e101c2cf84af0dea121c23b8480a927013c3af8f470f52246c98f892310624d8c36194cf19e6524c5b3976b18195db60a88176aed7085c13c82c6aed358f4054546792364c7cad184cf1242229449192dd28cd5d461c9839b28863412a67c04f0ebe56c2a3cc65528f1519ea3394cea8f30e4c1cd8d050d9251e2a49c6cf044a5cc41a796172ea205440da95a329255d8e32a82770e45457e7d6823522bd40068009386aebf055c0bb44b588aa12d422b57598d4e1d421ccc3f100a50e561cc8394aeab043c87455b18d8656c2ba7d4432b5a00ec00e974eaea70abc3a8574f804600a40d484250bbe0682398c68f0e620cb2ba5c4210b0d5c16b8285df2e8f17ac88e5705a23e17dc8d64349869a0d24155835cadfb0d9c606567986ce2beab26c36717c158feb17912aac6705c47ca560182c615f4b0056318b3e525ab17c3392239571e08789d6a927524c72655c58caa0e4c31555b1a5825d7c48d4f47809e1e8c3e34c9d993a3d1aa5ac37b296a43a2410c48d1041553e0be9024aa5f1d7c3d494e192364904a6fc157104d1eb636186f10f594c7698e87a8a95f4c749604239836a08e2a36c53723750e561ca92b4a883136490e85ef2bf94fbe025804d0ca54f0e13f837ca72b09e416f52f780ea07a2956d3bf24494a960a88568a50b0c6c3c952258b6e4e128f3cb9d04f22c028c7cb6104f2301a8c5c36706f53e960878fa4a1d305640ba50d5924e21d474850d18d6e3b1a82fc15102e941660d6830ea0ab06b40f44f338dbe19743ba863a9d2309fc16f4d758a6e44a2339c673124d087e348821f087200b495a4bb38f164522571c377225527c6017803309e5236613f837891ab19743ba878e91a31b4c317486d974e2eaca588bb280f305c4277404f809e01e43e28e9890ab055c42a485784fe228a322c1c5075d01e602780791a2e19144518c2e90ab0d8ca694645809e191474a484d850a055c1b1964c8c8b09fc617444da54a0462107c4210b8a161a0e0c5f102cd051e32288f2809f051c03c81c1009e11343e2884d041e21544518c2a909b1d6418d829f021e0b044268857263e490448a87931c62576c72c84cf02be59e242ac04f089a1f142c988d48ce721d41bd444d80f2051c0e0844d041e0c6c339829f0eb2043c160885110a919ce0a3844d041e013c3e384b700f207044f8858d0ce6397a226c04f0f8e12dc03c8147038211342c68e5f0ce6397c1b1815f099e214c436837c8ce709dc618815f099e1b341b0821d104e21943ed856d0822370c37a87230caa19ca226c079028e07042269054904f0d8410e8330889b013c3e38079028e07042268b8b04f230c2339c15f0ce51f8e27491488ce7133c198885310ca236448587db038e15b42b486731c6d1f763608614889b09dc2268e5f0fba30c2339c4070d1610442cf8dc32c32120474883b50eea18e2226c4b705521b3457181a90836576c990844f1c6e02841c984cd0eee14dc3f1954f060e1db4339844d064e209a3f1c72328d61bcc37a8e8528b20ebc7488dc307fa19641df91d48fbb08741b084cf02be0cc443287db101e15b4203932105df02440bb404f80f2051c0e082ef009e1f142c78d6f1cb23ccc61544b9863612e2027c079028e0704027820f06361f749f88c308fbb051c027820f00f207043e38d7506360bbc2f987e304ee23443ee88fb18611f7632a875910c621849b188c1272e1f7474248d18e4643343648b8b11a23a123f1c29f06361e6c3798c312e9e3a42027c079028e070482a804f18610cd604d81571f165bc485e404f828e01e40e082ef0be61f1c6ba859b0f3e09dc2ef879b0eb20d8410e827917160cd432a870720b24e5c74294430cda19c4adf8e91009e1e0c3028dc31c6e071c9f787e2a0b3232c9209348866b1d64866946b0dba1bcc37a8e851d224e5419a8dc290675714a6742ef80f2051c0e0875905de416482f8833041d) (q (ReplayFast.packedGroup 6 0x48642c586af0d461a9c213834b0e4602a403c817b13b2541c57d8b3901860b6c05b938e80f31d7c6068921114a230432a80790d4e249c43a8925101e248c418936309d206ac3b6950683570e1c48781711f1d01e63c690c31f261cb403c410b857e12f404982a70be617dc2f785df05560aec18f8321062a013c3af8f47181a249c43a892111822294491883104e61e543d1869b0d3a1b242c583490e7a132c26c835f13e20b0429b8777038e13ac27783eb020e042c172929306fa3c348a090f71206034402181ab0fd90a9e027875f1e8e3034493887512422304491883104e657bc1608537038e1954153858723fa1a6c351975706be480a153c5eb034f178c8a4409385560aec25e8315009e1d7c15f8c0d124e21d4492880f12422294491883126c609cc0a8816502c605dc0ba8107034e0df404989d90bbe17bc2fb857712d625bc48792e50eda0b8ca8383391aea0b020d3d67901365dba049c151009e0afc3af8c0d124a203c25e827302ea042c0bb802d02c6059418f8321124e21d448d87952c7e0df42f5827713b20334b5786ad12d625b44b78b29005615143c384e50fca1f9c04981a7054e1f443038848921f05dc0ba837d13b22ca45bc890f2182133416049d984f2026c5e6490f96522de4860839b0f06139489996f30a4d1ab635683772c7e17ec8d58339237512f6027875f057e30344938875124a203c49088c1124620c413987a30f260b042e184d9097a162c3578f4f069112f60a8837b2cf2479420ad18b17990b065ac8d472ed62ffa15fc2731e8e013c3af86cf057e12dc2c6841b2bb6113c1c982c1082a0c6c64187a9099a14dc49088a509d510561608f47057e12dc139858d0d9e106c22a844f044a10549279623121e1624b5385eb04a61cf426f870705aa41448884415809e3d1c15f84b704e61634367841b08aa02443af815128461ea2160c2bf2e6205441a782730b1a3d1c20d804f0ebe1ea47a08925101e5dc215fcf470d9e09cc027875f259a528c4918921124e4d8c4288875082a177c2f785f70be60afc160966d1a4e0c6c4eb89d92e4a0b7c13b84bd193e162c351842708421c8c0618c670caa02dc9cb8feb1fe2326422e866d0ce24e8c7f44c9f8e9613649838c8318ce14dc2de914a897b1b3c0b28163067215e4972912924fe1e2c383912e8583013c7a386cf259a528c493887512422144112875f193e12f408782c1053a0d347a7c35f06f5327e0278f470d9e4b34a51892710ea249440792da897b462c5d142bf8bee177c91e9567260e0afc693831b0562319cb6f80b71fc50afe36782250bbe48f4b5581b52d4212f41a5829d25de0afc4ec44bd8bbe48f4ab382250d9e15e493f870d04be0294a988f4e882b013c7a382730d9e4b3420a930d193e59b220acf4704e6013c36792cd2946249c43a8415124a203c49088c110a208943cf875f0bfa179c39084af097a1c2c92d8427017e02947d28d270636319c8d7c0b71fdd3e96112825d036a1e4c7d295ef1906043c1624fa5844a054419c912b1f4a5c9264fcf4704e6013c36792cd2946249c43a8415124a203c49088c111564c34693831b13ae2764b9282df04ee46bc10795ef18ce320c26685370eee16f40e385010caa0efc86686f3193d46be112815102ca058c19c963f02ee46dc2f58091085e5abc12e91af005607141d8530da59a528c4938875124a203c49088c10f264b6caf7918b17fd4b6e0a8837b02ea043cb9244158d9e3d0498384151a4e0c6c1588c672dbe02dc8034415844a4654a9882b1242a4c641af80a5082a0de2966c2250ebe50a4b98834f06be05443d48925124e203c43a94eaa3f323044528537038e51e4a1e4c578d8a4f4413c821725b6248a606d3d123f22ca2139cc5704e63032956c15706c623ba139c2732a5e013a93ec7d12d7543069cb839b2b9942e629b81c72b8a13aa62bc04f0ebe4c741394785914a1d7c3ca8603272e0e6c481878509d5245e4938875124223041bc97630f1d09ce7a38273009e315c679891716ce3034b7e930c922f3974366875f122e560464787a9021e2484452885111820b1416081b50e661cbc279878f0726195430990b8922f0894366875f2e620d3c0a88c0d0f522494493880f10ea05dca7482de882b09dc12f42739e8e09cc62b804f0ebe1ea448d931f2c62248445284cf0d9a12dc3d1841506b6245c66384172dee4e442fb87f108a60e4c279816b26e9245e027875f25591056139804f0ebe1ea448d931f082a4894663441598ae105c117804f0ebe3d1c1398c570f522494407891b263e345c26784b708561bec2e9816b02b215b40bb841501224c842f785f7218643042a294c684e7013c3af87a912364c7c9128273009e52d43d1835d122e056486985f72179245e7a38c570f4209cc027875f296a1ea4492880f2a164b343d1835d12364c7c25b81512d260d0ca4a859f2ef65bdcb9285f72e5509ce62b94b5009e1d7c7a387a9124a203c48d931f04e64894a854273844a1e8436686f5082e49f413984170dea1b3425b97750bbe171c48b9321299e1212bbac4170dea1b34240939128b2533c229550baeaa319aa5acc571e8e013ca5a97312eea1d7c3d4892710ea246c98f950b244a5ddaa85c22b0d5e1a9436684b72a16177c2e393ad267a1fc4b1d84850e46245c3369458aa17) (ReplayFast.packedGroup 6 0x36be0cf8157217a0d545ad88ef0f8224d46bad4cb260a167c61296191c75358e0cf97229a4f05ac0cf8cfd1c8605842688c9f8f6e42f2641ccfd1c8618963128c94984b30942e085b91b2d309672185b71b4d30361b3836b18252ffe377836929ea405a5c4c5b928492ce61b2836118250a461018290880b04a42024b2982ca058c9724b1786ce2eba582c92b03812b763b486329433209ca698b98942b443cb32904293e712a4bba49d9823a48fa4b6c4e102cd245e19f86b0921f19b439148ed99b24a1461d48d9816e16f481148b586c60cc2459c6cd095249c2424c4a9082e114a3e8c11d0fa120961fd83b28c4b057c2678759053e189425c47ed821e41123f2c3532be11f4618a929e8f0f067c0b5878582ae42f2382c19f220d086e29b821a8d5b09e4451412385c2048c173460782b242f2268c32b09a115162d293c689df0d4ca1b44e5917e20448f244d1833e05ac25ec1572189105645a949487fb2dcc32c8b7a872f0c6c9b7439584fe5cb2197c3fd07650c664768824862f231c2ed42db84320d8c8f942a784fe0a9a160c31b11650afe2838296854f1b9438142a1807600e4319427dae525242139c0d523e109ae43a88d88127133c9d24079a0a24f82027c04f0ebe3d1c1398079012612dc366858d0836576c22784551c6a0e4c04884cd0f5224844928927114a203c43a84f3021e329c135975f1a2d09ae25b858d0d9a106c22a809115b62b7c3d1976d23c65cc41a4835f2925087e0ab91e482ab109c054409380f2013c6b980931a2e1d7c61786c329c24b02049c04f0ebe01e47a38d730d864b04491883101262e24bb58c2e81271d7c6b986c32582249c43a8925101e24844288add15b21b3c11292cd194e043c617918b05be05d40bd8317063209dc13e815502a6024412e81b505861ccc1508395280d01e61398f47009e01e404984b70b1a1b3420d84550122528c49281cd901e5d7a0aecf8b223210bc88b415b8f164482049c04f00f2528c4938875039a2f341b0809324722ca2049c079009e07345e683612946246c920821d065a0a8c3978733104e05440ae815b012659b450c8a15063e0c8418d892710ea248446088a512464d8c19582730ebe08bcba78d630d7a5b1c3c5866509d60e5c93e41cd809e01e4a5181cd12364904492880f02ae0b020e6c21f0126013c7a380792946246c9208921114a248c9b1832b04e61d7c3d1826b0bbe17bc2fb85f3039a133429b90c109de0b6c1b088270e620a9cba7835922350a9e3d681711b5e3e4c37a80d30a49073613585f70bde177c049807904e60a9c1b081cc854f1e7c6938bff09b20a9a0e6c26b0bee177c10f80930636013c03c94a31236490449088a512464d8c19582730ebe0874196873321820734641974f1c450736361832b0f2a136490c858b080e109c0e680c306ea3f92135c21f009e024c03c94a31236490449088a512464d8c19582730ebe083caf7826b099a14dc86082db06c20afa16dcd272e9e307215fc32b06ea46ec2fd912a843f024c0278f4700f2528c492880f1236490449088c1114a248c9b182730f3e1d7c0a888270582349c10f85df0bde17dc2bb82a717fe13340e390c10caa51ac60e42a786561e0c29395bf06ea5bcc60e83630736448a10fc315065606a4ad68c1d076243041cd93970cb21ccc26686550f1630941978bff238a1bcc3bf864d06be591494f4093809e528c4938875082a013c7a38079294624844608793124e21d4492880f12364904139821f0126170c26c82c102a20a9c2c585ef0be61a6c15f42c1904e479457d421f809e3d1c03c94a3124223043c9892710ea246c92082730d9e087c0a882a70bbe17bc2f982bf17fe0d841bd42bf82a2136490c858b0d4610943c1852706c6249c43a891b2482248c9b189210ebe0de448b82770e5a1cbc391832d0f0a0fe410e8c1d0cda0f52153c75f041e57bc135cbff1b2a0d8439887ac843f013c3618f4700f2528c49088c10f26249c43a891b2482214449192dd26c609cc3cf875f104e2ffc25c85c309b21e0c5d1949f183a4f7c1cd9397184a1954379944117c2209424690cd04ee0e0210dc3bf0a01073648d92410e62249c43a8923043a238c135837c81271e4c5ff8b5906c2514a03cc2731e8e013c3af807917761ea4491883101262c5c62b976b012232ec0d5c4b70d9a1634085c41b08a9024e027875f1e8e01e43d48921114a09cc3678093096e163420d95db089e1c146724093809e1d7c7a380790f522484452892325ba4d8c5dd89f304e61e7c3ca8cbb0d86024c18d8321063e311cba891f919ca170c26c8783293e341430190c1272e196433284d309a23434a208cc70de2102441288e30872033c10d821e8127013c03c875f0f52249c43a918b177501e61398f47009e1d7c15f8079096e1b342c6841b2bb6073422a839301221ea449088a50d262d6462b8bfe80f3013c15f875f181a248c41884bd00f2349c582976b2cd901e67a382bf009e12f418a82730f46024c15385df0bde17dc2f9810b00f20aac1af83490d5e08a4115858b0e7a1d0c9aa929f034255bc01c82e480f31d7c606892710ea248446088a5124620c41be827700f20b042668537038e13bc8a590c3228219540b887231f261bd4a88977708c23fb203cc75f181a249c43a837d04ee0aac492880f09b2)))) (q (q (ReplayFast.packedGroup 6 0xb14430923f01363a743d7950697eb0ac419a860f0d525dcc1a5486184e208e416d82b1263202a43e48fa50ed64a0491f42c585b609c460988611cc60b1464a4b0f833e18962ba911c89731dcc92d423984722c3c13887c90972189414b8cd90a6e2c3c658809b1f5653cc88d462584e20b6c3128c3b0ee60c6c48f8bae8c4b1e0c26c8cb10f3e0cd4a4f860d0c4a33d211cc4b91ac61f2416d827104722bf43b58fa5162e0a5c5a68bd58a6e300258bcb1f0f3e13643c18335293e18343128b68847308e43e543358f3e13643c18c848473086425c8d630f920cd46a4823917321bbc13c96cf10560b1a11cc4b906ca08643e486cb066a35243638d55052e1dcc16d879f04e21dac154823917aa2fd437a853701363cfc58b4d57807200dc1734d49852e358c1388c4f1a7a1dac29b8fa51803560c88d43358f921d6413882db0f3e12e41b28d6309b21e0c60082190d8e35546a48335243a316a6aac6ed0812549a19ac2712b060cd26a4c79f0ed63214b4c8fa4990b1dacab04c018ee6313c3b582a9293e1d446aa860b0d82355cb0893048973134425c4b17aed23eaa25cc7c905b609c46ad8cfd16de12e464a809b10c20a5c70c85371f56413c8be8279182521863cf84d90f062c5a25cc7592b16218442884b8962f356c3b582a9293e1d44731860d0c4b0e6c1d88f3a89a30d8c58b42db85b6189411287c906a613443b982b106960544739827109a21dcc3e482db0c4a0d4c11282b1069605446a4927d2be20d7c36c87970eb2300464286ef0636405c498892f11821e3c32a8d97231638e26cbc7931c1247149ef84091c7652c46cb4d499ce6352293ec5950891496e1b4885e8c4b189454084d0a47f1dcc58f8c4f1786480e18d891e9ce75be42dc8f0c9a4f5be42dc93d28c4b13443b98b5b0c4a321418d891f180118963e482db04e20d4431244d189a20b6c6938e431ce60d441a98c9516de026c08794cc9ce7134472187592b6239ca79ec2792979098e37982629a4f349c3e482710b2a325418d82711e79349e69387c88c4b1dac31251fd8efe51fa7d2d33b0f7113461388d5a85b713447d282daa38b4b749b186030d7e5d349da518b8b2a1442268c2710b2a134240dd64b27120e223e6c66d2961098e33682630c5506f615282a30f9a206c0de423984321bbc48f82792d9e0c54415823905c118963e586cb2b3d13c62df8e0885b709c42788d5b1c8633f48c5862506aa0b6c5b7518b9c86349c3124f3d9ab614448ca8e6320a20e6c1d991a69a4f1f2c36582710ed6567a278c2710eb2356c7218cfd1ce61ea448d931f09e128561cd9466921716443dc484f8dea12a4391468f8f2e1a3a316c29f0f360c6c3bb8537099a1d643c9890b109e24049b886030c0a3cf40da8e631cd21f2c3d8866d0c59217e3779016905b1e049b3427184e21f246938a1510be3d3c29b84cd033e1dcc14b836b0b7e1efc49788ab118214043c983b5063620b420d85911e1e452c3e585cf0dea4c1c8f94f4f8ee631ec18d836b06f621ac8f690170dde2fd242fca151a4e09c414b836b10be14dc0cf918a942b349c13882971c32325429b831b033e043c50a4d278f921b5c13882970ed6067c8e287731a4e0d443dc85910b963d3c8fcc5bf0a6e452a7a7cf4f1c11349e693853706d6067c14b918aa3e712a4b2688b29a4f33646938bf50b22228c2248279169947163e4819f0ed61b5c13882971c3214dc8e283510f7216442e58e430b66452a8e2c2711c3214dc14b819f19fa0d8c8c5c3752251369e18d96cb06f5217e63d8d6319b109c642f836b04e213643e4841b0b2216242c1859f10be1dcc3df893510ea369c0a8921d2412440e62d81e1173143de30487692441408e1ba912a9b5f482461d4da784e213643e48591033e1e7c3c182a90ed63c443a84c0d8dc21adcad24aa1ab52246a42fc27109b2106c3c187c90b2248742c1858902a2167c6d3819f15422a8c42f8cfd02ca58043b58c952d26304c9ec810f016e3f1a42fc85f182509c66418270905b3d3c6424271981a1dcc416836b04e135d63db9052905b3d3c71e427184e21dcc7a7882c95031dcc7a7482d990a0c6c1bd886b23da35d2162c31b105909c63b982c50f921b5c3ce87590ed60d443e58a8106be3d3c1384a8185621e0ca149355068e5bd4150948c84e31dcc1588783150229fc600947f291a1bbc0a88daf202e0c5449788c103c21e446cb853304e1303616287c91cda408c64a831b181a390c8118c95021e43a4070837a905b583c13c882ca047390c5508aa305621e743c1876b06a24ea4a3f948d2b76304c1af819f2046180445885cd184a369cb6f930ea04705445b7977304f2085c45888391b4d36beadd82b1289a55bc07a9557061e05a403892c703d21bcc4954c838df61f2a162cdaf0f921b5c3ac8c830ee6408c6738c3b175e133c18d83690dde405c49788a510a223043c78655021e0b1427981b50726184c3178cf4a0471dcc6b18c851732087437793449f4b1dcc7d24d6386ca1dcc3cb8d628e6b2184811468f8d1e1cd448187c1204724bcaeb4d6386360a7c6b195d50d1f1a3ca914d6386360d948814d2782d6349c1ba87731f4a0d8c6b14daf8f9205ac69387731f4a0d8c6d74fa599ce3d3e2dc96f91e8f0564786c4c5292936be3e58daf1c4716e40b094a92929) (q (ReplayFast.packedGroup 6 0x4e1aa56c04f0f9152a620b84a9089d527e05496f104560d2aa49c01f00d6045a9d9c5b327654e8e22a909f2745523620688e2916f0dc445b4c858f3a3212320c2290c8141763cf905ca91312bcb3a548786d25b92093c05d024d243e364890ea5b71dec96d547d8f3e3ceaa3dc76329a90b6e3bc82da90931b3442453978ec64e5aa3cc2b32d69519e36094aca7d31d5c9f4544580da19faa20c6c10cb252b4ad593de876f2ff461183bf17bd02d620484910dc6119c23280b1016a0edaa1ec4a9090150662468454a7db4fb421c42a18da20a82a0bc66d0c5d504603584c0a81b19646cb95ab273d501e2e194408633102418c53ebade2026c7d953e18caa4f9a9ebc21d06594c8e35c9322892b1b8c24a9764a61b1dfc98653d39ba614ec6e253cd870a0eb29e3c6f509094eee2468722a76b1b8437f53a9a6ee34da9d2c5a7282d243e379890ea7471c8c22786552be54e3e37a9486a6ef180c35f933aa6df10842e2858aa68b1a8c22b533b8f361bbc10e88e2a6431d5cafc521f8dda16ac90f52fd8eae1afc30b48dda5fa16d4a4448b7916e484446e52b58b7e38421dbc3b725694c761da88f8a6335114088530d87a214c297ec6ed0b6a1f0a96dc6ed0b761f0a966c6ef2599093642e82c68483090412686b0a59b1bb45ef5015a7b24052942c5c728f50e9e3698419074e00aa940c65d11f1405605b85c120290e9e1d3844e99eb1d6467a523f842e09ec163518b8f52055c9dd517d92564e9a13ec6c90eda09f2881d2952b4943062bf9314a17305642dc94949e77182c79d4901839e510c22582588d131bcc3bf866d0c991a0e48086830d1256927d5c6f305293c362dc81591e1a1eea263c6952afa115c1fd84c685cf0aac17380f52b653d3e087907a9e7f0f2c1c84f3b89b251f274ec41b0b22242c739c73d0b05398e01281669c77102437f941108c9098e365876904c538e626c858b254e106c2ce4e09aa7245dc22a4daf843a1bc26d1c6632bba54fa6cbc75927ad24063ca8901120624b449093ea9a93197431c4d1f8ee64cb2262c4c526ed33f625496fe99eb133485c448981021222485c6d712150cce14f821903760cccb4582c299b31e0c2264c958f020a52648c36f0dde0874a8e4c7b86e248ac2df941898b71364a834c4f9256059a61dd4630f9e52aa609c84b09091bc6378840911c9300690e85c913e616725e1c659038d2e66352825e94331b2431549058d9e097247ed6af2d6e160a476d1ed2482575a44bc6ed2c3518f632c89048c5b52c4a0695fc89a31b3c12f42db8dce18f2162c2190d8a4bf214ac7770a6e133445588c10a0250440e3427192424e1a11cc203052905be16d87c909a208e430088fd0eb20b6c2688239044a05bc3e483530c5a3004476831b0f2624449b187770a6e0a5c13886d905620d2cb0b81b502a21f941af819f0c021e7c2e796df112e535416287690a2215dc87b82eb060a3f82476c2db09a208e4112816f0f920d4c3168c010eee0ac41a581510fca0d7c3008c9511fa440a316c2db0f92134411c835302de180426c87832a0e43dc316831b11d923f698387ca91db1ebc47e48979ab62f0c0f08d1e8c5b1f24268823906a6089413886d905620d2cb0b81b502de1d646278c95173232443b9925b27125352268c16f09a218b466c877719fa23b448491ed24b62eba316c4d1052e08e43e486d9112e358c3168e18912f08e436c8c3b02de325463d877306ca133429b8b990dde405c498892f26c622944608793038e19543ac84eb21820e4c9e68c9089a3134467e8baf06d21dcc3779017126a21d40b78dae89a3134461d878305b605bc11c87590f92180450c831b1ac6304c0878896943313643cf8b99192a08743778773202e24b49078a19065a054414e92190ea2316c3b48d550d7e3242658c2b32a8130ee0b782711ab6358c6274c0f870e5b342c5416f84720b6c3cf827105521f243b586d90c0211241aa87cb181e0894a1497312632058c2bb857902de0bac38682e304be55c4aa64c0f8f9208e41aa819f09a22c7e1ba9114866b03649f2423984720cd41ae87b7163e0a5c19a819f0fb230067a78e18963f08e419a835706ba0b6c6008b1f16dd300616d8239066a0d741ab878309b243dc1388b1f18752f5605496f1010a162258fc4d90f6e1ec4a83819f249e0ce41b58f04962f0e6c7dc4335866a08e4578c3510f9112f6b67882a866b08e41ad87b7162e0dac0cf8335052e2bc425e815117aa09c447788650f82203c49a8b1f0b7e532a578c297033e2bc219ac19f04720d6c16d8f1106692c5e2688b1702a209c467e8b6f1ab62fd6477809b039a21925eac7d916992c7e10f8d3c962f08e41ad819f19fa055c57ec7b7218912f614b819f097a2bc63ec8cd8897b067c25e48d986361dcc48f427d854209f2430c3fb09010b1660788d91b4508e61628239052e2d3429b8c01235508e613882db04721f241628b6f15e20da43b986ef202e24bc4528797163e1d6426c8783162e43dc57e8b690636043c301839b2baa1ccc27942c585b608e41588271263202a41628bf510c22f540cf91e897ab0a5c1388bd51a792fd614b8d5b1c32026c29b8faa858b09c416d82390f9213643c190f717ea30ec1b582c49877356c731924719290b1616d82390f922fd413882b126321364054878321ee) (ReplayFast.packedGroup 6 0xf442aa940097ef1b8498d4be98b5a1af49734bc5978a37f25ebd38704352f160278e6a93231dac3e3498da72e4d64960463ba95a3812280d20f264e5284198421b84361db4741876d043614043a98c1929ea0da43779305294e53e4b8088911cee16bc6d58e1f1c92501c73044378ea65692141c827268e5b4210dc76d043614045f48753286a47b425c8df28503248446089230a5e1dd43a9873f0e6e18ec423878e8437341c280821b118a05ba10dcdeb123647b4683877324b6341c1b585010eda2f5c57986c5132226346f5891b23da2484460892310624b742e98d070ee6086c80b87bf2c961a3434586ed0b3e305c6f88cfd0c5a2f145fb809b058e071c3c9843705060a0419083ef26b92f5e6f5891b23da24844608d070ee6140410d876d17ae5094a0985b10b3e37c4316925b17ed18b63a9873d0c592f5e6f5891b248247b468387730a021db46f68bd70dde1f5c80b8e4b06be50a25ebc7730eda1cf439d928d176250a41af90172c961bb460b930717ad4a361b290170f7e1a34376859f06622f5c0a88e798842162a725d25b176137c692d8bd69bdb496c6014deba94614026d6c3f9041a19fa6b0c7530e6e4f6c14a868512424b0248ec91d1d8d34362e285249a130d0c98a961703864bc2683cd070eda0d7c28087530f522494493880f10ea0df413b8c1d06ea52fc13f8b791cfe5cc4112834f0d9e0544bae4d078a021db43a987a91236490460e94df297e3414a148b789a071634b6e92308437086c67f87730a021d4c5ff47d78dde08741b787d7294533fe3b594ac983700bc01984f4918b16bc462421b8436306c027816e9327163491842db925a0b6699394a284371db439e8501183605bc60a821b05b216e460142d98e7a1db4280821b0b3e264c4c787530e6e4ebc5e286c327f24c24491835f0a5e33fc299853717ee14ac29383b505b623e40ed865d182e0b642e08bd685b31cfc25786f50a4a48641e5808701f6059c015963504520b640d94cff8e7a086c2cf93af178a4fe449088c1124614bc3a986c326120d7c3b9873f0e6e30043c88c17062a17045eb84af08421bd424083b5251a0b6a10dc773284a4acc601892f125a22ac99393f9178a4ebcaed85c517ee2f5c266821a99ef174c675c76b0f9133762d7943898371db460a85410a02174c3b6876b0ea6300460b8cdd183616942d485ad18062fdc3e88bd699bb15042cf8c1b923a528a600c7750d6e1974b0147d1a43a16746008cfc8a031dac28087c88a071d4c39b88ab1182140c3e8879095032a0492d45018ed61db42808d031d0a37c460d8e231c95306e3b5876d0a02340c0ab8e851d02306c66e8a81a422209a280c76b0eda140439e8df11d023a145408e4b275e358467b8ceb02a216142c59731084e2ddc054809b2b063e5a675c76b0eda3a047428df11502392c66e892d10120dac280873d275e35843b991e516ee33ac6d681e1183533ae3b5873b19d533de3b5876d1d023a146f88a811c96337449688090a021cf49d78d610e7616fc2e08e211b5a48640a891e516ee33ae98387c699bb0dac3b994cb112e4c142df8dad1cf2501c7104ccf8dda16d43dd48818b624aa444045018eda1dac7428e811be21cdc60d836b0b3e532c49788c111561dcc3778f0d1c96170c2e28e211b5a133429b8501038e0784667815112325cc45bb4ccf83b60ed432a86370ca239e265fc7732a32347a659cded1bfa19646fa49e19bd65a5a43dcdff1c06198c6f84233846610e2334c87b0cd124a64f08d0b29ae33dc3e28d0d1a0e1b8465f8ccf27c232cc4948ceb24d21f6c49988909253535c67b89e11a16163c0d48d0727c232cc6868cbf199e34243b98d1f126224bc9b188a511820e2467f86d10ed224a4a91806f00e633740cd85c3229d4f8668686e129ae33dc65f89e11a16333c68487731a3e3c344978ceb2bb63374266853727c1535e6848d0d0ee6333c2a08cbf28730daca1c5497a4d25724a3d4cbf93c2342c68685af0b7e17042dc8cf719ba32fca668cea918b1d7c2a08773118927864f08cf7292e16bc6865497999e278467b875f0f52249446385d70a823422a19c5a5292d2786667875f13c23374a75942da9ea5c024f0c9e11966576c6758ccf29d616e4a168d0896271b8444849e1999e4fe448d931f13c233ac93485b90b4a2c4a89cc5a929ad278666793f9123647b44f08cbf29f2343261fc27f26452c4e0278cf693c3333c9fc892710ea2494407891b23da248c9b1842b286633dc4f08cdd13c75c0402749e199ee116c2158ccf13c6278490e9219245e0544b8e83ab02ea05dc087810d0136026461f8b132b5a33fc1cd939728f607e432a804f0bee17cc1b5913922620df437e935ca8671e8c66785d30b3a487466e85a9286553fea7f9700ab730c6cad952e78eba4b9aad9c36b26fa532aad8c6e1050a4b52ad5c31b06f1567e2e09310ab170564863558186361d6c3c755678b4e55063bd932caa5f0da4adc55238a6e4c8467a8cfea85b133ca16551d8ee61eeaa85c5a328492c0e581892ca7c31d6445288c109d64c843c6839327c233faa75c04f199d53a639194e18d961f22a6ac3d10cf9533e3a193bca99b13649de54c7849e427a98cc249078549e60a2927881db04e4076931893eb413c4fa54bd8a26120aa5ac6cd0e4612dc3e446738ce6))) (q (ReplayFast.packedGroup 6 0x37fc1b58a5d14b21dcc39f873b0e721cdc32c863d27be076c18a830f023a20e45a39731044a1b3c156815101f64e3c0cc80b71b0520e6377836b0c061b048fd821704f2101c0d89463015a360c37a84af11312056377834f269a2d1a3eec4d3125a4c9c5eb46a18ee6347ca90932089e70ed494842958ee624a468886f3052a193c3268ce303b60ed45dc94b125223312269d61301250b4e1b287be847716bc1b28318821316bca53409399ee024a006c43b04760fbc06884a326ba226c00684d3021213ca13ac16b2a9a089412f42338d2208ca049c21b01261bc413a86a10b720b4a3e8c3d1261a5084a77812b24b10b4e04986a104ea0daca5388910d162fb48fa87db297509d613a80930d421d4c71f82d30f2b3674b0e87a885a7264425786f501261d4c3d4891b23da3024544873d0e6e0da492d86ef260a4c6c3bd8e510b3e383ca10930d07a2108c20f812b22f2194a13ac0930d4209d43a982d319f61ea448d91ed06d653e4b80930519863384a03892885a7024c350821b0d7a1d4c9c3891b23da0b4c6f2836b29f25c049848d811b9a501c6fb42d38ed61f244c882d30856024c10d86a1270e248c9b1947b036a19a43a986bd07362494407891b23da4b7439e8795013610e4203868b2bee167cbb6858a8f2b0daca7c970126122cd45aa940716f90b4e04986a104361af43a982d31ab21ea448d91ed06d653e4b8093091a46350ca038d6685a7024c10d82d30de324b4993938685a72644366873b0e7a024c350821b0d7a1db43b5875305a630441b4925b0dde4c243bd931b1cce385c2cf86f30fa238e492490151b490b4e9d7836b05a51a86702804f1ce119a6112821484eb086c04986bd0ea609d433494af1cb919a6049821b0d7a1d4c1b28ea9116e302218cd31b0f7e1a347b342d38b3e17142e192f52622364213ac21b01261af43a982d304ea0d841b28c2e84eb024c10d9387123647b418c8c2f280609d42cf85c526222f7213acbed04361cf40a889931792024c4c886bd0ea630bc9848c210de64e1c493887512464b742c5888d04e90c66049821b270e246c92086bd0f2a180c3a9873d043a3aa44138151132635cc378936f1b810b4e7388b391d52304213ac4070d361af41cd898d086219549dd42158d9e5cc41a79616837b246c96040938ed6024c74c40bb93e633f2049c76b185a0da43b580930cd22e1a049c76b185a0c646df80b713221d4c10d86fb15a22b547018215037a396c2dc80931ae21b3405d8d150dde1cfc39b82252e620d3c0a89709107222ec45f82770fd6206412d827503320b4c4ec46698ed60c646df81bd1cb630b43cb821b0c061b04350431993221dac3a9821b0df62b4456a8e03042a06f472d85b9012635c436680bb1a2a30b43b6873b0dea105c25492ff170e33f418c844f0bbe165a18cc4a9082e1bd4366821b0eda1d4c39d873907265164242884b0e461954a5393890fb906f610d876b102a35c435f8e03073602ec68a8c2d0dde08543cb89910c061db439d86691c66240c2e981bd063236fa0dec76d0ed606f2481cd710d7e30b43cb86031206232c8f686f11d0636fa481cd710d7e30b437787971c06180c9cb8655120636fc20494850b82238c0ed89312b1223fc74649039c0635c4737839b260e108490c9489245e2e1cb7893e501aa0ecc04d8f8e8cd31dac10d88151ae21afc701839b0176345461686ef042a1e5c30187530ef616fca558931125e238c45284091b7e22e43348e6e902b1dac05d8d151c0626443b6873b102a4c1c67e85c50b9239bca1d8e32902b1dac6df8c2d042a170496c876b0176345461689910e7620543bc8e8d0de65a9c13c8b86902b17043b58c2d016e02ec68a86ef042a52ac0f0893102a21facb9881b1170d02ee3b58c2d102a38cc3bd8157017607846df40bb8ed630b440a8e330b7e1deca5580bb1206396c49788a51c0624342c6943b1cdd24364c884a908361b343b58e030ea61cf490d844f1cde0e4c45c49038ed630b47018215120520563b5876d1322085405d8c2d1c06055c4818e5b2bb61f447378dbf0b5e0784928872f2d0a2052481c1570b72525445f87db0f8224cc486872f29551f46aed81bd8b921f4205dc76b065630b437782151c062b545688ad315ae264410d860305761d4c39b8d710d7e5d2472d8e771b7e10840de8e33243a172490c859d29124f9405d8167004a03ec2f79524837b1bbc3cb86030ef613342df94ab241a24c4497936326ee240ca3d9397081e102c0fc81bc9173133445c4e83a94e4c142df85af1d1a38cca038e6e9cef10242e093771c9724c4a534ded8b6a4c4245cc53509d50c6624783188cd31dac6b889910e7a1cec9838421170e026c2e294890cd2034c7da466988421714a44858b01a60ce47d74093881a133c35f839b0f2e180ca4b9269012622ec45c936325ba238c4529397087210c437384f303f20fbc06781390cd108563b582151c962e1a10ac76b042a30b2419c39b106651ea10ac76b043a3454b9881511c06085472d84cf0d2216e42b787db1266529a10ac2150ed62b4c56b89910e7637b468a836b1c962e1c367930728525cc41a78dbf02a230b40f087791d1a1bcc82e8d089c97085c6164df18736026c0bb8439101b4b744064ded8ed608746164deb8ef6383a683c6f70eda1cf439b85c72bfa) (q (ReplayFast.packedGroup 6 0x125a41cc6bf1be22d5a006c73d0ed601542cf82950b82086c0498215086e0dac0cc85bf0ea61f743ea85af02de4ebc498892f125a4d8c96e8831114a20249cb947b0cce06d4334800d26de0544119840523ca2d5a119d1e516fd0036018839b0d7e28d459b809b092e08cc006443780aa167c14a873d012608542d7816f275e17042df876b1a4a35142028d6906d610da3eec39b0ee61b84331953f233a232c9b191ed1222405c1bb878e8fab38bc6dd84051d1106660cc930489a7196447c4405a80e52c498684052bf910de02a859f0126086c32c8436852b01542dc8294886f1dcc3a9873d0e6e10da14ac0550b3e024c3b9821b0ed61d4c39e8737052a39045458a8d0b7e17041b58e111b3e1f542698e52852b0a5437786e7180a085404980550b7e170414a86dd0dde2f4c2d7816f0b3e1cdc9f78bf313121f5639e8d07095e1f42349c21b0126196410a80550b3e1d4c39e87371b2e4f14465853311924c74293428186be0a0231ec6bd0cc64e1c37087731246248448d88cf118247b4380878f06ee592a1c4c3890c734d649fc462d8e7a1cdcab781150aae14aa205c6632e1d08566758639042a086c20586bd012601543b98753270e248448d88c123da496c5f285b117c618b45f58505a6120d7c2824639842a086c20586bd012601543b98753270e246c8f6925b0b7e0dac5f19309280e2faa10ac21b08161af404987730ea608542e0805489a7196421bc83b260a0ed449785271182502a207c5b90b7e3712205c09300aa167c3b9821b0ed62fbca43925b06d237fc49788c10b7216fc2e08ddb1b9e360c210862d095e1bd42408df9076a196441d429586d6086c35e80930ee610da10acbcf0dde0da4ad241b7a63e50520ccd3891b2d02be2a0816e80ab01540578f470fa901564c8805509a606643ee876b036e302a0ccc0550fba024c67b80af02de1dcc10d876b0ea61cf4498892f26c614bc45288c1042a066414a840b0cb21b9c31c81c71a8a16340db921b076d102e6b48e290d9a12dc2c6841b0a6e13349a5844e852b0e6c6cb86931c51066610a893126c6024c67b80af02de01543ee821b0ed6576c0cc8d97036e308a10ac09319ee02bc0b787dd00aa24c49b186f30e6e24bc7d582150e7a086c3b6819907364e5c32a93670c9a516414a85c3239617bc8e3852b0f160bdc8cd42958e6e024c057892f1f5601543ee876b036e2ff210ac73d04361dac3a9873b0d9a12dc2c695db0836264cb5393a30d822d5a0ccc0550fba1dac0db8bca80ab1bec3ee8199012602bc3b9821b0ed61cdc678805506d632e414a87be80ab024c67b80af02de163402a41b7836e0d3c0db86cf044a1bbc49893630fba024c057879704361dac39c8737042a102c6a88d97272e47147298655080e1bcc9b392970c99102e3b582252e620544a14835f01261dcc39d8739116207846cf4215ae620544a14835f1266205c49788c1126214bc049821b0e7e1cdc10a93df0c7a0c540ed924c842b1cec9838093015e5cc40a8942906be24c49b187dd0ee6086c3b582152d4e1bcc0f08db4842b1b3c11296a12e6250a410a81b528f6284c6b486f31a1106de49787dd012633dc057816f0ee6086c3b5873710722d940db86550cb22dfc7d58b57280e1e3459b41b7925e23044989363272e071c59395db16ad0036207840b036e003241cc93510ea4e52411d73102a2078240ad429069e34223eac0930ee65be202ac7dd03321dac0498cf7015e05bc3b9821b0e7a1cdc90d95db198a338c37688970a6e133402a892f1f56342a14ac931125e4d8c6cb93970caa0a523c6c6f32b121934279c1db09e50b4e37686ef174d0666049877304360b4c195837503311cae39e87372b69141646092b70126086c39f87370c7a211c9ef419981261dcc39580af0a0a0664049876b04361dcc67b80af02de0d943b6886702ae1e32316c5c70c591e36195923717fa302caed85c3179643641cd971d076246c2395c09306ca1a34a65853d925a483c9a4450586ca24bca65450380824d72156c421291106660498537099a140a057c0930ee6086c0cc82d3033202bc15642d3a70e246c8f682d2855b024c10d86bd0ee61d4ca0d86ef17510666057876b19aa06643b5809306e22d1c3b987bf044324b4907922a83331dac0578cd506e2024c52b8a5b0ee6086c3b682bb0ea608bc0cc8dff10f6347c35a86a12b6e59047628931125a04ec1f681fb01a24d8c90787e70c2e208c11088eb05460cb20ccc76b012602bc66a8cf71bce1dcc10d876d0d9e2fbca55892f118206642828df90cb2024c3b987530e7e1cdc15645058ed61db410d809319ee379c0578cd50d9e2fbc0cc8773295624bc460873726ce19543b987530e7e0ab61ba872b0f1d06663b994ab126214bc10e837103b618f43ea92231bf202b405b82770de6360c2578723266a12142038417275102be3b587dd14ae33dc6f380930ee6086c30187530e6e0dac2698931125e24b449993630fd614bc45588c10c96205c5f786ef290e37fc40a81991bf21bcc1568b470d8247ec10b891904f2101c0d881db28c602b405980af26ce194c6c194890caa0ed41e88ddb0f1e1e3430b8dcf08260c7c29e81b709aa4b2428242ad8ed6297452c873d0e7650a4b9886cf02a249fc203856b1bb6340c68441998ed6024c10d8bef290e) (ReplayFast.packedGroup 6 0x8941a596930f5b067c81d476b869e5cc4155919f2cb24f52049c0930f95073e040802a81271eb454e86cf069e2a6c3b580931c7e3564b9882252c2e073c7308151036a1afc8358de48f7b50bc2b547ad9ce21bcc73387790dea3694608942906be208a3b5ce710d9e2a6c54e834f2e6200343d0876b0ef21dec7338e1705ce182ca8381c322f91dae3d68e6f0c021daa3d6d42906be1dac30586091cce39843cdc6bd2a191daea149731153a2a6cb6e8e3f06be054411287a1116220f46d2840711b914161a785048e7352546f247338f3e23c2349c3710b821f0a334c7330e5a1c9c1b2929522061ef49604667815e39c429a8e348c73003401c803705c9048e00681228bcb4a4c3298dad0c9d141600682ab1aae024a21cc6b9054d10de8948fed0312424a141c417287908ce0b0949d0e6615a210dc3432c41024e282973080ab4f449859238801b003411980551692086c3b58e07270e249c43a939517e1015600682330bca34e402a875301261dac703821b270e1af449193630c2a0e4c46782831bba2fc43fe84371c010a0e3b587c704660034049876b1c0e086c9c3891b263e179469c86bd0e7610e46c286f525fe335c0af82828873104421c45e58c72248c119800d17e2024c02a899108561dac703821b26c620c497e81b5270e246c920976b1692537c2f24665a3ca2d2231cc00d0ed608cc7038753278117963348cd688171b8c20545db87f20f52275c79b1b5d10de1c487c888630c541bd43898d9a12dc148c41b0b1a113a138c639272d0156049821b0cc6003402a82331c01015610d8389052209c402a840d270e246c98f8439043609c43a98093001a0e24148843700aa10c432a8d8529624ecc6e844378cb235ac6fd84318d7a28549fc42918436024c32c800d052208cc675827100aa1cdc37993ef071200343a98a5f1bba10dc3d48923106210c45a484eb102a5cc2282cd09285113ae1c4827100aa003439e821b0c06024c35e875319ae2fc414187ad02a24dbc6c244378712003413880550ea61b3c5a493d1124620c4218d76b17e109c6006876b04e210c4a568ddc886310dc366821b0126196432a800d0eda1cdc1198dfb0de61934a2c8ceb096e1c8c2758d85082e10c2275c41104360e249c3891b263e10e62db81590ad510c6b168430886f086c0498663001a38041388e59086e36f4912821b20020e2221bc0930436198c00686591d161bdc32a94b11c6238041c482711cb216cc6b044318e761ce435884532c7a090c93042918ed652b46fd42718126086c331800d0cb20a447458dfb07121af432a82711cd202bc7638925118e175c2ed848d0b3e1b3439d87390b5a36dc37a88690e4509c6049821b0cc6003432c82911d161b346fd841b07121d4caed84b70b1a38ac2278537099a0e4c27588a504e10a4610d83890d7a024c3318655001a1cf439b82910c9a1bdc3798dbd185638042188437275e576c2c693d91c6202dc29b8fef0bca408221bce6d015e3b1c49288c70b5a175a218c41b0b16264c2cf8e6d015e2472148c0930436198c00682911c020e2439e83b50eda516420d86bd0ea610dc5c286db2582248449288ab118e203c2188e6d015e175c2ed859f091a162c22982ef82a20bba21bc291001a024c10d8663185652fc1c44431a75e576c2cf8e31062f1ddc9f942918eda516420d86550e721cdc36686f326ce4a5c18b872308a658b41218290862f0e24006821b091a12dc25483171bd22fa46c2431784361af4049816f015e3b1c18b89248507335c1418bf087131dac3e4800d0ed60a560278e068467003467f42158b5a368202ac00d19fe34e2006c093001a086c35e821500aa16bc2e085bf052a167c3b987530e7a08cc203850507364fe41c489231242246c9b192dd118247b49cb947b1b2e10e4218925b0cca199c0188437019e4d742a383210f21141614a82330842024c006821b00aa167c39e82150b5e05bc9d785c10ee62ef4378925a8467024c006821b0d7a01542cf82950e7a08542d7816f275e17042df87730ea64e1c490891b23da496c1198bc1177a10142828bc68467024c3b9800d043601542cf873d052a160c9c3891b23da496c49088a512464b749b182150b5e05bc2c586bd275e17042df875307360e249cb947b1b2e19943338031046610dc34984310d1657ea349d35d018a0264065954d27ca17dc7b74437930a25f420289968467151c08684f4801b0854049821b0ed610dc006823310360dcc1b88bb884671dac10d8093042a01542e08437001a08cc3ee8295084216fc2cf873d1a221f543498c288fbb33146dd837110351a4e39e829500aa167c2c5815106e21f7421b82150126086c6cb869311961ccc920935e84671f740068215043610dc1cd86bf00aa167c14a873d012616bc0b793af0b821dcc301876d0ed60dac406842126de48bca4483b3046520361b58cc5259a2f7c80b821d126224b499d920f080e162c0a888b48fbb003410a821b086e0e6c02a859f052a1cf404985af02de4ebc2df876d0ed64e84671842126de0dc4b8e881b076238bca44823386ea4f9406a9122801b015404985c10ee61dac006925b17be024c3b9836b001a405c345873d0ed601542cf82950b82086c10a8437033216fc3a987dd0faa1afc2d7816f0e764dbc9838151107210145bf8233101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170431394071a4231843ea892710ea48240e646278b82576c4c28c531aca189ca324985a8e61b0c9e09309124a37d464d8db1101e043c82f921892fb316c59488ba923b21ec48cc5af1bc605bc0e6490d8b7e16bc70a490390ce21ec2df886710f6372c3af890317fe2fe2481c773039923c63af8bfe91d716fc2e08d8e90f738043af887b02a223ac651810f02ea204451f48eb959e21ec0b18acd02ca4b940068c5b11bb380471885a9009e39b245ec58d094e116243dc7a310f6225e0278e0090f7167c7368e390b5238c2433cd1310ce21ec6888d13112e16342df85c119be3304a038929196a1b0c66888b58ebe4de244bcd13112e344c90e88b490f7344c43d88b58b7e337a43dc87b0b1e344c90e88978b82330243dcd1310cf16bc67c41e186e6078242ec0a501561b3cb1e41b9809a06e242cc5a50b5e397241fc6d90f71073674a85af03991ff690381cc8d270504a614501a34e419427491aa843f23ec42e960e839b2f141b58093039a395c2dc821f0126073472b8dfd0d263a4c2808ca1125a2024baa4693978a0dac6fe8093039a395c2dc8b03043d14060068dfd0126073472b8bc50b721a4c687835110fa35b428092688d2737f404981cd1cae388c5e245018fb6024c0e68e57178a16e4499836b043d1396206856a88db08641b783918dde1e9a131c6d906a60894a8087b8839b098c2c78e930b1a35b436194612582246c8f681cd06d65c0498494f91c5a3a1ca038db884c73a541b583911d263a5413185c51b72170c71692db125a483c2368d0f09ca32842808353044a37f440686498bd65caa280ce9504c6170c71685c51b722e0c376877b25aa09e461344e5801a11241a882ab170621f4a4f85eb23d235b2236c15709c90e46a308e9504c617146dc86ed0b8638b43bd859f15922b1c2808d0f0d26106c3fe800d107e2e0c36d9731069e1daca149701218215f40b2816305ce39f4498869f036a070c35e936310f2186c015839307220a44324846c907f5184362941a8ffb328474a82630b8638b441f97008e734c9ca3246939d2a098c2e185c51b7251843768e2d0ef6167c6b686c32835140671686ed0ef61a4c496837128c2055c280426384c6054474a87c706d61ce410f892d241e13946878ac72d5e0594564816300560adc49988170326047449a887506f60c543fe91ad1ada0ce41a98b83015222f23fed3af1d3a1d0c3d6c33906191ce62df85c11c5a48746dc44e591de534c5c184491941098e74a85872bde1614b11820f0d36109c716873d09c237f46b68db90b7a1dec44b892d264e4fe474987b904c62e0c04d80a91f85098e6fe8355194204647a7421fa6361bbc61341cd809e37f2049c7fd0e7238fc2728e6f039a16440498c930892087c5b640938e7238fc2728e6f039a1644738809319f659449088866839b07346498de50ece024c67d829f0f5a0cb43e0893510f639ac6ac8e7109ca39bc39c8e3f10b24c1445a859f1cce385c3c084d9080a098c6d28e610d7e355239ac2c30e5f214439a41cd8126139473781cd06aa067c58f41cd9ab22db404d809319f6073439748278ef616fc3e146e98efa1ba2272cc11012633ec0ab88270f82249c27248c9801a1e7c35384272ea522ee3cf97590b1522d6266877b0d1d228e3bc87c29133079c75947399132024c67d815f0e5e1f6c39c48998b7239c2446c5b70ad521ee608827f0126228c67d443b924e4e1a219c43b0d0a10ca432c60b0c1219ea10fc8650f8224d410f8e7110cf024c67d837110b217042df8da5243a385a10fc09319f61cbc4078591043e3562432c093255a33ea41bd3f926b251ea3d3c7a7106e1ca4a8d4837a02e1c943d347ad812633ec10e8c108e5f24cc73887ad0e5e496c60847ad9ce2024c67d836510ca4f5c60844e5a94637921c5c6530c9e0e2caf14155841a074a02ac6ef2472015443587252b51024e3e587ad033e219c3fe809316da1e840aa8e3f02b242fc77383371ce216e486385cd1162356420684e482ab024c5b68c1104f205543058e670dd6597473841558f5a024c5b6819f182209e410b87fd10f639c4377889920ba3564163882b29c220dc0aa80ad0361055682e80930f421ac40aa888c91331bcc37a8e671b4a1de42e08c3a911b024c5b687a10d6241742108d591b4a026ca7d487b833e024c5b68c1104f2219c3fe87a10d3a1a941158337220242fcb1d884b2e7a3f94ab7817d11311eb60498b6d033e219c608827905621e841a58f01217a43fc34e86a5045658ec42593751fc61eb40be956f2111219e0498b6d0f422a7454d88671c7e05940b192e5111a0d0c19c819f10f63042446c8671c7e2a6c54e816302ca4b943fe80930f42067c88a87dd067e39bc1a8888d116a164482e88b125623694a6e8c10916b067c3fe809316da3564b78809b1f1922660cf908a911b219c71f809316da39ac3fe819f050a4454880835d213e3e3404d912b0b22356243dc27921fe0a4c84f8fa11f163f8c04d80b71ab222c46d248679ce216e43fe8859125a192c0a8873890b34c6c3778c10908f4c7c8f6856b0ad21a2c39687c289cb13942b54839846a3a6a374c6e910b1208e3da94570e01205626a85b10ef65072406c1192d2653da3fec36718211f763d187c88fab1b0ca37409381260d4c3e440938562024c6498de5021e) (ReplayFast.packedGroup 6 0x13e42ea8c268a1b3bac3538bcb15f61a7c24296611dde1d043a5806f00e61434b6485271dea13e46134c1398262f2a615c0732ce5304e06d96eb2ce518566098615185e30a45e58c2b1ed2062c7704c2f979630bc509ca132ce530be0568bcb0d3e1a9c3058afb090e4aac6178be997d23d7c22f8f56985f2f2cb30860b25561d2c3a085270cb6304461385d30c122f2c3069317075d309e2fb8d8898233d9460884f909f63b72608cf5309fe3b7a32dc13f298518566098c11007e02b45e587410d3e1a9c3a586090c163c5475f802f184e121c78592ab01961184784928b1e2259847878ec30a4e04e427c8d8b1b1a3c043db8d930d7a1d749c3892326c6185432b865b26b930ae304860d0102112ca2a96fa9853012407d81ce984f2bec7884c13aabe3c04788857518253076304860b1b6636ac32b865b25a5304e2ef87b70b2d30465e580f52ce601cc08a4be988c2118c7a84bcb9e9a2f2c5f44bef808e51d25f5c92919c20efc6614be9833e3c1a5eec2bb24852f5e223926a979f05149db4b35808e2cd25e5c5f71e0d073e307860d006a073a5e3c203258d2f1606d926e974701fc0514b8ba44e4c125c2c6590cae1ff259bc07103351fde06a87f6966b00dc307860d010e03d40154b0b833e3c1257dc6090c1a59ba563c6a90e9a1824307873b11120d2a545c2cd2cc928fe3db8f00887710ec51f87c5033e59ec780483986364fc221dc43b052a1f2221dc43b062a182430594ad1be637ec702938727c64f7a3d6ce9b1dfa08d477c450b82965c7a21dcb0b0e821d2c354874d0c121a5c39d8b371516142c7808f17087609741ad8eff1dfa0ddc41c8f0516f22e2c19c9387158e3b9c5468afb123604740ac8efb04ce204c5b381970b3e22ea21dca8b0a162cdc7808b0b0e9a182439d80910f5a2e8c21d8b3505ca041c3048efd04f230c45c28c1c97472cdc5458b0b1e2e1d043a682bb151a0c3c92196568f5b00d49a787410e9a183c306873b2ca60204172802b06b203ec3d6443b9516142c7808b0b0d521d3421d835b0fe20d3457d8ac71dfa3ab418082671df510ee5458ee7178a2a2c59b8f010e9a1cec3a0874b1176167c77380910c122e8c1ac82e5020e055c0bd8d191a0a204421d4ba39516142c7808b0b0d521d34304834f069a3264654835f17462b1c9c38efd023a0c0448d8efb1026099c0cb4bc5966e1d3439d8bc505ca05646474bc582b2182408380911c9a397c5c2d387124a203c0bd4b839c862dfe0278ddc966b2cd45bf8e8526da30c25bfd2170ec2248c62b936328ce307259acc9919522e8c3ae8c56907320e477c4b27840e07a2563c60b0c1e54cc0f482071e2d142e5858a3f166a2b345458b37147e1d043a6850b049e2b1c1858b27069e0ce4921938296db4e0475f4b27947e2c9c285cacd166e1d3439d850b06b92cd638e8f4295172a2c566813f2e3d2a2e51f869f0d4e1d2c3048b6d033e2cd42fe85eb0bee160c99a8a8b09021fec7b44b6d8e9a1d04187813f147e1f2459a819b168f01bc0368864967307dc0fd8f1a966f2c2c51f8b372d3e59dc5a34b37947e1d34304860f0e762ce41718b370412074c14787f71e012236208888c966f2ce45858a3f1e86083459b8f00968f1f2459a8f1696732c2c16b874d0c121ceca568e07245237ca59bc19f166a5c444324b358d3e1a5c2fe8722966709741ad4b278e821d3414692c726a52c2e3048b0b295a37ca585c60b295a37ec32c8e0496134dcc9c34b07a762249a566c60b0c1e5954a994ac78d521a5c12e828d258d2a6e45d859a951b081c96345db8c1618342ed4a3f8c16182433a8a3f151a182c3e58ac715362b3479b804f050a2d22566ca8d05252b1e3048ab7809e37ca54ec7b70b052a6e33186571d1d2a3630087c695171d043a585eb0bf6149a52dc6090c1e092452cc20903a5295e78b96a51df928fe44b87ca946b17ec9c94a159e42184c7a64a138d4e182434b860d07f611541d849f381f65aa24ecc16f1bd110062009252932f198cab549918eaa2ffa4c6c16f0125261636296d092fb1a548b7491d84f20a144cd4919aaa244aa486ccb12465240e4818b070b822432481c91912062c3248cc5b9121b013c5844903a43a2c2458585bf009d237666785b5125a192c9c248b5a3b6409422f91d690f7129c241455b80c201742ad48678dea01340238417268518b6376951c880b01740308562837f44f422f914282231bd4210879f18261c8a003c111000e06fa0d8c217036101561b48054839b219c0e684050c5a21ec2df8e2e90f7167c43d8e9d11d6243445a93bd0b1e237426f8511076216fc9028e1c90f70d441a987fd10f616fc3b98b5324062fe246ec5bf1b9522d62df8d4090f716fc63e462d91ba10163168e970f062b3456784d90b3e0ac487b897d1cfe167c0068ca31c02043c2028e6d2bb6163c6b796af2bde0e6c1d8969320d9101670087fd09b2167c2d68dbd243a10142c88e8b1ade1dd4a06462d9232167c1b585c10f8e576c26c93bd0b1e3484b5795ef2732058c34d862d06720d4c9f58b328c5b34846bf87b90a2200343168da9076231841cd810f20c10736433887b120624741b5859f09b21e0c31382b12bb61e7c0e6800d10f23cec45d860d0c1e1a5c34f816302ca00ac2828a4d156e51a445a46278092013429841cdabb6)) (q (ReplayFast.packedGroup 6 0x27aa25cc2c50d860b6c9bd839113010b7e16286c305b612e4347893f1d520b6c49f868f0dde12e416286c325825694493877310ea27ac36780350072089412e827705bd24fe3b089b88d1f0b6c4c044b985b624fa162c2db058a12e4526868f127f0da44c0468f927e00e401d868f0d7a26e43b08a430c5e2fa45298655148e1dccb44468f93721d845f794090d1d2fbe3b98a5289730b1416d8a4d007200ec49f9585128a110c1a784b90d7a290a25cc98114864ccc4ed4391843a0e42162c2db097200344fd8bdd14861d744c0827906d20b1458489db062a0aac31c44b985b612e2526c2db149912e64dc9217123647b452984b913011a3e01a803b10be405c4bc86ed109225ea16dcbef18020b6c4d087d713d519a64bb8d6312e50b6e3b9937b0ebe5b2c16d89771ac619a43478973053a3076218863885b71dcc9bd82db10bd30061588c1d088618e41a783152946246c49391ed10ea30044d0896706d2514a600c77324b63004a7c897a983b00d401d8c1d06d2528c491891b26c647b442f93050ee62aeca7c877b145e29cc42494b10f9a284432a9397155930764d08973063630044bd8c1385b653e2600c7730ebe00d401d884912f21b0c9fc892111821e3c3c98655130652c49bc899497df266ca51891b23da496c3b987fc97d300e401d9416927f1b34367893e847749048f6823a97bb00e401d86d30c652f2e1b58bf6978f1b843804b6d925a483c42a46c78dc24baa24bc6c7092d2cd63ae93c0954f043c6ba44578dae00d401d841b0b22115a52fc35d1f35295e02093ce944b16ac3164a0b8d9218ca348d0431f2605c48614233a6821a441194a05830a05f484b49579fe206047e547e3806e00ec3f14941a08a58cc86247e3a26a1f8c82248e5863641f245ec3bf258920a61ad84428e33277c15089ee8c6319543188a428e272b6c52f806500ce275c19495c7063601940318037033640e2388c60311ca20ac9ce46fd92d6169c4a846d5815e300233cc783001a0aa4399461f806a00ec45e461d8d6e4c22150c769054111f61b8829f2205110e00682a91aad0fd60278a5e87e7012c024874f0e860c4a14dc5bf0b82288211cc5b90b82289211ac043007e42b484e8fd508fa2db47c186d505361b3436992930cf2426c85b8239214208d44b089570dfa184c8588443215108e606b8238853711f4856829b0d922cd41f990b10086427436a847d05361b24949909b16da3e0c2178941140a08d430990a10e2642da1f9c043213a1b5423e829b0d924a4c84d8b6d1f0642b41fa87190e224f3485090b7215208d43098956853700fc7ea90ad053642c406c8a5685370a6c85b86fd10510a6e1f986d516da3e0c23e803f1faa010c84e82070c3a187c854909b085e250411a829b214120a636a8b6d1f06258404d8a0a87e71b545b68f830086427485692930cf2426c85b86fd154e282c30983f3279a42a236acb6d1f0611f4021909d215a1b6c36786d50cf242dc41483f507e642c437e8a0a905311f436a86cf0db600fc7ea90ad279a42a45e390b101b220a25e3d0ad0086427423e86cf0daa19e485b86db16da3e0c37e842f14152db623e803f1faa010c84e90ad2a7211bc8588bc70db6095436786d5213619e485b86fd16da2a9a33cc20707f2191c33c4bc7807e1fc47ea43f387ea0fcc858842f21512db63098b35a1522bee1f993cc88fb00fc7ea847d01aa425a23ec03f1faa010c84e90ad1dca3b8c59a847d23e11bf657d86fd21412cd605f802300420224045929725ee0f5257dc6fb0086427401f8fd5040647aa52bc3f5105311bc261481f86d60d8c5dd47f3aa060034b7147e78f3a1e841ac47ad8486509a30acf3501923ad228bc0350c1e18345f743c187060f02286c50d05ee5a0a286c04500863c92183c5171ea901fe0b78c6c80f72f2c03d8afb00fd07b6abc8e1b0cba196470e407f9796143403d8eb50bee185203dc50d179618243068ead060e5a3c78b8b6d1df207e4018804700763c2c1f78a572cc23c3c3f38efd17d2034403d881f23023b5c07992e500fe1eb417b8efb17ba07b203dcb351dce1fcc78886090c1a543c1d88e9b085601ecaa947e79e161f9c0678e9b00fe035c05e47e796da2f1c52b8efb00863c5c78583ef1df207e40188c130fce20a477d8f1703f21824a2c95432a8d304eb308f0f026a4daa52bcebf18263a6c52b8fa12701295e6098f1716da1a7c35486090d2e182c52b87230f5a09745b98b8516f5304e069844b1e212fa677f8f170f162fa25b6cf1716da3bfcb4796611e1e1e2c5f48a5b1e012fa634f869714ae1c8c3fe4b6dacb60b2c7804afb98565662509cf6108be3d6230ad3172ce5145e7b184fd1dc114365e586150a1a145cb348f108a2f00fc056869f0d4e18243068e9b005a2db406396611e223c047878afb18622a2c94d8f0b090a3c241d883071dfe117c2158f1702761e2c60e450d8c2a02b45e5869f0d4e304c509966115f630c42428c530a1a59ccab785170ba617846088be9184d145e037969a8a1b2f2c0568a131862143462986a715f61a7c2428c3b0a2e2f2c57d966118fa05c47518ea1185e3a9a63ecbcb15f659847658ed11d9a30be22f8c2e98a730c4b3087410e96145c2934c3b9d3e05c47644c318c125162286cbcb14262bec77680ad1dd6117c2869672985f) (q (ReplayFast.packedGroup 6 0x540088039290e0b0438c92e312aa23641c889c48583005416f948706d21dcc1b7893510ea09ec150800f0582271402c972112a90dbe92d801485bf019c007806904f60a8433f80630532005401b87fd155a0da413f82df1576182c1b7925b17ee1dec53994b1145e16d454484570cf2294c50884c3139e043c248905686df09ec1508aad00c6019c0078299002a00e4498883106de27ac97189672c1e273c1c8c35108850dbe00787fd002a09ec49a8875125a483c1b488fb139e0164b90896685bf1ad41b486ef0fbe4b4498242c58ee6003c00a89e5006a272a140c00d246909ee00787c6806b0a7c648400f802a0da401a800f0ee6087a007c015006a0da4007821fa4b6004e49a88752471003e0088ad30ef21b2c150879d043e00541b48035042e08bc377800f00262ab455d89cf0d82182c379844306a227ac11697192a4d087e01a822f26d2005413c8369042e1bbc00887970072236413d877915a61e7415086cb155a2aec360821f0376182c379871113d6455c8ac8407066e1ac213dc015006a2364008925b126220c4b078ad305422ab201ac015002209ec14086cb088600d4162971b2d4209dc11289eb135e1dcc1b4831b1886496a162c27b0022005414084431276259c3b9925b125e23048fb87c5015e251201ac27b002a110c01a893b12ce0a7c3b98c90806b004400a827b05021b2cb5086a52e3609dc01a80392e8618041b7844305421bbc01d82c5138a273c3b9925b126224bc3f588ab2a5202b43e2871d0e42114c4d99377081a10244de89b50222121c4dc83b50b3e172405792c513750b1613b801506de1bbc14f93f111f60c6c64888630ee21de43f58abb115a076c38e9366850325a4569971b0d9e09dcb508443044a275441c89ee84f7004413d896915a61b3c00a8011006a00e43b9828113de08941a7825d13aa0da492d82770636310a140c773002a0dbc10e853d10bd09ee032806300d209ec14083530f8a1edc0d28563058a0b7c3f189b885bf019403181a5002a00dc14f8c910ee61fb452942c580ce01941948037007627ac4d788e513b50a064b3801506d209ec49d8773063609f69be925a84f70054377835506a24dec49e821d2a6e09ae1548c1c802b00444d2801508860d5449c8011134a0054135822f001e004c1a88977045a4dec13d8011134a1b2c3ce803500761b7437686e712f62654424860b12f21ac45fa842102be262213dc015055218e418a8011134a0d444bb821926f654dc1bd426b802a00444d282a1131e266c02c893904d60d444bb8365123a56dc4d0426b8886005202cc06300ce0d5414c971a802b01644cd8011134a00544c0897300ca019c03487c513420ca42b1831b015e464a00ac9730022269400a893913020a844c781bb006e00e45534015802226941a98015130101664c086fb12e600444d282a1131e018c01c80670532016449c81bb050a455c3db915a80b3018c03386fb053200444d2803925c6005633489a08023004437d86e1002a0b14140805904d6260413d897312721e8cb02865504fa263c0dd904c84f71bec02c8939001a2f744d0898f0cc65812135c2810562004400a82c504f618e418a92c3124e0da4135427d807200ec468427b85be005401d803500221adc370839104f60b149618923119e1c0c246959504fa018c00794a70212170405e859f0b72288cb978a7e85bf0e4400882df2b5e1adc370827b002a0b1423e92c31246233c381848d04fa019403180350076019c034841b0b1a114c369810915210b7e00886e107220054162847d04fa0b7c4de858d021226fa16fc011002a0b1413e82de88fb00d401d882108b10e4600886fb002a0a0402c893b0722581c496439180221bec00a828100b20b7c4a783911296550496f86fd0c3e250a1c8c0110df60054140805905be253caed810912a10b7e2dc94a685030a0416f8015058a0044370803b12ee24e41c8898f288626844b9877308f90e4600a82c5002218f44d042df80221adc370828112ee08649bd87a6858b1d4c3af875d17ba290a02cc063006a00e403386db044a0a6412e401580b20da400882c5002a294c16dd64b04fb24b499392c2802b09f400a82db131909f616280110d6e1b8413e8a1085b70b1400886b727f2246c98491ed2c962fdc95d8abb0ef629cc2dc85c11512501c51742c58eaa1d7c5294059802225e44c093f9123647b41b580588503004435b86e1047a276c4f5875f26f609f63b995a4847b0dbc1c84059ac96268200ac0110dc2005435b8039007624c449688cf264e43444fd849927822cd437f87530c61005600886b70dc2559c08489791302260c24c93f91246249446788c70dfe19542d7923b256625eca5889948023293416286c305b600e401d82df002224fc00a86c90c5e2fa44dc8a53130225143198655148e485c3b986ef0502569200ac01105be0b1400a89731272263c0dd89390f4600d401c8a5e802b0b7c16d894500220b6c52182c501364e1c4918831058a085c36182db047a06ec4dc401185be0b14215801109721e8c414401180b20044007801504f912e616d8981055618e418a82c50972255448f809b0e4a315a25cc369055618e418a82db161209e44a242df806e00e416f800d09720d3c91a44b985be00eca2182c50d8612e44bb89df0dde0da43ae95a50ee6) (ReplayFast.packedGroup 6 0x20d21dcc6f510d10eb6b39927a872f02bc9e942e7801a0b9a199c7571b450c4e3b2833284db1dec63d41df8eb60e5a0eec6bb2ba107063b6949083472b8c8834001826a00020a3c2d72631048691081c081ff1bd425486cd08361e7c2c8921d1166113c1c9807b2a2258f424292cf28b2243c051851081670d4c288403d86260c2c07f96e88037011c026801b0906167c0d1803d0166172c21084850dea1bdc0908a99133a29bc732837311fe24bc4968935114a2304907932710ea051c56581dd29be279c1a9923912c507762888a4f15922f0c5544147828e1d7c5274147a782283422783931172293a090c01b007a02cc02680470906172c21084850dee1b740d1859f03ba0484533898b152e241c4969327028e4b0c54f414794ce241c49893630ef6051c549847d0a22270401a89dd06a656c44a941478cae08141c9844f14064e5c520412183ba006c01e80b3009a011c24185cb0842068c2cf801d00c20484959892d12664c9c46392c303be113c0a38a7b227229720efc047009a006c01e8483016604842cf92b31266231c9898a01227227fa090c03d03ba006c059804d008e120c2e58421090a1bdc5369567125a4c9c09092c31581048601e801b009a011c24180b30b96108424286f714da559c49888cf1332068c00e8061024228242278147828e1da41d741dd803600f4059804d008e120c2e58421090a1bdc2cf87530e4a077454b932d125a24cc99388c703be2b040a393131411077e8688a4a83bb006c01e80b3009a011c24185cb0842068c0ee8a671316241c498883103be2a7c3af8a4083bf1ca4392875300b6005c3dc8c9103be277450183532c19077e39487250ea61ee464889dd06a648fc4a941dd8e4a006c01e80b3009a011c241859f265a24cc46381dd03be4c4c50041df8e4a0134023801b0906167c01e932d125a4c9c3a980b3028e29ec8688a3c83bb1c9402680470036120c2cf803d265a24cc463859f00ba016c0ce804d009244f484a84fd0bad051e00d804d008e120c05985cb0842068c22a8019002e242c22b835302ce0dd41f985888243126421c411f9a3e4e24a9f40b38166006a01ec01b007a02ce90e83ac807b0134023801b08ca1a8c0d1803d1436113c37b86f514fa2b145678aa300ba017c0308adf2402158432e853b23bd00f600d84650dee2b1437a8acf135624dc5518499028e487453e804d009600f40238049215e45b48e7901f023e04840ef81dd07720ef4059932a828f006c23286f5159e1ae455184990dee2b144d586dd008e01340258a8f0f3210348b691cf203e18dc13681470dfd1196023804d0036121421083ad80ba016c0238049033a4e2c9c641a38d2a1a6c242401b803628e402e804700c22b7c5308563015e068c810401b8036017402d8047033a068c7f742398312424200dc01b092600740308a2908ca28dc11c83ad13ee017402d819d1da63e548a1842f226908e611c801d00c2106c36b951488cb1bc425341a380ba016c02681a3037d0fde89e845f1fdd006e3ee801b0c1208e433c805b00ba06742e7829b229d006e1fb801b0a222b5a00dc3f714662b5c2498239003627b423289d280371b443b4805b002e006c00e806106a64984b85810b075511962d58371262224b4907965087ef124c1fb89b708ca02bc50f44658ee611948f684a7821225fa232c90923ed0fde24985ab0472017402d83f70b9e068c23243f780ba0134024806109b2158c1fb4493931a290223ec47908922774906895288f30d4428840b18812124c058846688af016c00b92608473173422b805d00b6068c11c914e88cb013402391451fe2117c89f44578b9a2a8c5478a390b42013402388b48887129c9e484832a2255f21fac00f0452220a1c8c47f08f21ac2196c35b06ba0cf4172c00d05c905060a096c12aa90b162f787c88583184c2748c6e84d700b406387d284b31dcc3bc8e50834b1d543af8dd882931d543b092fa80d300bc0168f7480cf05243f94065801e2ca439940638dc6233c44a84911c75016620486e308c900ee04096c52a9900e627a872709d900de36c825904be06bc0ea400f8722016416282a90c720c544d08063001e19cc4c7400f8722018c007805912ee0b1401c803b2b0a510c35986c90582069401b96d080c7003c02c836312ed01661b38063001e00ec1628059127a510c4ef8391270e249c43a826a80c70b141b082a90c720c541bd936529bd0166117800f058a01644144037858a246c493924110ea0cb41bc829d062a18e2007c391058a0034007806500c600dc01c806700d20aac91a8639069e0c544d4896b0d8a09e41fa8a1717ba2ac43ae8b0725810fd6162800d006e00e491a800f07220d3c4b589a92ed620c449194c485832474160895e872301640078ae086df1abc22942df83124212162c00f0e250b0648e827f12710a861588312834b087410c893880b30a84007805900ca018c0d289a912d64da413c90ff0f6e441a150c00f0542275c1aa84428543003c15d805900ca018c0d2806715b60ca418d827ba2161edc8884059801e0fd200ac6f5095e1714af44011aa6e0df2007c27b001e005416f877306de24d443a836900220a8416280592472257a150c01105be018c033800f053209ec00a803925c6257c46c83911395004616f806300ce003c14c827b0542)))) (q (q (ReplayFast.packedGroup 6 0x3e6a216c6e104320a141b296cf097a549c479842c8fa30d9480b921129a51eae37386e128e11d9e16581d0878f088c1e347638f061e0496747358b1203e408b472f81be09141d0d63d07411ca601680cd26711c9e3b985a30f75172626c85c9001d1c2620686d38dc24ff235fc5b90ad1133626685a3281d1686392872d0b4119be3d587a90d021c94997461b8b4613343df931b0fb6530230cc2a905c113362d1893317ee1334a6587fc899b168c49984cd1266168c3df872d26361a2c2b3931f11861bbc36e931110e6174c2eb85d906f60df409d83ed091a034413b81fb121e53a432a893317ee532c4698bed133e268c60c939725a51336a6584cd294a3082266c6e7114512f610c86e1050a12f4b8b432f95f65b3419785268887131ca2c844288474e44a8888b28807327c86242dd840241520f2c1e50cde20b2044c7810dee4fbc98083d12962079c103800f0e921bf421194210916100c06c808923e21c2436982dc801f52c4980820703ce0f443c086f727de1f44293930d0256050c33f800f091510d6967848488171e64a4643df815202ac00f94b6862700b40198fbb1f4e1e2c7db42c39f7a3e7c31b8fc483bb02040b3417982f200bc0ee8a8721d2202c4528a510ebe220a0eec1dd141e576c538802d005e05ec40391ed2e022b620eec02d005e1b0c0bd8811124e4b043af8a5082f3294403e8ad105862a1c0ee89650626164c3e287fd089227343b3803302f2220c28888a715564d8c102431380fa2b441618a8703ba259402786e70db200b40188a0f07be1034555876902f214443e285ef0bbe4ff43fe867d14e20c4c294929d0ece55bc8cf89cc82f30d4c0bc4313805a00cc20686b927da220a0eec1dd009d05e60bc89e883bb102c373877905862a1c0168031050a0c4c5558d27141e164c0ee823713d220bc23c88a5139a1d9c44142c385861b6436586d112ca1ff41898aaa85870b0c4b28ad90ef256c4205c7c50ff9077601882190f8a1ff4b67882b03b90b0e56c87790f2e163c3028031005e11244e68767086a283caed8a71099a102c1a989e9053e516c161440babb629c456c858f1d3a14443e285c515562e142058a2c886b2b642c780310c3214443dc8aab0f8a1cf4a3d87fd2436234c51688930869186622489cd0ece00c4017835313d20d9414f873482f300b4017815f0e4e22140bc431386262334af343138d6a0c4a2d3d56f05c908163b18204886b00b401984090d72124421a440baa6a4ba496f4333877e16f480e4313806200cc32b861880fb2ae403e8313140d01f6561877311022afc018833300fa2ad4370840b12520d9480b892f126a214443a972126e2256c1aa89c688172b0c4408abf06a656c44ad407d91022afc03e87c515290cce4408abf0e522a0c03e8a950b1e14445528757006600c435f861b10fe23dc1998a6b243a28ac3e2840b15690cce3ab803300621afc30d88d31152291429b8c1a86272b0c3b987291506220455f807d152a163c01995db14d60c4c2888a45154a1f1429b833315690c4e561877311022afc018831306aa0d4c4e38929053e4dc41b2872e86271ca4541807d152a576c5358ac311022afc189892906a2271c219c31b0b7e56ca189c95b0e522a0c03e8a952bb629ac1368ac28223055c189407d958610cc515807d100e47b45128ab880fb0444535807d148904463948a8311022afc0888a070b2200b401784d910f248c203ec43314562b0c019802f0a6a00e403e88a088671ca45418881157e04445038591158600cc017921d14d61dec2d38a450a6a00e445091ed265a03fc55a41118e522a0c5618ab9111628ac3b9842b0ba6220455f803300f600b40188a451112229c454936325ba244ca3d8433273e2a9424684990caa1da4368862b156a5bcc088488b805a00cc2478a25111610ca444c033005e02bc01c48859016133c45289f08e532214522875915711c9e3948727005a00bc0af817911ae201a442c02d005e05640bc880b114a2914441c4cf13e12206016802f02f6204449394a3148921e60a88172880304d409c902c801f003c2004869801e27ca431c00f119106e600781b89073003c4864835801e5c3210dc00f04351f4600787d09067003c9c743a7801e0e9a414c00f111d208600788fc8fe7003c8fe47ed801e5de21e7c00f079d1f8e00796dc8fbf003c9ab47a7801e45e2157c00f055d1dbe00788848edb003c9944765801e58823aec00f2b4d1d4e00792ee8e33003c78f4713801e51fa388c00f2a491bf600793a68de3003c98a438f801e0e3a374c00f23c51b0600788de8d1f003c979467f801e4962339c00f25e1106600784188cd3003c97241a1801e068231ec00f241500ae007802a80ef003c03b453d8dde14f231ccfa3231210bc8c34631978209e458d461f84be089c11281668c270ce41ac4429811e10a22dac6e925d24b6a2d0d3bf0ad1158e26f84d907b515863af918a88171ad4205453d8ef622021f9c6f507e50fd604683f489eb1d240334059892201621c5c6a307150f7e35f883287830f7c1e044ed89b63cfa263c5931cf512e6006944c894f003443c42e1801a0b82171c00d05c5124e006876e846b010411a447d801a552205ac5bd01690db61b693c288cb00349f44457801a222222ac92b24ed10e635184c687e7105c8f943bd8eae) (q (ReplayFast.packedGroup 6 0xb47bc42ed85da4b1c3a848a3808a228a484c1fb03ea412a098c131205204cc81c49078cfe120246fc8df01a203347c848ffa20244240c6908491fb3fcc84c8189225d2346814903d03123f1a466c8d11fd522a60bf90bc8feb010447e426b919a034445440b984d61fd405c48fd808600fc7e648f787ce0fbc1f090712ac641d2472d10b057a43aa065c0cb1f8d05f60be902e826304dc098908682fb40a40be8fc691bf3e1c0679104818f3f7c0638f8691af237c46b423984723faa46fc0cf01963dba46bcf91018e3faa469cfc7208e061481748d1a122062c8a242398472449a31bc63717b123367958f291ff923267ef908503164422462c28504fe2bba45cc27f15f122b613f8ae8915303247f548a787c24752451c03f1fa1228606480cd1edd223e09c81312125222e36694a8911300cc9fa42158b4a0852442c79f0b95220e34b86a708a521e643c917103ea457243cc1f703f6456a439c87310f207f40f7916a90f321cc8b281f322e521ce0f881ff03f645a23f6c2b10fd921862e48d6690a71dfc29648519fc642f40be9088907b20f45028956907b3f5c83f818b218d15469de858f0aa1209e1428aea8fc7003430587812ac11b1620c883c8ad313542d9856888db1b142364245848a06be0d781d08fab04e409d9038800f04dc15e80068f470354b5e847b25411bc6225954c8d0b566cb04466f801a50fa0dbc1b7123619ba334c025003e08b22ddd6512422209a267cfeb21ea099c88242a7854e133c70c85b31c8514f67e190e702e241ea278c4170dee1212258cafb10c20eca255c4b1095601da271c69b0d2a011c026848a899f16e42784341808203ac9e742a78b5e16a42d28e12847700cc018802d1f3908ce2d685a91b29057e907864b046501960328b5d054e220c5bb4065854e2ddc11d88531622057c19c834310a22da43d08b7912b2058c0b2866906822bfc0328b212bb616345a785bf10f224b4993956d16e61f8c1c488b10de64ac49678b3115e640145b84065854e2ddc1a08aff10a62c445bc87d5099e246c5a791ed00c90d065bc88531622057c4288b6906822c84aed8b4f0b7e106c4ac816502c619a41538b7704760d0c3d088791262225427186b30d021a14a4c86f111621bcc598887315e5138e5bc885116d20d0459095db169e16fc3bd82a716ee08ec1af888b29050d0600688531622057c1538b7704760d041af8b790d86133c5a7947d16e254ac5ba44cf854e2ddc5bc86c329fd0a9e11d88531622057c19c815110a22da41af8b790a7a2bfc00687c510fa2dcc59086b909c61ee434a8b750ee6592c498892d1266233c9938817099e2d743d18195015a2bcc15381e1091a343459844cf84760d7c5bc885116d2214c588853d15fe1f145b9815f067200345ba964b125a192c0a8887d099e2c82271c53d15fe08ec4298b1102be0ce44288b690b1e2d7427184568a7b21445b48b79168214f42c7880716b914f65a0810f0576214c588823b02be0d0c19c880d20c9114600682ab06a211420afcb410b762d7411d815915e622145bb835f16f2201c57f853d02be1e0c5a748858b762d74441c85316222d043af888890f321e45bc45bb90a22da44298b1104760d7c5bc895911062ddc2c7820f0d1e57bc5988351169e16ec9888aff126a21d41bd831b16e9220e5a0823b06be2de4a51891b23da567c5989219169e21fe3bd85bf0f7d21ce05b949b16e121464288b4090c71bd4292485196f221444428b5c90a321445bb8b79118a2dd2428c8511642164411d835f16f250ec5a7921d1662487c5ba485190c621445bb486396f24fe448d91ed10fd214611d835f16f250ec5a788831266231c91d8b310b922dc43bc885090a70cac1ba823a899f568c5a0423b96f22dd43b9885316ea08ec5a7888f16222de40ab85bf246e2bca11dc23b16d22de43b9888f162225643c188b702ae2d742c784d9299a4e640d48b3110c61bb43e88afe8477223c5888b790ba6133c5ae8873169e228411d886a9143223c5888b7906ca0dec18d8aff161619e2439cb79111e2c441b28872911f2dd45bc8773111e214e5bb88a115e61bbc4298b4091430dac5bc488f95e6223c1a88aff06362de4449c77304fb0da413e488f96f21dcc1589635068e2bcc1b4925b126a21d422b920915fd22265bc8815169e16e4581806491072de4441930511122d745b885ab0b922cc2267c4cf16e9222e3aa8b749113532c5ba4885910624b432594331681220e1b5861a899f220c2678b4091071694a3b85d3263e230caec80af16811e8e2dc85af0b7e17045ae8b69169e2cc4aed94cd16422d049fc8b7680cb1e0c15887a312b221e42dc85c116ba2cc490c849300c92206496932729b121fe2d78879a94e2bca439d43b1681214e55094a290a32dd4428898d015e3372271c3510aca59220afc00d02be2c441a88ac7055615943ce88730ea2048c42981d300520094271485382460034038820b2dc60b8a0afc4cf06ca057c266885316d224b43e28b752c962dca439c87306a221e2439c87310f32bfc403c5b906d65d540ac8847100d21ce2b28959001a0aac389964908ad2146a6685c30b1e2cc4af793990d4e19e457f9693021e170483d482f8eae21fc46086170f1e06d418a82e0882b02bc20a482b94362b3c24c8aa2901710ac11790eb29e6) (ReplayFast.packedGroup 6 0xddc19149bb939626ec24147118a5201343884ad78e6e1cf429549819f5a26048694ac387da0f848e945098a2614224b5cac312d52b1e017803120652b0e22e8461203526e64dc890c945b1bf441c488f911e28b409a902887331e2c1cc43eb958e2b0c8ec83eb237d18a6314849295a72b4c8a083e922612b4e1f683e722652b1e1f68ac6959345043c591468fab1f545644abf87da2afa567d4b318a12b2e5308a6b092229fa564d10f026e410a563c3e707de4722561c3e907e2470a38fc71f040606ca560c02f006641ba55fc3e92349022630580889577013c63b4ab9808600fc7fb4ab5a05642040b88f7e8a5b516429649378c0224da558c2230df92ab6049816f17cd2aae32e8663182901fe03f809295530fb4957412782360464a8181268bab175488c49398a9e479a49bc2250db224dc49c86b08f5b03743d69592930305c4832443d887a2602553d1011fca43cc87e967095432a84552c48d13de1edc88f85d522352a868a187b722312a7e0b8907891270c6c44948ed8ee60c6c14f836511da55ca45ec541013655ea10fc369043d1df63be88bc95335a4c08c84e124612a5e2d091fe932b1ad44ca49cf808e01344e744c589aa131254ace49248e353a227c37723791076a02844f083a4a3c0379260952709e45a94a9195de301c5cb8c0903be300a42fc941067244aa137c36910be1f3c13740858dea1fc49c88084951f00a41eb4a89809e2fc2483c4ab120d2a1e46087931b092a0e47494d9298a2c9253fc04f1a7129ce067849e94e3013c6e84703ab861c0c0488407283129ae3e288968d5755bca8244b18dea217406986aa870f0e1c25841b78ef616c426a81b694c3013c6c2462d910218b2398c7d71b9913ae92083610e6213aa52fc4fb09f242aa424c849259e0a0a4a7c42113be089c4a74a5d91b2024a031c6b900c51d863af8760943355a418441af8d9228645058707035d22761f7866b113a1292529c9410f6e5412528c353107d293e1b29663263529364338ed294971644b6b4a47a0723e240b890ba948b1dec4784a43a29e29063db911e817300fc05c46ab8d56121a51bc79f0d361a8c20d9190946742f40c09088941b28348964a2f89f613e48474a11942242fc0c6907e82c330dc0b08c78945b223c821488380f60e4c4414a2b84160c224aac02f005a3dda2a0c9551a5215046a145359456150429a8c7e945731a429d8c7287f70feca0f4a298d361a8c3914a238306431250fd3e50905285e49b90cc94271a743528722942306040c3908a92ab14ec29a8d3488ff44544aa910a81af11fc06b871723e1253e3cf8421129e277a4afc66308c910d64af912a873f0e7c21a4a0f87660ec403a96c28623037c935942706212836863817f212d282657d890f259d281e36b810a829f1cdc0a74a0581be5532501c06f288928061f291cc93ff0034ab042c3805a0b0c03e49fb93f6150429a8bfa93f72fb429d8be293ef124c2f8456f8eaa52e2262c6e1098a15ba4f9d095227a13f48a446678cce374429d85351c0927be8a4914f0baa450a4f6c073282127ae104917a93d3088c01549e7903e44524f2c79f2649048e0e1812293ab1c2c4ea49df8d9e4c0a042c7f1015249ac042848693bb41a486b81711f65276e8238f9702e2431a0f7c1fd03ea07bc8aa499da97a26720d1c1a32221275e85a954f21cd275638a86b0939f1bd424549cda20e03347ca49cb808e013424149c786d644b2146c28d051e01da4e2c36b0b5e175c46394ba8ec31d84636484fa60a301230dc6cd109d057e0af83650c3527061b283691769186e496861a937f008473149bd85ca0d724ddc3cb005526e6230845d1fd126de35b9330936b06147f244f187a213c24d9c0fb29c926be26c9230807b1d3c01e420384060a62119c5af046510b635c842c92e7036c4b942838dea0a0a3b3c20b0ecd13d63a184f490d3011c43444ed883e13b2411c76910451e363bf878c81db00bc07646d58eb21b5216fd10105be3f7a1e0d25d0781085661285af042926a61578750903f0d9c40f4969ac7a25a24d2d07321ba05c47de49a3a83e5bcc29849a192c611844bc499f867222824cec4830a12266e353869f090d26663d0948a92d325a49304995aec2185a4c7d1db1f8610bc8e5498d86d20d945d249139226444a4c5d2bb25a22f1a4c4d10901a245124c1c27f050a2bb221ac4f1086926064b48b8092ff5684381497b8d6a1aec03249799f923dcc0b88fda886b105cabe843508b125de86290950302453a4b9d6872b1d25ae4b591ce91430d6c1ac825305c9031e45080c692d7118c80f41af835e1ac24b4c6db048e1ac24b3c69526892596127904e86930d241ad4963a0ee3efc0b890de92bf42540c48fee92b75abc976436f8d3a0dba05fc0bf10790f1622c8023083a0f124acc2ab293d255e34b86a7089d25561bb90fe92a70ce41ad45998aea16624a8c2a905c5253e11181a092970abc1714945a132454c0c090c891470104451494380de01ac2af493f94263af249ec7e306b1094684a912b02fe4312121c24304a21ac249dc097014924e634d945c926f1a545cc491fa0923e640b890c8923b0aa41724913a2120ddc89648b9850a22e22a7c28504fe2b9212ac2550a9d2396472903a921b45147f58463227501160228043007e3fe2485c02f0066))) (q (ReplayFast.packedGroup 6 0x10fc9e34281857e08b4140950500fe1f2438687210e3a1c5c28f9731206e1e7400696e305560d1c1a595912e620034a9e9767090a18643158a58857f147c140822d00fe0aac006911d0f420afc88d834b2e6243fc03f800d0b32172c2e6859510ce1fb22ccc6790b3227ec13c957a8b33024c0b78b3f04f22ab228fc28106ea08b412a42818b320a04116857500fe003428f93ab0b96040ca834599845a447228fc16b2a964a8a140c28101ea11140b685751616115436586cd0b311116116807f001a3e943e4428182da08b403f800d223a18949d58b0b2c924e2c25c82810a3e18cc2228a588c6705b4120838f05d5147e10593ab068605b4116807f001a13440e984458d92115408182ea845b067c116405f80c2017c432422d8a3e08b218ec2a9253e18cc184422d833e08b2166c98d179a0d8465d422d863a08b43ce8ab2845b01fc578807f063a11141ad87b70f6a1f2c1668a0b045a1cd4006801b0b9a2c2c3d3963d0a320f2c157473589b21cd23d3c5cd16160fccbb442cd863a0d6c222822d00fe294c166956f00fe0dd4af0444580fe2bc42224735a4622f52222c31d06b61ed43db822d00fe1f2c2e585cf08421bd407f85892ed2138452982cd022a0dd481b81a2845b01fc578822d0e6a01fa116c07f0f920d443da831d0f9626fc222808d04591e469e38b272e0e284a291c6790b29146e291851b094d1cd633c816a888b221422246338f02415417244858d5e1a943c18763090a173a19dcfc1153e438a18ec07f06aa1f22122c6790889090e3cf927480ff01fc12282430c161a5c304874d0d521a7c18e834b0676427c07b8b8100de01b433d967c8677090c30087c8863b1f243db8243048a180418e924f00f60e4c34f87cb0b9a222c4b280ab24d62d1ca74431d80f60e4cb788b8112ad090e18e87c90486091403f833b033e44743d782b1293e0d2c9168aff0b96016c3f6433b80fe090c943831d80fe1f24121824506a61e843d887b50f6e1f2c505801b0c660c741f988b106761ba428c85ca8c671e8405497690c6608ac58584d9088918cebb48bd5161515ee383870f2c790c762e689af0b9d091603f8245063a1d34354834b033e147eb3d87c888971dcc4c8431d8f960c7403f824505620d2c352869d033e541492187a1023601ac8f88850863b091403f819f0f921edc3658a530f62112c3d085cb0b9e1114210831c88972beca8344458b964be42e7431d8dd2017439a4245833e090c78087c9033e59ec121c7cb048a090c3d987af0aea56ec976938b00fe1e84585892b145a172a122c2d10487067c88e87cb0f921b2c03f8339067e067c3d08243271656ec58585cd122e0e4433f80fb0869090e03f87c90d9615fc48b86f50b9e1ec462d41af861258dc0f441118e0e1c3c48b407f833e090c1ab8f010f961f243ce824300fe1fc41ab8b41033e1b2c0888b0b06225da4b1e92612c7601bc0368723223a1ebc2259593048a172c27885cc82230d5c91680ab209e54c41ba831c80ff1f2c1218357033e2d04a82911d1e061f243d7807f19b2172a03fc7c91682090c1ab819f223a1ebca82950322364dd47818573245a046c08c844d00e601c401383ab035e01fc7c58783117901fe049807f02de33346ef8111167d095688a88a92111090e0cf84451e0215ec3ce8255048611140cf911d0f5e165408d844d00d61f2c2e585cd1616147c20b84a9090a1b643ce91f08793008400b801f044e20ca12ac445033e3c0412a431d833e11fa12ac57b088a2d040cf911d2a0a544436c879d04861f2c2e585cd16162ba4b1e831d219a1654225843f09e209549e3837515ba0f24b6d847e8af711140cf911d0b2e090e121811909c2046c038966524861e7c222819f223a1f243d78a18848711140cf8f01088a2d040cf911d0c4a1f243e586d9245a1ebc1ba82430d4a1c34383825b0c6615ec05246338046008423f905104160eacb234243833e2d0422286250f921f2c916879f223a15cc1ba82430af621721d0d513074115eea98847e888b1f9c1ac86010f6215ec66c857b088a0d643d887b70fce2d040cf8941049e094c12386d90c021f2c2e68b0b149a0e8445889df2c7a43348c8841f00de01b4b7083ad0c6619ec3bf93010f22566c3d34791a6021e440f386fc8af7172c222c7cb06b21edc3d886010fce2d04222844d0e8616242108b34888b0d643db81a90f6218043f38b41033e250412383a113ca111400d85cf084e15ec41c4a1986ea28625a0c3752756067c40f912a9533164454c46258c4a541259ac7830b9d2cc6061949301810bfeab482fe888b493c4f2844496531b3408542c1857a0b02296d65f0a592c964878b24914f0fbc1f688a6964f284c32193c6964b124ca3e4b218c161e7c21094e6962303d40ee4b0b8dea1732584c783061d214e94183d481fb04b401280fd2bd91e461e8885284d31dccae5879084cb09a41328fdc960f164c36b93ac952b32346ec8a9516c52c0e8d48461200d2bfe112942683e307c40998a5695f71cf43a487430e961132579d35d22812ba606e8ae895df00cc018916295d31eb48c84ae38c8e2c9a1d0c6cb0f3a1c2c06f83a094171c2c1884245848a282c33d4ae1827604dc83145d5a236175488f49178f42245a56fc6a7146d2b6e230935c84af091c12b86b0917322e43fe4ad993ba) (q (ReplayFast.packedGroup 6 0xdd440f971d219a445449e97068a1b18ec3aa93c1088f249440794ad0cc90e3602186fb27ca3e8403580c52aae04b4560911f111e451411a8953022244b41f5838d26ba07f447f409d813a1a042b7409d813a18b43618446888714345c38d711c6636fc70184431d011436a408a8289f329542a944d39c6e16cc72f44c5898a034c1ba82ec898b276c09e83751419125e2df8d868917170c2cd448581a650ac9ad84d088874b6c20484431261111e68d8bbd148a3472222c6ed0dce2f62221d2dd092d10fe04d839b1f1d10ee722944316bd10562dc89b6881f16e43f087db29910f9e7be9091085e42321efc5b9256902feab7811b02325a4c035801f09c239e405f43db8dbe35221ced73922950c1e183911e871b42640c6915287070d6cb9b437194665c121a4ca1114190c1e0c78fe285ef17046c842ed85da0bdc0c3818f1fad0bde17690c703063fc2176d12d136a42fa172c0a90156007c035812d10790af602182fc84df010c62d41f5808615dc4cc41ed87f227420e7c04304ae5da20e4c59f137105562d884c482731bbc13741358ba6199a07ec5af138d017e372805e807b1d0c01e40f38b22281a076c593088501ee2e98414800f07dc003405f86c2404202bc3710b75010e021819f01f9010e07e804300f60e4c35386970c1618340798f6d0272015c4ab933d0bd212dc429805e80af01ec07e804300ae3a9409a80ed008603f464b807b072618247a08a8b05ae5a0450a8d5e826b010c7b180fd00f63b3c274813501db10bc2fe8f5c80af03f44b980ed00ad03ce021807b072604e40e4895701e504e62fd80fc81e7182c30486750df6174c021807b1ec60fa40768ea503923d7421780cf094a226c021860b0c1219d4076807b1ec60fa407e80330272563c64b80f31dc246047a08a8b05ae3ce40fb8f208273010c7b1807b1d9e10fc274813902a907262fe80fc82ab182c30486750f8a174c6988d2f1a6a34dc3ab86bd2582248c2978155076a134c21d415580863d8c07e807b1eaa0e0c1ce84f70cb60c1a076c04301a63ad401f8f6301fa25cc767813900f613a42448ef129e608bc1f486fb0ba600cc7a0896504a63cd430a8f2103ea10ec2a980ed108a1dcc15e827c826b18243059694820b34bc3cd8d3081fb010c788405f80863da430586090cea3db47b187410e96149c7aa84f903d9015e30586090cea010c03d8f631eda3b3c2748056808703f402f804300b6497c9a7405f808603f4082805f009a012c02487410e96182c313855b1822550c536410581fa08b478040fd8be61a7c02180470d4e01342ef848b0e961d04313805f0092182430585ef182229d45348a6d1442196449f404381fa3c043db80430f9103f60cf80438be617bc02140578c12182c4f08056808717dc51f85f700863c0202bc6090c1632ca021c0572ade177c02b804301fa49cc56680fd11061aa434b859b2d26111c16b8b3281fb220c3a0874b0e9a1cec54d40578086220c2ef86a70e96166c2c5844700ae21a446b8f2307ce174c03d80330e9a1824305835b06b203f4b518a5b05ca0bdc7578f190f8e1bec7858ead15b63c5207ec99b0d3e1aa434b825d0596072407e87230f8d03f63a0874b0c12182c33d85db00e6149c1ba80fc80af04147d08056820b1aa434b835b06b209740e482cb0a3d015e3a587410a5601ec1c9860b0c1a266c1ed8d768087177c02b965300862e8cab7883c808755bc3008a8b0bbe041441e953908561d2c3a0852b026a12142b983e70ba601ec019869f0e9a1d1c305873b08b64f241c68075258e010c28b41058e961d043a6873b11760f7a02bc5df0d521d3402b8a5b298e093c1ae8349020a0bcc17240578bbe1d043a5874d0e76073c1768c291176166c215874d0e761d2c3a08c2911763c8c1f385d30d3e1aa434b860b11420d341af87c70df61c8c32a81550876094c1a7848500ae54e422d93c9076a20ec20789c9150a201c524440f890a15cc31540578ae63c8c1f3807b00662a347578057113e129478542ed839e1d043a682ed133e0c32176c5df0209073e2b98f230bbe174c34f86090d2e182c3078445081e073c07482ed0b1a1f1c39196db2d1a01bc07b834f02d50bb661483e700f600cc3a0869f0e961d1c305860d0e76034caa696f1133601bc03683d510ca0bb42868c11219a3c6452b8ec11dbe13a4957440f8bbe1d0434f874b0e9a182434b860b0e7622ec08287c70e465b6c21d83f905e6149c1b5840e8c5701ec0198517893e3c2a082c74d0e96041428b883c8c031824307825305ae075a2ccc06100b613022b9cf0b01a23bf2207c07b07263d2464e840e890b121459c81f51e390f9e03d83e707d23d6a2b8c80902f5147e9639532890b2ce479644478d4e183c30681650edd0f7e1ef86010b3504d678781351dad010e02180411db11116129876682ab1d34304860f02aa26f221fcef11d4a05c47674281850208b4122807f001a55bc0a08950857f03ec0ee42818f3a1f22125c24b2bc909161168f03050201fc15f8445079a1a54352824516150f3606e87ad10b90afe140951100fe003422283cd087e0aa433c82be879b544403f800d0b96173c2b985710dea293406f93c729d20fe43e486cb0b2258f4bb4885d1412510c036867b0c860f344d4443f8e16037e06f844710b90afe2e685950a32) (ReplayFast.packedGroup 6 0xd740e082d70596014648f89db0d221f5452381ff0f1618ec33585bf110e0142073c023005210940d040698b361f1c00296f3002a177c034971d07560ec40378073279605dc1c195ad06ea0d641724069808600143e385df02ea166c2bc85772de600543cf86fb02c6044436782250d624f64383870d0de609ac03486f100de01b403583b3075618443b580292a6207a43ea8873008a039caf882532b1a1cac096839d2e8a3f841f8878b02f254ea073c043044a1b3c19c96170c520bf4b9b40698086177c3e38005022208942cd85790f3e1b3c358870d2de600549ec826b0de61c1c117816302ca05d42bb86fb0ba6187c073825d067a0d3c19c862905ba1d445078045078e072c3b783a500ee04bc08a82fb10e609ac489910d229a01a40e4935c822b0e74464974507e207f40348aa704ca2112088c0430b365bcc00a8111022905d62cd96f3002a55bc0ba80bf2aae14a403983b30ed60452172c3072229054e08c811b004e054a167c3df09a5064672c85b31c6105de07d93ff2bfe04b20bad71d2aae054e03983aa82231cac62d409d82b2055c6784099a9b2528ca628d3480a71dd418f86610f1d001600284f70f8e1bec245809d0b361364029836b15a602643b9811102a248642c5842702ea24d443a837b06fa0c8418f831b04ee08d42e0913702a6262401980d301523fc4117803f016e21120bad219032104463b98ad306d613dc0888191125a24cc49a8809102e21d40ba817706f60df40178137019a0c7c18d82350b820d040c94235808619e46324191a9f2496c5ef41118ee60dac27b82ad0b9202b4088892d126624d4404881710ea05d40bb819106f60df40178137019a03ac18f8a5682234c1492d8c228133380c6b8809902a248646df85c129f2452c89b9145125a10bc274857081330dac04c8dbf0b8253e489b82352289026637a85c9002a3a341da8b8b260a20ec13b892d0caa433440491e5170d014e021859b013a1f1c002848b09ee174c1b58ad300a61dcc3aa94d92d9648245ff891b124a0dec1be91ed1026203c190831f04ee53e4982809902a2055c90c81110cf230d2088d2190ea62c945ec409982ea05dc088802f019a0d02029c36b01325314029891b124e05440ab91ed10ea4864a7c930506fa36cc66182770ea62c9204cc36b1a6a528c48d91ed29f24c144308d2280a70dac27b86fb298a246c492892723da203c43a94f9260a05d40bb91e506f60df4017809903f604dc1678a3100a62bca167c0430df617246fb8b7d157a4c1c42287d7125108d621782cf125905762dc8159289504460bb80b90321027602180050b360a5453f863b298a249c43a94ad0cf231dc9048367151100163e3800502ba08d42ef85d305ca1dcc17783710bbe166c08884c52e6220d441480bf06be276c0698253107a027417991b919010446021857906d615cc88f912d02220dd2177c0430bbe166c3cf85bf05de034c18986a3084a15e451b83cd05da20f4037835f060a0c041e9809d071644fc1db8ff12212099c87d43138b7e1b3c2b9911f0e0e073a177c5df0b7e0dac8a59137228a3e5c04e8537085e34da172c2e51b2237346098e3285cb2b4c1b585bf0ef6452c89b91450f7e00cc4968935264e202443a837d06f607ec068813b09f213a4a51817b085e35c211aca610c7608ec2de8a7f052a1d549e0892710ea249440785df046a034c17784c505da5cc41af9209157508d62ef859b046a276c2629731017d08d653085df27b208d211dd4ad1ba108d69878a8882bb00143e385df0b36057411a8ad304760dac17287730626054c1b8d3a10b821d545ff8bd082a7276cad98f97218e4514ab78321063e00b4067815314ae425a189c5bf2b66584c7cb914b226e45143c4892d0a6e10bc99387a91a6d0b9611a82e51b222d546a185c127ed0b9611a85bf0ef6276cb828443017e0b5cb9f423b94c229fca568b491ba2026c2de8f96846b034c172415d8bbe04560a8811506d6147c9d085bf0b822a0c595855b1a39045614a8a7f088e2a0a002c0430f8e177c2cd879f02ba253c73c82ad01a602b400a86f50842174c1c6800506b603c63558370800b010c73c84e109961bd4210845b0f3e1bec19588350eca20a41af86b106ba1c5c364870f0576237c1f581150b7e08d40028d451b9e2d5c21f8e20800b1dcc1f587552d961a0c281837b01e20c54190831f15920c4c251935d113600143f7423596aa387c6e6843f1a85045646f89db2ade0b5c08a823524c6251411d812f03fa4d748a2438d852a29fc31d87550a1a4f040ab8925101e0e34a568cd6871b010c27084df0e861e7c41a87650d621c3c1c6818107ce0c04096807310010e364ed8107295a53f45a4415d8086166c00a82ad0dea177c3cf85d30aee145c0ae86cf260e212c62787232e3a5c1c336864313ed057604380d3071a0d6c0b380f5223e445c88d85bf02ba40ec2748d28871b154c0a8838d0b7e16c2281cad306d62a0cb65891b06f6204c18a8321063e2b240c883130a0516c63b985b117fa087c5ab45b18ee62a0c3aa8bff124a2bb45e0880f23c90e362cd81630842116c1c64573a29656cc3c591528aa705442b985bf0aa515ce6e68b551c66350ca51855b8136508a2a9c36b0a3f447c4a9912c8a2f010c0a88015055a1bd43cf829514fe143436793071096))))) (q (q (q (ReplayFast.packedGroup 6 0x162c39292c3124e21d47488bc08b1734a43af836b1819158605485fe8a8315046a1401386d6004c08445419a8e34f43b983618a8233720afc5a302bd08765e08361043a1584694408ba856022c061457baa424e7a28fc5f70a3d15ce38681c0858b1edc16280050f9109a618d82688ae306d4411456d8ada2e1460f8663184115b660c8aab182d15ae11389e88ad31444a2c455b8b6e16e46e0455382ae056467945238bba02a2243c6f5090d146e05e887a8323146c0c8451f8bde02a228dc5b90b7e383224bc7fb092e16e43fd41cb8d9e072a28cc6f7284257f41e8889909ba19fa28bc8c5231d022e04581c0897709fc41340a9800a1f140544395a5da56eca2340a9800a02a425d858f02d6164c2ef87b70a2e1e146778ced0ee6332c657836b0d72592c40d95b1126224d46748b0d119e21d49048c3928d619541ca8bac8a2f16e4ac544bb8b1e05ac3db860716fd0ed614f810f2489054e621964a815300142c9858f0152177c3d987b714fe0ed411281531a9a353c1b594b32c96352c49a876b10ea482462643b5876a353458e8d4f08771dccad843b58f6e054e2dc911e815300142c9858f0a321ebc2ef87b30be61edc28d80a902a6089440683b519165cac6eb43b5844a203421d836b2966592c49a8875241231ac64391f918f2147c1da8c5888773764b958c8c82a70aacb98876b0c7a4bb40da83b128520d7c3b59731044a59243ce84bb02a6375c72391f90736066470691371c9e17043bf8d9b06de1c620a9d42906be1dac11294b31baa47e470581531b320ed624885c12289054ea14835f2c9624c4297822f02a60ed41e89281087512ee6ec8e49073651ec89b88cb0b7e17048f68e0f1b3a4c140a983d11ca102a6b248523015212ec54a85170ee60dacad8881b00c9148e4ac91e916c225648f48b6306d6145cb25881b126224bc03288a5118233d45a585230a525bcc33e94d527ce1dfc596863f00c717040314523aade12e417987ed2429147ea6a81528a3b0d7c3f24153844a1e74241929d2a220d2c7d0893681535c2ca23815300464bb405495048a2f145c59e427580da082413a451b881a16e40ac856b0fb624cc2dc8b132c261ff228cc0050b26163c3d787b30f6e2dfc0278159081a29ac35c8e050a32089428d8c77063642f413d961720a254c4105827529a201da28dd7310ed60b9c6f981b50eae198c30b88cb263e15b42b484cb05ae29c228ccb490a2f026c142850d9f16413c87f44bb9bae536c72344298af24bb421440e7ae3a039a1eac5c11a45044626c84af09761e0caff852b07aa04a408842f78b7e0bda24bc5c1092d090e06c93ca800b17cc00240438086090a284c0430a35141e02185228743010c1d043c980860f2206fc04301bd140e021857a85ff010c17f4273808609ca122c04304890a06021828089f3010c48b44f58086142212bc04304ad134e0218a0a8963010c25840d78086035a091c04302450c460218310898b010c4ea44a780862792251c04313bd122e02189fe88ef010c627446b808625a222ac0432ddd11360218b04887b010c21e444780861b12221c0430d0910fe021872e8283010c0a0439180860e42120c0430481109e02195548243010c0904425808613d220ac0430cf1019e021806687ff010c42e43eb808620e21f3c0430e650f7e021883287bb010c22643cd808632121dfc04312550ee6021884a876f010c82e43b380864c1a1d2c0432d4d0e3602188b08707010c2534371808611aa1b7c0430be10d0602196e2867b010c23b42eb80860baa189c0430a390c1e021959a85fb010c91042fb80865672177c0432b250b5e021950684cb010c8f8425d8086146211dc0430a0d072e021927e8393010c22a41c180861ac20d2c0430ea104460f287de815b435447a40698ed63752002c0050b1a06940e0811100d20dac056809d036305ac1ba90be815b16341b58e5b0ee602b46cf85c129f224c43f585df0f06302c05b8f3d03c23fc45b281512a725cc409389da815b010c94285c71ca61b9c98287c712624e4437a87eb015a4bfc60581b116c907060d2811100d200142c681590b7207040b585df218d07061b585b902b207240e087db1266584ca538c2c8393010c3d085c7218e44b43e383431161070644694951b050696002858d022207040d281c9039507a6095871083971e543b9817717fe17045e941c9822201a4002858d250a07040e494d9123647b412c925b06d6213a0e4c2591bb223c460441c1881e04420bac1590d7d044614a8069000a16342ef8b7f0c76536448d931f0f8e05644468a61022252b49258cd68223010c37a93910d9a1e8445883b92a2202ec1b787ed0c421c8a034c0050b1a177c034811102ea376c70891f91cb505d6167815903921dcc0ba8dcf03823c320e4ce330ef650c20e0c36b0d161ef2088c40f034a04443b981c117fe2fca0e0c1a5022206862df81779102584a034c23b052a18eca6c891b263e2dfc2d9806882eb15a43ed89332c2504561b596cb06f90446a168e0e81e3168492a40d38eaa1d7c702407582b21052034c159292a15a46e840519d1a0efc7194005808600142e987c70df6177c2cd8069181e184436480e7075601bc039807507ba0ffc07895ad017e0ca402880d3014a28dc41e801f0b16136409640f181ce174c05580f10c22) (q (ReplayFast.packedGroup 6 0x1a3a023c0170ce500ae00b8418803b005c94c401b802e00aa00cc077002f005c00d87ca802f15bc00e80470092181400c801702ce15bc0238049003a4e2c2ba804a803b013400e805d00b6011c024819d0535013600e80a51396013403085fd0665018605289cb008e012441e85f52e95013600b80a513960064023804902d217f441e401d802e016c02680a5080a146c27189cb008e3cc402482450a52006c00e8061091e29bc53e85b914ca2c845368987075628f41b985fd073a5cd47f384e70b1e187453d448f809a029420289cb048a012424785f514be474c27f90b2891f09140268047009228bc1ce4405809a01241228529080a16fc2d48aa2880b299c2d78a7c814b011c02480a50ade0a6e199883c814b013402482450a520292122c405048a0a6c02e80612bb6157a14dc05d00b6006400b8047009205a40cd883c848b15bc1228049008e17bcb9a4245808e006c02d804d00c2132424180610036016c2618049008e20f446683330b1a20aa052c29b147216f453e401b8ade006400b824502d2029400d8245008e0124b9a8579139e123c199858d8b5e1704513448f809a0124199829b0bde14a2199c019002e059c0238049223e0ce4b1540a5848a15d400c8245002e059c02380490097163421a401b848a016c00c801700960ccc0528a1b02ce4e2c247857500363e541d9809b12dd123e0258aa300b60184122938b0666286c026804700925cd42bc89cf14721304247433390ce28e40258aa3048a011c9c585ad135602dc7f885751fdd012e1228019002e011c0b3938b055a28e402582b1158a26ac05b833306723f8a199c04700924d5421a87830aea0ccc53e4245808e012441e82450c0b177c9c6460187da4d722f8c353069517a6370897e8bc31b5c25e4333809a011c199457b9a3e1dcc2bd44cd82a21332247c48f1219012e026804b0baf1bcc75944ab92d622d2103c5c10b6e397a007d4b12602081c3bf86f727de53bc007808909ba155c4834175a9624c041038175025212ac28c455d95262fe2299c00d055e0692291c6db0382089c55842fb8db60bea248c65510d90eee35c95812ba619da05ac5af2a11016624893b5264601640fe83bb0169147e2f08522812b02546468ca70b7205642ae85e8812b1804652809500fe024c2f8851f1186175c29985d9033e2a92300c0950fb917c604a80930b5e329a28fc5f1194d0fde0cf8a42812b31cc04a8ca507ee246c027851f0be10fdea518c72812b31cc04a858f0f8a329c3fe836b0a3e18042f585e70b8617148a18c630922315414880f3280a54441fb451f8b7e1a6428f46018b1e5abc8a791bd0bfa17ec64b91dd20f613a48e586012e220eaa300d3af2c463a7407984e111c112f637086bb050a0864b6784bd11e61c0a2f8d1ed0bd1147e4e985af0b82024c631851f243517a6a538b9e885f10bc53945138a26019a2ccce5d1b3a0daca7c892d126a483c43a837d050a2d8c1a9844919de215464641ff83f607fc380401b8b32006a2eec4f908ed176e41e956f11a516ee35e96d08b63067c14043f987f22b8c3238a8e8b431694647459b98f216fc64743c98d9e0f222c6d62f2719162e4ed9449223d15be02e805b0335092e06e824a82df05bc049450d8cba195c680416f82de03fa233c77302ae2a045cb44518b7e58543c941cf8bc21774002417580924e6a0aed2b311f2167c9fd40ff9bd2020e04180ff1ba62f9c1b9819f02b9020e0e78de302ea03fc6e985b902b2163466680830d9619ba041cdd317ce1bbc04192571bcd0f3623c845708a1073e07f8dd30b7254bc5f3417581fe374c2dc815917ce0dcc423886b02ea3a446f1417582ea03fc2ca8dd30b7205642d0892d0c9622346bd858d199a1e841c68225167e31b452e8be682eb2f9c1b980ff1ba6165c2dc86ef263624b432583cd02e903fe3e581cf0b1a333436684671bce164407f866f1af631b404984858b8256e2233cbe706e61634666808300aa162c59f892d264e4b049c387610ed6377a0e7c58d199a119c21087cb0dea0ecc6968b3f01362f9c1b9858d199a1e840cf827900aa14346f386cb039e070419b8f8c88cf34b45f386ef1af6170405b8409090a378c2488467112a392a242cbe71af617041b98083090a31b42cd8de70ade024a2cdc58d199a0aac5f38d7b016e0d44b6f819f05023fc2242cd2d1af610245f380b70b821e5c2c68ccd01060aec2cd8de70b4224c42d88de10c0a4d4459f8353090a01fc80445b18d960aec6bd8be70b1a33343d080830de601fc0458eb926a22cfc1a990088b432f9ca5587730125166e316809282bb01fc0ae458d97ce163442b8de28b1b020c2c6859b2582246c92094df17cd166e3aa80928b1b379c2c68de8879b132c26a83cd0f06371a2c6c58d18da067c14088b71ba610546e385bf04da447c1aa8b3e8b1b0d8c2c68de916da162a2c6cdd3116e37a22c5d3052b3e37846bd85c910fe371a2a0c28511590b6e3d8826e822b351c08a8d450a82350c3b987c51a8256c41b58b1b2c9624b449a864b10ea0b6c904844918950b6e6a381151a8a15042c78d3b217234a208ac1151a8d08763aa82da822b0874656836b0b1634fc6a181152d964824625876b0c61162e1b5821d195a162c9c3891b124e4c7c8f688750fc253e41be8d3b1a3a0ecc318458b9a82) (ReplayFast.packedGroup 6 0x3b42cf881f225e54bc2b6451b8bd603b21e7c6d90f3a2c1c20b80a1059a11ac37b809f079e131c2e294cd259e146a1e7c2cd06a605ac3ce83750f621b645838417014211ac37b82530df6154c1e7971300e2207c0cd90be879f2dfc1ba816b01da056440f9740859b164c288974701d9082e37d858d079e1b641668353044a0ac41a5961704161474b2496ad14a2148c2ca451d859a0d4c36c855119050b361e78375059a3ec448c41a386ea068a25ece73107d0f3e37d87cb079e12f4266836b012a1dcc291851d1866055c5408b8e8a3b1b641a9822501662b3a266c523089112f615d83cf0db212f41a982250aa22034029810f20b60c6c4038d4e897b0f3c3708105196e22dc02b8115299a353a1e7c3cf14fe356a1e7c6fb240d088e111973a85e30bc430c4203a9a21c7c96582030f4a58e418783cf0259123e371899488db31c44768cd088670dd4186442d80c20e72100c2011455096e11182b320b2096a1cec78309150d8601a805306c23814a968c770636070c66b839d1bf61b7c32e88d512222454467887525d6482428e8b48873b381437d878117e21b9413f8e9110e20e745a4837f0ed237cc35a8996873b1fac1b3885b1e7a1bdc6c2437f86a60dfa1b0c03500a60d8422486fb0b261f2a1b0c00d0df60d841a8837f90fa1f2a1b0ccd7109a2d2201ac6fb0f96014c2c98075006a0d841bf844917261dcc96b437f8ee61b8425d92d486c31b5c04a8cd3089212f45a2403580a60dac0828cd317da00d447d87792e061f046fb92852bb624d46c08ded07a101d6370836100ea0dfa1b4c35f06d250dc575437f86c21b841b592d506fa2e2cb81886b1bee4a148f694f91b010d8613f8bed0b261b5c337826984fe0dacb25893510ea48245c9410586d6592c05ad1ef241101d63b992d480a7014c37d8d3900ea34dc5df839d195602d458c8d350f96521c46c8d2f0a66312205acd39177e0da402980b52c9634d205ac39d195601d469b8353044a1b6469c8bbf06d2014c05a8d2f296634d205ac93510ea0e746558d39177e0da4029827f0ed63124ad58d3480eb2efc0298075189255b449388751a7209fc1b4837c80eb34e402980b5082a01d41e840b59a72014c3708d290ef62efc13f92d480a70d846988bbf0dd634e43bc8369202e24d443a80531892482469a405386c22efc69c80531a6e11b46558369020a02d458c410586c22efc69c80531a621bac3bc83691a6e405c4969327130a34d205ac76b0209014e5df8d3906d20d8469887790dd634cc4fc89fd1a6a11b46559305125e24d44608875085a31243ad831b04d22364ac080531632197c112835305620d2c0a887c501fe152c05a837f03c20344969442d977e34e41b483611a6234d49828933118e11b46558d330d961f1433780ff274a141c08a439d88da34e21b0cd3306c22efc69c8d350ee60e74624925b125e2304ac086551a6a1dcca58878d1a350e7669c8c491a5210cc69a43619a6634d42168d37073a34a43bb8d390f8a0d8407f439d9a721dfc2168d37001a11b41b58cab05560e0c1a887c507ce132c1ce80ff099a0f42216c48f0b7a32ac69c8415085916f62478d351a721dfc00682ab07ce0f441c184cb0eaa1dcc2dc941c891f34d43798d290b7a34e42368cab2e0224b4993898516321b3c24745bd9a520f4469a8755102a34e2236cd350ee62efc236925a8b1b1124294c5230f9511b6496920f29be2efa216c8b707a337746ec806919961dcc0ab8a8117c90b9e6ec823d82f608f46358355167a01a466586ad17c908f60348ccb03870c6c1b1957510a905ee0348ccb02f6070c6ed823d167a11246358dd9053e37743b98c9117c908f66ee81c31bb605ec0348ccb06ca08f46eb842d0bc234aa11ec17b0386376c2888dd500d2332c3658dd90f72587c0068c6a838701a466581c3167a37742368be4838701a46658ddd06ca0f4463582a903861a1c34086bd2a6e375421893d4838701a4665823d17c9004610c8285002105ee0348ccb0a461e1a034c58d17ca37646ee877324b624b4993817b1bb601542dd8069167905ee6ec8ddd0ee62f9492d893510ea0da40bd9239167905ee6ec8ddd0ee62f9492d8933118e1bbc2c6800d0a521e843b597310db229446ea82e7290e070c6eb87c501fe16549d2817b1b8a0b5c38383bf00c116366ee8c6b0b1a2f92294cbe51bba14a4635858d91263762294cddd17ca0d441a78ddb00aa2cf20bdc77324b624d443a892d10120da413e837d062a09dc30d89511af2041c2d5817b2a1202442468a1687a30dac6d38dd882eb0f442e3858d02ea14a22c6c5c7001f0f44007456f87da0fc48e8456b8d4a1a742b0c0d904c914ce23c85238bbe17cc2fb85ef09cd147e20a85ce802f005c2994519802e148a282c0170a3d139e00b8560839f005c0e742c5802e0b12271c0170ad5039e00b80e68223005c08844c9802e1462002c017000902a600b80a8851b005c14644c3802e252a223c017088d0fd600b83f487d7005c1f544a1802e20d2247c0170a09086e00b821a87bf005c1ef43a7802e0e9a20cc0171051101600b8820873b005c3f9438f802e1fb2157c017055d0cce00b876e8537005c2504245802e1db20cec0170ec9029600b875c80ef005c3894061802e1bf202ec017071d016e00b86e8809b005c3604049802e))) (q (ReplayFast.packedGroup 6 0xa0488f41d581c20d442c696490a520f32070c03501c2380463895972b721ff2070c0e10f8a01fc1fb40e181c216e417340e185ce00d407085a514d603fa070cc771c0a0c6c0ea80e12a6249bc88f87c500fd0756535819f00fe0b148a740e1a2161f140cf4083a06e5c7a01acc830a46038430880350076020c36c835304c6047e11296172c9209d40ea40e1806a320c0418353045e148c288883f18de37cc6f7873f06360da41348152810700d42668c8280eb10ac1b0403585ce00d403a8b491c0a31dc1b08285063605641c080e123c901d601a811f01061bec3688769052612ec3e5852300ea0e544fa9107192e0c8a041cdef00ca10ec6f94035823e0b9c37d81ff00ca37cc01a840d0da637246f78773050a1aec10180830a4611cc1af964b131624c432a89e1119e52c49918d7c8407168c24c85e883ff14cc3e5411f823e07fc07f8b49040600341a8887d0409082e33182850d6a0ef40da82e1062a0de443888cf2eb65bb2102cd391692256404d85231f59080e63b81df1c0907fe1b085d30df610ac14984bb0b2a1c1208fc2e7023e1b840ff87270cc624c446795bd00a61b5c101411f85ce07fc3ab80350b72047a0ffcb45006a16e420686e10d6a180c3cc8bed042e239ca53411f8e12198c35a86030dc2347c350811f197e24c41f4813b26c6233c205854d0c2e1bfc5e381ff115e126c11889472d61080e21585a30d6a180c37087970ee61c9c3ab86630d42047c498892d197e14ec2a5854907264d8c29788cf0c9607fc30b86ff092a2f1c246849d2da60f6c10184070826114c44487f1143a28ec2788a488407238c2b3823109ae251c44441a98b72166a0bdc7590eb61d5c637415d8b7216bc71e415582b21392090c64b09c9042e2d48cc881fb486490e87af0f661132031c0fd176e018c5d5877702162ee426687c517762b9cad88bb48217018c5d58ba92946246c8f689e281fb2eec0318bab176e2e3418d84511751018e5dd810b177203f45d787c500c503f603185d306ea067c14080fc80c70484031815502162ee40bd893102b905ee5db8bb5125219744678bb70ee61b1c57384cd171a0eec01d8ba482432edc5da8063125219740aa8baf0b560482031c7cb02aa018c5d6817b1751018e3bf815d126205545da810b1772163caed9399174a1a8c031417b976e1dcc46e415da9f205560aa8ba7176a2ea45db810b177253345d686e10ee63c320aacbb7176a2ebc0aa865d175216bc2bd4155975e2e9c5db8bb509ee24a443685c90caa2eb42d181218af62ea2085c4f7176e042c5da86b702422ebc5d48ec70daa248448d88c123da2eec3b98a2509224e7a090cbb70242042c5da881f043904860278ba8821713dc5db810b175e2eec0aa8bb10b76248c48d93630a5e47b45d4817b174e048425786f5174a4a1420b89290cb205720bdd4f9177504860908bb682ab05545d28bbb02f60b4c3618bb70ee61d5440f95a482f72eec3e6892902aa2e943618bb70eaa207c9844155976e042c5d78bbb0ee6576c5d48b89175904866cb849104e1042e5dd8bb70ee6042c5d6950b1751042e085892d264e528c5d4410b976e28945d385c92bd624a2079c1650665028e42f804d9fde063c8a7403b88561bec1668c83099a164c0aa804d0f06576c0518353044a098c1bf80b32c92203497685e30e7a4cdc050803b025614b42808034814710ac641804d2bb605542cf84cd059a028c3b98289079d028e04a836b006a2fdc496920f2ca2201c677404d82aa167c21582cd009a1dcc3bd952f17f5013617481551906164c36c804d0bce042a026cc8305d2048437d842b014603cc02681550b3e0b3437086d902f6058c0d487811252179c28687bb052224c4497839326c614bc46088f9006a2fac0e3820519b506a63ce82e90836320c0aa80f30df610ac051817b004e01340b182b501f606a43d8836e8353133443e87370bce10cc828951682f7027c050804d0b26133436c816706a60894158837f074a1be42f387370522080c2b492e32a3e082a026c41b0b261b644c9922d009a138426f817b09690486079815519060ba420d859f0b2610ac16686d9065606a425a809106ca1b843e1892d10125d7a079c15519060ba420d85930856028c37d879d0ed202cc28881a90bce03cc04f825702f613842c4972702410ba60aa842b014617420aacc830b260554174911c848f091cac342e986a605546418593050f207c811417b89c60ba20aacc830b261b640aa841b097a292c2c183530bfa4cfc4b64155990605542fd85fd099a325c2c9851110fa10ac16680a3050e1dcc1d4849702f60a263708f0d006905ee0bd8289190e31e429b86a087531cf439b8ad70a4e04a4a2c819b01421162144c10f20cd0a1e04a8035021e0a1c6ce85c120cd0a1e2ad8f4e82ab0d4c64184cd02d6164c21582cd01460ea41e781050ee6174c37088b7135a30d44d885b902b24b5478695b308220a1c144832102aa17f42fd90e1155243921e7c10508ce30e21d4c59902b2156c87342e9813e094c00d94790df10b36641804f06c1082e17486508347167c04482a68147082c64182cd079e1e741a98b070db2105c050846b0dee027c05182530b26131c37d87b10a360ea4b8992b927ba01c40cd81a28a372c1c1a986d90f3a105c050846b0dee0dd437d86750a36) (q (ReplayFast.packedGroup 6 0xd1c2b082f3107903ae07180cf0d260cd4b9b40e3855617f40718bcf24be0b8a06ac7a107be08ac00d40cf855600343d0838f073a09bcb24834b00ba131205cc325064e0062059c6d904c60d4c059811e814f0ac40b540378b8e03b2016c46108ba4032001c19f0bd617dc0cd80d52e2208c414d82c32e3e000c8d0802d24f2490c4eb402d833e17ac2fb918d0a7a46b40d9844e8007067c2f585f70bf6066c07180d5018a5c44118829b0ba60b0cb8f8003005a49e401b90692376465c80991b71f664614017813707da00fc23081fb017209fc9ae4037ae3e0b0c0cf819b01aa17dc168818f200500ce0c7818d1fa500b60198037014e120c0169243022e03e401383d7029e0812053c4970942046c40f89dc806f00b49218112805b2b640534003833e17ac2fb85fb0336038c06a80c52e2208c414d85d305865c7c01b80cf0236029c19d81f10646258c09d803f03f60fb407582c10f06000c11f842b093e00bc0168f7a800713dc19d83ed03e200fc29389a509b60b341d5842b093e000c43b42cd83e200fc48590db078249b2160c4972d5e5b5c1d582c081d7067c2fb89630bf60cec2f585d32e22120c4be9271047e0b041c280ea85830fb40f8803f1216436c21781851f0908fe19d83ed03e200fc27b96f31216436c554842f0599033e08d80ce806f067c2f585f70bf6038c06a82312e2249e40d98b03006d06ce19c8374806f46544ad80c50ba604ec01b86fb12aa45fc8d49007235607ec01f8600806f1f1c2888037140607641d782c122fe08fc1ba818b056216e41a18517214a03cc18081b285a3063c1bb8ffe859f3f6c0c59082827704ec09b9078858340847e490191fea0b0481342cd89d23dea164c5b90a2d03ae07583aa858708c41944291a37a062c809414d82d607ac043921b0206059a005cfef21f2099c8834001844a57040a380db044a1e8404084892a225b9c5e28f45033e066cb88814d2b0617f44ad829102d207a417d887b092e468400581fb204a42948ee84ab23ae032400042918db60b0c322829085872b7c16193ae82bb39b40e6815c858748f419985772d5d051e11284d1028e1f1a0adc15b22350ad634e86a5056a086c19f82e4856b19a40fb42af8a0a0a02144d57101ed07a600f80250f0607a20c8c2891c220a9c15787c503210abe37d8e131c1e1dcc157858d2b620932157ce13020a06a2144c289032202b45f942899c260a9c3e282cf1c1e112c5f9424d849a16e42df8b4a849b2d9c2d98b588433018467783630432093447742758ef64b52134c4a91049097600682eb12a1094606086f504c9033606680c9088103367fd80cd1ee1068e0d182148493260c2ae423b90be44720fbc16d08ed07c6018897881e7011c07941a78e9214620a5c363289d051e3d0893682671414168412f87c615ba07fc5ed01fd048e357879081df04ec1cc40eb882e0e7a067c0311341030e11d899c80cf10fc188406182b259aa020c6c90772243a019c0311de63c4c0cf85eb1d6e06147b54017855e005c09180608063544407587f7218a03ac097911d151604bc88e8031045a04bc075956f12ed00c609791111e26447407580310d3655bc019935b220e4ee48a18041084a019c2c480c30a1e25da061c4970ba2453a020cf132ade42548a485ff07da010459880c101860034164806f0046033c004913c819f0974b5e404183f604cc02088030e523e52019c12f01d63c4c018956f0d361a5406780330b8e17fc2898480819f03ac097956f019e11ec4bb40cf825e00c488880eb2ade42540a59143041e116c34d86950ba6120489e859f019e13f40d340cf87c204bc075956f212a04cc077911d02b23e547098a63019e07c487c814717e654bc932414b81d604bcab7847112ed00ce2378558806304bc78981f7277203ac018914f0bfe109403385850f06125a018d55d025e44440fb814b26b627340758f132ade450c2f1803116620304006806b068100c63a1914907da425418187810f0643e42e8858923c209240198031005a0b0c87783a31f71092607789f303e107de0978f13223a052c12481f70bfe0e4419b8374849304bc789814b01d6019c18285e3025e25da0fbc56b06e105c60ac815719d9051e0fb81fb21de051c883414b81d61fdc075956f04a104be3fb80ea8227044caef40eb9282085c07580d5025e3dec816802d01de260451a833b0802066c937819f014e17ac2fe853d12c613ec06783ed14ae07dc0fd905304920c8a097c0eb02e2250410b8f8101d625040cf85eb030214f2075c94101aa066c4a0819f12823e1413a814b014e2604097826901d509d64a0814d067604fc841807309ee13ec27e90e70f462692134c1fb03ee433c12490ca825f033c13440eb825e250409f908320623e14075814d067600b452b83ed04d317f486f42578bd62502124c249206d08c60368b36842f04fcacc42058f020ad40d2400f801e1322101d4f90f9e3cf20ffc523041d07562d78bca81ff17d405440e192364c7ca19407781c20aac1a8800d05ce07543e280ff03fe169410180771ba204d426a854480ef0b5c3c184cb254a01da101c0e103aa1f1407f81ff06a2003436587b905ce4c7c46195d9026a22fc40c85a505561e743c1838f17e201dc1b38151032a02dc6c2838d0b2907fe17380e103aa1f142dc8351033e) (ReplayFast.packedGroup 6 0xd9495f401186ca1b840084101abde170c075c101036502d63bc877b16fa2d54a3e95ef0b86040202fc5bf0b72064201bc7c50a46144402b80590ffa017c01b8551041e1714a6686950dae0e1cb7880b51f5a5b6404d920500c902d6370854104ea045201bc0570f8a01643fe8523006e0254006887d016a2d8c6a7828504ae086201bc05f0f8a148c288805700b21ff415d803700ea02d47248b631a9e07c40dd964903ae202a05ac5b92e0900de15d80570f8a01643fe8807152a2d8c01b8deb2b61017e3e285230a22015c02c87fd00be10ac43e8361001a025440380b51b3a2d8c1018a90816b21f40068e9d1532192202fc7c500b2015c45c85230a221ff4370836b25aa0df43b8886b23da2fdc05a83d480af1f1402c87fd0a461b6401d805f00ae144441f85510e6e02d41ea952f179102d6b82859f0b820bdc6d58d81065e481202bc35300be1f1402c87fd00ae054c031c5c10b7e330ca668ce080af01643e287fd0a4611241b5805f012a1b8414f805710ae055c5278063299a2fea031c5c101d6360202fc7c500b21ff401d852308920254370805f06a601840318cef053e015c3e88a4f1c1e09642e081751b39018e44888b70b7224b40908cb680bf01643e28523107e1cfc39b87fd00761124059806102d642f47d88003027e10ca02cc06300b204e43e28523107e1cfc02f844902960cac277835f016a084a09cc7c50a46016403186d90892017c3b98c7104f2098c0a88b9d0dde07847868c610aa206a2031c05f0f8a148c02c851102721dcc0328063162a2bdc92d892f02aa2c04337847305561a54359882f0caa0b0c1fe41558272017c3e281cd00c71f140cc805f80b2148c02f836506560dd48d1405f8a46016402f883f0e7e1b6422485110076018c11284ef06be02cca59964b0aa224c446781051736317461f8c5080c7018c0828c3c80c7521c031405f8a460164288813900ca017c1b5826c80bf148c02c8511027201944bd800d0f721a743b982a912be347cb2595cf1205016609c87c50a461ed402c84cd0cde017c58a890302a754bc031405f8f8a066402c84cd0272017c1b2964b126a21d41b68aea80bf0d94b25893510ea10c43e28059099a0d94370964b12621fac49a88750ee6148c3da866f02a60aa43d8813902aa076c02f8af50f020d943ce88b725aa0dd428b929f082a110c48c415586ea0c2c3c08e9115e9054e3ac82a92c9624bc46089310a5e197479988d5038e076c18a829306ea0c2c3c1824923090166110805902971f1413c8199043e56e202cc22100b20dac18d815304fe23b4031405986d6592c49a887504423a44031964b126a21d4160837b06420c5474887c502aa24cc40b892d241e24c44678895007608843d8814b02ae0a7415182a5066206cc3438375171e25c44ba8b950b7e064c02c811d1722533c18642c186ae08863d881390f8a148c528836b06560884b25893510ea04147488ae484db592c49788c10ee6198cadb95810a9d088658081cdab7207342dc8b60843f07342dc8cec82731dcc3e2843b0272270410f826d0442405a136c6ef0f561bb45ed817504da2fe210fc1390ee6087c03142798332310209cc43b0f8a148c13c832b02720b045ce831b06d64df410942c1827208bc3b988d90dde0b0209cc2b1065608bc3b984790cde0d4423986950d661b5c1af8139042624c423288310caa0b0c6b2976b183d0b0e3c0864f0bca0bc2109c77324b6532c0e685b9180d04e61178c171cea04e43c081db0bca194c327821305c109e6158843b045e1dcc3e285230dce0a4c16184790cde0d4423986b30dae0d7c80b8931106218d433a8279170a15b4bb58d5c84f3460c2328279182d0b0e11786e706561dcc16095b925aa073416442c192724b52159d6f307560fec0378a1e84af0d44b2483cc847f05ac86385af0b4a33ca11ec2bb0386024c0b5819f02ae01fc42c90c683e307c40ef8cee845716dc2dc8a60840f081c6cf85b91b8508169ec803083e30d8cafa41018e9e0acc080840482ab06a445b86e1035216e4448892d0c961f840aa81f1188a00ec61941f18a4607c20d4c523191e322c0d4820503e230e20d4c36b29f22fdc9828c59035205d46444205925a483ca6f8b9683e31f1c01d80b28337174c0cf85d515420d620ccc7c714d607c42c688b703322d841b1826d245638343e08935260a53e472781751b3506663e38a6b0ee6148c0f8858d040a1e740068363082a06643dc819b04da48ac3e08935260a532c80b8e2511d61b743f18421041e13842ee419b8ee60d8c4ae896116a616fc22881570f7e0c7c1908a81125e24cc49a88ab1182205c43a8317038e06541be83e5019221120ccc1f1082a1f1c535858d040a1dcc1b286950dae1b440cd8b2316a601942df81990f7e2dec64a892e83371f1c36b81f1082a29ac2c683650336055c5fa4205968622dc11e841504da372a0f8c7c714d60cac0f88d6308d907c63e38a6b0ee6055c5408b9c83671e0c1f3419b822a2c8c1368d6e8277095c29e4137841e17fcb14852482370aac2d34117aade1a4c1964113830206147e940f9a00646840c590a281db00c47f740bf992e02fa075c1570769038e383870f0381033e07180cf0bce0a02067c0e30e2a033c07584b9027a5cdc06cc7a101b20942075c7150e160aac3d080e301d6)))) (q (q (ReplayFast.packedGroup 6 0xfac093853128be01e4b7081b9100a5ab40a78b0902d64b8c1a1944929a25954b0b826103461bcc177914e8047005c0158063004600ec007803d0b2a067c05a912a807700ac0318374804700ac031837500561e0c031879d00761a9435784e3034e207c0d280230ed213b41e5805704d24f1ca8887af116500ee01d8063002e1e7402c838d016a008a031c2250be10166007819f007a207c0b881b08057005c08c86d9007a003c3ce816b2b76552c0b483bf06560d4ca1b8081010e187c13082092d5a29443868595053200ec07294ed001e067c01e879d0056030c2c58aa102b900ae007819f007a08542c54017802e1632011c03d001e067c2e682152259005e02c86d906aa005c1118449001e1e74011801f044e0294130870d048200ac283405986aa005c36c82230f3a10b200bc79d073a0d54224803d001e1e743a184dd09b6005c00d809f0b29005e0148021002d00f602c800f007a01fa02cc00f033e01648a78059001e067c520405980b601642d685af1b82016c2d785ad007a016400e8c66807b003c3e58075082a003c0cf805902de08cc14b803d06a2033c550403d807a003c0cf8375225900f6031803d00eb0164007851e80c700f4007807e807b00f4031841906be1f9490a805927b2003c0cf82b480c7003c0cf816f00b2018c03a8415052e08cc1b581352295016e007816e807b0d7c02d881f09b2003c0b78297007a137c3a1873d00b21e741a884a106a60cfc0fa80f3033e0f0c2c089ef03ce1ed45c084c509f25c5425f843912ce01bc1d7405b953a003c1af881f02de016425093d9033e058c16d805904661ec42bc841b00b2003c7f88189212e00dc09689ed1541016602d87b7001e016c2108059011a15d4b49955701ea01ac3d987cb0dea07dc06793e5090d023602d800f033e02540468418812b003c02d80592ade067c04a837506910256007819f011b003c08f405980b2003c02d82970f5e1f2c37a826f01f90166007805b033e048402b8139011a1bd43ce80df0172541421086cb0382016406c82b480b3003c02d819f0242015c38d87af0272023437a879d01be54142bb80eb012a02d402c82eb222902e6007819f076602d458f408d88421bd43ce86cb038212cc256800f00b6067c2c880cf01ce0e84529808d0172130a09cc00f00b6067c157862500fe16345eb4121801e016c0cf816f1542047e15787ca80b7015c007819f00b6108436586f50502042e2c3858309c207da02dc00f033e015c210800f0f3a1b2c37a81c10502016cb5783f481d7042c075810f801e16c2085c42101d61b2c3ce86f50382003c0cf82bb02160ecc114821b033a03ccb4984f909be256c3d7810f057611fc10888e4821f1e74213953104ca5cda085c0eb0dea003c0cf801d0576024c05a80fd052e0dd489685af026a44a207ec79d01f903ae075801d0ff903ae0078c82816b018c03ac36b06c6311a031c01d00c500b68da802d201e118c8d9406386d60d8c68b403781d6599a00ec00f02de003c0cf82bb00fe00743ce831b04f600dc88e83530f6a1f2c03c96651542134c06c80a2806f003c15d819f063609eca989051006e01fc00e80792cca2a84031807507a1018e3ce800f033e01fc02b85910d96130406c842107661bd40e082b5033900de007819f003a15942d280b500ed00760e1810f001e018c085819f0db20aec03f801d0aa608fa00ec00f057654c4828819f006e1da4b5c900b003a01d466b410f801e018c0cf82bb038601fc18d9113221616942d685a90f6e33cc663921d19c9042e03182bb06ae070c00787cb033e1e7408585a50b5a16a46798cc719ca1bd407ec78301f9042e03f911e816b0aec03f810f015e411ca81914a806f070c01b4075821e02bc82140378636003c0cf805704f6003c0cf807f1486003ca98905102de01fc073879d2cca01e41d7819b0e1600dc2c88e9d08365b5c21e96b2806f1c2c365800f033e13041d0842114a607dc27081e90b06042c3db972a802700dc0098cef19e6003c67380638b5e56e2009c06300ea003c05a809316c6004c60440b5801e01d4adc85af02dd01d67268e5d0636015c0318b670376510472a81e503b2003c03f819f034643c2031c0570d960ac4007879d06a608941a5819f00fe047c88f838d0429015e00787ca806f0cac007823c806b3ea48cc400f8f8a003c44b8035006e003c027852300ae2d2466b8449038631da02bc00f006a013c4268cd6806b00dc007804f0f8a00d41a983511c0231dc1b08b490636077c1428ab7070221c446788310d76026c16382370d1a15c201ac00f006e013c291851100ae01d401a84cd08e60aac1af8df300a6082c5a44035801e013c02b80750a46144401b8df318ee05ec01a866303be01245a486d9044a1544b0b8a61159606d4247405982b6442a02bc7c5001e225a01bc00f0023013c702400f801e1f1402c87fd00ae0a141b5922729f1003e1b587c500b21ff402b8285002200dc3da87b10dc2148cad887710ef21dec1be887110d6233c8f688db17ee2244246859f001e018c2cf82fd04de138417b8e27048a2c82007c77b1b3a383c007825880af00dc3d880570f8a01643fe86e10a4622e457c92d5016a54ba008c7c500b2015c45c87c50a4601643fe803700220d943d88057024247b495d8bf7016b02d42dc8b628243) (q (ReplayFast.packedGroup 6 0x124982803f00ae00145958b510dee17142468525129225343cf8b530082019467e8115073609c441b81f907de249c43a8921114a0dec1be80d126ba03bc086803880af02b45a6403f86d6249c43a8925118e246c40991ed124222943af89c503aa04242d7805706f60df42a1853f0f7e03440fd872d051627c4421803f108902b659785c916d5015e2d785d8807f460401f819680930124056836b00ae2d6c1e894a3123647b4b80959f260a2d2c596817516bd015e2dc8056815b2d24024809b809e2dba024c5d3033e030488e810100b20124b1f836b02a62d2407094a28127249c49a9212810b04041c1805880ff01fc7ed8187202501fe0c7818521ad01d64eb8113059d01568a7814b1fdd01260cf803100323fbc0a5914f0a12172a009c013018638d402f82f7009233843988bfa802702b471a801300fe3642009cbfb0dea38d403a809301860154a538b55257a1b3c70780490a46004a03fc0c329f224b4993815c80eb2fec0af891b23da042471a4049810a07fc04287a1009201d403f80ad033a0e3203fc0850186167c03f81612e62246c4748b5480935d2c1168048810b373421087a102c602f405d81370afa137c056824508461bd41d98085038204541598b550d92026c58b8e1e826f10842c1822d161d02ee05e87a100ea15d405680bb0dea0ecc0428849272212a402040ad818602b45fd40bd884217140b7816517f615dc0b885c5095e1bd44318137128602f20b8c0c3015b02b43fe416f8a46160a0b0ce3523da529c5fd415f81860576a518dcc825f229c03b812f23b1056e41e815986725cda0abd42b27b20d320aac6fb0079054e5bf810a829f00c402d89408297061486241398bd604d609a90b314be42d209ac13523ba13fc8e9413594be514208bd577170502260ba8088801f003c08b4133801e081a04ec00f013904b6007863a80a3003c028412b801e18a2090c00f0529047e00789528233003ca5a4111801e2b42087c00f15a9042e00787c88203003c1ad40fd801e302a078c00f174103ae0078a7881cf003c53b40e5801e364a06fc00f1d0103660078d70819f003c6df40c3801e38ca060c00f0b2d02e60078e8c816b003c61640b3801e2f7a057c00f1c41029e0078e02814b003c6fc409f801e373a04ac00f18e902360078d8280f7003c2494079801e0d6200dc2b9003501de1f783f1140101d6007859c80c7003c09940618a46439a02dd56f27190166007835c8077003c01385e70bd6171c0e785c30b3e08147f7803b271a288c290914300b2117c89e4059801e2f4c5ef8be100af0564078403b801e170c0e785eb0b8e08147f780270bce167c0a8816b00761484284913d2286117c5e98bdf17c22a5c5c8403b801e170c0b581cf0bd6171c102804a804f003c2f585c7039e08147f7800f0b8e073c10285eb0b86167c05b802702a2055c0ac938d1b42367c65e94a70a1224b439c8c58804f003c0e785c7040a17ac2e180272ade00ec9c64027801e073c2f590c5001e073c2e185eb0b8e0814013803b886a512488e402782d626cc013402b818a0304794402786ce08ea00cc0312719001601e803b06d600ac01380050aaa155c20a81490f06576c2e184d90f3e1ea448d892723da21d498285f900ae079400c80592016268c02d800f0e7e124c18786c9121e19b40f3828f13d618ba02dc5ef0201016600786f303ca1e0c09595590d12194c24982fe80af36cc9048c5e800b003c3c184150b86136429581290006001427396af022100f600787c680571704015402780561704013803b8a464872015c5c3082a0dac291800f254e46f430991ac804f003c11a8dbf06361dcc13e8bde803f401c0c590a4803b1e0c180852a802710842e2810a801f015c007816f0056009c2d7802b007a004c0b585530805004e02c802b003e0074365803d002619bc64785a5004d004e00f80590056007401e80270b42043c01e800f00b200ac0098027042a116c030879d001a0aac1a880cf0baa13d42d2805a8027016400f8013007a2d9c0ac85a500f600ea02dc02b021e004c01e8da1010a0a0c02d4061805600f400782a7004d016e01e8d530f6e47a202cc00f13b2007a01dc0131691007e0078093007a067c42c801e804f003c00fc2811485005e2b9825e8027003c0b78013007a003c93e801f001e067c03f80172c4a00f40078017054d007e009803d003e02cc0078594803f003c0cf8017007a05ac01d84028027005c01e800f003e009c1aa8353045a067c0b5805b00262bf401dc03d00c2007429d8160802700f401d8013187231e40ab85a9218d00ee2d2800f2c49009e013802b801e067a013c00f02de005c01e8027005614ec057839700ee33240af81348057005c00782972235009e007816f002e00f401d85cb223d007e00b803d001e007c03f80270126067c015911f007716a42d28e0e8057003c0cf8027007a0d4c0b5806115f9009e00f801d001e067c03f8017007a05bc14b8535054e452a00fc44906aa51ac480871d0b19005e00f803d014e003c00b801f0e7e009c03f819f0e8a00aca829511003e1cfc007819f0e9e1e7417682bd107900ae3ce83dc804f005c3db800f033e01fc8a7800f033e43140c280ec804756ec0b480fb0e21007e00b800f033e008c26e801f004a009c36c803d0f3a01fc3c181e90256) (ReplayFast.packedGroup 6 0x5b9c0319121029a10ac16e807702560af4175813100fa07141d34001844a06cc0aa80012abe08943d0800101c20e4408585050096042c00085e3044a1e840d8841f08ea03841c880c102c2042428285d308b60014158814524860bcc18087d5008a001c4d981a3069601bc06280dd04a60eb443c8aef22862b0c9ae4007800a042c0008145248614141af823a8003042c3d080e1018200fc0088007000201bc0e580ac8003042c060801109ce042411287a1056200140038143060a0c0401f80e1035200040ae944900aa54440e5833d038e01b40e6867b078e188c183819a800f00fc0028023000e25da011c03f2e6900461588005021608943d08161007e030408481bd01c25c441188273007a17ec00881c7036e057ca248075027e0c04182802308aa188c03d402382ea07a44dd83c70cf500460858145000a1e842fd810901c209cc7d8803f037a031c7a280110f06008c03a4011807e01d407c8339235a017c008831b1575001e19c9511010100160858005000e08940309214800b00141588225069a05147d897110462000c023806b027e58dc18681af0e8600a4320921b07ae171407f8a1e800b042c0a28225242a0ac41a68007005a001437780251f6208c432d81af06120c3432081ad0e861dc496a8277038e12242f593ae804b48541b9805c800b0dcc15881570f06011c0858027024e02f40518025000a26ca016c2b1000e089490a8145005a011c030c36700bb02f489540478f063ec40018129061900b6003822505620d340a28367005a37046ca8c6706364824543886e805b0ac40ab80b71fca067c7d897110cb617ac2fe963707b200b2003c047028a0894003805d01e202d4adc85b9036603f202ec047081e001c112814503660dac6048da7172d001e02382b1044a0d340a8814500ce103c003809106d6024c40c8875032601841bd4007808e0514033840f056208941a6805d088a001c048c5bf0b82589c5e9800517a1001e1b58151045e4c6c049892d1022206443a9327032a064c1bd837d29464e1c064811d062a07ec13b830905160b7442081c7012205cc00390ed2abe4582033c0f10166121405a405d80ba03c408280b480bb0524961891b23da1adc1b5937929f208746d940479512042a012d12d0176429a000d5f1044a06dc0b887a101c2019c0ae8179041a070c01f810b008e0094ac881c5035a072400084e72cfe56ec5908781039a0e2c28a825a808f0894ae087a101c205c411281b700ce05740a2847d22ce070c023805d044a06dc4d9951105ae06240d38489223906262e880012e6d05e60e18145044a1e84a9882b1242a0bd40d18adf069656ec0ef8446828b0d3c0f0834f2abe0004285971f028a12e20a6d2cf07b201bc49d407d8fea174c890807d21fe09ac0fe814d108901f603e8178829b09ac3f4889b094a133a03ec07d0cb2270cadc8aae80f321140bc89712b72269a024c1e5033e07540f28049029a01e4001813f0bd6007e00f91ac8093560c0f24033809200cc8128189216907c632d80fb09b210120f3c16b0c4a445415f95112c1642220f2c07903c300fc88e41df88fa0dba026c04d2255030e0618a0483b702ec0c78fca83ab01e40ea41d794463fba0eac1d506ea09549219505222a42f40c195111fc50756aaf807903aa560c8d641d583ae07540ecc13f0005075e0eb8fd92a2207640a29583130107660eb95991fb1075e0c08003027e05147e79511156907560c2818b2101073e2e6803b0ba1018618a811d2c6d00f6030803c839b175c01e4017802e00f2071c0e30079035606a803c8397094401e41ab835600f20e3c9050079070e0e5803c8383121c01e41bd879200f20ddc503007906e6594803c8247048c01e41b789a200f206bc0d7007906d6514803c8367129c01e41b1894600f20d4c28d0079069e445803c802b005401e41a5905a00f20d1c3ff007906869bf803c833b0e2401e4119823200f20cdc3df007906661f9803c832322cc01e417b876e00f20bbc2ad007905c6b27803c82c30e3401e415fa2ea00f20aed0cd0079052e336803c828f19c401e41378e1e00f2089c70d00790436383803c82131bd401e40ef8de600f2070c6cf0079036e366803c81a31b2401e40c7851e00f2061c4b700790306257803c80370adc00d40bdad7e0b1205dc18d2a8902b6b4885fe813b1dcc3bd8012813740d4824903f208218da003c7f9103a001a04bc31d04022472044c4c5007902067d0814680d3237c8bb80c680cb1e043264063aa9a018c040809680c3036c25840578d8613ac0de40498522429a020c0410216103c034804900ae004c1b580692946246c8f6959f260a36740ba8e5080af5c040db892d05b201a2024c36b2946246c8f693052b3e05dc225859f00be2f4c0448c048083010401f810b013a05ac02b90c50bd60182020c03f021605ac02094a3123647b4920840f06d6012418c805780620dd403f404986d64c14677892902ee567c02f81751979010620783d0807f148c08540398216012401f800500722cec0d08b44807f2d2401cd4a30072174c08540398136246c8f680490f3e0dacacf93052e0200fc02b800516562d442e286f7015a2d4c01c84af055a01040328cfd070e04541cd8523238102b648d91ed2e020124002892710ea3a445764039923647b4b80836b2b3e))) (q (ReplayFast.packedGroup 6 0x40400e816b0afa05b412e85eb03cd000600f8001002e0dd44f3401f821600042f5801c802f005c005822d0a0a17ac0008286802f05540708001009205ac08580070ba600742f38015002e10ac0d5819d048e05ec20d8e090bd6178c00f8375049e094c15f8b110ec6043411c881f229a0b7c0158ac7111e228c89288fd03fa127a00fc16d02d615f4245401d801600440b5401ba29e063484a40178a0a0042009c1cf0bd601243d0834302c20004b78850506be08ec92180f529c6012a004c1b9000f001c00885c3013a167c1b587bf125a4c9c04c80110b3e001c2e1809d002a0dac3df89310a5e4d8c2ef85eb0bce1e7c00480d90026029c067801b272e54d406f80b901a203bc0a5808b002e409a00dc0cf013a195400d80ef034a019427980b4803702743df8931112a033c37680b100261024088810f125e22ac05c80512aca16d43be846907da07cc29c81bf2a765014b4e40098022170c00a85e30bbe17ac004808d0fb20392004c0110b3e001c2e1809d002a0dac3df8933102e24c444a93630bc6177c2f585e70dda006c08a809f01d6039c058914322920fb42a392d52b6607ec3c587d3272e45443ff80af028e052c1ec913d08be065c00481948037001c008859f0bc6177c2f587d9003656e404a401b8022167c2f585df0bc6170c04e836b0f7e1f6400d89310a5e00543cf912b2b661e2ca9a9151014a04343f187810afa07b432983010031006e00885e30bbe17ac8a44007802214142f5801514c2013c00380ed016e2fc2003c121002204b453f85050bd61d549e08925101e0074822815123ca00e4003801a803b041cab7905f0031006e008881f06ea04b42f185c3002a04845308a7f14e2034ca368cd700ae2fc2008c523005217f400580290022036c9d781ab267e1384092800102cd004600a8029001600444df81f1001607ac1ba8032802300a4005948f09125c44b5783ab121600540f585d302ca006c1fa80230bf600047d8805900220d142808ae100a646ac0418abf019a18e40fd801f09ee136400e8ab9255d008e00580152d5e00a4b88841507a6196c0f585fb004612ac09c801301ca112c5e8401f8016196c0f5801e805300a426c816f00521054024800b2bb600043c184d9002a10a4042911c805300a400a800b2796090c037806b0abe139a014c0290a465cd2014c00b2daa530c273802900d603ec3cf802d15be077457f8088805b002cb6a80a906ea0d7c09e823a8053005400596d509ce02a4121804c802b07fc0bb801500d64f9200ac177002a03042e285232b324874b2185fe804704d45384017819e02dc05a4011a0fa00d40294003800658aa005c0110016008c09f956f002d008e011810b0a4601d2011c00b021654443fb85f70a79005e085852304625c4414d813a8023002c00b81d90216148c0058017042e004400682a90046105418980278342009611581330082045a011c00d0016085c0088443060a01fa00bc00b021617dc018807480234d8400580111e963bdc0c1817f1d76085c7724011801600440c3818503023b6c10b8eb08023002c774818d031e3b5410b8eaa8017042c005801101520152008c00b021617bc02a400b801655bc08580110bde25da008c00b2ade042c05489768017544401f8940800b0dac53f400383b6556a000c10b00160004002835f028a000c19c8011002e04cc2dc85c11b3a369c62c4017800a000400580030672073c01f91ac8023054c0e7803f045646b2001c00b0002051401f81cf00065444a78814e80070154001813f00e9002e0708001000a051411287a1021600fc003800b0b8617ac2f3801106724f640b280430afe044c077810d1e5e005c0a682dd0046009404d90ff04ce40d2012c1452d260042011d6931f8d0046085800b0bd600fc0089511029d0046085800b0bd600fc02d82b1044a0d2c085800b0bc6179c2f585c3000e00fc2e98155000200141af87a1047605f4129824f05e60c0418291070faa2424883914302fa00440f18455036a0e2c03d957f0c423c9c7e39267207d00468a180cb00e601ac56f80e30b1223dc39e84df13a20b540228f2720824d72005c007007e042c07080010f42002caf785850b0e1384351808b0bb6582403a400b807e5abc003810b00020014158814527b2058c0798011004602fc005973280470d7c11d924302b5004601f800500024f6419c8007028a000c93c813f214a46b40c58fc8800f00fc0858001000a051400394f10bd6000c09f80750672007a003c107007e0004002835f047654e40038055007e001cb578001000a041c1af823b2a72042c158833902c603ccb9b800b8016030c2ff400b860200dc1e3807a800f0004002810706be00fc11d95390216174c0aa80e1028a0894117859f0b86179c2f1800700de01ac06280dd014254c43ea80110672010cb0b80ef021a0b741ec804510e604bc883800b00f1004608387d5005e450c883911103f600449448fef24ce44f2008c1e32719001e08585e30bce167c0008005020e0d7c01f823b2a7200bc2e98155028a08943d0822f15be038c0e1811301de09ac00391430b12441c2b1812f271a0bcc18087d510e601149ae91af00f1001e0aa8107000a0d7c01f823b15be070c07781130f420894071810b0bc6179c2e1859f000254e40a2822f0672058c0b2857d2a9a) (q (ReplayFast.packedGroup 4 0x141400c40058006002c282803b027a0062001c017000e004401f8005001203d4ab78169010e056c00140098012003c4d981590005003e051911c8013000404387f102d208ec07d801a800b58a40008083291e17ec2fe8001024a08c400b803f000e00440028339001205a404781c1235a001c0088024801356ec0b68001020607a412e81d122fe46b48af824c800b005c01f800700220ac400283452a9603ec01940058bfa00040929711002e00fc0038011056205b402c800d0066196c07d8313073a05a401383c5283e46f44c78004800f005c00381cf2b764bb4282803b0bce00042f185eb0012003c07a956f29c6035406884350672115c009400f832256ec976816d000244748a49143023e0cfc1f6800f111e10d406b839108f6538c034910701a204dc89e80e90762454484a890b03fa13f452b400f82da530c07d800f00e2066c06881d280130424976816d0fe25bc484f89b302c2066408c834302460fe415040078a0a00ec2f380170ba600042be857f02ca005400e8155000e178c2f580090856036c07b87f12c76107403580c529864474451888f02da000402c811f067e021404b843711a20b7c11c80e305960be494d802f03de4b8200ec5050bce00040aa82890011005e0b5801d0aea179c00b8b1102aa002200bc0490002) (ReplayFast.packedGroup 2 0x10b0006002c2f58003001614140028001223a04043d08059001a001c0a091111282046c125910703f61fc47f780c90076174c0aa85e30bce450c0eb912b060a1154038806b0156498421580210376074c8a8861117662272003c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40818 : (runProg 6 (evenMask 217) (s40818,get4 s40818 0) p40818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40818 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z6983,(R u1 Z5 1)⟩,⟨(R u68 Z999 68),Z4480,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5285 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2507,(R (R Z5785 u106 106) u127 127),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z206 65),Z3642,(R Z7178 u30 30),(R u65 Z206 65)⟩,⟨(R u32 Z1193 32),Z4624,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2024,Z5388,Z2024,Z2024⟩,⟨(R u53 Z2721 53),(R Z5860 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3835,(R Z7425 u16 16),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),Z5084,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2210,(R Z5574 u124 124),Z2210,Z2210⟩,⟨(R Z2881 u64 64),(R (R Z6310 u16 16) u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4214 u87 87) u106 106),(R Z7649 u30 30),(R u15 Z718 15)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5186 u127 127),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2339,(R (R Z5714 u106 106) u124 124),Z2339,Z2339⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6760 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7027 u46 46),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),Z4520,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1911 117),(R (R Z5304 u87 87) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2600,Z5805,Z2600,Z2600⟩⟩,⟨⟨Z270,Z3707,Z7235,Z270⟩,⟨(R u57 Z1244 57),(R Z4670 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2053,(R Z5412 u124 124),Z2053,Z2053⟩,⟨(R u117 Z2743 117),Z6006,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3876,(R (R Z7451 u16 16) u30 30),(R u15 Z506 15)⟩,⟨(R u32 Z1413 32),Z5132,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2233,Z5659,Z2233,Z2233⟩,⟨(R u128 Z2905 128),(R Z6386 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4242 u87 87) u124 124),(R Z7727 u46 46),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1736,(R Z5206 u87 87),Z1736,Z1736⟩,⟨Z2403,(R Z5731 u127 127),Z2403,Z2403⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6819 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,(R Z7076 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R Z4564 u106 106),Z1103,Z1103⟩,⟨Z1961,Z5336,Z1961,Z1961⟩,⟨Z2646,Z5821,Z2646,Z2646⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3756,(R Z7301 u16 16),(R (R Z332 u79 79) u87 87)⟩,⟨(R Z1311 u30 30),Z4704,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2078,Z5538,Z2078,Z2078⟩,⟨(R u53 Z2760 53),Z6118,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4143,(R Z7474 u16 16),(R u68 Z580 68)⟩,⟨Z1485,(R Z5151 u106 106),Z1485,Z1485⟩,⟨Z2254,Z5676,Z2254,Z2254⟩,⟨(R u121 Z2936 121),(R (R Z6554 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z890,Z4288,(R Z7804 u46 46),Z890⟩,⟨Z1787,(R Z5249 u87 87),Z1787,Z1787⟩,⟨(R u15 Z2421 15),(R (R Z5751 u124 124) u127 127),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3235 u64 64),(R Z6874 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R Z7129 u30 30),(R u68 Z163 68)⟩,⟨Z1127,(R (R Z4588 u106 106) u127 127),Z1127,Z1127⟩,⟨Z1986,Z5369,Z1986,Z1986⟩,⟨Z2675,(R Z5840 u124 124),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z377 68),Z3797,Z7385,(R u68 Z377 68)⟩,⟨Z1336,(R Z4730 u127 127),Z1336,Z1336⟩,⟨(R u121 Z2128 121),(R Z5556 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),(R Z6218 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4175,Z7536,(R u15 Z615 15)⟩,⟨(R u32 Z1555 32),Z5168,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2293 u124 124),Z5696,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z2953 57),Z6666,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4401,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),(R (R Z5267 u87 87) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2484,(R Z5769 u106 106),Z2484,Z2484⟩,⟨Z3339,(R Z6935 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R Z6998 u30 30),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z4496,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5289 u87 87) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5789,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3651,(R (R Z7192 u16 16) u30 30),(R u65 Z213 65)⟩,⟨(R u32 Z1202 32),(R Z4638 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2028,Z5392,Z2028,Z2028⟩,⟨(R u53 Z2726 53),Z5864,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z444,Z3858,(R Z7431 u16 16),Z444⟩,⟨(R u91 Z1388 91),(R Z5105 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2217,(R Z5578 u124 124),Z2217,Z2217⟩,⟨Z2891,(R Z6322 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z722 15),(R Z4222 u87 87),(R Z7674 u46 46),(R u15 Z722 15)⟩,⟨(R u65 Z1694 65),(R (R Z5191 u124 124) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2346,Z5718,Z2346,Z2346⟩,⟨Z3068,(R Z6782 u16 16),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,(R Z7038 u16 16),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z4532,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,(R Z5308 u87 87),Z1919,Z1919⟩,⟨Z2606,Z5809,Z2606,Z2606⟩⟩,⟨⟨(R Z279 u78 78),Z3713,Z7269,(R Z279 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4680,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2059,(R Z5417 u127 127),Z2059,Z2059⟩,⟨(R u117 Z2748 117),Z6030,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3880,(R Z7456 u16 16),(R u91 Z529 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5137 u127 127),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2237,(R Z5663 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2918 57),Z6430,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4250 u87 87) u127 127),(R (R Z7755 u30 30) u46 46),(R u1 Z814 1)⟩,⟨Z1750,(R (R Z5225 u87 87) u106 106),Z1750,Z1750⟩,⟨(R u15 Z2408 15),Z5739,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6835 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3557,(R Z7080 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R Z4571 u106 106),Z1113,Z1113⟩,⟨Z1966,(R Z5353 u106 106),Z1966,Z1966⟩,⟨Z2656,(R Z5825 u124 124),Z2656,Z2656⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R Z7305 u16 16),(R u4 Z340 4)⟩,⟨Z1320,(R Z4712 u124 124),Z1320,Z1320⟩,⟨Z2082,(R Z5542 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2780 117),Z6142,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4153,(R (R Z7479 u16 16) u46 46),(R u68 Z587 68)⟩,⟨Z1497,(R (R Z5156 u106 106) u127 127),Z1497,Z1497⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨(R u121 Z2940 121),Z6590,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z901,Z4295,Z7810,Z901⟩,⟨Z1796,(R (R Z5255 u87 87) u124 124),Z1796,Z1796⟩,⟨Z2438,(R Z5755 u106 106),Z2438,Z2438⟩,⟨(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R Z6897 u46 46),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3613,(R Z7141 u46 46),(R u68 Z167 68)⟩,⟨Z1137,Z4600,Z1137,Z1137⟩,⟨Z2003,(R Z5373 u106 106),Z2003,Z2003⟩,⟨Z2691,(R Z5846 u127 127),Z2691,Z2691⟩⟩,⟨⟨Z387,Z3805,(R Z7393 u46 46),Z387⟩,⟨Z1340,(R Z5061 u87 87),Z1340,Z1340⟩,⟨Z2151,Z5560,Z2151,Z2151⟩,⟨(R u53 Z2818 53),Z6260,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4182,Z7576,(R (R Z647 u78 78) u79 79)⟩,⟨(R u32 Z1562 32),Z5172,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2318 u46 46),Z5700,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z2977 121),(R Z6690 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z966 u87 87),(R Z4409 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1833 4),(R (R Z5271 u87 87) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2489,(R (R Z5773 u106 106) u127 127),Z2489,Z2489⟩,⟨Z3353,(R Z6939 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7004,(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4502 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R (R Z5295 u87 87) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2560,Z5794,Z2560,Z2560⟩⟩,⟨⟨Z228,Z3675,(R Z7196 u16 16),Z228⟩,⟨(R (R Z1229 u87 87) u96 96),Z4650,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2033,Z5397,Z2033,Z2033⟩,⟨(R u53 Z2735 53),(R Z5868 u127 127),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z3862,(R (R Z7440 u16 16) u46 46),Z464⟩,⟨(R u91 Z1392 91),Z5109,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2222,Z5582,Z2222,Z2222⟩,⟨Z2897,(R (R Z6334 u16 16) u46 46),Z2897,Z2897⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R Z4231 u87 87),(R Z7689 u30 30),(R (R u15 Z726 15) u16 16)⟩,⟨Z1706,(R Z5197 u87 87),Z1706,Z1706⟩,⟨Z2382,(R Z5722 u124 124),Z2382,Z2382⟩,⟨(R Z3075 u64 64),(R Z6787 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,(R Z7064 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R Z4543 u124 124),Z1077,Z1077⟩,⟨(R Z1945 u46 46),(R (R Z5312 u87 87) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2610,(R Z5813 u127 127),Z2610,Z2610⟩⟩,⟨⟨(R u15 Z290 15),Z3730,Z7280,(R u15 Z290 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4690 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2065,Z5525,Z2065,Z2065⟩,⟨(R u117 Z2752 117),Z6068,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3884,(R Z7462 u16 16),(R u4 Z548 4)⟩,⟨(R Z1471 u30 30),Z5142,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2241,(R Z5667 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2927 57),(R Z6456 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4259,Z7773,(R u65 Z851 65)⟩,⟨(R Z1763 u106 106),(R Z5229 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2413,Z5743,Z2413,Z2413⟩,⟨(R u128 Z3197 128),(R Z6846 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3566,Z7087,(R u4 Z155 4)⟩,⟨Z1118,(R (R Z4577 u106 106) u124 124),Z1118,Z1118⟩,⟨Z1972,Z5357,Z1972,Z1972⟩,⟨Z2663,(R Z5829 u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z353 4),Z3780,(R Z7349 u46 46),(R u4 Z353 4)⟩,⟨Z1328,(R Z4721 u124 124),Z1328,Z1328⟩,⟨(R u57 Z2091 57),(R Z5547 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2784 117),Z6158,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,Z4162,(R (R Z7484 u16 16) u46 46),Z599⟩,⟨Z1533,Z5160,Z1533,Z1533⟩,⟨Z2267,Z5685,Z2267,Z2267⟩,⟨(R u121 Z2945 121),Z6630,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z911,(R Z4303 u124 124),Z7821,Z911⟩,⟨Z1808,(R Z5259 u87 87),Z1808,Z1808⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5760 u106 106) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3319,Z6910,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3617,Z7150,(R u68 Z171 68)⟩,⟨Z1153,(R Z4609 u124 124),Z1153,Z1153⟩,⟨Z2012,(R Z5378 u106 106),Z2012,Z2012⟩,⟨Z2704,(R (R Z5851 u124 124) u127 127),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z404 1),Z3823,(R Z7408 u16 16),(R u1 Z404 1)⟩,⟨(R u91 Z1372 91),(R Z5066 u87 87),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2160,Z5564,Z2160,Z2160⟩,⟨(R u53 Z2822 53),(R Z6278 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4189 u87 87),(R Z7639 u46 46),(R u14 Z657 14)⟩,⟨(R u15 Z1569 15),Z5178,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2322,(R Z5705 u124 124),Z2322,Z2322⟩,⟨Z2999,(R Z6721 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z978 4),(R Z4418 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5276 u87 87) u106 106) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2493,(R Z5777 u106 106),Z2493,Z2493⟩,⟨Z3373,(R Z6943 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7012 u46 46),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R Z4511 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R (R Z5300 u87 87) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2583,(R Z5801 u127 127),Z2583,Z2583⟩⟩,⟨⟨(R u14 Z243 14),Z3690,(R Z7200 u16 16),(R u14 Z243 14)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4660,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2044,(R Z5407 u127 127),Z2044,Z2044⟩,⟨(R u117 Z2739 117),(R (R Z5872 u124 124) u127 127),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3868,(R (R Z7447 u16 16) u30 30),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1406 32),(R Z5128 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2226,(R Z5586 u127 127),Z2226,Z2226⟩,⟨Z2901,Z6350,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z731 15),(R Z4236 u87 87),(R Z7708 u46 46),(R u15 Z731 15)⟩,⟨Z1723,(R Z5201 u87 87),Z1723,Z1723⟩,⟨(R Z2398 u78 78),Z5726,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6791 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3538,(R Z7071 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4552 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1949 u46 46),Z5332,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2634,Z5817,Z2634,Z2634⟩⟩,⟨⟨Z304,Z3737,(R Z7295 u16 16),Z304⟩,⟨(R u121 Z1280 121),(R Z4697 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z5530,Z2071,Z2071⟩,⟨(R u53 Z2756 53),Z6089,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4122 u87 87),(R Z7466 u16 16),(R u4 Z561 4)⟩,⟨Z1476,(R Z5147 u127 127),Z1476,Z1476⟩,⟨Z2246,(R (R Z5671 u106 106) u127 127),Z2246,Z2246⟩,⟨(R u121 Z2931 121),(R Z6518 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z879,(R Z4274 u106 106),Z7784,Z879⟩,⟨Z1773,(R Z5233 u87 87),Z1773,Z1773⟩,⟨(R u15 Z2417 15),(R Z5747 u124 124),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3209,(R Z6859 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3581,(R Z7114 u46 46),(R u68 Z159 68)⟩,⟨Z1123,(R Z4582 u106 106),Z1123,Z1123⟩,⟨Z1976,Z5365,Z1976,Z1976⟩,⟨Z2668,(R Z5834 u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z367 68),Z3786,Z7367,(R u68 Z367 68)⟩,⟨Z1332,(R (R Z4725 u124 124) u127 127),Z1332,Z1332⟩,⟨(R u121 Z2121 121),Z5552,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z6182,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4168,Z7503,(R u15 (R u14 Z603 14) 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5164 u127 127),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5690 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2949 57),Z6646,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z916,(R Z4312 u127 127),Z7835,Z916⟩,⟨Z1816,(R Z5263 u87 87),Z1816,Z1816⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5765 u106 106) u124 124),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3331,(R Z6922 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3632,(R Z7163 u46 46),(R u1 Z176 1)⟩,⟨(R u32 Z1184 32),Z4615,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2018,Z5382,Z2018,Z2018⟩,⟨Z2715,Z5855,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z422 65),Z3829,(R (R Z7419 u16 16) u46 46),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R Z5070 u87 87) u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2194,Z5568,Z2194,Z2194⟩,⟨(R (R Z2857 u87 87) u127 127),(R Z6294 u16 16),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4206 u87 87),(R Z7645 u30 30),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5182 u127 127),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2330,(R Z5709 u106 106),Z2330,Z2330⟩,⟨(R u57 Z3010 57),Z6740,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4473 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5281 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 Z2497 128),(R Z5781 u106 106),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3413,Z6964,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R Z6988 u46 46),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),Z4488,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5286 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5786 u106 106) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3644,(R Z7184 u46 46),(R u65 Z207 65)⟩,⟨(R u32 Z1196 32),Z4629,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2025,(R Z5389 u127 127),Z2025,Z2025⟩,⟨(R u53 Z2722 53),(R (R Z5861 u124 124) u127 127),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3837,(R Z7426 u16 16),(R u65 Z431 65)⟩,⟨(R u91 Z1385 91),(R Z5085 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2212,Z5575,Z2212,Z2212⟩,⟨(R Z2883 u64 64),(R (R Z6312 u16 16) u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4218 u87 87),(R Z7650 u30 30),(R u15 Z719 15)⟩,⟨(R u1 Z1663 1),(R Z5187 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2342,(R Z5715 u106 106),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6761,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7028,(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z4522,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z5305 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,(R Z5806 u127 127),Z2601,Z2601⟩⟩,⟨⟨(R Z275 u78 78),Z3708,(R Z7244 u46 46),(R Z275 u78 78)⟩,⟨(R u57 Z1253 57),(R Z4672 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2055,(R Z5414 u127 127),Z2055,Z2055⟩,⟨(R u117 Z2744 117),Z6010,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3877,(R Z7453 u16 16),(R Z517 u27 27)⟩,⟨(R Z1418 u27 27),Z5134,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2234,(R Z5660 u124 124),Z2234,Z2234⟩,⟨Z2908,Z6394,Z2908,Z2908⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4243 u87 87) u124 124),(R (R Z7737 u30 30) u46 46),(R (R Z809 u79 79) u96 96)⟩,⟨Z1738,(R (R Z5207 u87 87) u127 127),Z1738,Z1738⟩,⟨Z2404,Z5732,Z2404,Z2404⟩,⟨Z3158,(R Z6825 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3547,(R Z7077 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R Z4566 u106 106),Z1105,Z1105⟩,⟨Z1962,(R Z5337 u124 124),Z1962,Z1962⟩,⟨Z2647,(R Z5822 u127 127),Z2647,Z2647⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3758,(R Z7302 u16 16),(R (R Z333 u79 79) u87 87)⟩,⟨(R Z1313 u30 30),(R Z4705 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2079,(R Z5539 u124 124),Z2079,Z2079⟩,⟨(R u53 Z2761 53),Z6122,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4146,(R (R Z7475 u16 16) u46 46),(R u68 Z581 68)⟩,⟨Z1487,(R Z5153 u106 106),Z1487,Z1487⟩,⟨Z2255,(R Z5677 u124 124),Z2255,Z2255⟩,⟨(R u121 Z2937 121),(R Z6562 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z895,Z4289,Z7806,Z895⟩,⟨Z1788,(R Z5251 u87 87),Z1788,Z1788⟩,⟨Z2428,(R Z5752 u127 127),Z2428,Z2428⟩,⟨Z3237,(R Z6878 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,(R Z7132 u30 30),(R u68 Z164 68)⟩,⟨Z1128,Z4589,Z1128,Z1128⟩,⟨Z1995,(R Z5370 u124 124),Z1995,Z1995⟩,⟨Z2677,(R Z5842 u127 127),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z378 68),Z3799,(R Z7388 u46 46),(R u68 Z378 68)⟩,⟨Z1337,(R Z4732 u127 127),Z1337,Z1337⟩,⟨(R Z2131 u106 106),Z5557,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2809 53),Z6222,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z644,Z4176,(R Z7542 u46 46),Z644⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5169 u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5697 u127 127),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2954 57),(R Z6674 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z942 u27 27),Z4403,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),(R (R Z5268 u87 87) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2486 128),(R Z5770 u106 106),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3341,(R (R Z6936 u16 16) u30 30),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,Z7001,(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),Z4499,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1877 53),(R Z5290 u87 87),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5790,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3671,(R Z7193 u16 16),(R u65 Z214 65)⟩,⟨Z1205,Z4642,Z1205,Z1205⟩,⟨Z2029,Z5393,Z2029,Z2029⟩,⟨(R u53 Z2728 53),(R Z5865 u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z447 14),Z3859,(R (R Z7434 u16 16) u30 30),(R u14 Z447 14)⟩,⟨(R u91 Z1389 91),Z5106,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2219,Z5579,Z2219,Z2219⟩,⟨(R u128 Z2893 128),(R Z6326 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4228 u87 87),(R Z7678 u46 46),(R u15 Z723 15)⟩,⟨(R u65 Z1698 65),(R Z5192 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2347,Z5719,Z2347,Z2347⟩,⟨Z3072,(R (R Z6783 u16 16) u30 30),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R Z7043 u30 30),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z4533,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R (R Z5309 u87 87) u127 127),Z1924,Z1924⟩,⟨Z2607,(R Z5810 u127 127),Z2607,Z2607⟩⟩,⟨⟨(R Z280 u78 78),Z3719,(R Z7274 u46 46),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R Z4681 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,(R Z5522 u106 106),Z2061,Z2061⟩,⟨(R u117 Z2749 117),Z6040,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3881,(R (R Z7457 u16 16) u46 46),(R u91 Z535 91)⟩,⟨Z1447,Z5139,Z1447,Z1447⟩,⟨Z2238,(R Z5664 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2920 57),Z6442,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4252 u87 87) u127 127),(R (R Z7759 u30 30) u46 46),(R u1 Z825 1)⟩,⟨(R Z1760 u106 106),(R Z5226 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2409,(R Z5740 u124 124),Z2409,Z2409⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6843 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3560,Z7084,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z4572 u106 106),Z1114,Z1114⟩,⟨Z1968,Z5354,Z1968,Z1968⟩,⟨Z2658,Z5826,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z341 4),Z3775,(R Z7316 u46 46),(R u4 Z341 4)⟩,⟨Z1325,Z4716,Z1325,Z1325⟩,⟨Z2083,(R Z5543 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2781 117),Z6146,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4154,(R Z7480 u16 16),(R u68 Z589 68)⟩,⟨Z1498,Z5157,Z1498,Z1498⟩,⟨Z2261,Z5681,Z2261,Z2261⟩,⟨(R u121 Z2942 121),Z6592,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z903,Z4298,(R Z7812 u46 46),Z903⟩,⟨Z1802,(R Z5256 u87 87),Z1802,Z1802⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5757 u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R Z6902 u16 16),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3614,Z7143,(R u68 Z168 68)⟩,⟨Z1139,Z4601,Z1139,Z1139⟩,⟨Z2007,(R Z5374 u106 106),Z2007,Z2007⟩,⟨Z2692,(R Z5847 u124 124),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R (R Z7401 u16 16) u30 30),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),(R (R Z5063 u87 87) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2157 u46 46),Z5561,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u53 Z2819 53),Z6266,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4186 u127 127),Z7586,(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5173,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R Z2319 u46 46),(R Z5701 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z2979 121),(R Z6692 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z970,(R Z4410 u124 124),Z970,Z970⟩,⟨(R u4 Z1834 4),(R (R Z5272 u87 87) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u128 Z2490 128),(R Z5774 u106 106),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3355,(R Z6940 u16 16),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7005 u46 46),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z4508,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),(R (R Z5297 u87 87) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2576,(R Z5795 u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u14 Z237 14),Z3677,(R Z7197 u16 16),(R u14 Z237 14)⟩,⟨(R (R Z1230 u87 87) u96 96),Z4652,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2034,(R Z5400 u124 124),Z2034,Z2034⟩,⟨(R u53 Z2736 53),(R Z5869 u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3863,(R Z7441 u16 16),(R Z487 u78 78)⟩,⟨(R u91 Z1393 91),Z5110,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2223,(R Z5583 u127 127),Z2223,Z2223⟩,⟨Z2898,(R (R Z6336 u16 16) u46 46),Z2898,Z2898⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4232 u87 87),(R Z7692 u30 30),(R (R u15 Z728 15) u16 16)⟩,⟨Z1712,(R (R Z5198 u87 87) u106 106),Z1712,Z1712⟩,⟨Z2388,Z5723,Z2388,Z2388⟩,⟨(R Z3078 u64 64),(R Z6788 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3533,(R Z7068 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R Z4544 u124 124),Z1082,Z1082⟩,⟨(R Z1946 u46 46),Z5328,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2611,(R Z5814 u124 124),Z2611,Z2611⟩⟩,⟨⟨(R u15 Z295 15),Z3732,(R Z7283 u46 46),(R u15 Z295 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4692 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2066,Z5527,Z2066,Z2066⟩,⟨Z2753,Z6082,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),Z3885,(R Z7463 u16 16),(R u4 Z554 4)⟩,⟨(R Z1472 u30 30),Z5144,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2242,(R Z5668 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2928 57),(R Z6477 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z859,Z4266,Z7776,Z859⟩,⟨(R Z1764 u106 106),(R Z5230 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u15 Z2414 15),(R Z5744 u124 124),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3198 128),(R Z6852 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3568,(R Z7091 u46 46),(R u4 Z156 4)⟩,⟨Z1119,(R (R Z4578 u106 106) u124 124),Z1119,Z1119⟩,⟨Z1973,Z5359,Z1973,Z1973⟩,⟨Z2665,Z5830,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z361 68),Z3782,(R (R Z7358 u30 30) u46 46),(R u68 Z361 68)⟩,⟨Z1329,(R Z4722 u124 124),Z1329,Z1329⟩,⟨(R u57 Z2093 57),(R (R Z5548 u106 106) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2785 117),Z6162,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4164,(R Z7486 u16 16),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1535,Z5161,Z1535,Z1535⟩,⟨Z2268,(R Z5686 u127 127),Z2268,Z2268⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩,⟨⟨Z913,(R Z4304 u124 124),(R Z7823 u46 46),Z913⟩,⟨Z1813,(R Z5260 u87 87),Z1813,Z1813⟩,⟨Z2454,(R Z5761 u106 106),Z2454,Z2454⟩,⟨Z3321,(R Z6913 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3618,(R Z7154 u46 46),(R u68 Z172 68)⟩,⟨Z1154,(R Z4610 u124 124),Z1154,Z1154⟩,⟨Z2013,(R (R Z5379 u106 106) u124 124),Z2013,Z2013⟩,⟨Z2705,(R Z5852 u127 127),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z415 65),Z3826,(R Z7414 u16 16),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R Z5067 u87 87),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2161 u46 46),(R Z5565 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u117 Z2833 117),(R Z6280 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4190 u87 87),Z7641,(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u15 Z1573 15),Z5179,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2323,(R (R Z5706 u124 124) u127 127),Z2323,Z2323⟩,⟨(R u57 Z3000 57),(R Z6727 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4419 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5277 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2494 128),(R (R Z5778 u106 106) u127 127),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3375,(R Z6944 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7018 u46 46),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),(R Z4512 u127 127),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1905 117),(R Z5301 u87 87),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,Z5802,Z2585,Z2585⟩⟩,⟨⟨(R u14 Z248 14),Z3691,Z7212,(R u14 Z248 14)⟩,⟨(R Z1234 u96 96),(R Z4662 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2046,Z5408,Z2046,Z2046⟩,⟨(R u117 Z2740 117),(R Z5970 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3873,(R (R Z7448 u16 16) u30 30),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 Z1407 32),Z5129,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2228,(R Z5653 u106 106),Z2228,Z2228⟩,⟨(R u128 Z2902 128),Z6354,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4238 u87 87),Z7709,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1729,(R Z5202 u87 87),Z1729,Z1729⟩,⟨(R (R Z2399 u78 78) u106 106),Z5728,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6796 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3539,(R (R Z7072 u16 16) u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4555 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1950 u46 46),Z5333,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2635,Z5818,Z2635,Z2635⟩⟩,⟨⟨Z311,Z3738,(R Z7296 u16 16),Z311⟩,⟨Z1288,(R Z4698 u124 124),Z1288,Z1288⟩,⟨Z2073,(R Z5531 u127 127),Z2073,Z2073⟩,⟨(R u53 Z2757 53),Z6092,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4126,(R Z7468 u16 16),(R u4 Z566 4)⟩,⟨Z1478,(R Z5148 u106 106),Z1478,Z1478⟩,⟨Z2248,Z5672,Z2248,Z2248⟩,⟨(R u121 Z2932 121),(R Z6538 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z882,Z4278,(R Z7787 u46 46),Z882⟩,⟨Z1776,(R (R Z5234 u87 87) u127 127),Z1776,Z1776⟩,⟨Z2418,Z5748,Z2418,Z2418⟩,⟨(R Z3232 u64 64),Z6861,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R Z7118 u30 30),(R u68 Z160 68)⟩,⟨Z1124,(R Z4583 u106 106),Z1124,Z1124⟩,⟨Z1977,Z5366,Z1977,Z1977⟩,⟨Z2670,(R Z5835 u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z371 68),Z3787,(R Z7373 u46 46),(R u68 Z371 68)⟩,⟨Z1333,(R (R Z4726 u124 124) u127 127),Z1333,Z1333⟩,⟨(R u121 Z2123 121),Z5553,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z6200,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z605 14),Z4169,(R Z7508 u46 46),(R u14 Z605 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5165,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2290 u106 106),(R Z5692 u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2950 57),Z6654,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z917,(R Z4382 u106 106),(R Z7837 u46 46),Z917⟩,⟨Z1817,(R Z5264 u87 87),Z1817,Z1817⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5766 u106 106),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3333,(R Z6928 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3633,(R Z7167 u46 46),(R u1 Z180 1)⟩,⟨Z1186,Z4616,Z1186,Z1186⟩,⟨Z2021,Z5383,Z2021,Z2021⟩,⟨(R Z2716 u124 124),(R Z5856 u127 127),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3830,(R Z7420 u16 16),(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),(R (R Z5072 u87 87) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2196,(R Z5569 u124 124),Z2196,Z2196⟩,⟨Z2859,(R Z6298 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z4210 u87 87),(R Z7646 u30 30),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5183,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2332,(R Z5710 u106 106),Z2332,Z2332⟩,⟨(R u57 Z3011 57),(R Z6744 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4474 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z5282 u87 87) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2499 128),(R (R Z5782 u106 106) u127 127),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3417,(R Z6972 u30 30),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3430,(R Z6994 u30 30),(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),Z4491,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5287 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3645,(R Z7190 u16 16),(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),Z4631,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2026,Z5390,Z2026,Z2026⟩,⟨(R u53 Z2724 53),(R Z5862 u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z436,Z3841,(R Z7428 u16 16),Z436⟩,⟨(R u91 Z1386 91),(R Z5087 u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2215,(R Z5576 u127 127),Z2215,Z2215⟩,⟨(R Z2885 u64 64),(R Z6314 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4219 u87 87),(R Z7656 u46 46),(R u15 Z720 15)⟩,⟨(R u65 Z1689 65),(R Z5189 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2344,(R (R Z5716 u106 106) u127 127),Z2344,Z2344⟩,⟨Z3060,(R Z6775 u46 46),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7031 u46 46),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z4524,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R (R Z5306 u87 87) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,Z5807,Z2602,Z2602⟩⟩,⟨⟨(R Z276 u78 78),Z3710,(R (R Z7253 u30 30) u46 46),(R Z276 u78 78)⟩,⟨(R u57 Z1254 57),Z4673,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2056,(R Z5415 u124 124),Z2056,Z2056⟩,⟨(R u117 Z2745 117),(R Z6014 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3878,(R Z7454 u16 16),(R u91 Z522 91)⟩,⟨(R u91 Z1422 91),(R Z5135 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2235,Z5661,Z2235,Z2235⟩,⟨(R u57 Z2914 57),Z6422,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4246 u87 87),(R Z7742 u30 30),(R (R Z810 u78 78) u96 96)⟩,⟨Z1741,(R Z5223 u87 87),Z1741,Z1741⟩,⟨(R u15 Z2405 15),(R Z5735 u124 124),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6829 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R (R Z7078 u16 16) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z4569 u106 106),Z1108,Z1108⟩,⟨Z1963,Z5338,Z1963,Z1963⟩,⟨Z2648,Z5823,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3759,(R (R Z7303 u16 16) u46 46),Z334⟩,⟨(R Z1314 u30 30),(R Z4708 u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2080,Z5540,Z2080,Z2080⟩,⟨(R u53 Z2762 53),Z6134,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4150 u106 106),(R Z7476 u16 16),(R u68 Z583 68)⟩,⟨Z1495,(R (R Z5154 u106 106) u124 124),Z1495,Z1495⟩,⟨Z2256,Z5678,Z2256,Z2256⟩,⟨(R u121 Z2938 121),Z6570,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z897,Z4290,(R Z7808 u46 46),Z897⟩,⟨Z1789,(R Z5252 u87 87),Z1789,Z1789⟩,⟨Z2429,(R Z5753 u106 106),Z2429,Z2429⟩,⟨(R u128 Z3304 128),(R Z6879 u46 46),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3595,(R (R Z7133 u30 30) u46 46),(R u68 Z165 68)⟩,⟨Z1134,Z4592,Z1134,Z1134⟩,⟨Z1998,Z5371,Z1998,Z1998⟩,⟨Z2680,Z5843,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z379 68),Z3801,Z7389,(R u68 Z379 68)⟩,⟨Z1338,(R Z5057 u87 87),Z1338,Z1338⟩,⟨Z2140,(R Z5558 u127 127),Z2140,Z2140⟩,⟨(R u53 Z2810 53),Z6224,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z645,(R Z4177 u124 124),Z7567,Z645⟩,⟨(R u32 Z1557 32),Z5170,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2295,Z5698,Z2295,Z2295⟩,⟨(R u57 Z2955 57),Z6678,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z952 91),Z4406,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),(R (R Z5269 u87 87) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2487,(R (R Z5771 u106 106) u124 124),Z2487,Z2487⟩,⟨Z3351,(R Z6937 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7002,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z4500,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R (R Z5291 u87 87) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5792,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3672,(R Z7194 u16 16),(R u65 Z218 65)⟩,⟨Z1221,Z4644,Z1221,Z1221⟩,⟨Z2030,(R Z5394 u124 124),Z2030,Z2030⟩,⟨(R u53 Z2729 53),(R Z5866 u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3860,(R Z7438 u16 16),(R u14 Z453 14)⟩,⟨(R u91 Z1390 91),Z5107,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2220,(R Z5580 u127 127),Z2220,Z2220⟩,⟨(R u128 Z2894 128),(R Z6329 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4229 u87 87),(R Z7682 u46 46),(R u15 Z724 15)⟩,⟨(R u65 Z1700 65),(R Z5194 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2376,Z5720,Z2376,Z2376⟩,⟨(R Z3073 u64 64),(R Z6784 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3528,(R Z7049 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u87 87),(R Z4541 u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1928,(R (R Z5310 u87 87) u124 124),Z1928,Z1928⟩,⟨Z2608,(R Z5811 u124 124),Z2608,Z2608⟩⟩,⟨⟨Z281,Z3721,Z7275,Z281⟩,⟨(R u121 Z1270 121),(R Z4682 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2062,Z5523,Z2062,Z2062⟩,⟨(R u117 Z2750 117),(R Z6042 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3882,(R Z7458 u16 16),(R Z541 u79 79)⟩,⟨(R Z1469 u30 30),Z5140,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2239,(R Z5665 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2921 57),Z6450,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4257,(R (R Z7763 u30 30) u46 46),(R u65 Z840 65)⟩,⟨Z1761,(R Z5227 u87 87),Z1761,Z1761⟩,⟨(R u15 Z2410 15),Z5741,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6844 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,(R Z7085 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R Z4574 u106 106),Z1115,Z1115⟩,⟨Z1970,Z5355,Z1970,Z1970⟩,⟨Z2660,(R Z5827 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z346 4),Z3776,(R Z7333 u30 30),(R u4 Z346 4)⟩,⟨Z1326,(R Z4718 u127 127),Z1326,Z1326⟩,⟨(R u57 Z2086 57),(R Z5544 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2782 117),Z6150,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4155,(R Z7481 u16 16),(R u68 Z590 68)⟩,⟨Z1499,Z5158,Z1499,Z1499⟩,⟨Z2264,Z5683,Z2264,Z2264⟩,⟨(R u121 Z2943 121),(R Z6614 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z905,(R Z4301 u124 124),Z7818,Z905⟩,⟨Z1803,(R (R Z5257 u87 87) u127 127),Z1803,Z1803⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5758 u106 106) u124 124),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3615,(R Z7148 u46 46),(R u68 Z169 68)⟩,⟨Z1141,Z4604,Z1141,Z1141⟩,⟨Z2008,(R Z5375 u106 106),Z2008,Z2008⟩,⟨Z2693,(R Z5849 u127 127),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),Z3808,(R Z7402 u16 16),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),(R Z5064 u87 87),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2158 u46 46),Z5562,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u53 Z2820 53),Z6270,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4187 u127 127),(R Z7619 u46 46),(R (R Z649 u78 78) u79 79)⟩,⟨(R u15 Z1567 15),(R Z5175 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2320 u46 46),(R Z5702 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2981 121),(R Z6694 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4412 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2491,(R Z5775 u106 106),Z2491,Z2491⟩,⟨Z3357,(R Z6941 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7006,(R u65 Z23 65)⟩,⟨Z1023,(R Z4509 u127 127),Z1023,Z1023⟩,⟨(R u53 Z1891 53),(R Z5298 u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2581,Z5798,Z2581,Z2581⟩⟩,⟨⟨Z238,Z3684,(R (R Z7198 u16 16) u46 46),Z238⟩,⟨(R Z1231 u87 87),Z4653,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2038,(R Z5402 u127 127),Z2038,Z2038⟩,⟨(R u117 Z2737 117),(R (R Z5870 u124 124) u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3864,(R (R Z7444 u16 16) u30 30),(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,Z5111,Z1394,Z1394⟩,⟨Z2224,(R Z5584 u124 124),Z2224,Z2224⟩,⟨(R u128 Z2899 128),(R Z6338 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4234 u87 87),(R (R Z7693 u30 30) u46 46),(R (R u15 Z729 15) u16 16)⟩,⟨Z1717,(R Z5199 u87 87),Z1717,Z1717⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5724 u127 127),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6789 u16 16) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,(R Z7069 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z4547,Z1088,Z1088⟩,⟨Z1947,Z5329,Z1947,Z1947⟩,⟨Z2613,(R (R Z5815 u124 124) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u15 Z296 15),Z3733,(R Z7287 u46 46),(R u15 Z296 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4693,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2067,Z5528,Z2067,Z2067⟩,⟨(R u53 Z2754 53),(R Z6086 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R (R Z7464 u16 16) u46 46),(R u4 Z555 4)⟩,⟨Z1473,(R Z5145 u124 124),Z1473,Z1473⟩,⟨Z2243,(R (R Z5669 u106 106) u124 124),Z2243,Z2243⟩,⟨(R u57 Z2929 57),(R Z6478 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z864,Z4270,Z7779,Z864⟩,⟨Z1765,(R Z5231 u87 87),Z1765,Z1765⟩,⟨Z2415,Z5745,Z2415,Z2415⟩,⟨(R u128 Z3199 128),Z6853,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3569,(R Z7108 u30 30),(R u4 Z157 4)⟩,⟨Z1121,(R (R Z4579 u106 106) u124 124),Z1121,Z1121⟩,⟨Z1974,(R Z5360 u124 124),Z1974,Z1974⟩,⟨Z2666,(R Z5831 u127 127),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z365 68),Z3783,(R Z7360 u30 30),(R u68 Z365 68)⟩,⟨Z1330,(R Z4723 u124 124),Z1330,Z1330⟩,⟨(R u57 Z2095 57),(R Z5549 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),Z6172,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4166,Z7499,(R u15 (R u14 Z601 14) 15)⟩,⟨Z1544,(R Z5162 u124 124),Z1544,Z1544⟩,⟨Z2273,Z5687,Z2273,Z2273⟩,⟨(R u57 Z2947 57),(R Z6638 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z914,Z4306,Z7825,Z914⟩,⟨Z1814,(R Z5261 u87 87),Z1814,Z1814⟩,⟨Z2459,(R Z5762 u106 106),Z2459,Z2459⟩,⟨Z3324,Z6914,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3619,Z7156,(R u68 Z173 68)⟩,⟨Z1155,(R Z4612 u124 124),Z1155,Z1155⟩,⟨Z2014,(R Z5380 u106 106),Z2014,Z2014⟩,⟨(R Z2713 u124 124),Z5853,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3827,(R Z7417 u16 16),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R Z5068 u87 87),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2162 u46 46),Z5566,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 Z2835 117),Z6282,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4191 u87 87),(R Z7643 u30 30),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z5180 u124 124),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2325,(R Z5707 u127 127),Z2325,Z2325⟩,⟨(R u57 Z3001 57),(R Z6733 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4420 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z5278 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,(R Z5779 u106 106),Z2495,Z2495⟩,⟨Z3382,(R Z6955 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7019,(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z4515 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R (R Z5302 u87 87) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2598,Z5803,Z2598,Z2598⟩⟩,⟨⟨Z251,Z3694,Z7224,Z251⟩,⟨Z1235,(R Z4664 u124 124),Z1235,Z1235⟩,⟨Z2050,(R Z5409 u124 124),Z2050,Z2050⟩,⟨(R u117 Z2741 117),(R Z5990 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3874,(R (R (R Z7449 u16 16) u30 30) u46 46),Z493⟩,⟨Z1409,Z5130,Z1409,Z1409⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u128 Z2903 128),Z6358,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4240 u87 87),(R Z7719 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨Z1734,(R Z5204 u87 87),Z1734,Z1734⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5729 u124 124),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6798,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z7073 u16 16),Z88⟩,⟨(R Z1101 u30 30),(R Z4556 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1954,Z5334,Z1954,Z1954⟩,⟨Z2639,Z5819,Z2639,Z2639⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3739,(R (R Z7297 u16 16) u30 30),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R Z4699 u124 124),Z1302,Z1302⟩,⟨Z2076,Z5534,Z2076,Z2076⟩,⟨(R u53 Z2758 53),Z6094,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4134,(R (R Z7470 u16 16) u46 46),(R u68 Z574 68)⟩,⟨Z1479,(R Z5149 u106 106),Z1479,Z1479⟩,⟨Z2250,Z5673,Z2250,Z2250⟩,⟨(R u121 Z2933 121),(R Z6549 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z885,Z4282,(R Z7791 u46 46),Z885⟩,⟨Z1779,(R Z5247 u87 87),Z1779,Z1779⟩,⟨(R u15 Z2419 15),(R Z5749 u127 127),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3233 u64 64),(R Z6865 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,Z7119,(R u68 Z161 68)⟩,⟨Z1125,(R Z4584 u106 106),Z1125,Z1125⟩,⟨Z1982,Z5367,Z1982,Z1982⟩,⟨Z2671,(R (R Z5836 u124 124) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z372 68),Z3789,(R Z7379 u46 46),(R u68 Z372 68)⟩,⟨Z1334,(R (R Z4727 u124 124) u127 127),Z1334,Z1334⟩,⟨(R u121 Z2125 121),Z5554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z6206,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z607 14),Z4173,(R Z7518 u46 46),(R u14 Z607 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5166,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5694,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2951 57),(R Z6658 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z924,Z4396,(R Z7843 u46 46),Z924⟩,⟨Z1818,(R (R Z5265 u87 87) u124 124),Z1818,Z1818⟩,⟨Z2481,(R (R Z5767 u106 106) u127 127),Z2481,Z2481⟩,⟨Z3335,(R Z6933 u16 16),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3637,(R Z7168 u46 46),(R u1 Z186 1)⟩,⟨(R u32 Z1190 32),(R Z4620 u127 127),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2022,Z5386,Z2022,Z2022⟩,⟨(R Z2717 u124 124),(R Z5857 u124 124),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3832,(R Z7421 u16 16),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),Z5081,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2198,(R Z5571 u127 127),Z2198,Z2198⟩,⟨Z2878,(R Z6302 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z716 15),(R Z4211 u87 87),(R Z7647 u30 30),(R u15 Z716 15)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5184 u124 124),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2334,(R Z5711 u106 106),Z2334,Z2334⟩,⟨(R u57 Z3013 57),(R Z6749 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4475 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5283 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2500 128),(R (R Z5783 u106 106) u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3420,Z6976,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R (R Z6997 u30 30) u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z4493,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5288 u87 87),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5788 u106 106) u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3647,(R Z7191 u16 16),(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),(R Z4637 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2027,Z5391,Z2027,Z2027⟩,⟨(R u53 Z2725 53),(R Z5863 u124 124),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,Z3854,(R (R Z7430 u16 16) u46 46),Z440⟩,⟨(R u91 Z1387 91),Z5104,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2216,Z5577,Z2216,Z2216⟩,⟨(R u128 Z2890 128),(R Z6318 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4220 u87 87),(R Z7663 u46 46),(R u15 Z721 15)⟩,⟨(R u65 Z1692 65),(R Z5190 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2345,Z5717,Z2345,Z2345⟩,⟨Z3062,(R Z6781 u16 16),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7032 u46 46),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z4528,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R (R Z5307 u87 87) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2604,(R Z5808 u124 124),Z2604,Z2604⟩⟩,⟨⟨Z277,Z3712,(R Z7261 u46 46),Z277⟩,⟨(R Z1256 u27 27),Z4679,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2058,(R (R Z5416 u124 124) u127 127),Z2058,Z2058⟩,⟨(R u117 Z2747 117),Z6018,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z523,Z3879,(R Z7455 u16 16),Z523⟩,⟨(R u91 Z1423 91),Z5136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2236,(R Z5662 u127 127),Z2236,Z2236⟩,⟨(R u57 Z2917 57),Z6426,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z811,(R (R Z4249 u87 87) u127 127),(R (R Z7744 u30 30) u46 46),Z811⟩,⟨Z1744,(R Z5224 u87 87),Z1744,Z1744⟩,⟨Z2407,(R Z5737 u127 127),Z2407,Z2407⟩,⟨(R (R Z3180 u30 30) u64 64),Z6831,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3555,(R Z7079 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R Z4570 u106 106),Z1110,Z1110⟩,⟨Z1965,(R Z5339 u127 127),Z1965,Z1965⟩,⟨Z2649,Z5824,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3762,(R Z7304 u16 16),(R u4 Z335 4)⟩,⟨Z1316,(R Z4710 u124 124),Z1316,Z1316⟩,⟨Z2081,(R Z5541 u127 127),Z2081,Z2081⟩,⟨(R u53 Z2763 53),Z6138,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4151 u106 106),(R Z7477 u16 16),(R u68 Z586 68)⟩,⟨Z1496,(R Z5155 u106 106),Z1496,Z1496⟩,⟨Z2258,(R Z5679 u127 127),Z2258,Z2258⟩,⟨(R u121 Z2939 121),Z6582,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z899,Z4293,Z7809,Z899⟩,⟨Z1790,(R Z5253 u87 87),Z1790,Z1790⟩,⟨Z2432,(R Z5754 u106 106),Z2432,Z2432⟩,⟨(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R Z6886 u16 16),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,(R Z7134 u30 30),(R u68 Z166 68)⟩,⟨Z1135,Z4596,Z1135,Z1135⟩,⟨Z2001,(R Z5372 u127 127),Z2001,Z2001⟩,⟨Z2681,(R Z5844 u124 124),Z2681,Z2681⟩⟩,⟨⟨Z384,Z3803,(R Z7392 u46 46),Z384⟩,⟨Z1339,(R Z5059 u87 87),Z1339,Z1339⟩,⟨Z2150,Z5559,Z2150,Z2150⟩,⟨(R u53 Z2817 53),(R Z6234 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4178 u124 124),(R Z7568 u30 30),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5171 u127 127),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R Z2316 u46 46),(R Z5699 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z2956 57),Z6682,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4408,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),(R (R Z5270 u87 87) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2488 128),(R Z5772 u106 106),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3352,(R Z6938 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7003,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z4501 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),(R Z5292 u87 87),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5793 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3674,(R Z7195 u16 16),(R u65 Z219 65)⟩,⟨Z1224,(R Z4648 u127 127),Z1224,Z1224⟩,⟨Z2032,(R Z5396 u127 127),Z2032,Z2032⟩,⟨(R u53 Z2732 53),(R (R Z5867 u124 124) u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3861,(R Z7439 u16 16),(R u14 Z459 14)⟩,⟨(R u91 Z1391 91),Z5108,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2221,(R Z5581 u124 124),Z2221,Z2221⟩,⟨(R u128 Z2896 128),(R Z6330 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4230 u87 87),(R Z7683 u46 46),(R u15 Z725 15)⟩,⟨(R u65 Z1703 65),(R Z5196 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2377,Z5721,Z2377,Z2377⟩,⟨(R Z3074 u64 64),(R Z6785 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3530,(R Z7053 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z4542 u124 124),Z1076,Z1076⟩,⟨Z1937,(R (R (R Z5311 u87 87) u124 124) u127 127),Z1937,Z1937⟩,⟨Z2609,Z5812,Z2609,Z2609⟩⟩,⟨⟨(R u15 Z289 15),Z3729,(R Z7279 u46 46),(R u15 Z289 15)⟩,⟨(R u121 Z1271 121),(R Z4689 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,Z5524,Z2064,Z2064⟩,⟨(R u117 Z2751 117),Z6050,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,Z3883,(R Z7459 u16 16),Z546⟩,⟨(R Z1470 u30 30),Z5141,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2240,(R Z5666 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2922 57),(R Z6454 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4258,(R Z7772 u46 46),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R Z5228 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u15 Z2411 15),(R Z5742 u127 127),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3196 128),(R Z6845 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3564,Z7086,(R u4 Z152 4)⟩,⟨Z1116,(R Z4576 u106 106),Z1116,Z1116⟩,⟨Z1971,Z5356,Z1971,Z1971⟩,⟨Z2661,Z5828,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z347 4),Z3778,(R Z7339 u46 46),(R u4 Z347 4)⟩,⟨Z1327,(R Z4720 u127 127),Z1327,Z1327⟩,⟨(R u57 Z2089 57),(R Z5546 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2783 117),(R Z6154 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4158,(R (R Z7483 u16 16) u46 46),(R u68 Z592 68)⟩,⟨Z1531,Z5159,Z1531,Z1531⟩,⟨Z2266,(R Z5684 u124 124),Z2266,Z2266⟩,⟨(R u121 Z2944 121),Z6622,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z908,(R Z4302 u124 124),(R Z7819 u46 46),Z908⟩,⟨Z1805,(R (R Z5258 u87 87) u106 106),Z1805,Z1805⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5759 u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3318,(R Z6907 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3616,Z7149,(R u68 Z170 68)⟩,⟨Z1151,Z4608,Z1151,Z1151⟩,⟨Z2010,(R Z5376 u106 106),Z2010,Z2010⟩,⟨Z2699,(R Z5850 u124 124),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z398 1),Z3809,(R (R Z7407 u16 16) u46 46),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),(R Z5065 u87 87),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2159 u46 46),(R Z5563 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u53 Z2821 53),Z6274,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4188 u127 127),(R Z7633 u30 30),(R Z651 u79 79)⟩,⟨Z1568,(R Z5177 u127 127),Z1568,Z1568⟩,⟨Z2321,(R Z5704 u127 127),Z2321,Z2321⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6716 u16 16),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z976 4),Z4414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R (R Z5275 u87 87) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 Z2492 128),(R (R Z5776 u106 106) u124 124),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3359,(R (R Z6942 u16 16) u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7007,(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R Z4510 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R Z5299 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2582,(R Z5799 u124 124),Z2582,Z2582⟩⟩,⟨⟨(R u14 Z242 14),Z3689,(R Z7199 u16 16),(R u14 Z242 14)⟩,⟨(R (R Z1232 u87 87) u96 96),Z4656,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2040,(R Z5405 u124 124),Z2040,Z2040⟩,⟨(R u117 Z2738 117),(R Z5871 u127 127),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3866,(R (R Z7445 u16 16) u30 30),(R Z490 u106 106)⟩,⟨(R u32 Z1405 32),(R Z5114 u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2225,(R (R Z5585 u124 124) u127 127),Z2225,Z2225⟩,⟨(R u128 Z2900 128),(R Z6342 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4235 u87 87),(R Z7701 u46 46),(R (R u15 Z730 15) u16 16)⟩,⟨Z1720,(R Z5200 u87 87),Z1720,Z1720⟩,⟨(R (R Z2397 u78 78) u106 106),Z5725,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6790 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3536,(R Z7070 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1097 u30 30),Z4548,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1948 u46 46),Z5331,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2623,(R Z5816 u127 127),Z2623,Z2623⟩⟩,⟨⟨(R u15 Z301 15),Z3735,Z7290,(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),Z4694,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,(R Z5529 u124 124),Z2070,Z2070⟩,⟨(R u53 Z2755 53),(R Z6088 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3970 u127 127),(R Z7465 u16 16),(R u4 Z560 4)⟩,⟨Z1475,Z5146,Z1475,Z1475⟩,⟨Z2245,(R Z5670 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2930 121),Z6486,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z871,Z4272,(R Z7783 u46 46),Z871⟩,⟨Z1770,(R (R Z5232 u87 87) u124 124),Z1770,Z1770⟩,⟨(R u15 Z2416 15),(R Z5746 u127 127),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 Z3200 128),Z6858,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,Z7112,(R u4 Z158 4)⟩,⟨Z1122,(R Z4581 u106 106),Z1122,Z1122⟩,⟨Z1975,(R Z5362 u127 127),Z1975,Z1975⟩,⟨Z2667,(R Z5832 u124 124),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z366 68),Z3784,(R Z7366 u46 46),(R u68 Z366 68)⟩,⟨Z1331,(R Z4724 u124 124),Z1331,Z1331⟩,⟨(R u57 Z2100 57),(R (R Z5550 u106 106) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2787 117),(R Z6174 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4167,(R Z7502 u30 30),(R u15 (R u14 Z602 14) 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5163,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2275,Z5688,Z2275,Z2275⟩,⟨(R u57 Z2948 57),Z6642,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z915,(R Z4310 u127 127),(R Z7827 u46 46),Z915⟩,⟨Z1815,(R Z5262 u87 87),Z1815,Z1815⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5764 u106 106),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3325,(R Z6917 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3620,(R Z7159 u46 46),(R u68 Z174 68)⟩,⟨Z1182,Z4613,Z1182,Z1182⟩,⟨Z2016,(R (R Z5381 u106 106) u127 127),Z2016,Z2016⟩,⟨(R Z2714 u124 124),(R Z5854 u124 124),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3828,(R Z7418 u16 16),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R Z5069 u87 87),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2189,Z5567,Z2189,Z2189⟩,⟨(R u117 Z2844 117),Z6284,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z4198 u87 87),(R Z7644 u30 30),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1611 32),Z5181,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2328,(R Z5708 u106 106),Z2328,Z2328⟩,⟨(R u57 Z3002 57),(R Z6738 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z984 4),Z4472,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5279 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2496 128),(R (R Z5780 u106 106) u124 124),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3412,(R Z6961 u30 30),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7023 u46 46),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R Z4516 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1909 117),(R Z5303 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2599,(R Z5804 u124 124),Z2599,Z2599⟩⟩,⟨⟨Z264,Z3696,(R Z7228 u30 30),Z264⟩,⟨(R u57 Z1242 57),Z4668,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z5411 u127 127),Z2052,Z2052⟩,⟨(R u117 Z2742 117),Z6002,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3875,(R (R Z7450 u16 16) u30 30),(R u15 Z500 15)⟩,⟨(R u32 Z1412 32),Z5131,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2232,Z5656,Z2232,Z2232⟩,⟨Z2904,Z6382,Z2904,Z2904⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4241 u87 87) u124 124),(R Z7723 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1735,(R (R Z5205 u87 87) u124 124),Z1735,Z1735⟩,⟨Z2401,Z5730,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6814 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3543,(R Z7075 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1102 u30 30),(R Z4562 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1959,Z5335,Z1959,Z1959⟩,⟨Z2645,(R Z5820 u124 124),Z2645,Z2645⟩⟩,⟨⟨(R Z329 u79 79),Z3741,(R Z7298 u16 16),(R Z329 u79 79)⟩,⟨(R Z1310 u30 30),Z4701,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2077,Z5537,Z2077,Z2077⟩,⟨(R u53 Z2759 53),(R Z6110 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4142,(R Z7471 u16 16),(R u68 Z577 68)⟩,⟨Z1481,(R Z5150 u106 106),Z1481,Z1481⟩,⟨Z2253,Z5674,Z2253,Z2253⟩,⟨(R u121 Z2934 121),(R Z6550 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z888,Z4286,Z7803,Z888⟩,⟨Z1782,(R (R Z5248 u87 87) u106 106),Z1782,Z1782⟩,⟨(R u15 Z2420 15),(R Z5750 u124 124),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3234 u64 64),(R Z6870 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R Z7124 u46 46),(R u68 Z162 68)⟩,⟨Z1126,(R (R Z4586 u106 106) u127 127),Z1126,Z1126⟩,⟨Z1984,Z5368,Z1984,Z1984⟩,⟨Z2674,(R Z5837 u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z373 68),Z3795,(R Z7384 u46 46),(R u68 Z373 68)⟩,⟨Z1335,(R (R Z4728 u124 124) u127 127),Z1335,Z1335⟩,⟨(R u121 Z2126 121),Z5555,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),Z6214,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4174,(R (R Z7527 u30 30) u46 46),(R u14 Z609 14)⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5695 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2952 57),Z6662,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z930,Z4398,(R Z7844 u46 46),Z930⟩,⟨(R u4 Z1822 4),(R Z5266 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2483 128),(R Z5768 u106 106),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3337,(R Z6934 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3641,(R Z7173 u16 16),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),Z4622,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2023,(R Z5387 u124 124),Z2023,Z2023⟩,⟨(R Z2718 u124 124),(R Z5859 u127 127),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,(R (R Z7424 u16 16) u30 30),(R u65 Z428 65)⟩,⟨(R u91 Z1381 91),Z5082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z5572,Z2207,Z2207⟩,⟨(R Z2880 u64 64),(R Z6306 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4212 u87 87),(R (R Z7648 u30 30) u46 46),(R u15 Z717 15)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5185,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2336,(R Z5713 u106 106),Z2336,Z2336⟩,⟨(R u121 Z3039 121),(R Z6754 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4476 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z5284 u87 87) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2502,(R Z5784 u106 106),Z2502,Z2502⟩,⟨Z3422,(R Z6978 u46 46),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40818 ok40818)
