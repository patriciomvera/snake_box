import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 990906278371524646) (lf 90117)) (node (lf 30239724216359) (lf 1026943867054456839) (lf 30239724216359) (lf 30239724216359)) (node (lf 1794251) (lf 8043744285419708792884) (lf 1794251) (lf 1794251)) (node (lf 66527500738601) (lf 1022413883442593828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646725) (lf 3359103) (lf 118760544075846) (lf 1646725)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 8855401027962940342330) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958063) (lf 1022431477910601798) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 1116987274514333740) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608782356) (lf 131956697071716) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 53332287332425) (lf 1117019159478976596) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437720) (lf 82472901722126) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14698373275) (lf 981886982274367546) (lf 14698373275) (lf 14698373275)) (node (lf 1556640) (lf 810743596075876398) (lf 1556640) (lf 1556640)) (node (lf 53332690018385) (lf 1022407284896333838) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 14765178902) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3490139) (lf 999920075367235632) (lf 1138823)) (node (lf 7046766631) (lf 1080989263955099748) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 9371972909123995729972) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164704931299370) (lf 1022425978204897318) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476770955) (lf 442375) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 16643981366) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1008918473160163404) (lf 14430134419) (lf 14430134419)) (node (lf 132506990543024) (lf 14496325720) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1220629) (lf 1080959577006932014) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 6862999537914772619308) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930377) (lf 9150621006130030886998) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826438225983) (lf 118756785979406) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120957017735316) (lf 1080976069681348684) (lf 120957017735316) (lf 120957017735316)) (node (lf 97926090784102505085681668) (lf 8855355985369596788782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 124804502355988) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 7969741125347505913888) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3228009) (lf 14898937912) (lf 1155205)) (node (lf 11611234467) (lf 1144050653720461432) (lf 11611234467) (lf 11611234467)) (node (lf 16040730823) (lf 1008923970718318646) (lf 16040730823) (lf 16040730823)) (node (lf 7584194661) (lf 124806381764656) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552835723) (lf 15033475168) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 125358016593996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 963853893275631750) (lf 1026919680013271092) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 8043699245025388494892) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 8855464099248444571744) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260675) (lf 96766955749396) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 136347495596039) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 1022439171270885398) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 7969741127546529169444) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598023) (lf 3473779) (lf 120959030591550) (lf 598023)) (node (lf 90673421238059478307651620) (lf 11677384750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 1117019159478976566) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 14764761148) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 17046757502) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1080981565829988436) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 999876089398886412) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 117656670355510) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9371909854331165917228) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 1022407284762116108) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 738672806287671318) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 1117010364392734806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 7896044232040197341236) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 124805307629600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3350935) (lf 14765293604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 972868785957175334) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1080987064797626464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 8265123228703135580212) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 1022425978070679588) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646745) (lf 3473791) (lf 14765654096) (lf 1646745)) (node (lf 26941189316623) (lf 131953475846196) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 9150566947541339553850) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 124807858159686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 810743599498428462) (lf 5570207763) (lf 5570207763)) (node (lf 99517749035156) (lf 136354877866086) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426865689) (lf 8265123247394833252438) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712122584) (lf 87970459942926) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805797013) (lf 1035930177802911802) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 8486313017503677579310) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 124804099702798) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244321) (lf 91269800181786) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3440993) (lf 114354578489400) (lf 1204363)) (node (lf 3825606697) (lf 1144039658604183652) (lf 3825606697) (lf 3825606697)) (node (lf 121509793800333) (lf 9150666023434607001652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941707) (lf 124805710676006) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 12482723847) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 117660227125306) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 1144026463994544204) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 1859804) (lf 811091) (lf 811091))) (node (node (lf 10182981059645284720644) (lf 1116988374160179246) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855654) (lf 8855247897879028072492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 8486511200076538052698) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1720444884026638398) (lf 5903633724897170210836) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1318945) (lf 117656670355540) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1026916379263664174) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976446263456) (lf 124804502716436) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408175) (lf 10737877024) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3359083) (lf 13288128572) (lf 1105927)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 16040730767) (lf 1144031961552699446) (lf 16040730767) (lf 16040730767)) (node (lf 893029) (lf 124807320944696) (lf 893029) (lf 893029))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 139651667968076) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907479) (lf 8486529206778466173004) (lf 65427317907479) (lf 65427317907479)) (node (lf 1728691) (lf 87970325725196) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1080962875676033076) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115739) (lf 9371864818334892130348) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 9150666047623862812768) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 9932570644) (lf 3178761) (lf 3178761))) (node (node (lf 87650737709102135901454371) (lf 981902375437156438) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503909063) (lf 9150611976940543574062) (lf 15503909063) (lf 15503909063)) (node (lf 134705543946405) (lf 1022405086678351898) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277113) (lf 96768029491236) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3408249) (lf 7674737355146901635140) (lf 598033)) (node (lf 97318390292621) (lf 117659421818926) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632368042000) (lf 1144050653250650166) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523735143) (lf 1859644) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 837764097616855084) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 123159932829786) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 1026940568519524436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 9395732492) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711134356) (lf 125353251864630) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 8855419034664868462636) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 124803965485068) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 96767089967126) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436579) (lf 1008926172358901850) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 918833285667848244) (lf 14027399365) (lf 14027399365)) (node (lf 1108012517094375590) (lf 1022424878290599968) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260741) (lf 96768163708966) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 11140923430) (lf 548875)) (node (lf 8486285992611741450374) (lf 1144037459580928096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 9371927873127721943092) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 1022439172210409508) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 8926167047) (lf 14496366680) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 13690830902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 8855446063959214129210) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 1022439175163199568) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 95666437783598) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 139654620758136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103972048106303450790821912) (lf 9371927891819419615318) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 96766553096206) (lf 2056379) (lf 2056379))) (node (node (lf 14832328853) (lf 112159112200268) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 1026916379263418414) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 124809334865934) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506467) (lf 104463939911706) (lf 3506467) (lf 3506467)))) (node (node (node (lf 1597587) (lf 3391845) (lf 120959432949816) (lf 1597587)) (node (lf 11879653543) (lf 1117019160351539302) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 1116994970222805046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 124806381371440) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 1089620) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 126456320278586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531272257522515988) (lf 8486466156383682871372) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023669) (lf 1859688) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1026915279751790636) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678942) (lf 720657307998093332) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 158336117121040) (lf 123154362794068) (lf 158336117121040) (lf 158336117121040)) (node (lf 1026932878448541828) (lf 8265105211006091182126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 1022413882503069718) (lf 843875) (lf 843875)) (node (lf 3211569) (lf 107762877497376) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3285391) (lf 14898937916) (lf 581639)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 16040845455) (lf 1144034160575987766) (lf 16040845455) (lf 16040845455)) (node (lf 892973) (lf 124809065988152) (lf 892973) (lf 892973))) (node (node (lf 1215997189231337478) (lf 16107233392) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 16174686383) (lf 15301640276) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 8855473095452583051340) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547829) (lf 747674507984289804) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 1144013269854748677) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 1026915279752036396) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 9372063007504822370404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 114359142055956) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1026938369496236039) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 9371981913024715604014) (lf 5436416071) (lf 5436416071)) (node (lf 1099004218327990436) (lf 1022431474957811738) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391803) (lf 11006312484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3219847) (lf 936856481612562500) (lf 1106053)) (node (lf 130304007577741) (lf 126455514972206) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 9371864826031473524794) (lf 14027432137) (lf 14027432137)) (node (lf 17114734831) (lf 120959030550590) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 981879285692973100) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1026943867054456916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 107761535320076) (lf 16577781975) (lf 16577781975))) (node (node (lf 1270046982567772170) (lf 131950321729590) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216672815) (lf 9371954890327439704108) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 1022439170599796748) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326229) (lf 990896381692985366) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 1035947770123173978) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 8855355988668131672116) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 120957017284640) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260743) (lf 972868784883204134) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 107763951239216) (lf 1138821)) (node (lf 1384489) (lf 1035953267681312868) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 9371954894725486215220) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 1022413883576811558) (lf 909387) (lf 909387))) (node (node (lf 2885902347) (lf 12080685108) (lf 2885902347) (lf 2885902347)) (node (lf 105015240155303) (lf 15033172022) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586627) (lf 9371972912422530613306) (lf 6107586627) (lf 6107586627)) (node (lf 132507124990128) (lf 120960775381080) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 1008901982968873006) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 8486285994806401679404) (lf 31339772796951) (lf 31339772796951)) (node (lf 136904298930391) (lf 9371954913417183887446) (lf 136904298930391) (lf 136904298930391)) (node (lf 25502253116) (lf 107761669537806) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832377997) (lf 1008918475643289676) (lf 14832377997) (lf 14832377997)) (node (lf 46734412128323) (lf 9371783754641110941742) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 1022405086275698708) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 10335617050) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3359079) (lf 120960775290936) (lf 106501)) (node (lf 3959791659) (lf 1144040757645852679) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 117653516222518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 1022431476434206768) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 14362001415) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 13690896460) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 8412697194487219961932) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 963869285229969460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 9150422824656682041388) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558297154224275530) (lf 9371981937213971415130) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 9408965512754617893054) (lf 7674584206371291693076) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100813465) (lf 126452897726548) (lf 15100813465) (lf 15100813465)) (node (lf 12027736542807803314182) (lf 9150566940944269787182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892579) (lf 1022431474689376278) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 14765260832) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3482023) (lf 114361960628286) (lf 1630343)) (node (lf 33538393350181) (lf 131952938975276) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159822) (lf 1144037459110920246) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676941) (lf 104460248924220) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 16644104312) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 17046683732) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 9372026965513663807564) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 7231916387398939181068) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 102263507337270) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 8265105209906579554348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 1022398488668962828) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 84672461881366) (lf 3260685) (lf 3260685))) (node (node (lf 24741763391523) (lf 1035945571099918422) (lf 24741763391523) (lf 24741763391523)) (node (lf 5973286981) (lf 1008905279020384308) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 16845586458) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195197) (lf 990906278237306916) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1646727) (lf 3441021) (lf 990906280519008326) (lf 1646727)) (node (lf 8707655931444491223180) (lf 12080037940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948553) (lf 1116994970223018042) (lf 16174948553) (lf 16174948553)) (node (lf 1958119) (lf 1022425980218163268) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 1026915281966759980) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 131956428636256) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106603593) (lf 1035953265466703956) (lf 48934106603593) (lf 48934106603593)) (node (lf 66527500640313) (lf 14765096972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 139647037456438) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866543) (lf 9372026947921477763116) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587355) (lf 16845471756) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 108861718052886) (lf 3277079) (lf 3277079))) (node (node (lf 8412526040113556504708) (lf 1117012563415990362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980291) (lf 1008905279020630068) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 10738229280) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490125) (lf 7969876236634862157862) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 114360350015526) (lf 155653)) (node (lf 56628540153895) (lf 1026943869403299936) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663115) (lf 8265105214304626065460) (lf 1663115) (lf 1663115)) (node (lf 66528037642313) (lf 124805576065060) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1253521) (lf 3383707) (lf 14765572166) (lf 1253521)) (node (lf 26941189349415) (lf 119858847760436) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579145) (lf 9150548933142830039098) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1022435875957178438) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 1543675923) (lf 1543675923)) (node (lf 11363464594523139899412) (lf 136354743648356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 66526963769429) (lf 1144040757645852756) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712122612) (lf 84671925010446) (lf 16712122612) (lf 16712122612))) (node (node (lf 120409073868947) (lf 1008908580038639674) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752126112) (lf 8043591159733843034158) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018337) (lf 1022408384407977998) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 10067181590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3318163) (lf 14765391920) (lf 1204359)) (node (lf 3288670245) (lf 1117018060839911524) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 8855473082258443518004) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 1022431475763118118) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 1105974) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 17046683702) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 1026932871938080844) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 15235481688) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 1116988373152940037) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 810742496564248620) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930329) (lf 9150666042126304673878) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884563640414) (lf 14765113358) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120957017735308) (lf 1117004866700378188) (lf 120957017735308) (lf 120957017735308)) (node (lf 97926681079912863791333380) (lf 9150503890549486485550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 1022431474555158548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375405) (lf 91270202834976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3260777) (lf 852024) (lf 1220741)) (node (lf 12550774955) (lf 95669054717996) (lf 12550774955) (lf 12550774955)) (node (lf 14027382927) (lf 1035945568885194806) (lf 14027382927) (lf 14027382927)) (node (lf 925805) (lf 11811971120) (lf 925805) (lf 925805))) (node (node (lf 11611021453) (lf 15033491552) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 126457528238156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641470535) (lf 8486511192379956658252) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 8191029985643268849676) (lf 2056371) (lf 2056371))) (node (node (lf 117657945956486) (lf 1026919677798285319) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638710399027) (lf 8265060173910305767468) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610379350219) (lf 9371972933313251541088) (lf 122610379350219) (lf 122610379350219)) (node (lf 3416479) (lf 936830091722686484) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 136348502523988) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 9371954891426951331886) (lf 14430036163) (lf 14430036163)) (node (lf 13134568226422340206660) (lf 124804636934166) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178809) (lf 91270471270436) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335877) (lf 3506547) (lf 14765506622) (lf 335877)) (node (lf 90673421184014633310388236) (lf 102266258800686) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750395921) (lf 1144040757645852726) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211047) (lf 15235514428) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 783720902088310828) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1117010363385823316) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 76972793724940) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 119855693643830) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 8265123224305089069100) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701915) (lf 1022408384273760268) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 90170020102166) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414894044227608580) (lf 1144031962022789206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512069) (lf 8264979113515059462196) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846534) (lf 87967574491168) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3547567) (lf 11006705700) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 118758396592166) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1080987064931844192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 8486484157588052852788) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487591464) (lf 1022431475628900388) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1646761) (lf 3506559) (lf 122059750096976) (lf 1646761)) (node (lf 34637904994319) (lf 136351522422836) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353737) (lf 9371927876426256826426) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 15235334214) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 95666437537838) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 139653412798566) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769417) (lf 8412697199984778100822) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712106200) (lf 90169483231246) (lf 16712106200) (lf 16712106200))) (node (node (lf 10805797005) (lf 1080966174076698682) (lf 10805797005) (lf 10805797005)) (node (lf 5033746499) (lf 8855247898978539700270) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1022425976594284558) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277089) (lf 96767358402586) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3490145) (lf 118753161871416) (lf 1335435)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 130305886822541) (lf 9372026952319524274228) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941675) (lf 11140882470) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 12483354682) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 8043744298613848326220) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 124809468772446) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 9371756731943835041836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1117012018962432152) (lf 8855446081551400173658) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884494345342271550) (lf 675621311724306452) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 158331889188880) (lf 117656804573268) (lf 158331889188880) (lf 158331889188880)) (node (lf 918844288368394372) (lf 1080959575597416494) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 15234924564) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440943) (lf 936836688792485920) (lf 3440943) (lf 3440943)))) (node (node (node (lf 122887) (lf 3391851) (lf 13959299132) (lf 122887)) (node (lf 12550758563) (lf 112161729380396) (lf 12550758563) (lf 12550758563)) (node (lf 14966939847) (lf 1008926169741606966) (lf 14966939847) (lf 14966939847)) (node (lf 7315693645) (lf 107758783856696) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 16107044869) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 14362001492) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 8855464088253328293964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 738667308461096972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1116991672560844852) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455804051498) (lf 963864884029325356) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956933029675210) (lf 9372026976508780085344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 936830091722719252) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 981902372551442439) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9371972905825460846638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260036) (lf 1022408385213284378) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309881) (lf 90163980468260) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3424633) (lf 891820485338775620) (lf 598041)) (node (lf 95119232770189) (lf 119858445107246) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226405969936) (lf 7896125300132025040954) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7449927727) (lf 2056252) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 837764092583575559) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 1080983764853276756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 104463000387596) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 125353386082358) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 9371927868729675431980) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321435) (lf 1022425976460066828) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 10066788374) (lf 3227925) (lf 3227925))) (node (node (lf 99517413531813) (lf 1026940570734198874) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 7896125296833490157620) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 1022425977802244128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 91266444886054) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 96764003024944) (lf 286739)) (node (lf 1035920284480454790) (lf 1144037459110920199) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 8412724202890844700724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 124805576458276) (lf 893003) (lf 893003))) (node (node (lf 1812045835) (lf 11543814188) (lf 14899970142) (lf 1812045835)) (node (lf 97318524510375) (lf 688182) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 9371954898024021098554) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 124808529248336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 95666572001326) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 6641611587432091074604) (lf 134152566636692) (lf 134152566636692)) (node (lf 103972048137830297584074776) (lf 8412724221582542372950) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3113068) (lf 9529917454) (lf 3113068) (lf 3113068))) (node (node (lf 14832328845) (lf 963882479369502796) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 1116988373153005614) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 124804100063246) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 114359544709146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3424613) (lf 13153894456) (lf 1597603)) (node (lf 11879653541) (lf 1117019160485757030) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 112155823800374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 124806381404208) (lf 1859787) (lf 1859787))) (node (node (lf 42334217707533) (lf 1106004) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 131953878499386) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531270608053633044) (lf 8855401037858544992332) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056437) (lf 78074720927756) (lf 2056437) (lf 2056437))) (node (node (lf 47832446984211) (lf 918833288956182580) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136297) (lf 1144008871808253996) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909905947) (lf 8855464095949909688410) (lf 52232909905947) (lf 52232909905947)) (node (lf 1148555360443678910) (lf 7674566191972782178324) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1297089471455625232) (lf 125353251864660) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649892996) (lf 8265123225404600696878) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811075) (lf 124804636540950) (lf 811075) (lf 811075)) (node (lf 3244337) (lf 108862389141536) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3375473) (lf 852028) (lf 1171591)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978771065159878) (lf 1026943867054456886) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177957) (lf 15234564152) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 16643981317) (lf 11745222795) (lf 11745222795)) (node (lf 11879686313) (lf 15435874388) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 9150621000632472748108) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 7969741114352389636108) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 1144013270325116980) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 1080958476085788716) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 9372026979807314968678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 14765162516) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1026938371845161046) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 9372026949020989390894) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 1022435873004388378) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 936838887815741476) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3375485) (lf 118760409858116) (lf 1187975)) (node (lf 130303739076749) (lf 131953073193006) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 963872580610719802) (lf 15101206733) (lf 15101206733)) (node (lf 1974511) (lf 124807321288766) (lf 1974511) (lf 1974511))) (node (node (lf 14026940559) (lf 981879285827190828) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1035951066443415636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050661371723990) (lf 108861046964236) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1270064574753816586) (lf 131950455947318) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819325103) (lf 8855464070661142249516) (lf 12819325103) (lf 12819325103)) (node (lf 17114603743) (lf 124803965845516) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 104463671476246) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 1080983766262743130) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 9150503893848021368884) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642343) (lf 124809335013408) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293511) (lf 11140562982) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 108863462883376) (lf 1204357)) (node (lf 2751782949) (lf 1080989262411497477) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 8486529193584326639668) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 124805710282790) (lf 909355) (lf 909355))) (node (node (lf 5033385995) (lf 12080701492) (lf 5033385995) (lf 5033385995)) (node (lf 97318524477583) (lf 15301640246) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 9372026955618059157562) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919390896) (lf 124809335472216) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1008901983103090734) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 8855220876281263800364) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 8486529212276024311894) (lf 123709622509721) (lf 123709622509721)) (node (lf 25502253116) (lf 108861181181966) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832279693) (lf 1008918475777507404) (lf 14832279693) (lf 14832279693)) (node (lf 55531042021443) (lf 918829987132964910) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 1022407285298987028) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326245) (lf 7674584212968361459744) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3408231) (lf 14496235576) (lf 172037)) (node (lf 3959808043) (lf 1144040758250029158) (lf 3959808043) (lf 3959808043)) (node (lf 14966989003) (lf 119852807913526) (lf 14966989003) (lf 14966989003)) (node (lf 1663147) (lf 972874283179769904) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270329483268) (lf 14362402902) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688721) (lf 117661435084876) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106587159) (lf 8486484170782192386124) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056439) (lf 8191020978444014092300) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044238889312262) (lf 981883683739484212) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94300641405253634983526424) (lf 9371783753541599313964) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1558297154224275482) (lf 9150666044325327929434) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 990882087907393556) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 131950321729620) (lf 1319057) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 9371927869829187059758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 1022435872735952918) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 122056528871456) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3359091) (lf 990910678028714046) (lf 139271)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065127054) (lf 1035953265466703926) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906676909) (lf 124807320944700) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731791) (lf 17046683653) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 119861129461846) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 981902372551442516) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 96766418878476) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 112159112134710) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 8412679162496524402732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 1022399588180606988) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 720658407509721110) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 1080981567239487574) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 1035926877187260468) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1022407286104293408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244349) (lf 114360215797796) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1187973) (lf 3473789) (lf 936857581124190278) (lf 1187973)) (node (lf 1062946280693907596) (lf 102266661453876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079633) (lf 1144016568389894202) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 1022431477776384068) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 1035922481221517356) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 136354475212896) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 1080989262411497556) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264484952) (lf 122055186694156) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14698111123) (lf 918836587491065914) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044462) (lf 9372062976718496792620) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114587351) (lf 1022398488803180558) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 114359276273686) (lf 3293463) (lf 3293463))) (node (node (lf 8412526040113757855876) (lf 1144034161046044762) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698520779) (lf 1026919677798547508) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 15235022880) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211601) (lf 990899681301659686) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 990910676418101286) (lf 548869)) (node (lf 56628540137507) (lf 1035951068523839584) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 8855401024664405458996) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 124805576097828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1646737) (lf 3408255) (lf 13288407110) (lf 1646737)) (node (lf 26941189349391) (lf 123157382692916) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353741) (lf 8265123232001670463546) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 124809335324742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 1144008872278605868) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 139653278580836) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1117024657037197396) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905708437720) (lf 720654009463209998) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120409073868939) (lf 1008908580172857402) (lf 120409073868939) (lf 120409073868939)) (node (lf 1441952) (lf 8264952088618760306734) (lf 1441952) (lf 1441952)) (node (lf 53332689952801) (lf 1022413881966198798) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 87971265249306) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3375457) (lf 122057602613296) (lf 1335431)) (node (lf 3825541157) (lf 1117018059967332359) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 9150620987438333214772) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 1022435873809694758) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 12482723845) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 112162668904506) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569875) (lf 1035940071327039564) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 124809469722718) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 1116988374025961518) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 7896017206044386557996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 9372026971011221946454) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1720444884563640382) (lf 122055320911886) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120956615032972) (lf 1144026464464650316) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681115941660810297348) (lf 963865983540953134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764448) (lf 1022435872601735188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457325) (lf 96767761055776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3309929) (lf 12751192124) (lf 1351813)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 16040845521) (lf 1080981565829988406) (lf 16040845521) (lf 16040845521)) (node (lf 7584194637) (lf 15235153968) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 15301910628) (lf 13758505101) (lf 13758505101)) (node (lf 11216124826914660876304) (lf 131955086458956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641470487) (lf 8855446073854818779212) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859795) (lf 82472767504396) (lf 1859795) (lf 1859795))) (node (node (lf 117657878806662) (lf 1035926879268028468) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638710399003) (lf 8412634126500250615852) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 8855473106447699329120) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 972858889278521364) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 139646903238740) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 8486529190285791756334) (lf 15503777987) (lf 15503777987)) (node (lf 13134568226422340206628) (lf 15234940950) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211577) (lf 792723698129174564) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204817) (lf 3252619) (lf 122058542137406) (lf 204817)) (node (lf 90673421238057828838834188) (lf 112161863598126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 1117024657037197366) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 15234564156) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 810742499852582956) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1144031961552699476) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 9395699724) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 123154228576310) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 8412697176895033917484) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701911) (lf 1022413881831981068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 99517413499043) (lf 1144031961552699399) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 8855274923874838855732) (lf 14027399367) (lf 14027399367)) (node (lf 1108016365720846502) (lf 124805307662368) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195205) (lf 792724797640802342) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 999920074696146982) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1117015861816655968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8855419039062914973748) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 1022435873675477028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454317793767374980) (lf 9060139013) (lf 14765719640) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609772716176) (lf 8412724206189379584058) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 1022435876628267088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422773267) (lf 837765197128482862) (lf 3422773267) (lf 3422773267)) (node (lf 134152566751380) (lf 136355548954736) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769369) (lf 8486484176279750525014) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 7969741115451901263886) (lf 2089211) (lf 2089211))) (node (node (lf 14832378011) (lf 1116994971095728186) (lf 14832378011) (lf 14832378011)) (node (lf 13356277955) (lf 9371756733043346669614) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 1022431474152505358) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293473) (lf 10335223834) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597579) (lf 3514795) (lf 491576) (lf 1597579)) (node (lf 7046897705) (lf 1080990363332509798) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629901) (lf 1008908577555300406) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 15235072038) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 13691297868) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 123157785346106) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 8265105227498765598796) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 15235530846) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 1144009971924451374) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 837764092583657516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843141784) (lf 9150593986731289870426) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204310257855) (lf 82473304375316) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1297089471455625232) (lf 119855827861588) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 1116988373153251374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 1022405086409916438) (lf 1859683) (lf 1859683)) (node (lf 3457327) (lf 10737909792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 188423) (lf 3441003) (lf 14496235580) (lf 188423)) (node (lf 12550758539) (lf 11543412780) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 1026940568519524406) (lf 14966939791) (lf 14966939791)) (node (lf 7315693613) (lf 124807857881144) (lf 7315693613) (lf 7315693613))) (node (node (lf 1215980696489771014) (lf 16107217008) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879702697) (lf 14630469716) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151126) (lf 9150611993433217990732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 7674584201973245181964) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 1116991671687872519) (lf 3825410071) (lf 3825410071)) (node (lf 11584825526706189451290) (lf 981879282807242796) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675162) (lf 9371981942711529554020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 9932603412) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 981902375571374166) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8855473078959908634670) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 1022413882771505178) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326265) (lf 936838887815708708) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598057) (lf 3449251) (lf 108864805060676) (lf 598057)) (node (lf 97318390243469) (lf 123156980039726) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078722576) (lf 8265060181606887161914) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735087) (lf 1022431477373730878) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1117012562409111636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 7674728317161321299980) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707987) (lf 126452763508790) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 1022431474018287628) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 972859988790181910) (lf 3277077) (lf 3277077))) (node (node (lf 125905692598437) (lf 1026940570868416602) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564335817) (lf 8043699249423435006004) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 1022431475360464928) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 11140530214) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 11811618864) (lf 548899)) (node (lf 1035923583082487942) (lf 1144037459715145824) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 8486511179185817124916) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 15235055652) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 11678031918) (lf 1802344) (lf 1812062219)) (node (lf 105015240155307) (lf 14362001462) (lf 105015240155307) (lf 105015240155307)) (node (lf 5704933395) (lf 8486529196882861523002) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 13959454800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 963865986695086126) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930803) (lf 783720896786710572) (lf 34638441930803) (lf 34638441930803)) (node (lf 103972048137830297449857048) (lf 8486511197877514797142) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 25502253116) (lf 9529950222) (lf 25502253116) (lf 25502253116))) (node (node (lf 10805747853) (lf 963882479503720524) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 8412553062806469427246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 15234875406) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 118757591285786) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 13288128568) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144040757645852677) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1026932871938015286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 1022424879364341808) (lf 1859755) (lf 1859755))) (node (node (lf 9887652990688889487364) (lf 14362001413) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 9371909871923351961676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267))) (node (node (lf 10256632912558071889926) (lf 98964972666932) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 66524279136281) (lf 8264979109117012951084) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909840411) (lf 9371972930014716657754) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148555360443547838) (lf 7969714097152671875092) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1297089471455625232) (lf 125351037140999) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 8486484154289517969454) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 124804636573718) (lf 811043) (lf 811043)) (node (lf 3260721) (lf 114359947362336) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3408241) (lf 107764890763326) (lf 1237127)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 999913480043151502) (lf 1035951066443415606) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175177933) (lf 811064) (lf 16175177933) (lf 16175177933))) (node (node (lf 783705509597364358) (lf 16644087928) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686289) (lf 16107044948) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 9371981929517390020684) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 8191102043237306908684) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1144013269854748679) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 1144008871808499756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977997) (lf 9372063008604333998182) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195149) (lf 122055723565076) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 1035945570965700694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 9372062977818008420398) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 124804905369626) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 11006345252) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3391869) (lf 14765555780) (lf 1253511)) (node (lf 792728653582860428) (lf 136351119769646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948557) (lf 981886979388637242) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 12751495230) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 1008900883457245228) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 125359358771296) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1080987063388209236) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 114358605185036) (lf 2039929) (lf 2039929))) (node (node (lf 1270064576834265106) (lf 136348368306230) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325179) (lf 9371972904725949218860) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 9396051980) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 990899680227917846) (lf 3211543) (lf 3211543))) (node (node (lf 8412490009117514285188) (lf 1080983766396960858) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107521091) (lf 9371864822732938641460) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243881) (lf 1022439171941974048) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342663) (lf 990896382766727206) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 114361021104176) (lf 1335429)) (node (lf 3288670247) (lf 1080989263820882020) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 8855464075059188760628) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 124805710315558) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 442373) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 15435874358) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 963882476215369804) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919390896) (lf 1022439175700070488) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 1026916381478387758) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 9150368781461153497132) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 8855464093750886432854) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089087) (lf 990906276760911886) (lf 2089087) (lf 2089087))) (node (node (lf 87971266199692) (lf 1035940073407561804) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042054213) (lf 7896125293534955274286) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 1022413882368851988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 90170691190816) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3424615) (lf 122060555403320) (lf 303109)) (node (lf 3154468875) (lf 1144046255673950320) (lf 3154468875) (lf 3154468875)) (node (lf 14027415695) (lf 136347495596086) (lf 14027415695) (lf 14027415695)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11610988683) (lf 14630821978) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672361) (lf 119860458373196) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 8855419052257054507084) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 666609717644263436) (lf 2023651) (lf 2023651))) (node (node (lf 118207768879251) (lf 1008905281503756340) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289750265880) (lf 918828887621337132) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558297154224209946) (lf 9372026973210245202010) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 1843361) (lf 131950455947348) (lf 1843361) (lf 1843361)) (node (lf 12027736550504451858438) (lf 8412724199592309817390) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859747) (lf 120956346195990) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 10738270240) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204807) (lf 3391859) (lf 972881980096708670) (lf 204807)) (node (lf 33538393350157) (lf 139649520484396) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071978770662473870) (lf 1080989262411497526) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906480301) (lf 124807857881148) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 17046741118) (lf 3288473615) (lf 3288473615)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 1026938369496236116) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 882782497342423052) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 112159246352438) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 8486466138791496826924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 1022401787203895308) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162383) (lf 7674566193072293806102) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 1080981567373705302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 1144013269854765108) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 1022408385615937568) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277117) (lf 990910676283883556) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1253509) (lf 3506557) (lf 114362497499206) (lf 1253509)) (node (lf 1062944631225090188) (lf 112162266251316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 8043744288718243676218) (lf 15101206673) (lf 15101206673)) (node (lf 2089199) (lf 124807723941956) (lf 2089199) (lf 2089199))) (node (node (lf 14027071633) (lf 1080958477495304236) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 1117018059967332436) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264484920) (lf 9396092940) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12550627467) (lf 102263507550266) (lf 12550627467) (lf 12550627467)) (node (lf 12819243169) (lf 6862999539014284247086) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621479638) (lf 1022399588314824718) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326231) (lf 118757322850326) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 1144034160575987719) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1080962874132299828) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 16845635616) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244369) (lf 107763280150566) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 8191327237512327004198) (lf 90119)) (node (lf 56628540203047) (lf 1035951068658057312) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 9371909858729212428340) (lf 14698504331) (lf 14698504331)) (node (lf 108807456308923179341512744) (lf 1022421580024102948) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1384601) (lf 3441023) (lf 118761215164496) (lf 1384601)) (node (lf 34637904994343) (lf 126455917625396) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556881) (lf 8412697184591615311930) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 1022439174492110918) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 810743599364210734) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 131956831289446) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865737) (lf 1144046255204073556) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905708437720) (lf 8191075022739054264334) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 981886983751221386) (lf 1026922978548154426) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 8412526041208705155118) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 124804099670030) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 90170288537626) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3408225) (lf 11812012080) (lf 1597575)) (node (lf 7046766629) (lf 1117018060974129252) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 9371981916323250487348) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 1022439172344627238) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 12483338298) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 12482936890) (lf 105015105872015) (lf 105015105872015)) (node (lf 981902380672499858) (lf 1080976068271833164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 1802339) (lf 974899) (lf 974899))) (node (node (lf 83418980840614172431630340) (lf 1116988373152940039) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 8043591158634331406380) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 8412724223781565628506) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884563509310) (lf 9530310670) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120957017686156) (lf 1144026464598868044) (lf 120957017686156) (lf 120957017686156)) (node (lf 125907840311491) (lf 1008901980485746734) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 124809334915092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522861) (lf 972865486348288032) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1613957) (lf 3342697) (lf 13153894460) (lf 1613957)) (node (lf 11745452195) (lf 11543167020) (lf 11745452195) (lf 11745452195)) (node (lf 14966988943) (lf 1117010363385823286) (lf 14966988943) (lf 14966988943)) (node (lf 7584194605) (lf 15234203704) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758734477) (lf 15436128358) (lf 13758734477) (lf 13758734477)) (node (lf 97318524526761) (lf 136353133035596) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641372183) (lf 9371954907919625748556) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 84671790792716) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1080962875541815348) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 8855355984270085161004) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245066907) (lf 9371981940512506298464) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 120956211626004) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 981902372551442437) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 8855464071760653877294) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134568224772871192612) (lf 16845553686) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227961) (lf 792723701350400036) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335889) (lf 3375481) (lf 12751536190) (lf 335889)) (node (lf 97318390292645) (lf 11677630510) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 1144046255204073526) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 811068) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 94566925910060) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 139652339056726) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 1008926169741606996) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 999876089398919180) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942553) (lf 123154362794038) (lf 14563942553) (lf 14563942553)) (node (lf 1423171021246464044) (lf 8486484153190006341676) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825364451415) (lf 124803965452300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 91269531746326) (lf 3178773) (lf 3178773))) (node (node (lf 125905692565667) (lf 1008926172224684122) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 9371783757939645825076) (lf 14564270279) (lf 14564270279)) (node (lf 1071983720075411622) (lf 1022421579755667488) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227973) (lf 792724800862027814) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 14765309990) (lf 286731)) (node (lf 783718705347707014) (lf 1144037459110920197) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 9150566944242804670516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 124809335046180) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 8925921287) (lf 122060286967896) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 12482723894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 8486511182484352008250) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 124809335406672) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570256915) (lf 918829990421299246) (lf 5570256915) (lf 5570256915)) (node (lf 1098977826827436180) (lf 139654083887216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103971162662587912732344344) (lf 8855419057754612645974) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 91268994875406) (lf 2056411) (lf 2056411))) (node (node (lf 10403094669) (lf 1144016568860000314) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 1008901980485500974) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 1022435872199081998) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326241) (lf 10335256602) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3375461) (lf 12751192120) (lf 1335443)) (node (lf 11342766245) (lf 1080990363466727526) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 1026922976333217846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 16845684774) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 13691314252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 125356808634426) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1531272257522516036) (lf 8412679180088710447180) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 852067) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810731505810817156) (lf 98964972421172) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 1008900880973873196) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454455960) (lf 9371954915616207143002) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 140203773386943) (lf 84672327663636) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 158336117121048) (lf 123154228576340) (lf 158336117121048) (lf 158336117121048)) (node (lf 1026930679425286276) (lf 8043744282121173909550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491)) (node (lf 3178801) (lf 7969876233336327274528) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3457387) (lf 1802300) (lf 319495)) (node (lf 6862972516324592599178) (lf 117659287601196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966907023) (lf 1117012562409111606) (lf 14966907023) (lf 14966907023)) (node (lf 893005) (lf 124808529051704) (lf 893005) (lf 893005))) (node (node (lf 9961448974183116652550) (lf 16107044871) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 15033172052) (lf 11879702673) (lf 11879702673)) (node (lf 103367511405016791359471638) (lf 9371972922318135263308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114357) (lf 90169349013516) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893719) (lf 1116991672695062580) (lf 5972893719) (lf 5972893719)) (node (lf 11584834533905444192282) (lf 1008900880974118956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029609626) (lf 9372026978707803340900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 104463537258516) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1008923973335646294) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 9150620984139798331438) (lf 4899528773) (lf 4899528773)) (node (lf 1062975421309026468) (lf 124804905009178) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 90166933258276) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 990906280384790596) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 125356003328046) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 8412634134196832010298) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 972881979761164350) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 94566926155820) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1144034160575987796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 882782499758440460) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707979) (lf 126452897726518) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705583) (lf 8855446056262632734764) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 1022435872064864268) (lf 15101321431) (lf 15101321431)) (node (lf 3293461) (lf 10066821142) (lf 3293461) (lf 3293461))) (node (node (lf 125906229469349) (lf 1035947769988956250) (lf 125906229469349) (lf 125906229469349)) (node (lf 972891882211819716) (lf 8265060178308352278580) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500755045) (lf 1022435873407041568) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 882796790993616934) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 11811651632) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1035953267547095140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8855446060660679245876) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 16845668388) (lf 909411) (lf 909411))) (node (node (lf 5033287691) (lf 11678048302) (lf 14899019870) (lf 5033287691)) (node (lf 97318524510351) (lf 14630469686) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 8855464078357723643962) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990160) (lf 15235416144) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013723795) (lf 981880385204600878) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509769) (lf 8855446079352376918102) (lf 123709622509769) (lf 123709622509769)) (node (lf 3113020) (lf 104463134605326) (lf 3113020) (lf 3113020))) (node (node (lf 14832378005) (lf 981896877879017548) (lf 14832378005) (lf 14832378005)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 16845488142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 122056126218266) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3506533) (lf 13959299128) (lf 1089541)) (node (lf 3154485291) (lf 1144040758115811430) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1117004865827602486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 1022425978875985968) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 14362386518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189365777) (lf 139650460008506) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 8265123241897275113548) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 666609714423037964) (lf 2007251) (lf 2007251))) (node (node (lf 10256777027746147745798) (lf 98961684070407) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119897) (lf 8412553061706957799468) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 8855473103149164445786) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555359906676926) (lf 87970862596116) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1319065) (lf 126452763508820) (lf 1319065) (lf 1319065)) (node (lf 12027664485213765386246) (lf 8855419035764380090414) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876195) (lf 1022425977131155478) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 118757993938976) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3457393) (lf 108864402407486) (lf 1368199)) (node (lf 33538124898317) (lf 126455380754476) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071971074081079438) (lf 1080987063388209206) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175177901) (lf 1859640) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 16643981396) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881991) (lf 9150666036628746534988) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 91268860657676) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 1144013270459334708) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 8043744281021662281772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 1022395190134030348) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 9932963860) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1035945568885194759) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 837768490630168628) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 15234973722) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 104464611000356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3416479) (lf 13154189380) (lf 1384583)) (node (lf 1062946280693907620) (lf 139649654702126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206729) (lf 1008908577555513402) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 16845881406) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 126458870415456) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 1144037459110920276) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 118756651761676) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1270064576834265098) (lf 139646903238710) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 17114325167) (lf 9371981911925203976236) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 15234859020) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227927) (lf 107762206408726) (lf 3227927) (lf 3227927))) (node (node (lf 8412526037914533249156) (lf 1117012563281772634) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679563) (lf 981883680853753908) (lf 1679563) (lf 1679563)) (node (lf 66527500755017) (lf 124805308022816) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 104464745218086) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 118759067680816) (lf 1597573)) (node (lf 3825541159) (lf 1080989262411497479) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 9150611980239078457396) (lf 130306155323589) (lf 130306155323589)) (node (lf 811051) (lf 1022424878693253158) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 1089590) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 16107044918) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 981896874993287244) (lf 14430134467) (lf 14430134467)) (node (lf 132507124760752) (lf 124809066119256) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7748434236364146507923) (lf 1035923580733145134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 810742494550982700) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 9371972927815693402198) (lf 136903762043033) (lf 136903762043033)) (node (lf 69826975096895) (lf 114358739402766) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 990879889287708812) (lf 1035940073541779532) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 55531042086981) (lf 8265060175009817395246) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 124804502323220) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 7674593220167616217120) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3457383) (lf 1802296) (lf 565253)) (node (lf 11745468587) (lf 1144046255808168048) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 139646433132598) (lf 14966988999) (lf 14966988999)) (node (lf 1941613) (lf 124809335144496) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 14630838362) (lf 13758472331) (lf 13758472331)) (node (lf 62125695672337) (lf 123158993305676) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 9150566957436944203852) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 81373255860236) (lf 2023635) (lf 2023635))) (node (node (lf 83573018345606) (lf 1008905281637974068) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511308765289616048152) (lf 7896125292435443646508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558295504352788506) (lf 8486529217773582450784) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 91269397528596) (lf 3227907) (lf 3227907))) (node (node (lf 15100813465) (lf 136348368306260) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 8486511175887282241582) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 124809334931478) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 747687702123823140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335879) (lf 3424627) (lf 118760007204926) (lf 335879)) (node (lf 33538124849165) (lf 98967723868206) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 1144039658134208566) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 124808529051708) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5435957263) (lf 17046683655) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1035945568885194836) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 972854491232010252) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 8926167094) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 8855401020266358947884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1022405085738827788) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 87970996813846) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 1117010364258517078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 837768492375031860) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 1022413883174158368) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309885) (lf 118758262374436) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1384581) (lf 3539325) (lf 972886378143219782) (lf 1384581)) (node (lf 1062946280693858444) (lf 12080283700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948497) (lf 8265105217603160948794) (lf 16174948497) (lf 16174948497)) (node (lf 17114718383) (lf 15235317828) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 1080958477629521964) (lf 14027202705) (lf 14027202705)) (node (lf 11363464596172608782372) (lf 126459138850916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 66526963769431) (lf 1080990361923141716) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264353848) (lf 81373390077966) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14698111115) (lf 963872583764852794) (lf 14698111115) (lf 14698111115)) (node (lf 1556656) (lf 7527082325669036064814) (lf 1556656) (lf 1556656)) (node (lf 1843297) (lf 1022405085873045518) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 999920073622405142) (lf 3162395) (lf 3162395))) (node (node (lf 30239321546787) (lf 1026943869269082208) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663171) (lf 1116991671688134708) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 1022408385884373028) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260753) (lf 108862791794726) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p32648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48863dc82fea43f0b5c90f51df8bb6477c1a5521f808a010413f521d8c621a7290dd11f0fa948662b785a8a3e747cc037521780de47cc05d52158ce6484e23a8696a42319c4399520f8ce611ec34b520d8cde1792905c6eb0a321c02904c67505a21a622e5c5b70d9a172a41ac8591069481e2b1916e8ebb012c437875d019948163c581b2900319a42ec474d90ca1d34037478f900206b43f0878ea40711b48e6d1cd00dd473e03791cf03b94806419886d10f147fe14c8210a3fb203c3b9c86f0ee547ee291808c90bb21dc42e86aea3f3371c18f8e2e8e9f1d3c03751f7835a47868f08776a1f320443b4c8710ed11d563aa90f9058947d65958361167547ce8ee874aa3e31e240da51ef820604da8f6c161027d1ece3e387b2a3d706ac0bbc1770ea947a644387bf90da1efa42fc86d10be1aba409c8651025479e3c291e590de1d728f1c1ad102647864328788a3bf20fc3ea47fb8ff647764388754a3b7059c07d808ca3b30d8c1b088e4a3af03f404651d583520e1235dc6b30d761c0a8e9c75510e21dd24f6c5631a1527ae4f689eb0119474640184b0a39f1e4c3a5474f8e9e0494428876ca39b1d3443287fc8f2b21943ca4a2b945228ac04651cb81e602328e4c2db05b202328e3d177214947168d585510c7a129425182452387090401a51c185e20bbc8a751bf8e1a1bb433b8732a37b0db4415435586aa1cca406c86d101946ee07f808c8faf1f8c3eb51b985920aba41fc859107d449e1b69126a36f0f242f1488191021f3c39286a7069546d6413858aa14f4374439462785ca18a43138623214e0d2c0b583690aa61afc39c51b3892e158429c51b1830246228d7c18121a946b636d86690e4546ae31986c50aa146a6200863c8a7b206c29e51a78d0218f28d2c47508ad468e1fb842ea13b117c34b509b8e22426c1ad909d05de0bc48a9477f90de1dfa8d0c78b222b4454037509b8e2218ec125824d2135467e3c487c790ca1f1a8cec6430d1d1f2e41187caa337125c26651998caa1a5a1aac6c106a9465e3328722a32b19d434e484f909e18828c9c6710e61464632b918f880245a28a8c6ef0e6121d638886c905de0bc48a885528e871d0c43a518d8c9e44ca3a3c747231721cc38a51898e2209241b98358a30f092431e51859036206429e518388e6168a8c0c71104920de433f83550d821ce2898c65d226145fe1219131818e09ea40cd1311031452644188188a7b14f429d86192291435e3888185080e435c388824d030a0d6a8bec6730d2d45ee3388736a2f319cc881482b8dbe1c9a40dc881110a1d1c3a18873103645e23a2c745105545e629e91778c261c4a8bac115028945ce33286df0e4542b632890aca2e313dc266516f8ca214a68ae87228a4b14940448528a2db194438c44f18c9e4592275c4f10d7e13aa8b5c66d0dbe0dc439251698ce618f28b3c40307fe00d28b2c713226e458e36d86690e4917762d885dca2c316e433c83c90de217aa8afc3f72279457689b8718a2b708bc2e651598b7216f410848498e8e2124310484b8c420a3c42588770f51455e310887311062122410c7451041455643b881aa2a7101c8a8c4050069453e1fe83f9006945362f685daa29720f444351498d4a1c8a8a3c5bb0b7a00d28a2c87b0fef21643fb51438d1a450643a887710a944fe8508852a27b1974881513b8cca1c9289cc5b70cb6440a89bd121110144d63929133910244c63a388730e2544be3d5883d90da20f2896c23705720a3a855d0ab0c4144ae395911da23a0a3a894c0c704f9449e172834aa24b08ec172834ea2472064890c88310e5447e42c87aca23b1eb442c8888a237083c33d8212a23304440975117867a01bc3e4911590a21d3a189c045045e072c0fb430986121ae4189511380ae08c414c820ea22305440828123035e443e3b4817790e21e1a0bac177001a05d2886c0e10355018e0338063012602d2885c2e906a9136636086c909d1134626884d90d9544260e581f4a20f440c31e870f030d4416118822f04ed440e38882430c79440633c83f70c7943fe1148338a1fb003c000822503b943ee11f865d07f618f287cc8710f6143de2dc870d0dda1b2a87ac19506211e4e4388792a1db015c87650f1845e43c2879c00f0002077432681e0a1e3015c0e58212a1df0a6487550ed8426007404650eb80ae08c410a40078022001c000806f076e1d243f6c86f0fd943a638686e721c9439e240808ca1cb19fc1bb8732a1c7438c38d88730e8e1f3c42d834b0c3e1aba871c6110c2a1abc1a5885f10da1f4a870c0830a4d437e340845ca1bb220c3e750db85ca1b7c1a790bb0e4943668628588a1af1b242a95099a132154a86ac71104860d6285bc5af0c9a42da869c2e90621434627b8588a19f16dc2e550cd8eee21943b050cb8e1e0fec2a850af8e1e42ba864c723218f186429c50c5a1422092861c3a700694306387849d0aea10042a550bf8e1e12742ba84010aa542f632883650e2942ee44287d190ee1f4285cc2e3069542de0ed85c6a16b1c441aa50b39032206c3a3874310e62214858c7130c1e1c8a857c401093a154a856c66d046e1c943108885215721dc42550a98c9e1c52853c2e5069942962498538a1470e341f186cd075d42864418880a13f1944389509d8aa21b241ad509b8aa2426625184a50069) (ReplayFast.packedGroup 6 0x4da09dc04d027504d60268134824f00ec09340cf8096033a066c04b0199034602580d08417013c1054209809e0822094c03b0251078e01e81e2841b013c1064125807604921dcc05107710eee02883ba876f01441db43bd80a20ef22edc5b10bb520c643b88308ea3220c3a84839910620e2404c8831011005e42880168fd321443f4479790a21e5a3acc8510eb120b642888428f6b21443da476390a21d8a3ffc8510ffd1fc642887f08e7f219439f47e790ca21023f1c8650fcd1e7e432879e8eef21943bb476b90ca1daa3d3c7e30f4d201e41688068ff320b43fc484790b2213a422c85910ad20ce436886a8f7721b43dd480590da20123f5c86d10651f863f087ea90471f8442348178fc2205a3fac7e10fe91f9641188448fbf208c3ef47b790461eda3d0c8230f411e6641187988e7b21c439e47d990e21f923cec8710fb11e0643887808e7721bc39d479190de1e72357c8630d5d1d4e43086ae8ea3216c3574621909a18820e4c791039101be3a9806e8e971d4403747498e9601ba3a0c74900dd005e3a080168e7f1cfc00b473d8e7a005a931c39f0c96104c058827d03ae171a8a6c6630b6245322e2c5af0b89171e2d785c6a3f716ec8fd51ed80aa47b2922c70d248948463869210a41b16e4906498988ea26224a2c655128945fe32e917ea2f71c348bd51938e1a464a8a8c70d22a1446e02b911aa2b716dc8ad5119808644628bac05522e9442e388910aa21308bc88450e58e1a4392107c057041d084602b82108427015c109421780ae085a1e5c05907951cd638687348e671c3439947378e1a1cda398c70d0e611ce63868738842b015c10a41f5808a07d22a7c70f0a9d1536387854c86bb1c441ae45538e1e154a2a5c70f0a951546387855083ab16f40ea43958b760e522f5c5b90bd5050602a8140828b01540a2414380aa050a06ac05301a9032602080c8825f010c097413f80aa04fa2e6c5b70b9917462db85d08bd316e42f445e78b72179a2f2c5b90bc9178e2dc85e283e701140f941fb808a07ea0fbc04503ed07e602281f8875b011c1d643ab808e0eaa1d8c04707610ebe02383ae8767011c1d943578e220d5a1acc71106b10d6e388835a8b9f16dc2e745d38b6e174a012c0450049498632985caa44b195c91251ab8e1e46aa8acc05722b1428e02390a2a4bf097412c8ece8e771cec00b525d81aa029c054863ca4b701bc09187690e95496680886892005495e27f8f7ca4ab409c80f86f92029494e31a824d04961b2c250c49f094200d2928cfad2096161c826524f8c6a18cc0579146a49b069c0d0809f0191492e33485daa4871ad435e8700a483014c02b82aca4471b34380521f8c9a076c13051b78dd619cc83bc5b9236d3ff678b82891fed1c2e7fe90768e131c24358870aa3f70f9c1f58394a3bf14848fd49898ce60fdc22c402580ee00940fb49458ce611d434e42b7a412010c0228309056d23961b7836b12ed231647388e306d623a23e7c5b10cd61b8c92a47ad91f6239c47188e90b6219ac37182070476477a15bc6bb118a011c2e588e5056e49143d68907128224c44a9864904761e8a3d6c6bb056e491446288e5008e172c3e786510f5a24744c38a290fab08dc3d1c36f0f451eb635d88c511ca0adc3e7924503b61eb43ea890d12560db492547d58faa25123d6c6bb118a239415b87cf12161aec92289450f5a25624a2c04503b63f5a3e7c0470b961f3c90f88f88f9f4914462804100e20074022807f0c921f3c1079239128a238c486892b123e0b5c13c836d0cd208d44404945918a493c3eac36b06e2263a3e7c041008a495c92288c5249e494c3d6c36f12ed0ade46288e500e2007403f8369056e083c91c87cf120e24c44a2823b05ca1eb41a547cf80e201fc00e88c511ca0adc107923906d2011c2e592510f9e24744c38a17046e42e43d6c2070cd61f5442c87ad0ce6490414747cf918a239415b925105c20da43e7924d12191f3e46288e5056e49440ed801d0ca201c403f820f06d208dc4c490b90f9e220c33992429313076c91c80452446262292bd22b11c5495610385daa4a70104022922b11d12396020804524564764498836511d10ade46288e5056e24ba3d1c66d11010ade3288369008e172c01b86f512b225a4447890b04760b8c85c85af03b61f3c441882f0f461ee42e285c704c20bfc181822b07b60adc0a99116a49b08e4926834a91cb0104022925124562392928c369249f231402080452456011c2e588e311d223e485c924d8c921d1a91ec6b709aa1c12462d23d118944be897828ea49701147eb48c5808a0104923889f118a224c1b28898918b011c2e588c500fe007403880450082491c1079239112622640ed924aa31719248c5524b808a225446382071f7d49263248714a47316e491c524785ae090c13c52458dce4842921c7a304c2490615a86989ec33f2c7b0831f1f7d1e9642c87a4a47f3f547a682fb205948f602180450d9e434a91dc77f02e142e611d90b8a4731ba4906523783fa48d615a828ea467076c7ea52318ce611ec34e51218cde1a62440c71522422202917c5670e4541b60218041003600640d3819d0a8a061a3a3c7470f9d3ff67fe85d720d948b611d836b069548ae16b827ea453010c0228308a44f010c02290d2a44b010402282cb047e09e2911c2071f85)) (q (ReplayFast.packedGroup 6 0x116e3fa877c88ab115422d53d38cee1ce29e8c587211d424607f848ca103420484853cf884a12329e6c79909194f2e09a801304114f262ac92e2a78f188c3178434a78b1f843b8475d812a1d728a1c64322854f0e1ea874c8f33105c213863c8677055408184c10271082e0e1806500ce1e843e5879904160cec2f781e0a7830fdc21a539981da4e6208dc11b0d954efe0818124a763040c9d853bd8b36149a9ddc4730a4d4ee6117820e8eb701ac034806d03ba1e643b7875b276f048c00680b4a76b10741d553b3820a04929d8c859275f1dd49d6c76902494eae3cc876ea7530c7c0e1820aa74702449d153a7a3ba1d7a9b8c12326e204da9d2c091019d4e8e06693a30ebd1e0e0858173026e1ddc3c153a3a3ba02da351c6a30d564e8639290bb06954e7e11981f6a287450c389539da2ce4dba40dc56310354e6e0a5938902161d843bb8136a4070f742c380e924054e6604e80c8a72f0fdc2ad92c2a72b159c96c53938dae13fc2b084caa723183c392538f8ea2219a9c6c2e521c54e2e0858134a713025406653878eee04d2440c66d047622029c2c3dd1d2538967418e250bae3a7a9c1c74b0fca18329c0d2990e2d452e36d9163229620029bfc55b085d42661f19098a6fb070c0ee537b84da07d24f6cd1f13da344a5adc6490ca22d6a9bcc6df26814dde24884b0a6eb057c0a1537382464dc63b487749a6f41dc69b536f8cf218f29b6c7450b154dae1ba936986ae0d6436086310e654d9e32585c6a6cb1d643b652f787e6104a670d11519c1348e1bc92f699c3205428847fb8ff633842818d228ff713fc27b8d048173039423787fb01714d8e08a8140a18f1a948635361911621f49afc7290c1e1c4a9aec6d3268144ae336912aa0ef19e43789076a6b7076c2e2535985c2217a9abc5af10bd4d561b090b8a6a719b439453518daa217a9a7c0e101752d1e3278b4696e719243288b72a69b124c29d45c7873e171a9a5c1f106214d26174925322154d1e1038feca68b19f439b5343a2ce18f29a0c713226e1c9a99fd25306b54cf624992d8a677146485952f98e6a1cdc36092f8a67311cc1fb92cd8cf24b3299bc6d1219d4b3e36692cea66b187429c53338dce1cd2998c09d00694bae33f92eaa65f1ba42f5532d8cda2f32995c37326254ca61b9932785920e0a859c6eb21654c961709316a6471b9c859532189f6133298fc4fb233542ce36787048a7b42cc29e531d82ba04fa98dc1f10b992d1e3288b46a6331b7c95e53178b621b8c42f531585d20d5a40dc81b0e4d4c4e124910aa62320cc37f530f818e197411f82c904f54c363088712a6171f6c3b58122a6131d4443951a1a34206aa983c08b010e14ba982c2071fed4c0e33e8732a2e312448b853018d9e0c3297fc63b04f54bf60b08142a5f71ac435c873325f318c485a52f78cfe09241aa52f58c2e1c8a3d9c3390f660b12979c08309194bc6174830ca5df10042a552ed82be04fa975c3770e714ba63b48748a5cf07c432d85d2a5cb49c48918876a5c70fec96152e183024b7296fc24321694b761fd85590aa1473617486ca85eb2014419885f09620bd437f446b87be08b48e6846aa5b705ac8c452d98da64b0296bc7430e254b563248712a5a7090c88552d183ca09da95ec4932579492e1fd924aa59f1ba48ad52cd8792114a965c6dd09ee4b2695f858aa58f1bb433b8730a58b0dcc94952c38cba031c21a52c1a16614e430986190e2644dc39152bda50642cc29c888525794afe41388250e86428485850c9a142432295ec6190e4520261cf8491095e200c40492b189960ed42f1515b8bc617a4311867b22b64ac410752bb89ea1bea95cc67b0bc54ade0e781f2a56b060484d52b3900e21f2958c1cb0b994abe24b84fb23dd4ab633b86ed07ce178a955c6770dda178a954c87d0e254a9e8aa8538a54b06f42d452a390da115a950c83910cd4a7e0de85aa875319641d490cea53b208435751ef873e47ba94dc0a501a94a663a18868a52f17bc37e529584860d6a8dac4f7250646d2949c24921694a4631190cea51f3ef47db86f91f511ede3a587b705854a362f791298c9644a28f7d1ef10ed4a2e442915510ed4a26891871aa50f156c2d552858ab210ba941d1550e86471a940c491095d49fe09c87730e8149f628f8708a4f711cc1fb8452a4f30b3c166808ca4ef0ddc93ac67f0e6d49ce4038836a4e3193c389526f8dde4392936c401247949ae327881924cd49a62818588a4cf125c932c3f30a7149761da85d8a49715542a552478cfa15cc398523d8aae152a915c6ef0af6231290bc23303f547fe16a82d3011947be25788051039471608a813ea25b140c37d5129873e170a892c4ff0df5436e37388c488ab18bc22a5081a016175c8405099871a0f2a462c67d0e61220e27d86fa90ef0fcc85247ad918a1eb2438c039242d21be38791c490db014c92e486b8e1e42621aac70d06a92196321913290c70db486d48618b62492a42dc6bf2479216602691ee900316c440048578cae48aa428c657248d213e02b91fe909b199c89648438cba44a2420c36b2249170e2d785c2824700ec09145d98b6217620efc03d03bd078601e81e083bb00f40ee43a3807e0e8a1d0c03f07410e9601f83a4817300e405c40b5807202d205bc039016d02ee01c80ba8273013409c4137809a) (ReplayFast.packedGroup 6 0x25406754ad8982370a418c5c5106220eaa55c0a5228d4e6e06d939aa953374c2c38dd0a94318d4a5054a78b0e3942a52cd9b1c06391c17e8d9ea947036c6c654a184fa521c13d549f8d1237b267cc5f319f1527617c81530245526e0a49499820604d2680c31b0671335e2dc94991a020e7c66b8cd38bda334aa4cc5f90bde33441cf8cfea92f16dc2dc8e7d9836307c2f98c1c9cf739ec73e83d71d25525617e937ca20b4414109549381da524604e80d4a91f0114020827ca91b445437c87c9067d522e0709489812602d2a43c5b70b7a4e7aa42c1650a5d520e07580dd1b1930a66148c249b430bf45fd4d9ba906368417b8d9aa9070be417d8e049cf70f7c1ed8e7aa39f070c8e7548182aa47caa3dd47b0e9151fe07080e91ad951f63a687490eae4ede3b493b6a8f71da4094547988520ec2a3bce930b0e3a7aa3ac04f0096360a63ec3e718f951ce6d285871b4534062db85b91a0a33f667e85ed1a0151c609b91fd0a1d30a62f68c28a8df30742f78c22a8db4794067546b81c2024c05a946982ee06b2a33d3d90f095196a318d3f0bf23512a31c5ef0be63502a30d0dd0f7137a62e08de8a8bf052c09b545980a201346db4cdf8b6e16e466f85ef19b9514e35e86c509de10fc27653cf9d623a8c37c8e56a6373a3c2c38e9aa15f39fc2568ea29e33158424b853a9d3b16dc2dd83ae9b831f943a54c7d8b7216ec26b83ca944b10741f483ac94030c7c6d649438086250a4e0c3e901f2108424649b581f24f3a4a6ce871d3a13046e049438226027c8a3493782fe05ec01a48918cca1b4c39245df8da24c6a2e4c5670ac631fa271cc7d0aca3212005c04d00163c021d2c31328ae0c1e32d90ce824f058426f814080bf058426f805d87ce14aa005c05f00a23c6c27184df1e42177c1838eff00163c64851838d0bc21b442e48f2680170c1c77f85df00a23c6c27184df1e42139479284b7009e3c3c2568891001624dc02e83a50b7e0c4c78585c11e4d017602a85830b023c2478f815f01fa02341178f1305f63c2a005c4ad1e4a12dc005800900ba018417981270eda1dc43f488170742143c204857f0b063c8c784855d031a42ba183c5df00a23c6c27184df1e42017c88c83070d9e1b447858f130bc23c6479386f90b8228922f0c38d075d177e0288f1b09c6137c79084e51e4a12dc02f804f1e1e0f041f283e321e23c9c78f8f191e1616042e083a5095a3bfc7919119032e1b442d48a00874b002c02e80610a1e0e943f4881489c7138c044814289c7138c7908f27028a017c0288f1b006204441e58eff0bbe172436883af1e3212b44e086f91e25172602f8f130df227044a684ad05f63c6478585c9075d177e0288f1b009e3c3c2ef86b10d9e428c36694531e323c2c25685c11369138e0288f1b009e3c3c793805f02c20f9c0a0852b02221b3c85186cd1dfe3c6478983131e160bec2e0894280bf013c78780511e36365c6ca805f02c2137c1f3814100624f9c2f083ca80bf36546cb80511e36017c784815f09c6017c9ba8f0893a34f9c09f44e3827e045c27144e788021162271c4e309ce1b2a02fc04f1e1e014478d8d971b2a017c27184e70d964f9c0e989d10426021c09f49d180a20f2478d41b383661e1c3f3c7690245017e790804f1e1e014478d89d10baa1784a2d8f271b2a365c9f3945900a23c6c02d805d00c2017c78986f913820504044815d1dfe06cc25687891e321f9c1c686090b7e0eba4e8cf21009e3c3c0288f1b21323c6438490f11e16174479385c1136a274427d8a24a8bb04440ae8140a8b71784380545980a23c6c2c385831e3e10fc792511982ba4462a2bc1cb03e5515611885e8a727125c9c9545386261792a28c2ef049642d2a27c659074e174aa26c65d04f950de3739436a13706042ac909aa89703bc94d54498d2a1a4c31e54478fca1dba43ac6c910e9511631d824b049a21aaa21c37522f5510616b8698a87f1b7c39252cd87ee11d4966543d87f6152aa03c6490bde501aa1dc6dd092e4b02350d1c90d3f1a84311869ea87319542428696a86f0dd4399525da4ba114aa1ac6d709fe50ce38992990df550c617086e50ea14aa64108643255150be1da845f08a550b641c8872a85721ec422868aa6670dd4999542989ea13b243ac553080e21d2a13c49d09d150961e486f109d148be36e922ea847151c84d51f18e9a47c2a10c65b04f5507e2fc86faa20316e4880541d8ad2492aa0dc0e3058202d48ee87b0a8334ff437d54178e4a186c1a554158f7620cc42f830109561bfaa09c6f10bc550463378696a2a319c48a8540f8ae64b1a41bc835103d1fe63fc8836a81b15b4398540b85c21d42a04c8290b11468e23991a2a80f222441a85c503ae0c2aa02c6c106154fd69fa8888a80707c432d8276a80320c442a53ff8bf2170a9fec83110d14fee176812b06194fe613f827b03ca091401a53f78bda170a9fac8450d194fce1b08714a7e344fc39153ef8bae42529f6c49d25b94c6e32d931aa6931c449a453bba7760eaa9f5c0db03554fa617d81dca7cf046408b86caa7cb0edc3b2c7f50ec910e6311862f086510c621c862908611e3e074878f08d14f8e177824b06b54f86091833927bf1f2c3b753c5879e0e2409293c507414f7632d85cca7b71ff423453d98ee604d29ebc62b0c7610d29eac6d10ba5))) (q (q (ReplayFast.packedGroup 6 0xebaadac1e9061556ce37485e4ab63069c07b924ca187196486790c30b9956be0f48034871f0e3c1d552cf8d9a4b3c1f1c5cd0ba20f8c1c68659075556b636b84fb0dfd56ae0b2812ea54701641e3803490a701742f148399072214a92ec6310c6a18ec95150398be64972818c5f31a993d1e81c8f47095a40c2ad4c4930a7d569e26c91ed09e556960f985cca5431b5433185f30bb64a8437e55a389262172ad0d44510ea0d72861c1e921854a4694885e2a54f48bc24b8567254e2212acfc2d72aa91f0611d82e5040e0ca4147911f0f8148de337869b246e4832abacfd704be3baaa02c6b128094b4612092d0a7eb55d49fa559d86da2a4aacdc14302ba0c32accc61b0e49565e36986df1879565632485c4a2a71b2417691530aa5564e20289370a9a153c25284070069101625184050a9556461fd80c72b1f197421b50e785d24a52243c48721cd563632b824304ed44be103912f2af9562e9f1929503e94fd63328641112217e49fa55898bde1f3aac3c23f0cae18f29cbc473272d56162fc94dea2f3195c2009178a83b1274a0e539f8cba51349cf827aab0719342fc94df27fa4d6a418c6410bda20c4abe558186ca08dc15c90bd0f4f487c3d3887ea2bb4574392557fa7e6429c9aa557d8bda1f3aabac2b506fd33e62fc8cf8a9bf0cc436c86fca79b16c4a6f539d81f24f3299fc5b9273918de388933e815b18dc05655598c8655d2288c1550a2100160288004a9630544a5853bb87ca4eea9f0c15327c1480e0ac9202a4a71c44929542387c255628fbc10b23ed14a636985288b93052c0d644e38b92138a9f5c15727d515062a094228d47185c35151b58ac246d2888c03b222155de1729576a87f1994a1f554d82a655328ebc05523ad53160a994c4aaf7037c9c454e381be0332a69c3db29a5531e0a794c6a92b086ca4a54d7829651aa9f4c22527d14a5e36a9296839316d40e443fd82ce538a060c3fd018152862cb94d6a6fb086c9be53ff8c824ffaa36c62529414e963299410a6f703649d24b7384664dea5a3c643168d21863218b7290b31b6c430484f82922162400c6db10011ebe118884e85870374161946d0f5d524607694908017012c00545e187c61782abcc3eb1d394f4e37693d2a5cf1b449735109808a4422abbc23906da0d2a056c11b015a061aabad133287d55161769544a383453c8e0817906b543e60aa90f8a387031c2db83fb10de10dc31e817b02fe0e9c8e1557382d621baab8c7d710fe1c5aab7c6e72325513e36881f11086513c1228241006a0bb40958310aadb55b43288b4eaadb190c67a82d70c9e251465053a18c1e18549d0556b8cf6179aab4c23303e5559e1ee80eb0e8155961f6852aaac7022c042826d26f600ac064556181160224107802f0281557e026814f0e994cde0f9933703e955763148458aab71a0422b5559845a555e0ad874caaab195c34d555381e24a6aaa8c6310c761172aa7c1772219553617d8128aa97477413547b58f6a1e2aaa4c6eb09e5545607c9514aa8f03f4246554585d600d29dcc1cb2771550e1c693b4aa8319cc1fb86550c7954fe0c18034aa7b193c1f9840ea3af057c8eb553b8dde48428e6c711239954e617582ed22cd54de94a91032a6b05f40bc9146aa6719541fb89892a635324a97c0f110d954b628186ff0d4a12baa95d1410d1d216e27586eb10b613a2a94c70d0cfe1cc435e863c856347943b980cd001a04d2154c2b10c620aa2424c5b10cc62122a93c2e926014fde32093f6aa4b12742bb854aaa47190c9f940c18182091405755218476218aa8fc66f0bc554760b9877f0ecd4ebe08193aea77f05249df551b89ca0502a8cc0e923e1545e32985ccaa2b1084064411d8ec24e2208dc11d023509ae048826aaa271bac297426b81b202da0efc26b0c79005600a81deaa230e24a76550f807e0f5c88a475d835a1d743c25469a8d202daa86c3e70119542e01c80e902965382a31d463160d542602891f0aa0f1fd40375505881202daa81c09329e554063ab80b708120eaaa7fc09301ca47cca7954fd881a1e3a13fc76f0f960cfa13ac2750c5609faa7dc45b07754eb63bc87f1076d144628893ad102153e61c483b6a8cf519c0d554e5a9ca048aa7bc38d07c60eaaa7ac3eb0a4d53ce072840d016d53c604980b6a9df1bbc2bd8734a9db0f441db51f7829647dc09b5499826a0cf43e5877aa75f05249d79498a74703649d154eb8122036406654e98ca61a62a73c1ab233e0cf2a72c76911c31e1c0d548dd91c2237404654e387da168429653c380a24f0a9dbd1dd276d4f7e9ef8128a9c301348d054df90ba20ec2ee54dd8cf21792a6dc4730a49028e0a893b281430284051863ca9b3136c9b154d787da058426d85269e0b03a406f8f04a8af08bca2b474f80761d3aa6ac03b02aa0f743a754d38712175c1dc536382c24d8aa68c43d089218f2a67c3cf07120edc1d087d90fdd52463409490a99b0e441d854cb8ca6483aa64c297054618f2a63c4c1026d105e07c841701460322a62c10505f6048a680c21f1a01530e0b084db0281530602794bf8e9652f63e58338a97700cc0fb54b98296042c8fb8134a1f3049487c850ea96f04548f650e1810a4382a5ac21b038607829d8c149276100163f89115000a0edaa59c0e723e152c60d6910f02494ed61f493b4a95f) (ReplayFast.packedGroup 6 0x157469f8b6d140a281ca274b6f89262dbc6a0887926a250946a24d419412282c96a92711a82513c6625655927e1b646428d2b0c865aec604833106c24fcc72c9654ad7734ac321871310f25aec42f849129de3422b04c5f92c115aee73896bb0ab95af611c83632d06429c1a554198bf250649ff56bb93ce27a42d78e591a4e0d8ca278b62927f0b9464886430e2621e4419893f2b5a53bc63f493f85ca3244321871310f620fc18b83192bf6323c37694ef127d50969e986770dda157c9589634a17742ec1a743c98de20f24a1296b9a96e13cab5bc61b069d5ad610395faad67217442f888510f24e42b58c8330dc20c54ad656afa17a5ab6a058872ad5717cc2ec56a98da6465ab27c2d71289587e39188872c9e22129c7c491271d5846248961eabbb2014b0884b4a8c31d4440195dc86070b8c11c81db069a5184181519585a246528e8c49109f61d448e8446986721f243ff8468ac33192cb0c56059a26581469f56a790be207429c56a58bf216bc3698889110e20d4419960910bd50061cf82b928014abe5de8b9f255e2ec2b51c2d707050aa616882a88277478409d56a1845a4682b4fd0c1031a42fab4ec55921815a6e318827aa87b1564a1e56998ca6433ab4bc879100a12c29c8d3910e255a5627d905ead270e9c1ca43378a120cdc37f440782fe101c2a956918bde2162b47c65704f55a368e182d72d1718c489844e389c6324a3d1c363047219443d156898ace2b72b3cc55f25614c7e2fc8d3e927f21e449f867727a6157c9588adc927f21e4406887b107e24fcb3c931ea5631b5c27d8491101a4ac2b43c57927a55a162ac9590ad070d8c8b650b986c242e2b40cd1724d63312b3fc2e326124fcab3ed123269959ee08293e0acf3157c39a5677ab5a57b468a56378dc221e298fd31f2bf658dc68a531f9a8a345c36a931eaceb08c416e510990c21c4a694c6b50b6e4424185493f9a5657ec6944875927e2fbc60c88752ce7193cb32567183024a52660c23f235117166568cc1198a13ec2e2566fa09a414c37c902cacdb192cb2c566b8aee4542b34c6ef0d95599e5a18b710c9e4d72ad7d2732b5d59962af9340acc712742bb8552acc3060485f565f808a010c188565d8af21cd2b2dc16b217d59661cf87eb100a171c89481d70df20c2409084b4acaf1b0439c5655abfa21e2425c5b10cd6081c425565387660fa434b5651840e1772b27c85f2c9b455499a564b8ace4af299ed1e501a1138e271933cabb719b439254178fa6221ca0b5571a2c6576c44246a38c3e1a8a85cd5712171461e33a9186ac93413482384ad1e994cf6642933d1925561e33a9586ac8f0fac2975645818e068ab21c655008e0104b19564183024c52b1fc6ef0aee1cd2b1ec579118958eea0a887896b313ec5ac5639a89e349ab1bc4fb0dae466a9e0c65508ea4f02b1ac57b15b958ce23a83f708650b2e165823f226158c623a83f7258554de17482432a6e210c0f291c0ac5f0fa41d9562d8e264b543278cc0a2ef124c8aa874322ee14faaf9c103029257ca191c32310bd4a8e95185e2a5270ad40eb827486f30de4949540b8db2502a9c7c6d7271e220a2e2c5f90c820c2c2e2830cac57157c9e944d189a21492939c047008a174a2e2c12103ae12c493985c4ab5f56bc2e6562983520672b13c80510661bfc35295dcac4b09d40cd8308a3df124c8f75623894a4b72aebc4912bad58862489320a6a316c49a8561f89f65776b0884aea7ab07c49ea95dd26951bde40285af22520e7c42f86f7095d120621a8481086d454e8a9961d8c661b2ab05c2e52c15494e37586cf05d2494cb0a515385d6454aaf4c5572bd1586e33c85e28dc31244370560b8922582ab0cc1d70b8d585e2e083a2833f0104021819eac2b0ba41ad561387be1d32b08c397219d583e37485e2ac1b1ae43608706abcb168c0d084f52bc9582e37290e2ac131bec25493feac0f015c02c85eaab83198cae056058be6220a9c6c6d92719580eafe88790e2d57f636c95fcac03193caffc3f3082157f61709414909b081c426421183960842afdc6630be61b542ed55f98dde509aafbc557030256eaafad1e7035951a604980e128d157ce9b98134abe3041409141b3820a05440d9510fa21e06b2af7c03b007e12caaf6c5f30daa1bf2af5c6590b9d1b862d886e0abd310042b5854eabcf02c40ce4685873e16bc1f98645106a1fdc42391290d0a103aaf2c12109610ea636883a8825704ac18447f98ff24bda403c4af100e1abaaf1c49d0d9557861d390cea3531a048d455df873e4ffaaeec397024212ca441c6d711051b86370885e83d7156c06395c303d5576e2d886d52b45576633b86ed0bc9575e27d84b0abab0fac1d555c3837204b4ae141eb8cba18c49e3944d291e07ac24355d38c5218ec13e55d1808a010413a55cf818a02fc06a53218dae4c82adad5452b69120624083aeab9b00c40c3534b8da24d2a9acc6d926b1572ea7b85ceab931bc490655c781ee0322ae2c18f04f9570e2ad80c7034d4a8610392a0ab8317cc34655bf84920d62aded44510ea0d6aaddc54d0a9e1b2431d835aa1871b44861442b8d7e154a20cc419085618f2adcc49307e614faa00c6410bf24ffc94ed4010d190c9e24985af073e0c9a7fdc6231eeb18bc217432787e63dd47fd853f064e0c8c94e55b787d6)) (q (ReplayFast.packedGroup 6 0x15745df906291eb21d48bd880913da23d40d894510db2499c92086b905e243541ac824d17dd23d643a917b10121b640d89241130a435449e88f51412560c4ff49ed8caa2024b2188750db206c4a28898524ce490435c82f106b2578412688c300692616a2884930a624af42b3926705be1b04178924106b218c412689850b5e16c44f692a31a7d2616b59885f06e221e44c2526786ae49060b58c6c90eb45ec40484930a621b640d8945123124b140b5817d02f21ae416f8875230e1574753885f103a4666adc8abea30f4c3c5f7487583624b1416f917b10124664987887503624b14363945104920b4433a9241230d4666249962d10f621e457a8abf106a1bda8c3c2490e221954b2191c1230d45ee40481b105d20d5c0b5932b0db231b285dc3c3072931b68bb8a6d110a4172601c2f103060d5a5f7c65924e65694af0807700692efe1b88a6c977b096c77c487595f22bd45299583150920264048ae9036259040c0835906ae462431586310c761ae436086c9219e4b84a7b85e305be06c486a86d910ea30645b88d47066242f41b285b12c7521d636485530abe42fc43a480995d206c40c090bf1011279e33786530bc648349dc95ca91ef23dc8614985a5aa2ef243ac6b924e60b7c0d890d50db221d419889e706e241744c28c0293cf2ec45df84910b62396243acb8506e221d2404cae9036259040c090d506b20d5c8c486310c761b04364855325c2157c4048d4318322dc46368d1890131b644048bef0662279c5de8bb1162e31b62d784912d5d2fbe63683711709202636c8bef066220244f3c37120ba279c601d667110e0d94afe4809977a2ec44048b9e97df300c6098bef101313ec404505d86e2576a737d27117dd396627d94609c770b2462c4d17acb6210268ac0b108211a8e198836d05ca1b4ca0b86a32bf9344ea8394ec9a130db4172854b0aa2157c0b590bb0e4d31b637a85251806305460984fb0bde417262ac493092234224f3c6f50a4a16bc73784fb1a2524fe2f986d9107a20ccafd831b0df906c649f8a98802f005c0d8493f927e2ab46368c5513ce0b945748af90926190c3898879262e509457b4c6d86d60b9462a89e722f62ba48df953b092631b456e4c7f90f221cc42f9149266931b62af8a6d15ee0b4498b8945103a499c55f4c4189264a0c40588690db213ecad6831d0999283e00b8df903631e2c0d7c1af00ca06c24f3cc6d141e31fc62086d71cb2279a63fca0f18da31fa647c879106621ec41f8d151a2e57ec18d967698ff396456e849118fe21e440688332d6256b457b831d27a6157c9904c7f95f22f0e3218712941f283c54c41ef83de4cda507c6f518da149436c82e506da346424884fb141e352c750864310be4e3c43c85f92d064fcc6a18b710bbe3062507c36d06d62f0c1688a0f14275a0c9388b71261e331a507c68309f612441b68a13141e0dac17286d910f621e43d2880d1066217cad688830b5e187c3088e3b063a0cd419983311a86133c60c85df0ca60f543688b710f6e17341b180e303ae0992636d63f18ab2a641b68afc965f11d48cc4a05862a1bf249fca0518fe281449f963f19262cbc6479163110a1d0c938969d18d9314e96b886896b31564b184b2f879224fa502c93f140a2cbc37a90e30a4a31545ac905f09f6345c5b68d1896b3314c37a85252d7a2d6482f50e3ad3e0e02830c64322c939d632b944098a70b5c1bf4a05965e28146298e598af245ea502c6f52c7e28126a2d65b10c50f2624e8575079242fa62bd0f10555314eb4396bd14a61b64a77898518a6156462b8cc31a2a49c4248930898af315c32185f30cc61c4c9c7914310f621e465682b5106a20fc41995df0f9e537cb028bb11806316611f940298af331468b963724e1314e37a852520b613ec68b8d150be64182597c6ad05be0b941718bd91a8a58fc62c904506c62cbc72c8c5727ea224462988870cb620149ea4e5985ca41141a38f9106c62cbcb51818d20c535161728c558dea281629296951881279e62b86430e2621ec43c883f1066279c62a93d30cee1bb42bb96791881279e2f986631106176437d8c41076a13d42bb95f8927f24fc55649858dea14942d88e6f09f6345249fce75130a1b6449f96bd140a279c24990e32d660d845088c1916de2dc24f3ca05130a34bc4f38d2b16db1994aac4a05927e5af473a89850db2351424986af10be208443c91c70abe45ec5028b6c9a8b26145b196551897195c16b8c2d8ce21a624c2c93f185a312c249896712ca39d483196bd0aba2cbc822836117b2513c62992d510f2217c9a886d318aa46fc62c493f9a8a0b941708be3130a1c4c43990a11cb224fc648943f192539666a282e518fe54ec59a4c7f8dea1494b4a8c7e9a8b30b48319045068e3e446a0c18d070132360d1816b10c532168de961f110e185c42f4b6fad66217c50a887925aa49c46a1944f198d279e59a86d9190a34bcb5e8b6313ce30241988361282e3964afe49e78cae0b5c4f3871310f621cc41a87f721421c9430c866d17664c3c11f8cb72806498c69349e793ce27a432786492c7232da59ac2e505c2324c2718be3130a459483b8c8e930b260c4c2864f0c9219446368c8d289e2cd25b6c49321c60d8460b86430e2621e49a894251829281624996bd16de190c389887910be4d442d78e71284a) (q (ReplayFast.packedGroup 6 0x246447b81b109a20dd457e84d103620dcc1ba86d906d22db44c24919836213441b983750db223dc4f484d103620dd457e81b112360df4268818103620dcc36c8369133224f448c49999336193c4cc493d86620b8449e499b83025994add49999336266495a491b923606c4268837515f9246e26881b106e628540c086d906d22fbc49e849106622cd41c2905d05ae221448d87432c2a39ba4f4ccb71a5e27a45d9493d97de124459a905d110e22143df8743065258b49388207195a24f46614b35a17e2ec248cc6d903620da448c905d110a1d0cb168e6f213e49c46098b42923306045c289192c2928560c086d903620da416f967106b6246e48c905d110a1d0c84f92711685246648d8919173e59cca22435580460d5247bc4d115d22304461909a802f16cc2da80171be1171605f90c2885715e4200842b2c79138e3a3834a89a31bd42688525142a124c2718aad05ca06c42e286d906d223dc9c688f506c22bd459a855d15f2190c389887910be3a6427d8adc966b2be459a8643056a1c4c43c885f0c2e3a8472a86f92285134691584d09833190c3898c1590f22dbe753885e966b031c13a81f1150928562e28ae889c706c426883690ce239d447b44d189c60b942e28b3518aa1bd429286d903620da460a8a1509a2284468c88f509f6582c6a183611832513c5b7855d1d3130561728c550db206c41b48bee89c72cd42e284e2982707c4b124c0989262fbeb5986110c2e44d259ac1b106d2171459a8afd03620da4574957120ee2bda5e0c39f28312efe0b5884094271ac4b1e49859a962f044f48cc48b8b17140d88369130a284c1bb8aad05ca2be43218bef0bbe2efa5f7c6d916e22bd25dfca6d2afe2a125b8c6430e2623d443d8879106a20ccb044b63ad16470a509c9850b8a1c3c0d8836906f608fc9878b6316e2352c6638a1310f620d4aef8d430b6e196c8d44b7195f206c41b48b6c96c7324c5b68c90962f05148ba962293d349c489b905c8b8b17144c2865705ae2c5c61681b106d227a468c8c1919260d84b0549e993d22ab258bd66b130a06c44f3837a94131eec17f49e9950a1a8e1b086a293cf195c904498583620da447bcaad07530ea4529483b8da23962404c5592c89171636c81b106d22ab417296bd14a62d6455f864f0b8a2b7424888f50bbe2bd22e2c3690b8a45941e48af68b8b1714b3582d70cae324c1bd8cc7142608fc2ef887b04ee350c41a96188b8b15641fd82cb2a4a0dea268cc9316e20ea617296bc836306c454c43238cfe46e20d8c80903620c8c96f86c10e6a06c4404832325be1b0436392110752157c16f86d929de19f462a915f15d25a041bccc7f17850d5603a812e864706c4191883b06b218c440483570d821ce42af82df06f20d5436c8b470e2617142498c7e864706c440483a906f215741aa8323230246242af816b168e1c4c43c887322924d346048b630662279c1b286a92bf90de619181b106f2134441d945106b20d5c12686b905e22fba41dc16b06aa0c8c40485c5092645dc41d88f715f2190c389887910e645249a695a90abe18749e993592d6a305247bc493170a2c5c85e96af10e618748a495a88b8b0ea457444d186f20ea41aa83230362202436c85c506b20d5c31882df0d82134439c855f092631fc88445c582d6202447b855f27a6442443d887910e620fc41991490b8a124cad4861d26b22e1460a95891825171660485c51a550de61d48355064606c4a28880906f246048c486b905e2157c0b5817d230e23de5df910910f221cc4199149269a30242e2d5851a4d0ea60d8880903020d5c360965c86ab06c4a288809288619c4a9d936b237e348c97d855f06aa05ac0c082170c5631548ba8d3f219e0e5c574934d103a201425784fb2c690e464a284752aa6115a191c1b12c824c540b58a0907520c8c1c88b470e2621cc8a49198872306c4b208ae886470e440d89641262a05ac50483a905d2597c0bc910b049a2024a2885c5092627a48ba832303224bc2191c1b105d24cac40486d9191e43dc10b88f7213e21e44c28322991f129c01390c293d30ba4b2f86ef11864d222e2d65f13d2430a1c8c1b12c824c540b58a09075205e49788191031e04b409f8391036205ac50482e92656323c249917714da20ec73888750b8939c60d882e92cbe442c12686350c624caca2888090dde4a8c8e69349042e53349338a02991f34ac8bd8bb2872306c40b58a0925e20484885863b0c6a18ac40493d7086e0fa41cb83af072247343778c5522124acc259498590f2323cb588af689a334ac8918bb2875306c4174965f262a05ac88586352c82202499594510e221bd4a21953b237e13448ba82171a7e0ea42ae8a6d2c6a2bdc27d820720090c8e7388f7106463fd21d4c62b128a11d41d482db130a016492e4d3f83622024a21953b18aa157c8df86310c5634fc2ae965324262ba429d881f107e2bd4933c3272b12330a909d2af176534fe318862b242528260d8910b0c624cac40486b10da2484439c855f141234fa8bdc66716c6349ca008cb694132efc50491238cce2d8c69382b90bf2450a69fca0917652efe6958a09acfa44224ffc08305b927b616b917e93cf0d9485e8e612d5926161bf8381036e472249ec6f113cd20264048afc91eb16bc98492d490eb49c489195b89013202443a853111ea) (ReplayFast.packedGroup 6 0xd846468bfc92132e046428b828a9b1014647836106da1b6417289090c9e14cc9388bef268221cc247855f21424374392861b069e05ac2a685df1505242620285df1212246c647836106da1b641728be917de12448608bea9213246c2028c93191e0d8436c85df07f6031c484823b185a34240b584a5034a20240b1812e92135644023930f0e1e196c5c589092d19246e2028c93191e0d8448d8bb50bbe2fb25dac65b018e324436881f124e6215c4fa944e9237101464783610d460db436c881b224605ac48d85df17d1246e06381a5008622cca278a7e8f6b1ed40d544058d460db436c82e5123619245fc840524e213c45f7934110e6123c2af856521424374392861b069e05ac6748aed20ee2b6a5d7c83321ed101636c836d0d46246c3248bf919260b942028bef25aa4d048b2848f10e6157c2b290a121ba1c9430d834f02d62ebc6748bb6975f41742ac930f176a2bbc9668bae880b246c3248c930d460db436c82e5080a2edc67a855f0e262fbc439848f214243742a68d2b8e4a05acb5b4cf58db20db448d8ca38c924d025dbc64917f2327c5f79165092232ec83b8caa880b19241b68bb725c656441f483af2cca10125dbd30f06da19245db913320b92ede5fc9631176d246e1b686d905ca33d448d864f24e24d045f788730abe123c85090dd0e4a186c1a7816b19d22baa48dccf519261a8c2bf836d0db20b9448d8bef1a5615746518491195e45ec30a860f1a8945ee8b283c9199134ae2ac964f1a65323623a9554923733d464986a306da1b64172891b0a062fbc2488c8d197243046574c8d85ca0db45f7848f018e34ac9a092bf0b16185430781a9191934ae2af943d2c6234ca67ac6a322462b42679c673268533c6439855f21424374392861b15060d3c0b58ce98802154a648d63118192fe62b193409237246c6518ce904760fec97195911a120fa425183ae9753053ca3849b1809e0134196491b99464c3c5d446a386da2db41b686d905ca3244351891b136226ec4de8c8f226a33d41b08b5319e6329a4d8c91b0d4632441b686d905ca44d4678956d136226bc5a78c8f0a660d84650944f17f133c61b686d905ca323c1b08cf5149a0b5c6784cf58c9e14ca507c5b30b6a283a679d44f17f933c62ef869f090a2fa2648c36d0db20b9489a86a31236324467a956d169e33c429982d70b5e328489882cb046a2e9c336905d185a2224443917b108d32461b686d905ca32446798d2b16a64e5c6534d2b89a206f48de855f198a2ae2679cca319f62d44675c55b090a031c9e3959e992332443258533a68249c45f7853310e6428486e8d2a992333ec6368b5092371a8c1b686d905ca3022351d13506821a8c679891b19ea339c4d889af169e328416b8657261e0fec2ac9131174e18c4ab98c2c92370d0435181bd123633ac5a98ca7261e20246488baa99e70d04351913506da1b648ca8cf519ce2d3c32b918d0e1e458c82e8cf3174e16e4660519586821a8c56a891b86821a8c48d518788f616a28c0c74324e1246e0de891b159945ee29b885ea26b0d8c64751278c5e10da891c6d9190943de28196590dfd1e6e40b879aa15b0cd419991a0990b0b942b18493190941b62308588a00b14ac7bac655090a0fac7ba94389feb4a2c395491b88f6246a67ac1b119e9350e2428d429ce318ec1564c8f8db2246248dc5571235302e2b1926498033004ae48c0a965f0db444891bd0ac62da250ac673165d246e2b585a692330b941b693a10e2a246448d46a38d4626144f4836d0e3a06f450a8b6d1986323a50ac1bd0e3a330c69382b50dea06f42ab82e506da5af438e838106f60b241668ff507f62c5c738855f20da46f44448885108a1d0c80290ad0b5614ac03c8a14a15b117c24388ff0cca4672802c3fb0aae01d409681690b2e285650a91089feb1bd42ab836d0db22d1c7b896651a7d3dc603e812d2b611136226863c9ce315549258d3f0b4a1adc3648b349cdf06f41c04d438caa465269fc5a52aca169a69bc26704de18f2697c37b070534aeacc834e8d471a8c5554d27837a0e1262cc38522260e02351c98505ca0db462c86a32d7a2c9c6368c931819346608995aa98db0b5c6364cad8cde179a636c6572461316636c8985192606f462c8cad18da345616b838498db0b941b696bd18da2d5a663c66f287131664c28c59130a06f438e8cc2997b06f4168838498b306f4172836d2d7a1b645b48c59176e19b411d905d10c622140b5874324e232f42ad964498b30b2462c8d330c92459469b4cc58ab612142d34cc3870a0e0465bc2d106f532b61b682e50db231b46874c9386da2db2648c16b1859323e1b682e50db21a8c6028c6d89222fba403c5af073e201a62acb3f0bbe32ba616c66d2a41304e83b8a70976715bc99c4bb1a0ee2ac25cfd5e50346117c68a42e78b6a0b9c3a845e98bd20ed42674b85848650825a1c1812bd12cd60b2830c942b1b449fd8659086a10bc05f83a72b6a00d24f4c5572181266e3928999910a0d1e3a19177068e1c5a4c2c1b1153124f632986d12b5d1aae41985af0d55246e9d0915c923321cc30d90dd224d23de09083088d57582442f45358cf6504a268d13725a906c626881b106ea2bf447b84d103620dcc36c83692482124c5f7853505be4a5229ac49318da4af45f7853514a61aac8568a6c91ef))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c4a48947165249c44d88873183a437432d867d1645101e17296bd05ce14d42bb849d287a101c37792eb0e1e1b642b48b1b160216dc2ef86d111fe23f436584d90786551258dc6d90c924b544d88879175e33422b4cbcd17422c6c5db85df178d14d629a8bb505ce15a40de85570b4a13d45f54bb58362140c5f545358a6a043c1728bb50ca6177c5f696bd06d6482453b4bf5836e330a5dac53506822ed40de8cc297d7043c5f54b63aba21c3c2ac8b6297db043c52e4beb8a7e2a325dac1b1021e1b645da92710c9e21e45d78b04976b043c5da8ac897d3043c29f8bf4976f17bc94693fd225927462f789d08a6b27a40d88503021e1b6437a82e5173e2edc1b58a770c8614fc5b88713151a2c1443c8e3b106624fc52e86ff16160d8c18e8535209a017c7b74bb7976a0b9c4f481b1173e140c08786d905ca2dc429f96bd16d221e4419912d0be60f246a68b770bbe309a5dad69d05cd2e7e0878b0e93d327a41734b83904e16225b3d0a716fd2d36331868a96930dac5c64b3d8a0621f43a2909d0b11274694c912c93634b54a1695888e7f031c13a42e7a4560b9a26cc70d0dde1b2c27984d902c22742351c6d90926140c17295a30ea21ef44138869100626c435145b591ea217c3a8887910061c4c84f84af0c860e5c5808a8925ce296229fc6d906620d849c086fe85cf0b9c29f8683096e1b6417284930b6a06c428188f50e7e16c4308861d0e2621e443988051066452425884af225a1bfcad483db066a0ccc198816d0c0e511c091473f8db2124c17288f50a061a0c08795a310be1d443de8869103a21e4401912d0dfe1c4c9388717213e12c4257833506660cc431f861312120e5c1ed95a902da0d14091832d0eda20b430382070e7e16dc86786b30da22fd45c68b2b07ee561a39fcccf16ea4c3c5e545b58afe124c087873f0c2218742d985b50e2621e44398805229257bcad4816f02da06f46fc81af0f0a237c39d473f8db2124c17288f5021e217c40e8879238e1c5c938909f0abe0d840de8cc517ea333c2ef8b488a7f043c57942e7821e2bcc25b86d905ca124c17381b10a062d3439f855d08122cf4308861d0b661c4c43c8873100a20cc8a484b1095e44b437f853f07b60e8c19a833102da1f843b88122967b0b9436c810f0a062d3424995a30ea221a443986ff06621c4c84f86430fdf2d9c6a7473f8362140c24986d90dea0b94753908d2b461d444348803225a1bfcaf784b1095e0cd4199833112120f6c7c0816100be14bc84183ed00a20e2484483b70fde1fb43ec874108c60e8a173c493021e1b641728b3d0ab62da443c8873100a217c8a482e72bde1874ad4816f02da1cfc73349558db2013c026895506620caa507c57f141d1cfe2d9810f0ab62da443c87bf0afe1b64172834513621cfc3c481af037a37e25bfc2e524592d4686e834c967b2cf424986d905ca2d4259ec493021e1b641728b3d182a2da259ecb3d0926043c36c82e506c20d8c60c8b6696d31c4c938864319b1005e4d8801696cf28fc51e8c2b289e2de259ec4930db20b9459e8b518e2e39849844b3d85ca1b6408781bd0afe124c59e88f506c22d44667927110f221cc402885f229212c46f891112b712d4608786d905ca4e5c5a6836316e92cf617286d9021e06f42498b3d169a353c667864324e20fcc43d887910e631fc3fb88052292157c43195b8969b124c47a4b3d89ea06f4597c56f23052c9e2b891509647100424e8575217e101c0b5817b069e451c11a91069213040c9b848f384760d2a431c16b173d218633984568d4757bc2a6458d88c219143474411abce1042299c0e1234110162af858c821f101489a836d0db20b942998bef021e156443086150c1e193c4318b3d02d6124485f8b3e821f14cc351857f021e15722e2c66f0d35043e36c836d05ca2fbc2028c8f06c244d43518b2f0c2a18fc30786490e4a218c443810f16a22c8c36892730b8a140c64296272bba23cc19a812327f61d9c861877f011e05ca2e2d135080a29322a6c6d90df6153437f45338b8a1b64200853290c3100448445c58b8a101489a86a306da1b64430864f1682448c59e486197f24d048b2856516ce41dc5ab45c58db217141fd853386da0b9429945c5880a44d4351836d0db2218432c8b270da249cc59786150c1e218c392816b110e2da44798b4d0a06577409093fb0b8a06925b4c6a3080a44d48918a4c965f0db45b68bf90e262da443990a1165d2c9e6478361226a2c8e59391231645218620291350d4621843248b5196ca448c5a848618db20db43519135080a21845fc9133165f0db48de91630abe15945b392cd16ad218689a8b2f10c244ca484cbef091e4d04389855f10e6154c85090dd1a55153637c858b0b1203a41ef90ac8a672fbc2478d090a961854b324405991e0d841b686d905ca10145f7848f0bbe1534327853324e233c49a0454d8db20db42a682e517de101432d85b7191e0d84484855917d212445f58b8316fe596c6164b838e1e33025c0d2bf0b11246e43488670e8642849c8490985ca0db436c854d17de324c64783610d4615fc2ae930f018e2424336823b20ba30b444488871116447c3df8745123630345fb82d710ae140c2489131277218c46009555040e117c148832d2736163a48dcc93191e0d84351912317fa0b5c8988631191e) (ReplayFast.packedGroup 6 0x23fe3219133232d21762b192bc9077158c416c72925062212405c6790d621acc2f29101052708c40e88293041d1fbe10d91ce8f3f1ddc3cf93ca8fd3407c7a084ad20311f9e50488788fa709248d3473d862e4d4224cc4990e791ef63638d288d530f6cb0b46a38e1e43ea313c5632875171632985c48c431954b1946118c9a4d6a2e6c03d298116d616483848b6717bc2f18d528ad317bc6a7453fa62e18821a7c38505ae493219ac36b14ed0b9e0de848517ea40142d541e988e6169a0d8d68306c621e4733885e802f07a4248853f05ce2a040f48491002e0b9c36c86f50ad20cd4338834f03621494281908d209a15641b185b310f220cc37f8579258e464c35886c12b363df418f940521e2402a2d9d27125aa31521a7c56d0aae06f4a068d3f0b4a1ac43608b34866b15a40f4848f002e0b9c37a834f036214942818335211915a60f4849309220b9c56d453f83d21aa419883612c050cd62bc833487c71d1483643358a7e140c0f48491002e0b9c36c85690da216cc938887910e620cc86e912d0dfe177c19a8b5f0be62d7433b86ed0bca456c97593b907c50cd6172823906c65af4313831b066a17348788ff08b6715a4368853f0ab207a4248801705ce1b6465986430e2621e4439883321ba44b42ef85f3167e32c411c83630c4e0cd22b4c53f0ab207a4248801705ce1b6417285b324e2193c43c8833175e44b468e85f31a364f4c1b496bd0ad116ce6598b71195d15362bc92ee8a7f140c0f484910926005c17386d905ca272c4e38d0f0c862dc43898d0b10f221f44198745225a17cc2ef8d0d16ae5af42a683692c5514d6376963c87470f142f1434f8ada49b219ac6ed0cee17942e693b906ee59720f7c233070907a617386d90dea14d40f486110e2621e4402880d106657bc25786ff0df60f6c19a833303de25247508ea70a4a16742cd857f0b6507be36c86110e2621e441986ff06660cd437d83db0b62005c17386f51d423a9c29285910b3a166c2bf92c71bf23a544eb951883d314d429f86d905ca23d400b82e710be21743a887d3105221e44058869100649c484f87130dfe1becaf784b1095e185431f860f0c860cd4199834f036207a44a4854d0abe16d4338869923260b5c3588e5914a907a642f88790e26190c31f909f24e223d40f786710d320b5c5ad81e916490d3e1ed812105ca06f41c0836906ee0d3c0b581050342048c2ad876d105a1fa430383a307124f3418f8207099e2e722d9cdf92a323a5229ac6d905ca005c173850309f6261429a8e550df23aba2b4cadf0bbe293a29ac8f510be21e49388717213e1c4c1b0863f0c8607bc33894390d320b5c59f41ef9a3a27744ed8cb316be513c60241e98ca615a20b6c5f30bde307200bc10f05ce1f9c0b680170d060b9c08786d905ca23d429a853f03d207bc2d886110b661c4c43c8805101a20cc25884af0dfe1bec1ed83330c0e1f9419a87f30ede048c08183b9099d07be36c810f05ce005c0b682e511ea14d429f81e910be21e49388713199e2fa431f883a83d332d468f8c0724e2194c36888792bba201409084af06120e5c0f481f103dd14d627d88fe82db005c32a82e7021e1b6437a82e502da23fc29a857f0a4a1a8c29f87bd0ab23a6472c86d115191ef629f810f0f7a184430e871310f221cc40291492c2246cc3f747bd821e1b64172885f10ba474472c88290f7a21a401d86d112aa274460846a38dea0b9c00b816d11fe14d42bf85251362043c36c82e511ea34d42b08c7f18821c4c30886a293a315842a6453585ce1b6437a82e5130a12142ad81bd211a42247538fb91eea14ac074938f23a205440b081b507be00ec81f8f810f120ccc026874c82db13d42818985090a156c94f4017821e0b9c0b684911a4a14d400b81b10a061bd429286d9136232d45e08d1f0a7e301c82685df06c62d824d8c559211915a6368850328c105b637a82e7002e14940d8810f0db20b940b6885f10f223d42b48b6882db140c7504017802e0b9c087816d16d221e43f385570db20b945b7494980a2013426748ff85ce043c573416d837a005c2ab857f05ce043c58b816d0fcf1244573416d85ce043c36c82e511ea15a443c880510be37c46de814b15ce06bc27d95d702661e1c29f87e6802f043c17385350afe1b6417281bd11ea005c5b4887b10f21e94402883310be57bc30f861102da27f46888d3d1a6a13ecaeb95ad1106180c29f8121066a0ccc60885df06122dac0eb836304c252cc6f1416d85ca1b640878b6910f2217c30e88052bde21cc8a481bd0afe56a40b684fb2bae14fc8888df882db043c5b4887322921874ad4816d02de06f417389e5141d005e36c82e5021e0b9c29a88f50ad221e440280171a2234d427d86590a7e58443f7c6d11821005e17286d9021e23d42b4887910be187440295ef10e645243df855b037a15fcad48e6102de05b41a280168ad31c4c38b909f0c860d843f745358926124468844078ab63a9a173c2e70a6a59ac20344d993a24b52203c2e7079227a40d885030a7e14d417386d905ca101c3218b710e2621e4419912d0be615dc37792eb09b20dac53844d98c861c4c43990dd05ca5af468b8b191712177c5e2440793d206c429a82e70aee1bbc975840706d629ca203c2e52d7a0b9c29a8577093a50f4281853f0dde4bac2038bf11846)) (q (ReplayFast.packedGroup 6 0x1c9444287430e26190c31f86150e2e427c44587451112447c281891b0dfe44b411683470da20bcc35882c5002e2c0491b920d08be07f42c7828f02ae039c3d942c5845a1b4417986b1160248dc906845f03fa163c14780e7058a1ec43ce83668c0f2664336899b130a140c36983470baa0bcc1b88a1b14121c8c95f8887110a16244198743225a1bfc389822d07be055c32186070672208c3e64a1b933626144cc8565068e1b4459a499b93321b444cd88732142286c8b58a9a966b41dc56f4a1b964a2e224cdc6b70ad6266c4cc86d3068e1b4450d8b45190e5a0c5b24a1b933649c436893971669266e93886d11336094450d41eb8cba07aa4cdc6d1133249c43698347168a427c4cd8b64968b49c495e85670e26427c884855f16b64b345a24b25a6562c9259bc36922152cc60b5887493332664592c6d11721266659f899894372b049cb8a5483d707aca9b499b8d721adc50d496b86d25902440c55f28791e3601d803f09691a8e1439142868f0d1c368878d11020da435186d30cda1c94442874312d645dc84f816b21ce29524b5c6a3068e19b4369888106d21c94442874324e21e34368899b12d225ac61a909b1899266e35183470cda1b4c44083690e4a22143a19271111220fc3c686d1164a5ad44cd8ccb1a66288450e909a964b286450b8cc9213634c24cdc6a3068e19b4369888106d21c944428743213e1a8c1a3866d0da622041b48725110a1d0c938878d0da21ae435b899b143759c49708b44933732e44f68b648d471a8c4ccc6d11609220635186d1160a0d1c140878d28a2085c4408b250da22a6a440c6d115fd1e363688b6b0d460d1c368899919321e344c2850316d2220427891650ca22cda440c6d113351e3635186d113323264440878d068e266c3688a1a964b0dc49824a1ba0c645942aa864f18dd266636889990d462c924ccc347002e1b54440878d0da21adc1b79163110e221444588330e861d14938968313322614281912d0e262da437f863f06fe286c66582d7168926660de896912d62cc459a838305a6570c24393c891031b445ce8881130a1a8c1a386d1133232645da899b86e230ba4ccc6d1068e1a8c4cd8b2506de26624cdc4931a9a3254369866d06de266c5f748818d461b445fa888116c22fb46a64b618daa21745924881802e1b44626478d8d460d1c3688369178226142818beb17ea22043c68bb71a6a34c42788b7519711e3600b878d16c12fd664c8c8717db1b4c42e4b7596ea1b4c42e964f16c92dd6b278b7491030da4328836311022c925f5c6a30da22c945e089850a060da41a386d10d6e1b4c336872512362214445912d0dfe1d0c3a292710e26427c31f8643166e005c50d8ccb168a19cca204a1b85e648541168b07143e286c2fb943d0abe2e2a59bcc6f166e593c64b4bc197822fa635b856a97830da435186d1176a005c6268bb7802e0da462d8b2513331b54604899922c52ed664c8ab122ca190c3278651192e31bc6758b368d471ac43518bafa48e26125cecc4d002e321a5c5c58b0b12055c07494be8d471b445c586a28f1b2da462d46a38d46140c3688aaf0da21ac41ba910b24224b4c31891090e7221f42af936c8d471b44351878d167e15e464347df86ea59023c6c6b111891a8e28186d10d46157c57f8b69155e510c58046a38a060bcc941882724d203a4249878d10f2201425881510d451e362498717213e471c40e8805096205440d583670fbe1e325cac6b90d6e06041ad863b0aa52d7e94c92708d47124c43c8873100a4524258934d214a0414091809b24761d9a1a3c6d116be26141a386a317962dbe35892468d471a8c1a386d116de4c4c5924b6f8d621abe33f87328d470d1c368932b06ee2c921a3cb89068e4cac1b486d116d6458c4428aaf0e865a0c00b92710da22cd49878b30868f2e245af89850d5e0d1c3689313155d0d1e368834716de22143a1968324e21b443518cb9261e2d92351c8850e865a0c93880170da21ad461a896b0d462cc25b7c6d30d6e458c3938d310abe49b21a3c6d30da230245b78017068e22148b18c5a96df1b4457f8aaf22ca4b4c3288a548d5f2e2436886af16dd2e465578b8b802e2a6a2b5c56b24d91abe5af898517121abc3688b8b0ad62baa5c5c6d117122d7c4c286af17161adc91e8aea9717100457546afa6561b4455786d3257a157c24986690b621b44357887b10f221cc5c5883f26a245241a495b92b520fc459a868108e640e458046af89261c4c38b861306860d1435788212b512e2e249887910e64d448a483492b72350c5604b5f96be2e263688a6e96bf2d7c3688b8926562c925c4c6d126562abc0878a9a96bf1b445af8bc516df316c00b932b15612dae62d801715612d7e2818b690da21ac45af4b698daa190c2f9943296bf43945af4b61992e005c62e4b5f97222f1c00b921106ea2e525aec6432bf650b43894b5781de035259fc37525f52cd6637801718692ca635b856b24952c9662f801719312c8e67d8d050bde33fa58dccf919f92c663668b178dce1c0a305cdc10c15283e43b883726cd282628186d3259127f633e84528d4707ac35149e988a6275e1f383ca93a3190c2fc959525261a424e5c2d72d1d271e3db822904561bf240cc64f0d4a206493249b1a31a4d8439388210d4a302a4aac56f28b925262b286dd232d) (ReplayFast.packedGroup 6 0x2f065da81b1058a2efc8b58a7108d317bc2344bbf83620b1454f8a9d090a4a3454844d1952e0b145df84d114d52efe9958aab0362043c54b4a05873e49c4959928088d31b4c5029162862b192436986650bf22efc9ff868d0d16507c44895950dfa0e7411180eb0a120c542344bbfabbe480493844d189a245aa5dbd0a122d52ed61628bb525aa2a9c439932b2142299c8b58a92976b06c40878a929757452c8b183b5110e13a441992ba973b2b342b38aca84c309940718260972f18041129594972704d45c8d4bd0ef52e2e1cb937e971345248644b75821e30e25b5c5031309071616281c509a246b20e2c2c5038a21e496a41c5858a13440e242bf86d20dc45479641152d071615f81b10da6071435887230cc219b429492b120ee2cd6554932b14d114a6558932b14e10d0e1e18452838b06c415f810f06860b1432485290cca0d040e289850e3a06f46618a9e9437055c0da919f067120ae2b784e8868706c408781c5057e261436982c5257a0d8c50d8343148e20ac5f48c6d15dd286e0d886d319460b12173c6cf05cd20aeb5296a8857f0b140d886d3057e1924ace9340857f20ac55342bd857e0af4a5f482b83621b4c16292d510e64284391866d10551e6e332866d17550b2e43c8712838b2cd416581b10da60712165c2cb03621b4c59a91ad0e461c9c8b5860f0f362a9c415d32b14cd1e6e281871310f2203441986ff063a58841a3932b08cb2ec45544347982629a2165cb3503621b4c08781c58e46183c38981b105e621f43a2887910661b4c549889d1142140c89683470dfd06c60e281b1058a0b2c92488732142119450d86cf156a4c4c5508369105511963678b6a838b071450d82c50f3606c4165924910e6437436786b50d6611942b18af10802561c52d95771541119616281b10596492443990a108c92dae5b58ab4964b0da498a42cb8596286e162864903621c4c43990a10d9e2d92232d1bd14350b2e5ba8b2506c611943678a5b038a0b14324871310f61fdc41a86cf0d6a1acc32b82cb2b0e08fc1f89263158d2dd6162864903621c4c43990a10d9e4cac5b24b6b83621e6c367855f0ac62e545784b6596ca29d24cdc4f726ed06c60d8899a96c31adc96e479b83621b3c3cd8b1092330d8c48c44859a86121432a86d10d6a1accaa0894505b649742ad85e123451e6e3678afb08ca2cd40e2847b0d3e0b44907862b0d9e1adc2b58b6122c62bc458488d30f352d86367836922162d845b2d16b15412d865c9836d172d2cd64428743141f4b5416242e7a83a0b9a0d8c1b10d9e284c5784a098302154a0d8c6cf15ae124c3678b6f038a0b143588afb1412207c563922b15422ad4b278ae505ca1b940d88a5a94134b5443c880510f61fdc249839f25ca54f42c084ae903f0dd490847f9890a4a1a342c47507ee19cc4c484532b9e178431044b389260e7c259460b820605249b9441387e6124c325839f0b5e283c43b91ef103e207441a87f7108e20148948413081e19a4259822707be03940aa860a8bf71ad4359954084ab0e7c3fc9366838b17ec12a86cf038a34145b68c3c8bf7095436781c5187a0dc41b685fb1759071634281c50d9e313c5048685038a1b3c69d8b6d04a9282634281c504aa1b3c627837106da2822342c6850abe1adca1e86cf161a0b143248b350e2621ec41a82550d0a159416286cf15ca2b1c1e49129168b17b45844b358d9e2fa457d4685858a4b5412a86850cca21cc85087230dbe286a592c6cf1569286e3678aa0941332249958bb88d0b1b3c58641c584aa1b3c0e286851a0a352442e86df18c91a1612a86cf038a1a142b18afa8d0b1a1412a86cf058a4b5443990a12b2e465a342c2550d9e0b143329283110a1ca41b48649230a05ac95e86df0d720d5c3428c3091af1b7c64248d38dba592a0e2c2550d9e1a140e28d050bf630f45d686a386e22db20e2c2c50c920bcc36782550d0a15fc4698c3118ca4cac3328b9325aa21ec439883f214248bc0e28c47186e2ecc63085ed0db64594351914c91a71b3c12a868511a60dc455a932b14e9234e12a86cf16da2c32342cb0d19262a822fec6650e510956162864904aa266c36786b70d622c341fb868514ea491c57d87130bfa21cc57890dd2cba15e41ba8553156a2efc55045fd8d9e2b5c2498a75058a19242d7871310f621e441f85fd06ea2ad455082e52afa217c58486e50f3741dc57245fd858a19243678ad70e2621f43a28873229221e4402849305e61ac439a94ef0abe2b949a684f7236a43442fe84b08d0b266c35890e48bfb119c3d945fba65631e212ac25508cb1b3c56b425588ca09544cd82c50da21b3c35885fb0afe58f465f855d073e118483a962f211117ee12a899b0d9e1ac42fd963d1a5917ee5b7899a88cb09544cd86cf0d6258f469d42558d9e2c3424982c50c921b3c46b88d3158e0e7c43a92d510f621e441a87f70d0a20149b391292a7a4bdc04c84b3095e17f42fd846504aa520405a41c590f2201443d87f7106a124c324839f0d0a4d9c89492f7096612bc0e285fd0bf609540aa81dd0f36144a4cdc6cf16212666b3e8712904717b45a647cd8ab6413a3d9c1050f630544a7246158af64baa162c2c50da21b3c58146078dbe2462162c6d115a22c941624347845a140c2c483df17150b165c489991336261433686d30c0e))) (q (q (ReplayFast.packedGroup 6 0x17e496a8315228621ec5a782b5106a56540eb873e890b0b140d885f90c9214a496a887b10f220d441f884510664ffc11a85550d1611845cd82bf194a533c24245298ae20b1429481b08ae30b140d88a67062a29322aac66714cd14a62fc865d018e4b5443d8835108a4ffcaca89d1072e075c22f95d30865142650981c489b32dbc0e244d783024daa268cb3f038912d621f83948967157c8c342358dae44920e2c1c5046a2b62254c01706c62cca242c6d50cd6176211ac2c525aa06c4242823510f220cc44181c5161641dc0e28ae6890b12140e284a90cc62c3a254c2c5036221e4419823510f620d432486d50b861bec25488f50a1213d424a8985252e0e744418845107e12140e286b70d62176c2ec8317076a12cc345882b1a4912ce0d886d5046a21ec41f85db10f220cc1628835252e2e5caca81c505e617340759143161d125636a84d8890b121411a81c5058a4b5443d883522522b22127c1cd049d121623a85fb0c76195411a81b1058a192417392d510f620d45c585c285cf2dac4c286490e2621ec43c8835100a20ccaca912d03ae1a9447b84b084c713ec9404235858a08d40d881c504c6121415f82f315b218042ff849324e211a443c88052bde0b9c83b89e4890b18042f785ff05e6335451c8a351a060b9e1cf84930c9249c443a887b10f220d43fb88050dee54f497b84b3095e0434072815524b5098e11a82c50c9206c42f781c505ce3354681839f090a351c3898879100a20cc1314485858a06c42f781c505ce2fa469c42e785ce12145f48235057e07140d882c520ee11a4688448585ce07145f48cee85cf0b9c0e28ad885cf08d415f81b1058a19244c2871310f220cc1cf880504c759b4a96423585ce0b140d885ef0bf207143588485046a2c1c69e8d4b25aa21e440686790b6641dc1da93931a4908d60d884b5090a0b9c16285ef038a08d46778d39002e322c99584d1177508d616281b10bde071435882351a0633dc33785e3076a125211ac1b1058a19242f781c516d6124c389887b10f21e9440284af072e170432a86b50d6619cc23a95410c421a6c11a80b104d20ad4405826316ed12d616281b10bde0714631848505ce071425a8c5089a3134483b8d10896b1ac433785e3076a0b1432481c5036212d44c2871310f220349c99077189112d667b8495a5aa21e4406939320ee3392242c485198e12140e281b1058a17e4683849517a6134483b8d24892b4cac2944485858a06c42f781c50bf212146a942e783620b142f785f9038a1adc26b8d53092a155497082e6892b1adca1e82c50c9206c42f781c509ae340c6a3871310fa1d1443c8833100a2dac2b885f91aa6195451a8a3907f618042ff82f30abe162422f80e916c2151421783972a5a12bc25a8157092a496a2b8c1b1058a07142f784d71a06192435b8b291a8e2dac389887d0e8a22042c5452998ce005c64d44d78d62586c0d882c50bf2071458786d10bc2100432a847525091346140849103621b5c27d82c505e61ac496a88f510f2201440688332bae220cad68121020e180418493e106324ee42f442bf95720afc0d88aa5002e2a421a3c375237d0c562fc86670572450a15fc2bf038a2b2215fc2c5062a0afc1ba93d30abe4b544399149068e4d3215fc375057d0e8e26783b525550afe18a8677057e06c416286b127a6157c96a887925625904655857116d6157482d84d725550c5618a87df193d0c56162837527a6157c96a887322920c5215fc1c5058a0da415f8ca927a64b5443991490abe590464f8315862a0d1e0b59314862b14ec24b94ef19390afe1b481b1058a1ac44b582bf0cee4f4c2af92d510f221cc9589149164a05ac9a694ef19550afe1b48b37262a0c540e289a5134e02ac0bc82bf00690c561b4824b22150afe33c86b1074507160e282bf062a2ed42af81b1058a1adc1a3810f07922a542b2846917290d1e16281c50a520afc18a8bb503621adc3588ae1068e4cac54783c909a12b861b4855f06e2227c4518a8f21ae442c60194510c620e8c01a4347838a0afc18a8bb50abe06c416286b7068e299492589850aca246e1e48a68868f175423483468a5314a483b82be8a530c540e2855f0d6e14a448d943d1575246e29481b10da649c443990a10e4a19b45f54529862a2ed40e2855f03621b4c16286b709f615944c2924b08d24b5448d8873283e4284562872508f619b434f82d114c90afe18a8bb5038a06c416286b7057e2cd42af86d315c217bc8b18889110e20d4419928d110644b42948aba95c3157c5704b35857e0c545da81c50abe06c416286b709a22cd2570cae109f61594502898524962b0a59ac6d3175513462af810f06e22cd427d8565140a26149258a6526562a9215fc315176a07142af81b10da60b1435b84d11756043c15f4bab953a4b542f7887b10f220d4419928d225a2e565488529a496261215fc3150a620afc2948a8f26562982294c52903620b1496a887b10f220fc419969106364a5a268c315038a157c0d884d1153a043c5ca8ab089a307142af81b1058a17bc36986b70d622eaa234c4fb14090c565da81c503621b4c16282f309a2158c2498567130a4b5447a887b10f221cc41a88451066428418a8bb503620b145e0828126562fac83b8bbf021e11a45584beb952a043c59a4bc1978241dc54a916b14d1) (ReplayFast.packedGroup 6 0x36c19380ce84ab095454642a784aa391c36385b70b7216f435a804d063e053470e8213042e0a9c87790f104323624719830b1cca03744a88c21175617c43db42559c8e09542dc85bd065e24b470e8217054e43bc8788d891c663814a528e650586373c4a18d6904b60244a0d42c38b6e025416185ed160924b6723833105e616dc2de831f1b6a24b409f808702ba07dc6cd492d85e6391c35e85b70b7a1ad40888d9b03ee399404585d71cba2fac3838b10875b036ca578327a3ca0ab63c281aa84ab015402b8bd4804b16dc4968255004601d40128957025e529212ac92d12f218b431a86c70b6e18942dc85bd0b762f4ca47946d16ee4b14164827703ae43c40fb82ad0116021c04e8035151a02c43128635291e1b1436385b70b76031c1d6832706c232646388649171a047c0a190bf04a92e362db8c99016218cc362819b0aa2095663d825519150c9e2db85bd0b7605ac0c991c5126e0d8464c8c7119160c9c63d4b778c6a1b1c5c6836116ee2e625e9c6350d8e30049628b7797ea0d6a496c9790d8e1ad4185892d0d6a1b1c1858b7718062f4c2dc86b50d8e0c2c87882bf0c5a18d45aa93fb1732451c06982ac980f36bc6e185d71b6d2f4e5bb8bcb86c629725bbc6b50d8e0c2c0eb86350c4a2ebc13d86c7057e1ad45bb4baf8b6e16e415a82c905ae2f2c5e98bd10c922ebc603492d8b7243c431686350b6e16f403b8053125a07d416482ac940328046ee4c07a53a56524bcc5b90b7a0a0410b8e2d1676081c2dc8a37050225e45aa4b3b967616e42de8281042e301c7164bd59b6a0c7c70e4b3b8d6a1af438182810b7230545ea8017167530661bd837e982b16e42de8281042e38b2608d19f0355301e558820717311f06371866b06d61f025e8c5b70b722f445e985ed17952f566aa8c69040e2f52602cc071d012e566028dea8ad32e542db85b9161a15a46a94c0d981a0f841ef8e8c981b4e1474f4a258b6e16ec5124c079d26175c7114c059bba175c6fb4a3b94763ac25f3ce790b82382251dce2d0bae3a2a4bcc9791476081c4964bbf9d6239fc2e08e14974f2ef46fb4b7b974e38f25aac6350d8e2efa5a4cb4917cd2cee6818207187d12a65bd8b3b09522d52237c3dd08dd300e2db85bd170530068fa836506c62f9a21ac5b70b763a741d8855b08692fde8578daa97eb24ac496953497db08941148e0097d716e42dd84df07952fa66ff85c11c3d2f062dc8b0a977f54d41ad4bbd9bd2376a5d5c5b70b722eaa5ddc6c70d6a0c325dbc22523e12e5e2de85bb172d2ed617d8e0c975f199c3318bd0975730842f68c26974f36742568e3497373854722825b1aed2e562dc8b94972f24dc8d54b95972a17e42f68d54972b16dc2dc90311aa12e2e3448e44970708cc0fa4b7f9bee527c6ef44358c6616dc31285bb07d210d41d84b77a7f602f48a34b6f8bde3ac25b0c11529552d3e31586310d312cfe0d8965f26912cf62f98b0a966f03840a881aa966b0fb48e54b33930a2bea594cfb9211a161c8444b258c4655724d7c985135d2b8602080451fc22ef48114a3f892e4e5251cc64f0be650ac9384a358dde127444046f788021bda509c67d07ee1172507d1811705282603c80750a4d2816339805900a60fdc8d249e58cee1bb4b0349d180ea01e429549a78ce618a421d869692d70f9c1f6845291ef0ddc2b992748e8f2accb3087469103015402c84f2903f0b8419894148e8f207c559874711022b8c2b28af891032d0c55947478abe28fc51e874690571b04ad3481f95660dd4559855f0e6a100435f8a089017044498e47ef80b254323efc6d90dca2b923eacaa106e229d23a3c1812b791cfe172885e8a1319ac284471586c61f5237bc67d08b91b461f283ca8d9f1c3cb0e85528c2b06c4387849d0aee1bbc8a996628c031afc2a387308bf7052c8d045e98926217a2e6c5af0c92455c924434d8e8e0d322e1cbb710e516ce938920126cd15c61b6943e8aab190c38a450986d62dfc103921b051d13669f1835706b21ae436082f10c5618c412690cf0bc60e3401a44d185de092c1ae439b892e159c36e92c0862b027c01a42e78c924592162c70f2bc50afe0d8965e838b2aa400b8a9483631ac416281c503620b9c18a86d7092213ec15f864925aa23d443d8879106a20144068833073a12bc25886ff0df60e6c08381530bde132c2b08bae8997132c8cd83b90632116c09a42bf8a1213442ea82c503620c5417384fb140a0afc0e2867709221b5c2d786d10d62283c43c880d1066217c958941f0746157c9758685153d0e8e36b86ff06320e8a268caed09b206c418a8985092a0b1215fc2bf19750b9e2aa81c50d620b9c40f82e7058a0c540e281b10da21b3c3589247152a005c338898516d6149496a84951562464c2af92ab167a178432a9073073e31aa173c315036213441738c45002e32022aad22b038914a65558017152d0b9e0e28b6f03620b142fc82e70629121602787ee873b0e742ff85c2862b121418a8ad4890b121426c82c5038a06c4358919315262b3c2af92d50a5215ec565452990f220cc40686d909fe125c8cd86ff063231fa242c50915990c56242831503620b142fc8649038a1ac4a1a86151595121626c8ace862b06c426c82c50c9213442d78509090a339c63b8ba70476199c18a8ca125aa0fcc8ab43158cce)) (q (ReplayFast.packedGroup 6 0x16b4223844317ea04f47448dc31c5237547098389105e21c40e18da90e7239cc012871f0e42083409187670eda1fb43bf873b0f2e0edc04d809921e6130c2b3884702ea0d243a9420d9b5216f42db8b731c260bf4732413d8b7a09542db8b73013a014c020914717d6111c2218bf50d8e1ad435e86c50d9e042403380d708520e5c31686350b723014438873906ba009406a8281027a2fa42e08be729a6381c2eb87f315621e841b6820c827b110c2238053008202748a386bd0d8a16dc57585670ac62b7c57a84e9027a11cc59a82c72731301636286c7023e066c6df4bf584aa042421485b70b72389c7088e871d5617042eb8afe97d702740298041228e1b143638131023e04040cd8943826201940348429088e110c5f58e85026e0e249d6425581ce03a436286c71286312471c8053013a01048a38255026238fc0c9819b023d09560298041013a451c12a8db103c237345fa8c050147028c3b48787035d30166d881e10d8e1ad435e86c5088e1b3c0298041013a451c12a812108520e5c5bd8e3f084a166c2ae4bf59b62111c0f086c70d6a1af436286cf0afe38fc5eac4250ab92ed69b294f096df0f4488a4a0187aa4452438c29f01a904a68878128885339fcabc8428886b03c450044299cfe2dbc2db85bb10e210d421494791ae52896082874e885339fc5b78871086a1af435a870717aa28942db85bb076210a46b78d6d1ace1be42c3855b15f521c631a85b70c4a16e42de821910e208b411382211c06386c88281f490e308642dc85bd1ca6087c1098e28886b2ed45ea8c3f1cfe2dbc5128c0d086a2f5407080391cfe16dc2f095091d1110d673f8b6f144a10d45da8bd501c200e461f8c0d17ea54247264435976a2f5407080390d7a1ad43838c3f1cfe2dbc2db85bb086a21c46d283b10bc2102474193c30eae313a438c6f915f639fc2db85bb0ab60ec221acbb517aa02c435e86b50e0e30fc73f8b6f144a30345fa88710df210d457d487190e23a0a5dacbd5187e39fc5b78a25181a16dca3b8c4d28e6301472888710bc23a0a438c22d17aa038401c8e7f00a24f0c3ab80390e921da42db85bd0b763a741d8808b081202dc438800d04a2048c0fa8bb4980b2f5473f8b6f144a51dc626947301c200e435e86b50e0e30fc60680470d8a16e42c38e4f0df208b46178c511d0201449e187490eae1da462a84f718563a746c6807901162d8461a84ef180a348262ac62d0c664efc6dc805516c2115a628cbf51cfd30be5ea8e7f16de289407094a9185e2fd47404c2f812600e42db85bb27861d5c6174c4d97aa038401c8c3f1cfe2dbc51285b70b760ec42f08409032252a404980b70eae31349e18e830b0e3a02626cc4d045a529a627c0b704d6024c6c780a51ba531361168e4e982b1af435a8cdf0e02338a50cc5b70b7217e42f98a18905f01544174b6f9cfe30545b74c4981ce03846b24c4582b2052c6dd4b6f96de2f52620c051009e38825b7d31b035218b431285ab24862bec34b8b6f1d6130fe0ac8c3d82ae394261bc0e9294530d62dc85bd042530a674f94ad1d11255e70d89571c91308e2dc9497185220c42fc8c229863042c5d44c2faa0a0ec24bccde71bb604246ee81011b3236b419293d91bca1d9c4bc4bd5985e37ec73f95791cfe30c46ca8c3517a930a62dc8c29292d30d62db85bb089e3aa40c68199186a10241d84c359d163a5c7518eb11aee375c028803901ca53c43ab94231cad2f560de86250c5a1a5c9218eb117aa2eba618cc151cfd1c560a489088c9b193438a4c2f9cfe305473f80cb0c5a18cc5fa8456985b1d6405a4c2b8b6e16ec1d88e8f081210a41358d6c984318b43198456983b0f4caab4c1587d23a725c5ceb117163a5a5fac5b70bc12fae7528e85098e36fa5eace971d5a1604751494d929a2f5425e84bf1b6d2f5674184c71b75078602a811503c12f4e04894eb274e02d25e8c0e123ed2f0635e86c500aa01642774baf96de2bea5d5c05326612e660a5810b28cd0ab63b982ac971b0fb4a424b7787da14b25b7c5b70b725192417c111228d029602980a48da316e42dd86d0862b143c5b5851283c316f42dd804106290426118829b22b1004e04980e3016900263c487c70f0e1e4c3b481530076089417d954d02460cfc19c80090026042408386d90e9a07740f087510c9a20bc1ce4b3b812202d2500c29f253525e617e812292a3165c29347b58d8e1ad418694868583055c07387b50581250e06d80e71b0920c62f785ed16190cd68f4832c85870cc459c42559b6204446ce40258b6e00944a18951160a09541b48a8d156e0cd4418897914ba076c1618e1292f300941b482551286254455b8335106218d431282c904ed254601283690c6a1b1c85a48318c5a18d42dc90f1290e0aaa12ac5b90b7a25e410b8943004a0da431686350c4a442c500883104aa2cec4a1483183ae250c01285b70b72300c16b8baf06d62ac464c88311935095612a895094031b1c35a830a92f30b0c7584957864a36ca4a8ce53063638a2012c02512871af435a87030b72318c2db8c5f16de31a2496c6bd0be31ad438145698b7216f4118821289c728046f040a5808616f42dd80a5022600d2161c6bd0c4a1ad490487030ad10a9e172823909c5095634c8bd0804b25e45e080251cb61b1c35a82a71b6a0954405830c819f) (q (ReplayFast.packedGroup 6 0x12b472541318da6257c4db89351376179419882e12d5207f437f855f065613d409884bf09da26a21ddc8d5008a011c0d8932b0ba226cc4b48017130d0d7684f831086930c44328913306221944389811f11aa458c1b4807b00fe01f404085d521da0c443698879069217cc1ae8a1d136625a433a82d1002e0aac124898686bb16c402280470be6173c2e88653036225c44dd894706ca207a1a4c879106621ec41f811f11aa458c8d6855f00fa1b4c00d86fd0df6200442c84f5076a12f418d8961027e13aa188c0a511250b1e1f992a68567013493f42558be6285a106c4ff0dae1bfa09ec63f0c92190c9398a1c823f04f4874811e833f06040ce411f938a48a44a9813d041a0954514811f13f60acc2ab82c7037a067a163c36502d606044c782e304722d448c542b383b619441b289c500fa010c02280810e3621ec41a90b70b8e26942ac8f3b095a5a742938fdc823f08340ed865106ca010402384930e3621ec41a86110b8e2694310811f20ee25dc4f182e10dca23d212ac045008e1b342e842538ca20fccb00825310910836052890483c3055c7a2413d827a22c446a88a7002e227a09ecd230279070e324865111f105d64b1893b066227da09ec977148227149958953066201f40218041008e020409e8f47034e06f4297413da3120dcc6a0411f947a17b451b40dd96be220a059cb6b16d1029616495d08137015c029863b0c5e0aca00ac5c1002a1aa204cc0f12ce9019e34483df0f6d016e012809900b636b40cc8dbe80b7026402d8025032a37ea02dc099004a016c0c581931be5016e04c802500ca10a41cb86c50d8e16dc2de811f014a016c6cc8d7f020603746ef8b730ad2376c5d38ddd1bca0bf409193ab2969016e36286c7023e019c04c80650b6e16f40b381990136037c06e8e8f0b420fb429384b71c7e2dcc6d38e6300b6383a04dc199014a3642033c09900ce02cc0ba81991b221b1c04c8067016604f40ba86c50c6606642a886b50b7a16dc5b990f501be3a3c74d85bd013216dc5b980b128a61b446d38429072e16dc256809b1d1239747048be71b41026e081809a82eb009403284291bde36646bf84ad0206037c0928ded0ece514c3688773298e37aa09ec5bd0b6e2dcc21483970d6a0094363818b1bde36646ed8de5062212b417e8ba717f502ce2de80990b6e2dcc012806501ae1b1436380a5023e062c94d829f12f1019e36280990162009436380671bbe37bc6cc80dd01d6040c6bf8ded08860294a298deb023e05ec04dc4c10135019e04c86330d8a1b1c0cc818b0aa2047c05280b3027a363c2608066827b12dc06f80dd1c7238f436884c11c6d02ce059806701ba38fa033cd851b16019ca4140b38d8a026405886bd076a13bc71f80dd1af6040c6c780eb0135029602085bd0b762eaa04dc065085216dc25693c519ba336c3258713228a580204cc02500ca10a41cb86350c4a35dc07180990136514c36880a51c6e377c6d88e3d098238fc0cb8d9d16f609ec08193c501662d2a052c09b0132514c3688d7701b2009435e85b90d6a1c1c2b480a5027a36ec6e18db3180e1be4630413d8ad21af435a870728a61b442dc93cf18c2311c71284c1129a111c6c540a58ad2138c0528dc5063e38b2052c56906fa255a04dc09b1aed02666bb80e51d2e04f46bb80e301b2361422180a502ce0fb404c8174827b029404c8d7701b204f42218d94827b04f42b481c31b26362c2eb8d82827b0fb42b4813d0387059c1f681758d7a1b1422384f30a4d04f621485b70b7235f46c98d831b0e0c7c4b78c5b12da17048ed82331b0102966bb80e301b200946bf8ddf088e110c0128109172a37dc6f580531b5a10a41cb86bd0d8a16dc2dc8df509e6131c68d89d5177a08cc3da8165166902666bb80250132026c2d0859b1be5026e0728e9681331af436280990ade13b204ccd77004a026404d813d02ea02946d6859f1b7d05d66f7859f1d3504f621483970c66189421b859f1bf502962bf80e301b200940328069085216dc2dc80a51afe377c6f58109071213045ca83bb1962346c3f6839f101e143a052c59f1d51026e04c8d7701ca009431686331bda3a3c2ca8452813315fc6bb80d901ca01a421483970c66189436884331b7236347468e93089e3a4425f80991ba202946d184ad1829026625f84290b6e042c5d48adf073e2aea033d4530da10096034842901c2036c12a802528fe355c0848d731ac6110c6b583890bae019c6ad80991aba042c04d83bb08b6517a04dc4431ad6131c2238d70813310a42218d6b071202942238d591ae2131ca7d884e80cf0384012825528fe35cc06d8d570212358c2218d6b0bae02640298b6100cd026621485b70b72011404d8a1680cf0094070825501b6355c0848d6328fe35cc2218d6b0bae014c21486bd0d8a16dc2dc809900860574a2e844709d22cd41198066813717046b04099804a58a2033cd610b822bfa012c0e9004a095421485bd0b6e2dcc70580670b823a4a033c02501d2095461b81091c46397c2de85b716e6382c03280670d8e16e435a8e4f06160bdc60d94b50f261f1419c8d01040e39b414f8b86804b036c6ca80250326014c0f08041013a451c08089431b7d016e17e8908804b2fac0298041013a451c0808255021216f42db8b7300b60194034806701ae10a401f86bd0c5a) (ReplayFast.packedGroup 6 0xafc256835d066e01c45e18b6d10e6259485085fd0abe57da15fc0710c861994163916516da0afa256c0710cca55644b1446980e21994aac895a880f00dc44a435d80e200dc1dd890f121a49c443990a106b90eee03883bb0d4625621ddc0710c860dbcabf922900e22db4497435d8ae2242a19bc07110ca00dc44a80710cca15fc8b58643008201144ad835d24e221ec422868f056a0ae413a88e6857b118484441c38dba070a038c071066d02961b2864f0b5e076c05290b7217a21ec3d28407108d02963f58879217901c615e864f014a00dc02383bb00e211a49308935137e244447783650da619b48ae837112bd11a6052803712220eec05288ef00e202944d980a508d20d9449a4469846e19b415e80a52492173443d883508d2102c85b893488d3492443990a122d621ec3d282bd046e193c13281db125d101e205826480e302941dd8071023e00dc48888ef136619344be407180e2006c00c801f12790eee020804510ad0af605282bd066d0e76337960e866f02944dd42bd8082011c31089908387159439140a5913e00dc02381c3014a248415e8b0d021e45ac4c58885023e1d0c4a39271217a2684b4288fc8623010c02081bd0aae069a15ec037014a24848b588850e8649c496a82bc8603010c022830923b10aae02280470ca6173a052c0370dbe02941558925021e243401b892500820114023885111c6047c48390bd06ca0cc443c830126210aae03f8037003a083c02392612472247448f8649056e18ac32a8657121e238c1cf832b22ca0aac48683692216241a052c1c322d622143a192710622029415b8655245224ca052c1c3062245ac442874324e2010402380a50c4224ca052d09f01490c468b588850e8649c436f8047217a0cdc18889a32d0a240219bd16b110a1d0c93890bd056e195432b88ec8623221c4198043008e0cc437f84f516d6155c7a341c3806e0104022922903860c4419b8917127627dc8b5810f110a26043a18851217a23c219bc6df006e0104023885d16660cdc4928907066211ec31090331dca40dc206890e866f1b7c0208045008e0dc48b58c09110a0b841728743126249c484f862110a223b20e1d2290dbe00dc49089f30386251a188c6f5245201fc01b801d041e48e415b863f066e124c3898873214245ac48382e106210cde01b891713de0dc48b2431180fe00dc00e820f0dbe21e463f931726ae159c18882a713be41dc518431193b641dc51642a7808e498491c8a1683870dc41708c08823f06c491340a58362010c0208045014a043c86988e910ae262a052c041008a2c3442b8900806f48a418880a5023e1b6c36f86dd006e0cdc4b08965176625b2052c899014a22f419b88c11162124c85e8879006e227c170840710bd00de458811f006e070c98c81c3006e22c4972895a8493193c9448876838702944b180a5006e047c36f839d11fe27ca01bc0a5117a227c08f8037178621cc8508571116222b445392db10e900de46688b1006e047c0238675244a498415b81c3073a124c2b382a70492227a153d2251125092608f86df0c560a9c1dd82e1217a21e49ab93170492285a1ddc337006e0eec4988983267625fa1ddd32b11310e769128047006e49840e180a51162047c03e807b00fe02044cb896311e227ac153839f13020aac995893a866f029408f857f073a0eec2b189f308d20cdc2ae43bb873a047c05288b10082011c1dd862113e6217436f897087770e7408f857f014a22c401b855d08d2234c42e92e507761b6c4d091b7133911a61ce80a513e648941688ae111e10cde19b80368777029445889c925ca264a1cec11f178621cc8508949014a22c408f88bd116e217483b86db118d0d764b2846112b50d261cf82aa857b28744d086cd057902968d880a51126229c08f832b113d0cde32a82b686571b7c48c42bd808a011c32c85d2855f199434642a786da0d8c15342aba17a480485b426186e60e0a124c037130e28741b982d12c1e0abc221869e826323f491c88fa806f047c46a8311026200dc4af810f12fa4cac49a90bd06ca076c19882e10fcd00de09883110ca2047c46a86d3050200dc124888f055625641b1968310f621e441a87a510660e74130832b12b6590c4b886650bf2507c37e914302b60af2195c83508d24a3415fc96120ee25b2130c39d106608e436982e303b6487c19b86ab04c2271a155c24902620c4446a8041008e4cac49790bd03b621ec2d9883512b618442fc862112e1092609885af0622047c46a86d30656226412488d5023e043c09886d303624cacb2f82df05562dc44c542ab8622235408f810f0262010402382d10c4225ec1cf85b304be096476c42498086011418488d5023e1b4c09885af249221e415f885f092221ec41a86ab06220cac087801d00fe24c44a38939049219d41b982d1055641dc10942bf91aa04c408f86d3062216bc195810f05be0afc9628930865742f41b2833105c258ea098c311023e2354369804706ba21e441983bb026226cc4b4894106620d9418086fe8263047c46a8131021e227a098c3bb06ba21cc850887910661efc1a4811f11aa011402385d10b9e1ac435b86b90c46194c098889906ba21e4419811f11aa1b4c25686ff06620caa256c31106ca0d7443c811f11aa1b4c023830106574b144ac43018f760cc417094150602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22de00c8b54916300645cb44d98032136230ac0190c291fbe00c87ee915b0064ad046a180321a820f5c01903d50d3e00c834e914f0064679489f80324a8a44cc0192b79225600c925291270064861488f803256c243bc0192b2521c600c91d690df00648e0486b803254e2433c019289d214600c9544906f00648e1482b80324ad240fc0192135200600c89368fe700649fc4541803215023f8c019267d18de00c86368943006425047eb803249e23f3c01924991f7e00c924e8fa700648ff47bb8032477a3dbc01923b51eb600c886e8f4f00648e447638032459a3a9c019229d1ce600c886a806b006401a408d8032023239bc1b103121cd698086c10e05096612e82591d991cc6774825b1fa91c86a6f940b10cd1b0e386966885df006436182f105de090c679471f80320fb48dd4135829a04d21c8c3f7072114160288504802b089c00a471b80a23072383c2e9167d18e6364882a890b00f424245c38ac626c219bc6390b8502ae05583368dfb1c443e9430386be0c0a37bc565259514260a485088d570414a4e4691879e53e2020c3e70081026614d8098893f127c85d464d8af21bda191c3770645192e0d892f08c7f06c48e6462183624fea185c1b106150c360d8830c8c2315dc51a45d382ca1c222e6c1b1280d0e4633983908b8f19645b145c38c5649722ddc663225d16ce3399532815b18cc05645af99ae10a21c6c38d277516b62b192c0864708fc191450fa9c61614afa45098206048a282c0e916dd13ce20680d089d3170c93844e3a35a2322256c6230c52115a243c10f115511460ac81570dfd113602c8055093a5522203c47324f61154a4893c6877721dc41b912886f32f0c89b8948866f0064125953e86231144226430f83620c3a180c4db25f90b2e8f1831485730ae45b58afb09ee2b9215ccacf159613fc56b42b788a254ba155c655247216e435d912128220a4c1fb9448854f09740094255898e47da0edc0f125360fdca6441758ec61fc40668011076d04f61eb803f01d2055c3a4412781c203a477a411f80a2141427b8d1281a30384a78408187ae0f7c835407f95fa2a641b68aac80fb2dac59984f7190501ee0af91c480e3053c09b40478032121c961404381be0342020c4df024e00c41e54037863a526a00fd2892b5100669148018803b18ec219401991320064038801d147a007c4c7952300e200dc00e892b003e263c44c887321ba23949aa401f80e2006400e8a3d0c86226401b892b0cce010400f8a110086241419b89a524e21184a95404380e2190c01b892b0cce42f4ac0887b145221143478461023e2692020c071006e24ac15a82b92ba2241200fc071003a00dc495889900fa01ec020804700fe020400f89a508e60fdc19b8433120a19641b28237217a1e9c515401f803a01c40218041037a0c440ce89c5166227ea00ec037112a007c00e82b505725744449404586d655fa00fc0191199007600c88cd1132007c00e84070c860da4abf86e70cfa0dd491587312c7a25644bf855f13020b84372849718fe1c4a00ec643003e226401b8045003a0dd4485890d002e244200ec64306d255fc01b801d00fe0dd4107895906624a84aec8ab0808b0da401b89252afe0dd44c6401f8cfa007c2b98736803f011402381db0d621b9c04080190dda174400f94ef079604f444c867d02ea15e420084530e26117c43d8879108a20cc12a8b0d12e228741dd94de84ab00dc34786910cce09544924175803200dc153891713e605d44fb8963254227ba153c4ad00321c4c43c887322920a9c58689db143a0eeca1a42a791320064153914304aa2c6c4ba89df14620b8437042a7806e186433391b31229076e33e87350abe5974a7780a511320064466889f116e22f43ef82e1092e0de2098d2b105950296373873280371b9c92340198032226415b86230082011442b801b00e20c041b288e9286e241200dc2b70caa011c9308041008a215c01b801d00fe083c91c801b1216239c4b4895b12da08dc33580a480370b8403f8037003a083c91c82b70c46011c9308041008a215c341807100362414471813111f250dc10387ad1f7e17047f7401b80fe00dc00e820f056e188c023926100e201f403d8041008a020400d8a2b054e2474a1b8207130e3b447df825b08d1006e0229232803301040228857006e01f400d801d00fe00644a5890106ca083c4ba82ab1446076c09f8f608033006444c42bf83b63d8200cc4e300320afc27440198086010400d8019062206f41c0819d06ea061a274c07d010214bc816833112be2dac82644e38082011442b8071120a01c41b2807d00f6011403f808112ee0cc47e581db055628aa1aec33120590afe1ae82be8987405c76d825f1f9112b64d78a0c88d308ec284425584aa0eee2fc85ef14590d76021804505ee0be479e42bf808601147e882fd1e91047e02280472bd501c608f82bf06ba1e8c038895886bb0afc08f8037121a0cac48542bf823e0afc01b804706ba2444486890b11c60b9436f836d18125a1448b435d823e0eea038c6a300e1047e01b8895057e0cdc08f84ad008a011c23495eb06b911a603882bf066e047c256866506ca11a449744ad80e2199401b88e311ce11a61b8955886bb01c48b68873214245ac497958112d10cde02080450486513215fc407057e0dc444f42bf88d2) (ReplayFast.packedGroup 6 0x308407b82dd0f7609b41aa898f0615306e2bc868321d2438460e936b0dce4c0c2ae87030362306a624c579188524061f589010765310e2ae8c20987f4e8c77c4c3786ee0b7261acedb1dfa1a2477a4c2f985e3d02618c5730a4914b6490852c985f3d5c3448f5096633d7c79b8fa91f462cc47ce4c1b98364222615c2292341308684490230d12425260ec3ed0919306e1b48b6e982f27cc84448bd820622f2056c4e7015925d69418826916310041fb855c8a93027c064401d8c5600721cac8b10a920e522a2c5450ab910be217819b138924ce8788975061d10be3128633085d1ce61868933061109061208738982b21441864c078dae1b6436a8c42872b05fc2a383950d950f2e33e896b07952ea60408ba923e1021e045808696a30214041852a969700fc01c8b4a810f021c29540159dba3b2c00a8ee2967f2cfc5a88fc5044e404a602cc7d18412ff61fb958e97f72a742f68a9a97eb189431a827c97d709a4138863c97d3189431a827a97cf18a497f4a238c465a6a4fec5f90be6332233fca2313f909ce9e9867f18ad077e13981de82db1a0c0b685f918352f6e1b08a4896730d8459c4bbd95162ad41af8a5a975705448d04ba987b60f548344b9797522e5c7a582fb1fa52ea65cb82f905ee3ce2512c15114492e9e0ab94e6972f3f347a182fd20512dc60158b70946f41ec1e7907093fb28dc794814d1e610f2e1e589fc967f2d4459f4b4b96963b625c3c02d2b992d7e22a83e716bd2d1621482751aca38cc720895f1c012bfe5a28b030be62bfa5bec3f708ad2dee18e8b98968b17e45a24b71805e061a5b7cb6f157e2a145568a6d0c8a55fa5b7c46114ca2a9485c8a7c96c702541934b6181d201340a5950f2409074e0e9803496bf19f422c845507fe0f2a040c0e9035a1e243c5874d0a0a020256fc04d15bd2d56156945e94470544511413b829604ec0d548c19eba3ccc7d58f9b11823e7a5a8c22b044608a41d28fce969b44348f394ea96973bbc3448eec967f0e9459f4b49805a0f2a1d2c219074a26ea59fc225045a3f1a32fc2f90cbd2cd60be803496630bec4634ae18bae2f6a56fc051009e3d9251ec05704620232056c0ad08b125869dc8a3d18b1252e4a58960957700eca3d49f7845a27da0f0c98303c1290607280e91d91285e50b8afa947b0bac187409b8136556a50ec0e9143928de0a9815102923d6a51ad017203a405480c8f411db63e2c35580e5081a2ed24b6c05312d928c680e94f3203128b65118eb71d723ad475e822d007e0f6ca704a2ba3ca4dea514c2330611288e0ab814b1e55287606d8f1e942f17cc98f49db870a059c4ed465f82a64f7c19f45c18cbe23ba12dc25b0b81284601480c8941b4cf43c24a01820604e2193c327019927fe0288a008253054409449fb81e626324fbc3e1291927ce07c848c827b1da409e414589ca05124f7c621027d27ae32d85ca93c705448f549d9898227624efc16729e9276e0dd808c93ab0f5ca7f49c98e1a1c3c2be49c58c4a18cc219430583620c1436549bf84da571a4ddc9bb137e08ac10e8fea937f26ec7f28221202526ee10f822d04523f9a4dbc1cb222526ce17c836693631e6406449af82c21fba4d4c22d2c2526962c984231241116e26094c708b60ef24d1c29b134308c4107499d82920c745c88036932f0bc431c499395220dc4532499185f2231a3f8d4df182e537c8968bfc86530cc410383288e6319e438890b50fe21b04b0344d986ae0d6426c86c10c62581a1cac39510a1130e261925f0e61185e30b961e931f1b0435c8702931b0fa424647538ea644f24c5c3e9212107ce0e681f2930f042c1ee8c3112232dac488498382aa05640ad8f30930300eca3e497f809a0ac406680010e8125f6081945e92f7059c2934979953e0cc45864977810e27fa4bac1d3042525c636f86db0dba310a4b7c5871f2525b6078808c92d319f4052496392a6258c57e447d9f5240ec2c3903688ef11f423b808c92cb18a4311805300b211724b1d68915d125869e8908a92bf097c2e0c5c114a9256e042808b05b9256625f891092af3e2c7c986891f31254e4a98af30ac22b9a4a9c5650ac62b6a4a5c5850b06421a4a3ca7906e2297a4a1c36d14ed25061b7836b15450ca636f8328927b0f24558493b8116021c29349398b820f6c9c142a5854a10f431e493786d20e0a49ac3610c0d24ce17581f4837f06fc38485210b421a82498c49d0d8524be174830a89731b5c41e883326a2176425c86fa925719acb28492586621b6437f492181124bca48fc64508c22d3248ec6690cca4cb248ccb4906da0dc45be491786160bac107491582065272488c14f0a2647f4038490f81ca53c230cc35b27c61b1c17888a688d703a437f86fb08a211aa30bc6190c2e5a9a456c181115924362db86cd0d9523f62b188fd0e4e1ca441090c680cf08ac033490b82ca53d2484c37f120f08cc18549058dd22406366870291fb222c43e856326bd23ee4c49493278123e65998ace842308bc10848f1a19a53aa477c0a1019107c6873824305d24d2c32d81f12b8923b618f8b9891d33b1477b84c11de5239e94a910305e21d8a472c0f705b9238e738955a91ab1b3490548cd821605c2463c31f2be5004e071821d23e6004a460d49505fa1e5c3b68508917b087418f882f85f24f8200cc019105d)) (q (ReplayFast.packedGroup 6 0x1ca43d6854e885b100c21647ad8fce2cfa2a8cedf1d820c7c769454f960e2de45a987e72359151e8158ff1063e3db2042c401010a06840d1854f0aa2517422284470d6e1afc1c285472b8e023c38082b91f6e3c8460d832781b60c9a2a3c2710f5902160428380896b100443b88010a8e12d21cac94712322f720e2cacb038a2b92042cc5b18be2f6c415837b02f602140d8870f087e0e1414c898b2ad61c2437983949243056c4fb40859242021409789f3034d317e2da8c5e98c725c43934c5f90560dea394c91d0e512f7e4ad909097b720ac6614b818da6140c5c04b3f86c60d945ef424f8ca22cfa050c63d0142093a5adc36517b51f9e4458745110a1d0c38990d116b512262448a7b06ca2922244c36106c62912181cab7160a2a341818a5c810b0214044812f0fcd120e2448483011931760e68233266d24e6113893898b73ee484685832125315e387919096c7036c5b14c5581f223ba626cab3021e2a7a624cb11156e2a8c00b8ad89887195c8b44c3f94ce298400b8a62975f2ebc7584c358c5a189434b46178ac6124c30b4c3181f226c2617cf791f06175c7b3434d8ca208e41a64c059e020a247b34bb58ce611725d4c3ed0d3d2e5e21483db079e3a225c4c05300b21152479d08327de403a1a5c8f3069608e45214b878ce62df25b7cab306de29ca5aad18d23592d2e5c48824967f192452a4b3190e642848b19077160d2b7e21483971cf637dc7498d732a16370a51cc3c3006928de18e8f48945b036c5cc4a018c8646124fec295054218f24f4c6650cc62c2a145c61506e2298a143cffd050e0a2c78749df812a143a4bed1e112f91d962c281ac82eb213c0ba8778819b1d9406649dba17e15724d2c14b02162d524a1c10b28bd0bbe36382ee8d5b036c0d6450f81d2143a0f0c15103c118561b589428437086c9d44611829228021fcc3f92d25127e308861487ff0ffc24f44cb8d5a132a1d1c6ad074520de32d883680cf03ac033496b8cc628e244fc6f1113d21be31d886e918b22fc45988c90db64af238cd6970e310e961d28b3e8fb33c249d18ec88e6703945da472f987e3c8a20dc9fd08350abe89d913f055d0f161a8837a803b08cc00e41d380b253741e281d2885b19944b893f10d1d100e320864714a901765468a4514f61e8c52f401d8e7207ea004c00921b61494397859d003a06440b2852b07d64b1c46286b10cfa25ac31490cf08060174ab28b5f0afe2d449a2945d01aa2bfc14f842c8e5f002486d801d02ca14ac1f592c7118a1ac433e896b0c52433c397452d81e64a6a216cfbd204e425c7c18f99210a039c12a441b99a6333205dca4b152229945618aa506c611a200ec01d0a5a156c05d801d0a5a10b434187d90012106c4ed80f7018e24ec16e452d803a02ec00492c70d06436c296401d803a1ccc00489a500122314358801d01761f6407b92c713be027c2a489bf27ba1cba4efc7330341276e93a82952a5114b62968b5f24ee524a4d2d4db0b4e14924abc1051eb1230606f80eb1e2107a61ba92f88177007446084310012230400e852503d2059c1fe80bb0a55240607080b68e67002493b801d258e1cca460c00924ee007496393450e661f6446084350339230600492c7003a49dc399868316be14b40d347d9803a00249639277070a1cce33e83fd16be03bc06a802d080627a2397caff21290a96152886c8be3038c072901c8a5b0fb42cd852c890b089410f8fc2803f0fcc00f411382a2055c7a4401da1b600266188009003a044c0b2812f08af06c458b44318ab6149205dc3eb086100262b985250ae6007422b800903161a0c1f6867d01f21c3487483851276255a004c01d08ae111c1f686e729b21c34341893b21c225ec2938c1d08120fdc33e87330be212144d2841d0c7a0e141498c371a6e09445988009002b036c0708eb280132cc4626878723ba1e4c3ec80bb002a28b46ba80091d9d121622b83ed12f6069a22bc01d146e064c242896921c224ec5048a3707ee1cbc87494930d06115c96183e7186e276a242c579146e438400e854904a21b9c480854512d20dd4397836921d2524c04f89df29b21c340c38c430e06301401789bf04e209a40d88c590cfe18f42258b6f172e23048378f1d20f23f6480083cf01b6121251bc57921d20074870929b1276277c373868326062c5c33e83750d9a2e1cadb8a3707ee115c21987ef0cba25dc1c24a378a8a069a4efc01d031628dc0c689df086128de4b4837d189100762b9801c946b02048f88ba9146d0b4e7d48f5f063e3e8a00ec70d0d06149449d90e1003a0fb44bd867d05a643a41c28957925a0b74134939c85a700741f6852702ca25ec0ce401d8d06149487490e11276007416980c705ba524c1c283f721c224ec0b389df03321fbc7fd8456803b149487486e721c224ec169868326060fdc00e837d05ba19740ce890b086500761c2852505a60fdc49d92fd21d243840b3897b13be1fbc1e692ad003a10c42199131042a065c32c873903f62b7c5a58c3512ae30bc51a84c324b2004c628c14902a63daa627c6630cce29c2626c67f03562cc2610c65d04f5306e0a581571ed5188e31191268b830c9418f902e8b2f3dcc7b3831b1ed50b4e618870d0d061b9c60d85990b2e16440d081a31842313407b82d307021c0c496872f0d9a1702626d0e90d06) (ReplayFast.packedGroup 6 0x24c20d82510171088e0128c3d181a15fc2d489550ad232545cd8bec829f2c6c45b8191027a156c2bf814f1abe37946e48b7f1bbe09746f0414f987a18d4312827b13a630340da878723ba13cc0a787bd13762fb40278d631c320a9c6e5414f987a1894316869b0c6a09ec4e98c0d125a10a41cb85b70b7a1ad488c81f9074a2b7c0a78bed1846088c1b088ea829f303449685b7029e2b7c5f685af143d2c6e31686250d2e0eee214839717ee0eec758494d8d2e319a1ddc92d0b6e16e458d8b22827b156c2ab819b032616dc2dc85bd0b52157c4a68b7307764e641c087af28ea04f21ddc6c70b6e16f45b9830f125a18b4acf94a5279e308c1dd4c97885200fc01291f09717106c6654b23925a16dc2dc8b22929b24b431686250d3a2e2c9e78b0c843725344ca40af972e32540578de10436376a64acc95045a088470d4c959ca6087c71444f38852397c6b484f31b9d276e2cd89da9923066c5facbf5188310a42db8e691d6235dc4af8e1484b30fb42cd909084471b1c2db830b04462d1488c825b04b21a2456f47a1885200fc8d0827982a2055c6cf413d885237ec74b8e151b56375c72b8225027a5312084c6350c4a09e421483970b6e1e82025c04b0212310263fcbf5085216dc64b425b885216dc6b48e0504b639924e9c0251bda03ac6ef4995885216dc4ca89ab073e274a622cc7f08512fb6214803f0e9247c48ee8ded1b92540c6af422399222fb41118e02829f31140a74c3d992a30f46f7404b80a2012c6c54c979bb637946af895f1bed32560ad81591bc132465f68e30829f37bc0a78dac9737013c0268dae91c71a0447141df80f201cc24640a183be0282042c52501091e865df8b9b14a9086e6ee8dad00b610a401f94590e961e845ca821a815f02bc6f0814d1b5902be0a581571b650066057801889070b642414c8f863a3e02641c14d02ae3d7a4e4c9c91905323629281690f4d322e3298b82991318c431587a70d2e0fa4b4c4c8781f60b72642caa109fe2a52641d18f0af931ae63586d90dbe2c42635caa10da62a8a62ac6730c7a10ec34e42b398aa31ac159491d923a3e52122c02b004200a412288a68b833fdc2e08f72990325e45444c7f879e0f647414c7d80660eaa63dc5b90e1e10049b74c7994922974523810f14b531de48c8c4906e20dbc54744ed8fde13b2638c22113fd31be112822d1fc531ae8178c69864a3fb2633ceb1294a308a632c01512e23b2262ac14d18a9318e315921c842f448410b46b189da1ac4364863698bf1b4c36f8c5e98c31b2427746b18d621adc2764c5f8db6318262ac31d0565260e1ee83d71f5d07860f089831f4e31360a981571e69311e28f851d01192f162f985f91789310ea378b0c90430f94aa341c99042072261fc4970ac231fa60fc6d311fd303e329869697ff1e9c1bf4b798dba1b7c5bc4bf38cda2f6a5eecced021e30ea5edc6dd0ace3fd21dfc679077e583a5cfc7d307092de63698c4696eb1b4caed4b6f96ea338a5a9d2b32bad20e641c95c08e7b1cf45ae44b9abda0c5c25c473d8e7a57b259fc8390d15285e33c95b293fb1cac44388852c9a17a24fbd04d1ede12fc82846758cea0b44a7449f38dd2488a4e2c71f0d2d1cfe372873e8c5318a431786968e6b06c439a49c18d6e1afc38149a7934e21824c5cafb142e518a4bfc03b25d21aaa4b8c01501b23c224b7caab06c22a0a4a5c429072e27124a0cc7909fe31ca48ccc3f14e905560aa8918923b25bc7c241559296055248cc94b1f6d0976071822904b907360e68b82871f0fa41c748f38126025475943bb983e303c5ff83bb17e51d563aa8f968d2710f434a86932a611d568128efb1eaa4144479904084bb09743aa82a691e71aac9b282a690ef0a7c1bd483787b60f3c83f41559f7616047da412382aa048a404c1052a3a57c23f8c9bf04da00acab4442d8d2610b2120c70f08020904621476181ee2fac47740859d520212394c2d104c111be3ff846e8a9f12f41e98512896b2db454c4085810a1c2447c43b3955a2bf452987a314d90ec61d983b1011652ea001c2b112fe1d043b08003270d129600091a08947036c17c87b2886f42347c084c1210510b634a82d718a9109e08594c6883f25dc097408598b602142be4403898205d21fdc14b03550c0eaa7934e848f05fc5874085810a2ca20e8c361156d05fe54f836d156505ee1b18ab6818b100c58740bf96de2c3a042cbdb010a05ec86584a5034602fc2518035084e03140d083fb10121c3c1c2838113fa256c4bb84b5025d05ee62d817f034e04841c280ff056a05ec0b5808507f6117c4158bdb0abe111421f8471083e00cc25a824707020da421683af2d0a10dc90b89770c560a640ea83030bce58340e8442d87020da407f82b508be1f4c51e87eb0bce413c216854f1801091e1fd870f0cb220dc31e812f048e25da25ac2eb025a0c2c119808c883f02141c283fb10561c3c25a841f0e511f9e15887848f5b29dc4a08ab68e530e044fe837a8a9f24743948889108a4672216c8f3160d100e6268b0c83a325c46318887106610b45838b0d153e2e7c3f88831192d05fe1c2817f010a20ac5ed870f1382063c25a8033182a316c21389c108be111421f8799048e07340e885cf0bce157c06382b507020da48278c01123a1ca444488450a9e100c347454f9802))) (q (q (ReplayFast.packedGroup 6 0x16a422f879a914f2a5c5b688a709951916122855715e5094e469887524e205ac4399189214231ac129839f953e45ac5394253a7c644ec1b4835906ae0934178803509360f0c4cb42458ab609143228253158a24c4548836d1549094e4758253073e1c24062439f84b6234c2af9271254a21ec439845f0fee4284a9e8571073e2a5454d907711aa2a744b58aa084a723ac3278ab3151e199412d88d316da157c9388aa906d20a2c952887b10e64c9c22f87f7108a29243478253176123ae5498aa719262b52322c2450e123122208c6eb094218fa17acb470e2509162ad8709048a0bd43228ac5082223ac2af92a518d6117c321879b178523ae496918902d62802322c645153e25542748a728c8b191412d855f254a31ac22f92710f37199443d8873108a4284347913b056a24da208cab912aa23aa17ad32b12720bd4249894b04b64b6458642f5a656565c3cd894b0e46221417a87431786329a17ac79b231a1c8a122c55b15921c244a6855b15b20bd458783f315b21914972855f254a117c122927110ea1bc443d816b0d621fdc405841092ab0dcc1c044f3a2c2309a17ac493162213cc5468c6b24e23a8417a8878929b156c5648ad925ca252e174855f254a349c325830b08ef04b411984769273264c562893196da2a42496c993092624b454f8ba117e21b7c170866d13f924b64c98665105923be1b88ff491d7299c2748a9291cf58341ad48b78abe4b92453d60d258922061f9884a90db2f7463a484d97a23b6a41bcaa51522005c56348098faa2e8c5dc8ff5175912e65478ab109722ad23efd27d238909165648b1112d62c2a00cc01904891ef600c89c88f6b006462a476180321d82120c01904811a4e00c8692860b0064182442d803210b23d7c01917d51e8600c8c56814300640504799803230c2152c01905491d4e00c87528e6300644d84725803224c237ec01911dd1b4600c88e683b700640ed42b780320ada20cc01908310c4600c83108d9f006437e46c380321b0a162c01905891b2e00c88a68d8f00648af46c5803254ba35ec0192b0d1ad600c91788d4f0064aa045b3803216ca31fc0190c7d046e00c811a8d3b0064a68469b8032512231ec01927cd18d600c87988c670064436462d803244f2312c0192205186600c863c8bb7006436545298a522bc22decacb15ae2b5454984b915a516e65868a3f15c516de31586310d2d16be56d8a9715da2bbc25c8af08ad308ec11b8a4889e72b6427d8ae6815f195c12180ae89972a5c1b88a6a89372a541b88a688933126c24c44b9978621e441986630be612e45ae445b8daa1052217caf1183e2bca101c2030bb510a64268a5c882b198cb5543ef95922c445738ad916a649c206ec0dd07772cf458843a58ae224fc558438f8cca50fc39286dd15290ca65468b1106622a8a187cab506da2a8206ecb1115922b9c06e8ad8842f268410b42ef934e11520a7c2e1029d0b2e0588970858303645e942a78cae0bba13dc15b189909e61ec883684bb10541c741cd84ce073212dd18d1032465a10dc6a70995047e1e8811e802700e400941d382b20b2a0a7c371065104f6a288730821300ec4ea40f9807a24e2057c7110c31011e2ad804680b708a4160404b8d82074a012c3d308b500667548019004a24b403a80790a5e00645e0805900ae01542dc8ea31b8a28ec4ec8e8a804b006402c8055125a1af4362855b004a22044e8821a804b156c496801900b201542db85910b2630d45e08025132a30a450c85af144d00965e0892d00b201542db85b913ba2884517883118510066012804b032e0064496805b171a24b4057405b8096066c02d40afa79e03e457d405b8d8e1ad436280250d7a012c0c886cf0032252c2ae404b815e016c02540af8c6a1b1c2db862500b609ec0a78b45061e096c45b848880b70664057804b00b503e67568dfb0b063a8a057c6c70d6a1b1401286bd03261b3c00c8bd500b630d42db85bd16e613ca02dc025003218b4312805b0d3213cc0a78be901f2109460e83ba80b718b4312869d125a2ebc7568e970b0a37ea012c109004a065c0cc804b8f6a2fd2012c109015e00940cd819117ea521c310825c804b04243da8bbb015e0a9c2de85b907021ebc64a87b5294a2eec21f8b97009624b43168193084a016c0128c231cea571c01494c3279e309409e8b94815f042400c8429072e02bc0cd8191085e09e4a438c03025a18843e9855d0fbe24b421483970aea113c29283ee84f3042464880af8f6a2eec1d2405b80b61e8405740259cca37dc7298e131b5237540128279044a25fa279ceb1125a10a41cb86c70b6e16e45df830f294a39f21d2c92d0c5a18944a642a7a8da3102084c109032e0e1212ec4470fbd042608483848447054c4bf41098c6a18940cc827b0212053e36385b70b7a0c340fc413d804a1e8205cc0931011006605c813d029e166c2cf857f0c6618d42dc85bd0336064461e83810f5e32546fd82230da2110c00c9452844731140258c96827b02e4312920f0279053e05c859f070904f62cd83ba817302e44a5862d125a10a42db86250b721a5c7588e971aee16bc2068b8a8173066c312862d125a1b1c2db85bd01722dcc187894c817302e42ce8384817306f42ad8c0d0afe24b421485b70b7204f458d8191029e088c6f68d5f18fe37246fb840d1806) (ReplayFast.packedGroup 6 0x116422e854b07ca50f40c88c8d2121148e58f957f1629147e5238c8506c61494826435da45615cc1ae44b3a4562a52050c37501422a3a1aec0090a41032659380a908f615cc2d340a1819202841ba922b15660afe00487088193028437380c903621c0a155c7bb0e11032616b851701422c6490b837506fa032487782d905b60aac38480a08557311c97e8a49155e29ec24482be819355bc16c82db05ae19c4ad9839d0e1231643f7816500560aac06485790c3502861ba8ab501422ac428f82d706ee0d7413095d886bb29ec244835c8143147c16b867106ee0dd41be870d056a0da42ea90ef156a298c45288a90ad22924103866b096619447f98fa31fda1eac425848902ae0ccc41e83f1036256243e78aaf0bee194ca8b91a10d8a028400a451f86ee0dd41be851e8a4309242d2451f956a2acc321851f25ae2152130c23104c1147e15a8a630c86147c55886ed0cee4b1c28d866711522294346868f0c0a180c95595d9046231649dc8917005e29ec0a283311ed63ea478285fa8a3f20e4b5a451da1220f94955451b889e178a28bc37511560ddc1be83690a2e228c4f282b50a360d841b1851d0476147c519894f1206345458685bb0bbe289a28fc0171165147649480171225146e1b086e70e0606c444d451786ee0ad4451889713ca11a446444b98492168a259c381070a0da491a449ba0ee258a207c409072e53dc20783f108ba27ec229447791f219f4a1b4431a45600221f7c00926450f2e1b48968871f1bac16242f58ec20b640ce85d3138a1c22163c51d0a3e2ffa130d3b9122d096e17a8b0e84a7094c4188bcd0bf22f3a129cbc9178a2f1a0f4c47b01ba07a490c85170a361e9a0f4c47b03d2486406e41e98b361a7a06ec2490b36164413080a9071e2d440f484310aae255406e83cb04b60b1c23b8b6d04a6264a06ec71115b22bcc5878ac907de037443a812102d619e40ce93e329262c9436886fc88ef132c5b643cb8b722bba1c7c0a9049209842188557038a0e3c62480c504b6234c294438f8aae16449638009097216ba1a3c381086a0e12054c2490b36164413080a916a21ca4218869f05ae0d1c1c7929b164a483a1c7c38f033a0594097c12f05e216dc1ad438f810e4f8c10794932b8e00b4126835b0d8248344eb8454868f0b5c0d882e90c9606440b293e306b6322423b40a984c209242c8859b068e0e3c5a88c49258e2d7c06a802d01520f2a1c7d27718910d1e2ab82490b22098438e834718ee0dec1c78b9d20c90e3e38e8261068e31dc12485570862071448c852917e620da1a3c2490b36229a187c56715010bd61c78ae284c312cc12285190aae0c3c321800905ea148c29084f5093614fc2ad826115e62b245738ad914ee124c1f986e50cce189454682e1100e2c141c287d314ba08dc1a385b48c4b098453b8381173e0ba41c2952706d2297418582b5032208dc119958b109616d64828b0a8a7f126c18784b3048a14640048aa2893712cc12285190aae0c3c29185210ab60b1c36f8bc316da21cc1b4837121420e0c8cb87eb14d6159c24d42c78cca1a84163430f8aae12cc122859105ea4ccc29185210a322a7c130855b15aa2c3c571838f15de2b141878a72871f159c57742618fd60982163cc3318760b1c61c42f58036155c2ad84b3048a148c29085190b6a189417a8a5d15b22a8c55b8ae706c614fcb0542f584b60bd443990a1071e1a841b68aa911a62aaa350ca9711a62a5212dcb9d1572096c566462589662c3c2598a9f048a148429185b515660cac52c45b58b6a1f4c697461b96e20672259c2490a4614842cd86a08917195c3124413840e402a124c245049211ec2b992a486871d8c1a18034861f1b7c33688ee84930c3c56c855b061e2b2420982450e120c3c62482490966122c3258d27025a1e9a124cc6d14ba2a341b2847b125a0922259c8b72549104e2ab8af3061f1c24122830f18da156c12287290aae104c5668ad7147e11ec952856f18722e942748c9c8827156c12287290aae12cc209853f86d20e02209c4930e5211ec952855f0ade4b645bc84130cda3fd456344138d06248c40489271746186c3348413179e4e945e444b38aae132c2ad85570a7e11ec952855f26ba2bc2187c24518da09143848557061e21b423d92a50ade2b5c51f8b6f18e50c3e12287090aae156c2948937061e124c25992d8926f32f4249893708f64a942af856f25b22de441b82491fea0d8c3368b1c926f124c23d92a50abe4b6455a492d8abe4a92475c64f0c9232e2453c2d10d3d14fe328864f168111de5c1830a868f16c429f424588ee09142ab8acd2456006c29483470b5d11de12288eb08ee12e654f8b0d097216f656a8017156512e62ad837525f2157c56292e515a911de122922b11d609142ad892d0b7a12e447b86430ae6491c2d48477114d12e625c88b724ed12e63218573248e503c9a285a906d211dc0e28919097255fc5458931802e29e22dec24511d6503c2de44778d8250146938477061924b61ba936b237e4be40b5855f0b7a4aa49a648eb80360912453caa5152229f40228a648c8b0dcc8c492c528a205e40be8a39132d10be0bc8b34848b09142ab8aef0c8a09142ab855b085e229a46ac5291599229e55e8aab24e221cc850879b8ae22a5a217c6450c8609142ab88a7178610bc578855f0da6)) (q (ReplayFast.packedGroup 6 0x1d9c3f682f9012a2a142c09023203e066426f8edb2036243ca8884092baa40620d7c0db0eb902568118095056d051e11689fe812b02547c581a9028e3da48e2805502c2092204ac1e10afe0254a358edb057e3c442ad855703363d040d780c3017a035480b81a9028e3da402a89e7048a166c80e80e903b50afe0f0857f012a51ac76d819b1e82405c06d81db83660be480a41af9db629345288a4b273249c49728f1110f606bc3fb9600812b051c7b481db0ab6094415f81e10afe02540d942bf81c2036c76d93991e2102560828251035a1e143bf82bf1db64e6480b8f1106be025215fc12102d606a4af341af82a2277a0a3c1bd2046051c80e859b203e164c81284bf1f4a15fc0d78191033621347c54147828e408c0cd8edb028e06f47d280e90296408c2bf81ad0f0a1e1c3b991dd060653cc05b9019081253dc80d832d204a095415f432da04606442c88f8b084e407a181d02301260afe0c88f8a828f06f47d280e92046052c2bf8e431e82040c0a38edb035a52c43c2878723ca1dcc3b4945f2936142424886e505c21d4440194eb1e22014c12484f5095e0f5ca7e41479e82040c0de8fa501d2408c2bf8e43028e407c2c89025057e06cc8fb94b92962131426482e10ea2200c2578b61065e405215fc2bf2045051e0de8fa508be408c2bf84f50b52051c15fc1931f15051e07485c90f0a47dc8f284c12036113c0a38f10835f06bc4be8f40856f06f47d241e1829605447b481db90163d020bac0db271105a6a49843d0d7a4e620a3c8c12711028610f822d18de515c808404785f2087c55d40338d8e090c421804703ce00cc063865d0c5e02842ad8480814318bc32e804727c645fc38881db28a2090c42181cb03ce00cc063840904a20284961843903220634adb86a722021c240f088f908fa1f64640830315fe3bf2050d17f06ea0df431780c708e2111422080a1075e2ff2050c243108645fc11980ff011a051c40f80c7081209440c8841d014245d40b087df02d1030677d80c11d9105a647c87d906063bec060c5831ded028607f808d028e1c440b480a112c612dc3ec8303002a3acc7788ebf1dfa3b1477983db02e9011e063865d0372090c9cf886f0ea6011c0be8035074e10cc15b86b701810ade1d3865d219d02860508ee71daa3b0c75d89911dc1028605083031e0d030622083f8808f45fc0dc82c9018e090c9cf80470ea6197438890d5252a0df435c81a3033a56acb0680c1083a433a060c65d08720e9c01a80c1056e055447c41b985e205e494a404790de44e4121884322fe08cc06380470ab606e431181a3074e10ba13ec6670be62cfcb5a42598dbe2fe20b7caa1040e29d20a1c5910491032603481ac817743c40e5911b2c1d02a61a288cc812b02540b840a1814210249d140a18d360962043c3690142032404380a924560afc91582d715aa2b8cb05836108ae2a22054c08705ae032405080a92456002456a8017161902a6050837706ea2464064851706fa02a48778469017648ac15c40a982860df41bb829327721bb41b483750a2e028406480870152491c1f288f91652210c2ae4143a58e1bb433b851b010e094438685eb2456491c22582b90f5e3c841608ef681530b5c15a80a90286576428f4143923208ec17286e30cd6081c3e0828f0f561ea43df883d0fa20cb42ee8841029a05ac234922b0856071415c88d5098e3e840b79007064e111c78640a98e1a43ac9dc82930cee09f4a07851c810f0324050837706ea48ac1a58919010e0ae429280a9028602ec87592c70dda10fca8f41438696021c47c922b0a4a0ae41bb837512320324050837d02850ea65de8017066229fa054c34b010e23e4915852505720ddc1ba8919019202841be80a90287494405d8261091102eeaec84130a3d02a6915837712ee050c4ad80a90696021c29282b906ea246406480a101fe26d45ef8c37147a154420e8423046657642a385cf0a3e081c7e0900912be3fe2054c34b010e23e4915852505720ddc1ba80c90142145c1be836918b62ca439680ff015225dc4ad8c37087e28f4a2a90810a3d02a647c8525165202a423a8f71075102a623c87a6810f02841bb83750696246411d922b0192145c1be82b506d2148c0438b5105ba19c4054853f02ca55942958d3f181e4ab47ba856d049e147c05d888111a914fe28b8377069648ac2918b51010e0b741be80a90ce250e41a745238a2e0df4234434b819202841bb837506d20b9458c845709120d2c3eb887f24925af452a451f9612005c56944e79e1e0c7c78044698ae614821d4c489056a0ea49288469258e10fc955446985ca0d2c3eb887f09ce11a48b68a5689cf45b452143e58cfa0f942bc84e687cb10d421540dd8cfa10ac300854c819302841bb836901ba032415a8aa114c242e453c826107ca0b5c54f8667228617ccaec8a9c87cb15fc915851e8193145c1be83e501922a621f2c0dd11f22a7c28b837d06b90aae31e91ec84fb197413e40dd8142145c1bb837d06d203741558a9f06ba2a6213ec63504f90aae16b82db05b22c6422b82ab049e2f64abf8b8e81bb0374050837706d215fc91582bf153e0b5c58c8457049e148c1b18a150aba413a06ec57921b615e428b837d07ca48acb1e84010d7e152c06e88f887cb15e428b837d0afe48ac33e963d0856100435f834722ea) (q (ReplayFast.packedGroup 6 0x15421b4001875e234402980550152026c000800300923d7c7bd8a1d008647943c28c1b0355012604d80010006014c054804900ae015416988a28093287450683fa8007016402b805306fa238c44b400181360e9c5c4855f00a602a403a807300b2015c03b8079027a00047ff900311ba037c1e88e2b0cce0da42fe8889110a447c41f8003012a0a14344868710b242ac1c58097019a0ee2001c369056a0df41478fa3047a0f0a000c13d00a602a402c805700aa0a2404a837d00023ecc7da82d31f520f4410f814d0005000602980a900b2012450e814b03560c9c3c280010562080418f91a1206a0f4481b413d80a602a402c8057009201547bd8f671ef2301406f83d1012a0df47af8f6b1836087c25283268137026c1d383b28137026c0298059095a0e9c03983e5066e228c02b805900460dc47fb8207119219e409e85eb06aa1ba446c43e58136225a1e1c14b064d0e9e1d7805900a6115446883c30af6002400f805900aa19f41d388bb115e118483e8f7b0982421a1e5c05900ae01548429081098230ba1e1c5731711026e02c805301350ece03a807300ee01e446e43af80b2014c17743a780b2014c5be42a980ae014c154435f80b201543608c6086ab228c03a807300ee01e424388dc8697113429743438686270c27f89aa86872dac27b89e08647277427b89bc862345842be418586e60df4a258a2317ce11620c1c6e3125502ae85f8185030610042ba870f0ce6194c30c86cf0156092c1e183430a5a2ed217ac6590b950b2e0d18d19034d01f603e894085572d9c38b427f836221442ed424180a601645c48a1303bd006632b870f003209020d2c80b034909de1b18b1e84e71c341bb8323047e0b24188827304ed076e114822d0d19065616f838e82730aac27092fc803f007c55688f9027243a457e8a99032a0cac529419591f204e4874801f00fe2a6457e8b6d13ce2be209cc195027229b447c801f155a076c542957f0c922c6457a41db8272115c47c419591f20f2c09ccafd14da007c1d9813915f20b5c60c4139803e2ab41b784b4803f11dc57e801f032a2be200fcafd11f22b3c461801f142a2afc09c90a910f221cc8509189153229b436f83710cda1cac2af889915d2258c24d8493112a2bdc9928a848273285400f8afd11f204e4529898f252904e647c918914da19b454c8371157e2b3c38888c306ca2a14a939615112a18ac318863b15ba2f6c574882b032e0bd41c2401f83022ba40b58acf0272007c50a8abe803f193c00f413991f206045748acf0926076c55f8139103a09fc542836514a60b5c32b8a9922424c9457b427f959e04e440e880511f2060457484932a4e048425884f50e11076e4f68a5306ca2a14a938191031e4f020cac71d15322bf436f88c316da2f0c1b8887314da42848d891970abe19144b1413982d60604adc8ae88007013406f800281f30bb418640a99e26015c02a8f0109ce076c13f80a901f23bfa054c27f03b6015c02a84e71e1e087c780814d015206540c78f091e062e444a140a99d6600e402c8f1b01520b2c09c82b787aa3c9a09cc27f00ae01542738f0f043e3c040a6800b297d02a613f81db00ae01542738f01029a062478a8f0311e6042c09c877b0eea1f2c3c090ff015109fe13f8eff05f23c5213fc2f306a902a6054809506fa3c5a0edc0551e02016478d807500f212dc26084c71e423c944a880551e02016478d84c11e4212dc02b84e71e1e087c0a6807500f2076c3e4852b0dea0cf20edc0591e363c7c1e8805700aa139c4468f01098e3c942608f211e1e087c0a6800b0a0a4454784859912ce119c2318973170e257207cc60b0c21028618686c104c24ae4499406f8afe0e2401f8051044e01bc3fa87e10d52118407c94ed0dea12dc2924095a04647547d280a11ed2025480f834b0982406c1af9025031a3e2c13f81db0ebd09fe22782b683b747547d29017031a3e2c0ed8f410ed209fa1a5c1db1e8247547d280a106963da21afc1db1e82025480f91d51f4a02847b484bf0697213c3ba90230ed206347c5901704ff1aac80a41dba3aa076c7d24095a02a408c8ea8fa501423da40cb8f41202e0be44638fe900ae025407e83ed04fd025681191d51f4a066476d818d1f16024c0cb8f41202e4054355876d0eb202847b482f90e2a12dc04a86f5118e3fa43b787cb029a40742f894f3121e522480c8409067e130ca7b8219017502568ea8fa502ce0254b2383fd146109fe8ea8fa502ce023410c80a11ed202540a4852f0dea405417c827f122905a6212816913690cb69f2938881931df43b988170f0a032418a4303863e0afe0a5938a856f3c4421f9389118240720edc197204502860af91c5202a202c7a08f8b020a028480e81db079a0fb41f4901f0fd20afa0edcf8b03b61d9c3f680a1203a03f40af8055012a023415b9019060624ec25b84df0d22406a181c2b720323e2c4058f41020a407c3f483d9057f4dd425b92550a210ade0af80a1203a408c20e83ab006204fa0f0c6eb0e0a428c42d41db90163d0435590168143202c7a09015202e01ec7c586ab26ea076c26d901f09ca406c1e981532046014402a815f027e00c40148c150eda1d640cc8edb01ca024c05a897f04a202820edd02500aa202c0af8f41202a405c03d8f8b0d5604fc0188029182a4dd425b876d0eb2) (ReplayFast.packedGroup 6 0x15bc47c43e58326413a151c3dd051310fc82540ed9e2a3eb48168091016202540ab80e70356033c3c38281051247747f980b52772130a071c3d30b06412421f9050813b03f4246805b1dd200e42219049088e41442638e6b021604dc3bc902d0d260254071814720a5016e076809d01aa016c7d682978332413a02dc26927320944140809500b640b2134d3991cd609a2138ce6b01d2039c06d904b202e3c5414b939904d309a4138869c852f03a48258425209d00de090902d02ae39ac179923f07ca411401b87730f0a0fec88680d701d2039c06d8ee92096405c78a826d013e0a8c14b873087cb0a040ab83e51fe60c7c10f879f0f120fec07380db202e10d478a43e58502515c14c825107c90fc60e594572772444c128828107cb016c04a43e39f5a40b40ab803b0e9a1e240b083fb1edd0f2e816822d20a50f0e028800b089e41221d3c0e501b20e9a1d9c3df20a50ebe07480db074f412c2238f148743065c827435f831a3e3a1aec733276507be0f7830a86ab0e241e783a080ab08cc02a434b87da16844bd43438dd21bc42954337aa26149a193c0e90ec90c8e1f693bc800b03a400242fb82162562007c04d044a0bec4c085090eb61db40078c2c861f0fdc36742f5861e2a0a163c563003d09ce32d8272828716540a1413187c621f205ec565026101e62bc90da805b00b401480bd00f105b60b68a8a85531a9429c407d8afe01f2152c0e90f6103ce07982a4850706f4141418788f20122055c1870065000600080aa84ff000413f4019800200620a1c00102850a9e00084b8850b00042904033800200ca141c00106b907a600081e884fb0004163427980021042122c0010489092600082488483000432240af800202ba11ec0011911086e0008482810b000404242098002311a100c0010d6106fe00081be83d7000445641df80020a9a0edc0010e3d071e000881e830f00040f5413d80021b2a09dc0010b8d04360008898819b000444940a9800221aa04dc00110cd025e000882a811b0004400407980021fca03bc0010a8101d6000863680e70004250405980021faa02bc0010f75015600087b680a700043d34035800200d2024c0010119010e0008706804f3df47af85871ef50086259802115422274450867d004e006c9638a9c804f008455086430e2621f43a28873229221e4419880d0dae157c2b98579003e2a5c11a84ff187e46cc78c85f30c06162c37f810d07ea114410d4021a1d22984321867d286e02949158a8f06d20024abf932314f1006e321871310f220cc43d8845107e16c433185f316ba2da436a95c12bda000c0ed868b02b60fc4ab388470f220a0c0e382088007198c2f98415285e1a2a000c003000211ec468801b0006000423980490dba00848cb88850e8649c445740218042006c01385671175009e45f855f0006006c000805900a611ec5a1840112ca554446888ab21be31ec44b88c906de4182001c01f003601242b280010006009c22f88c9235a222c3a290d11165008e32088228007008400d800108be23e41a1800300861b742b28055135a125c0114055803623e401083430006010c36e805510ba27e202ac00108be006c2b28b808087008400d800108be26ac4f089cd09261b4c2b1802396961622001c02111f2006c000845f0046157c00189ab17022782001c01b0dba008c2af802111f20d0c000845f0006077c2c48043104a19b4850872706d20aa44948b811225000e010807500022ddc2ac8002804723e400d80490aca008a024c0211175008e01088f9068601d40008b77211d008602480530002008c05481bd00aa008402c84eb0b3612dc00d8057117e22cc7dc900f1f02036c9cd813b08f611cc43a832516da2b12024c02300aa0084000805909d6166c860402380b2015401084eb00ea01e41a5801f00b2015401084eb09ea006c000845f00e6015c02980790092008c24683f722c2117433088c90db6010a011c01b0092016402a802109d613d4000845f00ae45845028589218a008a024c563117d008e00d800108be46b4507899e8043026c04b800100e601e401081bd091a1024029818d03161cba010c0790ade01d4066852f0136000403984450876012404b80212d3a008c0c3862d0e221024029807706be4b1416e838306a6186439884230e5d033604d856f0036025c02480012d3a015c8b0816b0abe117c02c80550dd6138c442888b22aa1d0c3a280cd09de123c29d8bc313e903362af84f50b122f0c505409b800211d402440978ade157c00d871d00ae01249f68311118901262af801b00ae22bc8b08b551191010e86c8722804f19e402c8057265d006e01383b300362794000845f08f623dc46488d91146225c468864304f9009e1d98001004e11d402c80530c9a1574021402780b2014c326922b0086279400080730046009c03c848d136a0904204841d0abe28242538049019a23e404d8097145d033638686e72c1a243204dc049141200040398079091a102402c805705ea420447c80970ff50126504800100e601e4246840900b2015c0248a0b0646420451740499412025c50389cf0092280a04bc8bb00a602a4000845f00b20154474803901b209ac3ab809713e226e44ba90d0812f016402b80550e1630bc84083cb04f217d4aaf40498bda0f2a021d22b117612dc504800380b2))))) (q (q (q (ReplayFast.packedGroup 6 0x147b7810b209a052c0268acf11f251a4a6b8bd1297206b425d84f9007e1e148f890470efe102c1cc817302e21cec29c823905ca07fc0ec81c8807f41340028f6f096e13040b490488063004c0188591209d00c68278fad04e205940028f6f02960134018852712160f348239053007e5a8481640319f5a00147b781911f1e052c25b89430eea066c8ee8ee9012603443c184090a621572009cfad000a3dbc82880130afe16142c1904b209e41341f6819102ca149c7c784b71286066c3ba8ee923ba034420489da80273eb48288013209e00147b7814b009a06447c7819b1dd200e40708bd1035a095425b8789209200c41e5874c8063059482983db07be411c1c6904a80270a1400289f7209a3eb40028f6f029603244a18f8f002306448274005816e004c0028031002201042d48ace8083004400980b704ba00c40028ace802300c4002801100263eb4a2e93631e9a028c7c740318022004c7d680b700624142002c01100263eb405b9051000a00c62c285832096413c82681610645001600880131f5a001482681610062438449d8527135e0fac1f69049208e412c8298051007e4d8c0a081f91f1e00bc04081af0456088478a901713463fca018c005209a004c7d6815f020a017c1f381610022004c7d68e6b28ba4d8c0a080411e9a3e3c0188029022e04641a18a170366243413f8313247d04160098fad02be0014826816100224124028810520960f44a2e814103f23d3401881ad0f1e00ec3c2878b081247c43f687ff2baa11b4823838906020ee2082c005209a166c002904d002251749b1810482bf03a40af904a800b004c05b84f5050a004c7d6815909ea004405b9051130a23e4a2e9649209e05a482483d3097a153c40788150fda1ffc1de83b7070e4ed4002904a82d34264851945b142d00460f090470022412c05b905100263eb40b4904d0b0603a425b83d904d2074a008c169209a004c7d68159096e09a405b90510b06078482383d9062a204c3c480112092110c3568f1483c302dc82880131f5a05a4826858304d20784567401180263eb40b4904d02b202dc828858304d212dc1e98315101e20443f691dd0d220edc823838700220c1482583e907563eb4204842112023ba2182c4b702d241341e980131f5a056413480b720a2160c18a880f0fda0ef440a87ff000b03a4002846d060317d4829427181c209c477442a38bae3fca0b4c26900263eb405b90510546161482583ed209e137c82484b71cd6202ca5b91ed1f1e00c49da9053208e0f540ce838902d209c41968f148547007c134c0131f5a0a8c7a68151016e09a42d484df2092412c2bf84b707a2004c7d680b720a20c9c3c7878508121fb4a8894ed208e0e1caea42a384d2412c05b80130b52137c82483d100a213542708fad01d2169c2bf8e6b2232066c81683051dd207e47ea8039176d09a600980b7045e09762d2847b048908be2cd904e83f3004c7d681572059057e07380e101b6405c7748f1508e609a2082c1a100270e840de801302be02dc9ba810500f63e3a082d04d1e9a12dc82583dd20a2160408290f92c9207860f08b3282bf413c0718f8f26ea12dc009904d032e3d3408292ed00624ed4823964907b259bc288411d88864122088d64904ba10744c694f71769004e0de815f1cd64bf425b84df09c21354824805100f63e3c08e83ed01fa21c49768031005e00a408b811104fe0a8c7a69047079e40b40a9830106fa02541aa94c51faa08bc297904f1fe624340cc81f91dd2094400943558ece1fb43484301a08a0dfc8248a29147a0154a2a902d20a63fcc91f831b15c1047605b92fd09be47b4014811c85470facadb890d0a5d0476827845501de047214bc1991dd1047622a80d50d0222c422940e3831a413a05bc301016e038c1d38ee88203037c14440ed888e412a05bc0b71dd2038e14b80e2816f40b4826815b01c6057c05b904909ca0a8ca8d945d02023d3407683c307961d3a076c039205a41340ad96490786113c1e594f71e2a1d24204954a816f03b47c78093007240b4826815b01c601441e983cb0e3644543a587570eda1f94a4480b704a2102408e880b1e9a5924a6295f1209e3f5417985950762515c5b590530b7e3fcc2eb8608823b40b4826815b07a600e402883cb222a1db40768f8f01c64ecc1d08f4c81db01ec071c3551f1e40b47d6811d0afe0c04928904d209e038c0ac80ed075e51747a6819d0076111c212800b1856405c1fb84f720a608b4512435581da45d208ec3552092113c1aa904907f241341518fad01da0ebc005945d02390fe67d6902d02ae0d5482483af29b23e3c0d6878523ca113c9c48f1487eb113c78a435586aa53647c783f51e9a3eb40a8803b02c203b41d781ad0f0a1e2c8f294a12096414cabd850518e208ac78a82191fe6405c4b6829b2ac10fd6076945c86ab03b4a2e904d07a63eb402883af023b3d3401d8fad209a05641e591f081db3eb41d784b709b61394824880b023a3ba41fa904d07a601447d681590afe494482780ed088e0fdc78a8409083a09ac82396490eae1f8c1aa40eda4a2111c07643f7a05a3d3401d904d01fe414cb37822d0e9633843f296492c5e26342df86830c190476816880b1e9a00ec26d904d09ca41240288fad075e0fd49288447209e3c540c98f8f20a6508c08e43f58e12) (ReplayFast.packedGroup 6 0xb2400882f900e200243259451231255a40c58a451ec6097c762400980ce016c00882f900e20b24168831d037a01f493790e921ca1b041868a8b07522f8c5f28be10012495a03ec06700b6004417c807105920b3418e81bd00fe01bc18683090e72073c04080930d820b341be8597053a084c48281b710a601f47be409380ce004402d82f900de0b34184830d039e01c418e837d0b2e084c0db805907820282040c36d179501c603d9375006e4624937806f94f60db4546406780b6019c17c801080cf0c6c18e837d00ce192ca28894713422a349b4807b1ecd019e1be806f06d618548df8a5f21d6019a037c37d14f60984033c0370b2d016e02d806706363d2202dcf3f06fa3d3c02d803700be001402d807b1e5e0d147a4837d05260d641848f3d05ee29ea033c37d1e9d017e9dc82c928ad016e1be8f4f146e3cb2018c0311ee50156817905f0df2419a020c35705e24bb201fc6c90d8213b431c4037901603e49764031863e3fda012c4890021004e22480f28023004c00282711f59001601b904d000a3dbc00889f7098241241fa8037209a00147b78011098241244fb8101002500460098037000a3dbc0088f4d02924ec48279649031a06647c78ee901ca03648258f150b3e0fa401f4013806e41340028f6f00223d34081802500263c540189251209e010427b81991dd223c40384041800a3dbc0088f4d020605240928037209a00147b7803120960f740088f4d029200ec026876d07964452018c0131e2a00dc82680051ede00447a680310082100c8244041802600942bf8037209a00147b780111e9a10fc82889f70b063eb482780fd02224ec2018c025006e41340088f4d000a3dbc27e85012761004e0128037209a004c8288581209600c41e9811c806300dc8268013000a27dc7b780111e9a040c0a4803b009a0f2c0184013806e41340098025006e113c824844720964944827818d01de00dc82680051ede13040088f4d029200ec0268f8f03323ba4020808b00aa414c06a802b07961d043f6820f05460ef2020c041004a00dc82680111e9a00147b783cb0206052401d804d01261d3c02d8387023d016e01d955f2a01015614080051ede00447a68103029200ec026905300ce405c14f829b07960acc8224041806e00147b780111e9a05248239649081a0d72012c037209a00147b780111e9a040c0a4803b1cce010402d84ab00aa41241e980250ed61ddc409955f02460cec28982e10e42502c1998227244100960088f4d000a3dbc0a487890ffa00940d68fac804b00dc826805520920f4c0088f4d0082016c82780051ede040c012904b0b3e2442012d04f06be00dc8268041209e00147b780250b2a261a012c037209a015482483d3002200147b78f4d0206414417d846d004a17cc8294055806e4134008804100b6413cb2494f70812107482583dd27b600dc82680051ede00447a6814900761ddc409955f0c220154289405b800a3dbc00893b11e99010601b904d000a3dbc0088f4d020601344fb84c12092010402d94d50511016e0028f6f00223d340818149008204943b88817006e41340368515275e0156199902c808300dc82680051ede130482484b70022592427d804102d22bea020c037209a00147b784c120920044b2487cd29ed00de0028f6f00223d3408181491cce00dc2bf80411f5a057c02a94b1035a1e143c387730ed2213ca4d850909220b8419794310f720bfc113905280ab00dc0208fad02be15fc0028f6f00223d340a4803b009a47c41d9822f209501060de80378082412c0028f6f00223d340a4804d006e022c1e683eb07ce411c8249053209e016c42784b70a4a015402f818d1f1e06647748109044e08847ea80bb1fe5017e0208fad20a64124823904b000a3dbc0088f4d029200ec026805f1fe602ec7ea822700de28d202fc03b009a08845d5405ba0a6412c0028f6f00223d340a4803b0ef201540a3902c80ab03a407282971f5900de020904b000a3dbc0088f4d0206052401b897b096e04dc3bc8715000a3dbc0088f4d029200ec026902d247e015404a80eb04520ecc88a403780b63e3c020904b1f5a03a401b405b9f5a010482580e9000a3dbc5cc80051ede3eb40088f4d209603a48168b7b208a0c7c7f987b305e60fc491f4041800a3dbc0088f4d029201047c7904f00be06a40ce842500b62d8c78a405f800a3dbc1f680411f1e00447a68fad00be0d2c25b8715209e066477480930206052409b87750f0205c4171877b0f961e0c0b3852f0dea03f4024821908be13d4733801f0b1e40b4414833d064217a202fc0051ede00447a693b1096e0d2a020c0e3008212dc0028f6f00223d340818149026e1dcc3c28fad07ca2cdc774404180820d2c7d683af006f40b40028f6f00223d3408187b107f648fc01b87850ee6526c18f93b91fe5010682781931dd241440c680412092550c82381931dd23eb4070832320a640b40088f4d000a3dbc02683db045a0f8a020cfad000a3dbc0088f4d0206131ca2f87730f0a2cda01fc41d013900c63a0877300e100461d0801080270f740764011802600147b78fad006241340088f8f007e15fc0af91f7098241240a1843f0b5500fe7d680130abe00c40088f8f209e066c774803f209a49440028f6f0082130421f90488083038400289a51edd00fe04980e10072)) (q (ReplayFast.packedGroup 6 0x62418640f5825a192a079ca9f0bf22a6a077c6db0b5903b62ad88fa81cb21e444390b081c715ac068c6b70d7e174418392910bca0ed4a2b84cf05e62672042c803100a428443c90b0807f00c4121803f010a062c4734085807e00c412181b9037a062c0cc92ed06b20d6c08683750d8223e41008953212500fe018808502ce03d412181b9037a062c8f6835b260e00fc29240858062090c4c7818b06b501ce7bf900d063e40f2018c243184202140458031070a16742ae403180e60214165807f010a00c406881bb04865a3c6108c1d131e06141ad40d180e602140de82ca8117060408640858e1200c2039c3850062549c0c490e68063090c01886c1216a4b141ad968f18422f9c5118385289606f40c2882108b901563a3825a806300c402a8385032e4252018ca23170a09d438880730bca178c18981cb0362439c31f811b072600c2039c05501a2090cb478b8504ea022c07190e703ca18fc0968191031205f40398d3f0109022e121968f04ea2e14610805505e60c4c1c2807f03120dcc9f1825303ee022c0cb81bd1316551c07282bd083501565c282750c960c4c1c281b900aa4bb40088f83012a410c80888bd1ead01560dc8275170a288c121968f0c960c4c2f283850352034461080e3037a4bb4008898b00fe02541b9825301ca106c344927100aa21f40c68745252a04343aa858f0d9250a44b140e5953e25e49a38b0681a3288c1ba80d081c705b4621407b80f6202c0d340d983021572068d65725bd03260b282d903b60b6c3f782ee817f147c55840bda6160d9a05dc6f30c7d02de443888510661d0c938846a8147166c2cf824481432ca42d5801e813b0d8400840938ce618ca02bc009070a01fc39b805305020dec1748b4f06b5014e01b81bf00121c245d4922b12f500de1c280098012021c9224009942a0022007c103105d002602b800505b60b6401b86bb001e0024216855d00fe067c65b40098126015c16d82d9006e0b5c168800900a6270431487090b6e47ec3f783eb0aba0e74930821503f6263c0ea808d00fe0d6c65b4009801e015c004800505b60b6401b82d705a202242ae807f196e06049f1819d021a083c9cc95c70a8648e45a48860801f0b6404e85d3001d02760498057032201fc65b85d3025d024e02b82d90e6a04b40c8807f001e32dc2db961481031b8c101407f86fe017e002838080b7139c7894057800a0b6c384805b0596015c50a834e80af0b6c16b81652b56015c508405b800a0b6c16c8709006e00240d8873502ca242c029800f0fde015c93087030c525014ab181a3068e218202bc65505b2014c00783eb1ff61a5a01bc0570e1100c60be803480130b6c16c82090e11001601881b7006e017c002800900f900c602f8031000a00241be805128a24da4ab481890316063402d405180a20d941b08b2c80bf0014004805f008200c41be92df0d824c0a02fc00905ae2a7c1be8031237e06f40d88b17153a2a4c0598aa080b7015477c8fe104be2c7a018c00500120df4018805b14f20d9452390d50312063402a405b806e058c325403180620014004837d00b6017c164807d951e0d8c523405f85e60014130805f00cf1eb4547836f14c1017e8178f731fee053410f83390f861f143b98769122a3d3c0c4938b1f21016e00280090083010453c405184ee2f5a020c361151d00de0d8837d28a24cac969910b05d224241858c87047a2e0a018c0370082017c03d8005006200241be82b505920b5c01b825100b602fc028806383a22a32028c05b00a219941b08bc306f221ec4398aa9108a42842c68aa517624fb48d685631555017e0de801e80b740bc8318f91032e06647a78eeb0d560be4b3d876d0eb2018a02acf5305f240fa028ca7b06de297a020c005091200c61be804080130df400481971016418c647903e801f076c384400980b60df400480310c9651440208005205e31447b985c10526268414d805f06b23c5c7eb818b1dd655d406c800e808301ec020403180a2019c0db8059059a002402d80fb06fa0014817815305f201540188a8b006e3dcc48a876f0f96419c116833e806340bc73b86cd0e1204e41f587ef006202ec2e84055800a019c16682c90e721222028c067036e0164166800900b603ec1be805507d61fbc0ed902f20b2415482b815306660144831818d03323e440848eea80cf00241be902f0022002402d837d00ce01fc17c8a7a80cf016c17c815300ce00241be807d0102024c9dc89a11fae00bc0e0822525da3dcc48a876d0ede1e5c3e593e9067e09440878c0081270be40a98ff70062087c103807b26ea3e44355876f0f960cfc08784f2810346fc8758ff7040e2a1a03ec00906fa01fa033c00900b60df4033801100fa01fe1308037006101f617c8a5e80cf00241be902e801303ec1be800900ce01f4008807f00f64bb4014811701aa0d5c7f68f8d1e260d141468a6280ff0df4004806700fa31a47b5407d934243aca2891bf00e30a2c3d6406780220b2416882cd0012016c0de837d00ce0bcc01b830d0c961ce436086af010201fc1238f6b064a3fb414e8933120a2ad455b86430e2a02f455340678592002402d806705fa3f4402f95691fda00bc19292ed1ed5019e164837d00ce1c740378a4528a24624ab4818b1fa2097c772406785922a3469184888013016c1be831d00ce) (q (ReplayFast.packedGroup 6 0x2420f408985f202f45898b2b0206041c8b586df066901960898011010e001415a825105920b5c08d834104860194005818b0332055c06d8189033e26840c3802f02ee3cf417c80bd1366040c3ee879d10863d8c3ac878723da04fc0ba81b51fbe02240c9857f0b0e305a0bbc0db02ed067e06d8157001600441b484851f86067c17c8f3d10163d8c18f8ba7153e2a8c44e91a10da6190c0d1c603055d067e1a0825100220d9c3ce878727d50626008803d05ee08941b387db0f8e1e543a6833f0312078c9be85ff03823164808419980223c2c17b83670fb61e540c4937d03823164787418b80223e7417b83670fb61e540c4937d038231647d1406582360d0416a82c904a2044c0088087000a10d406a8167030e023c242818b00ca065c17b8367033a1f6c40587c70f2a0ce49be82d301c23b5a0cbcf9d01c23b3a0c5c18b032e3e740ab88e0832f0bdc1b387db0fba1e543ac937d016a3b5a0c5d1dd0f3a02d41b382f71d9d05de0c781ab02ee05d20c4c2f7044a07720bacf0b16763b3a0b6cf871e16128c79e411b8592021c1bd4113800a3ea4089811b1dca059c78980db03561e148f281751f1a064c81f4167853e524a08dc16d1ed602c4002880b02ce046c0ce416d800a3ea4089910d0f0a1dfc04381671e2603c421a829f10ee03547c68341011e23320b3c0051f522d34089c1131016306a08dc4351e2501c6119811a80cf01c40334159849e1c4a0a8c4192b8d052e7d48fb712423ef2069c55f0116258a01ac0d30069048e0ac81ad08de1e2a08fc0f501f6001463196150312192a08cc363069904063fc8249111d03be0d8800917520e140b383370e0503b607792d51786427c389860f020203b416341018e3a4af441686db0dbe31ac1b48a9d153e2a6c1ce92390d9a09f4a2d40ef8e3a21cc85080ef0202157c95e91ad0dbe31ac54e91b7153d0406439914901de428443c880510f61fdc2498241073e04040918c0b003e06f40a8811e820319cc38886850b6653a2077c8732142046409180ef0ade0402077c6430cca124c00f82c7107603bc4cc917306d205ac0a58a9c8203090443990a110f220cc0de8bb308e6156c080818b18be0a9c20380ab227613d426e8b690dfe18fc54e8331128d048e54886df22d64af40918a64823321cc850914909261c7460592e5003e157c0de810118d605b489d40eda5aa49c45e1819701da04620cbcac129962b120c5c40709a62cba0c3c29922264f8c1bd41858dba0e6c5f784911599047e3278493023d060e0ce8425034105e610f8a1a82e73004087805082e32964b5e8ab282db0da403f40038daa000a0b4c7430e2d04160828b0c82c713fc05587fa82bf081c5ae40ed8caa15bc18780ec82a717b448f914124e1030e06189ca82a306f40f4414b89a20d641ab8631049a0bc444f4149a0ee2c2a094caab126a2a5a036c06d05f2197c2858128828f2a9c5498a7f126a2b620a0ca6914ee0de45394139948e29e45498a9106922a6a09bc3771231012e0258a7a825f20dc55c40bf817e2a72092ca8d06ca297208ed2d515d503ce5798aab0c0e2a5a071c46b24d1034685092f50ea1012e545893114fd006e00d8af300962b240558ad91892190c389887d0e8a025c0c08557021a007c5b5855f20d9012e0e38c48803702ac321871310e64284b54855f112221e4419880d100a31ac341804b023a03445498c77113a2284340801b153a0f240e285652bae220c27d849104c656b447c80f30c0a0e5c07140d181565aa44488833101a2014635810f074a01c433d83c9038a2a9c2b295d7110613ec24884af2b5a2ccc30285f9072e15ac0688aae823b1e6c555404b90e6428444883692d52157c43c81eb09962a5cadf92c5127e05f40bc86c115da19ec02585e28157190c0928b110e2621cc850811d156a02ac57891b116c902ae0928b1101562bec2b18c6b11fd0476321871310e64284092811d1621049609784b70c861c4c43990dd10f620fc88f8125156a49bca778a7520ee313c1b4823b16122a84424816f03061f3c420828f05220f541c582bb065904be09780ab15f62b94321871310e6452443c8125156a04dc57884972366187439f8aa0826f05ac215412f81562bec57286430e2621cc86e9149024a2ad478c8af1025e59741bb8aa1108229d2097cae50c861c4c43c8125156a1bb45848aa105ca1b8456b41258c8602ac57d83750e2621cc09791490d821bbc1ab812515c904be1ba812f29de2b92097c87322920dd40558afb024a0d5c55082df0dca597461f8af0824b05ac0c08f1915e1048e2af8240823f0fcc43188748157047c0558a8b05062c4499587d516da2a8208fc2831622190c55a871310e6428408ec571154102ae055828316222ad449a8aa081570a0c588801106ca296c05581bd26522b1c55084e914e900d61ff8034823709b4472407b80f6069208cd39714b1033631080cc822f1f1419f411184da08cc20b88e5085a1a6c34a842118b904260a882ad293504162de8a9e802f005c56841018a320a1207ec365002103ee07d80f50d3d03ee325812d0c960ba418582db006e4cac07a81b101f60d6c94d80c9032216ac59488f881f708f40e640f986ea01fa07ac47f05d203ec1ad80f501f207ba07ac0f5030d03ee07a82e90362090c1258b4f120e08f40fa830a81f3) (ReplayFast.packedGroup 6 0x87c9dc8fa2801f0014764803918ca009c02681130022003c79b8fbd000a3ed47648f090122319401c801502260f7c4d49117297e1d5c94782f304d653cc064956908123ec44ad8c7c804f013400a82330226004400280ff05ba3ef4116800f1e6e03247db928f07c2445a00ec009000a044c641801500220a041b98299053e009c00e80291d923e8c7848051043e0bcc19c8a2b0f850076641801d00b601f2013cc831ebe3c047628091019d007603e80cf063e024476b4009800a044c6418011008e0024140837305420a5414c829f00aa016c06d801d004e0c7c1d68b5b019e3e24006818f0f623cfa013c00b000a320c7b38f7b043e371c06d81ab019e1e2c047950f02a23dda00ecc83004e371c00e4027863e38bc00ec0cf011e1e62004c015022601c40b3801d00124ee401391f90221009e329917c801300540388167003a00240238005022600440278f011b8e036c08893a504223d9c10f802714360bcc17c87f11e5a03243fc88f8804f001401380c91f023cb40c982f912ae4f82027c01500e2011c089801d009e027c0c7805902225454359969880b300146418a1d02120fec3f38efe809f01c402c8111143a2e64027810901923cba027ca1d17323e4c0388683000a013c1798f95123a1fc4204812280b3365c5168dd8809f28749d28b9904223e2448e8178803b00240029217003a2e0c064802b137e1fe40cd812d11f2086c5944047800a044c64180151ebe00a402a804f008e063c7c2810b0226001401e928f2931011e0898011000a011a02ac01106e601f2027c005002a044c008807102ce0324023cf37020620bc01ec22d1f7900a64db82d2802b044c0088087000a019400a8dfd1f3a0bdc112804f00d201ac0148ec900aa3cdc01e80471ebe040c9f082d304620a644d08293042a0264472802b0cde3ed40a883d71f6100f600280150226013c034806100223e7417b803d0295011e0898005002a01540438065009e01a403580291d920f346fe8161296e01640238fb507be3ef202ac005002a021c0898065009e01a403580291d9203dc1e68dfd011201541698231053226841498215013228f4472802b0cde3ed40b28151130501560028015022600447ce82f714f2001400a830b05d6316404482d300a9022600280150226013c034806100223e7417b803d28ba3ef40a583d509be3eca014cf9d044a004417b825f00521f1419c833f0dea062c1a0810f0951013e0028015009e0c2c18482eb18b2022440582d28113013c02ac015000a004403283091f3a291c12f8ec903363ee2027c1130022001400a8f9d05ee0194043804f163e062c1a08173032e1c24043800506f60b3c166829904124bf4169404f80aa004400280151f3a097c764811305ee37f403281671e12037c7da848906e6013c04c82d314f1015600280151f3a004412f8ec9022608940b3800b1f72064c0cd8f8504463cda00ac1130022005417b808900aa08940ab8065010e0da415a81ab0f0e1e243c987c706720cfc37a8a8d148a12241b98a5f017a45aca5a88850b7e1d0c0ac408986160ba4043837b053e002c02a8113002a089401e8157061246841e6812d00b101560898011002a0bdc04380d701c2022421a829f10ee059c06a818706821c4409380a70d26111c221844906b6043477d8efd132e179c174898f00aa0bd41dd4099882e08c4149869b11c9022606d80650022021c044837b00fa122414c812b061204b409f805a811300146328065143a105c06d8d9701ae044c008801505ee021c1b9804f1e023c9c04481871e063c3c02d830304161dea044cd9706a60d4434d830b12b625dc53c8a3d00b5013e1b984171016011c1a991c50d3625da023c0050306068421680a312b626d2014c79323ba0bdc12f90fd0169005600a8065022600440438369000a0ad404484851f8600a41688373053e0624785809901963d8c0ae811a805302247e18113090a00540328011010e00141bd818902ea0b6c07d8029008e3d8c18f836514f1011e00280fb001206240448fc3009e044c0ab80650022202c79e82f9151605b4a5b8fdf02022dac036804680531a0c0278e17086a059c34980d51f0e3b3c7ed802911da00e47b1920323da3f7a0bac369056a25dc0658f0b01e210d406a8f87005223b409f8f628197032c04c8f63101647140b64099809e055c18f8a9f154622745d386510da6068c8d040898226055c03282310532268404493e3086a3c2c04c88e5169a3b3a04cc29904c207f400a81130022021c1b4800901320ad405ec32906ca297c5ba866d0179022614c826103fa0054089815700ca00440438369056a300402886df0112002404c817314c619b4aed80bd846e447204cc3651515022611881fd056a026447282dd1e163b3c07f809104ae3f6c067850f225500560328011010e02241a0817704620a6448b89a102e600bc0cb8009017a02644728f3d002a278c0ba419796722a2a0c4c0db032e059c78541779f86044c0328a47063e3d8c044834100ca0044405811b86121222044c0650226004404380891f86291c18f8f6302360dcc40583091e7a0be4590411b948e0c7c7b1801106f624bc4058f3d05f22912044c2310532245c0fe811302ae0194008808706d2001452389a1005e022479e80bd02364f8c21a81770331046e1618b20817b)))) (q (q (ReplayFast.packedGroup 6 0x481a02fc0fd14a100ae0158047152e0b1c019805f10322a42015c6df0056017e12180470e2200cc0dc88ff001600f404c808700d6017c0b592df03ce14f41b488eb268100ae023801f0e3a157c1638953048200ac8b588850e8649c40198abc80bb246c538404780b646c40c081c7021a157c023805d1522264c525865126f10176327927110e642848d6805d22d64de45338a4314e20da41a484d914dd01768d68a6102722a749a9836909b1011e0c0810d0abe46bc1b480470c9e13c49a09379153a1b741e48a94808f46bc00283692ce21b0435c8243012e060408685430abe071c8d8871d152229948b58b6d26f2221c01e80990146020c04886490f7e011c5608ac303da053c56382090e01016e0368a5f00b629e48b588850e86017401984e914f9017684f8a4480b701b452f866d0022007c38e839500b625bc41d8a7e80b70044036871d072a017452f804109d22db402d8a7c80db004438e801f015e122411f930f008229f403785c315062db403640afa31229e40b591b10dbe2a0c163853c801f03bc00740a7823e003a052c68302c5028e061800e81431a0c0a0409f81ea003a029c053001d015e02b800e8133563400740939896003a048c48b001d006600c800e80030004007408f8cea003a044c683081d00de01b800e810f02bc00740838f7a003a03dc7b5001d01c610b800e80db1e84007406b83be003a034c9e7001d0196656800e80c31714007405f827a003a02dcb59001d0166342800e80ab1af400740518d6a003a027c857001d01364a2800e809319c400740478cde003a01ec657001d00ee329800e80731a64007402f8d3e003a015c56314d500a62b1871702d221cc442914905521c8a007c00f15a9009e40188050ea221e4986401d89ee57cc08391710f6220340749408802b0394068885f10e64c32007c015161e003c1a08a9f02fe1b7c1728bef09222b8c598800f002a2c3c54f893515120d040bf82e502e249c496a8ac501362c02007c015001e2c3c5598a9f0dbe2174577801d110a1d0c93881c71589007600a8b0f001e2a7c36f885d15de2acc8d8839e802b003c2bf88cf11962a7c00a8b0d020a2dac36c837525f2135ca77855f15de2b8c93591b52506209c43480e2802b19f400786e7014a58f4915800515de2b8c8ea91b48027002c1c2400f803e003669380051cdd002e002805e801305ec52e4005801200440438369001e52dc00282df06a20f14b068cb7018a0b246358c7906c6006c5538c0918910016004800f296e00144058015010e0c3400582c904da0dec03d80332ce209242ae400b8012003c8e28083000a202c08994b704f6007400a8233002212240f9871106e6002c00682dd01b604040d5801f0f0a479401380130d3610eca7580c0802700240028015001e52dc00884890e220dcc013807b101608cc8e2808305ba040400f811502aa0514009402783260444050400f8012202c00a8011000a0674136800f061a12249f19568801f0014004880b034200540ce826d001e092400f82330022021c1b492b72c1a192c65b8c7900fa0314323801b04b2312200ec43502ce0672005c01102260014004880b1e6e0be401d800b002a04540148145003a009a014c009238a020c00a802904da01c44c485488053004408980050012202c79b82f90076002c013cc6502950076043837b02fa01c41c889be8027021c1bd81430a8a00cc1c882dc801f05848f689ef00250036089801500120014784800d1b2e0044043801d10160dec77f864b05f255a4007802f23da3c8200ecc6502222872009c02f2ad1003e01d800b12423c9a006c113000a3c240ab800b00120054119801104a20b2416a826d18ca3acc9dc8f0f043e003478d89af1e42202c77f82f9130201b49db8507022d0036089801505924ee4787821f04da3acc0028c6504a23c240ab8011001a3bfc17c800b056e2602006c80b0013003c00a800904da0b2412880050226320c0098c65001a3b241608f08801b09b412883fb0f0a003475982b1063e009a006c78723ba1e143b980b5001a024409a93b900b5004e00a800904de09b400e802901c2049c6bc801280530054004826d000a0074520826704de37f434e8fb4803b10d40078015001209b416482510226001400e80291d923e14085948923a604d200ec01d1d8e23b4013d3b91dad00761fd878723ba1e143b980b52916003409a831f27723e22007c015001209b412880050226320c7af8ec501c206ac3c391dd016a522c0488f59086a3c02004c00f1b8e007400a823300123c0407882dd01aa024c0158c8a801300140078f5f00123b140898c831699003e00e80152772044c007821f045a4042007c00f003a00240028113190600541198011004e25dc4ad82dd12da035c01c83fb0f121f1c01e83388073320c18f93b91dae2d347874027801e013400e8009000a044c64180150466004416d8027063e4ee476b803901c20fec2998787079a1da402489151e7e059480583e12021009e0078009000a044c641802718ca011c6088338808f004401ec365148d009e00a8113002210d4013833905e655a49f18050804f1f0c3e387730f120afc8868ec6801f007400480050226320c00a82331bfa00a400780f1086a0b747c2810b007a009c3298092804f485c1798b92801f001400a8113001e) (ReplayFast.packedGroup 6 0x8405586d910f220cc40680a5074630fa00ac535000d003e00380f9000a2352001c00701f20014001800f11aa1bbc0d8849f0e4a15dc02382eb078e0232007c0f9015653bc01080bf02be04da001c00701f200140558bc310f220cc001802120ee1cf405f4003a0ee06c4003848f0d86124c0028bc310f6211441f80ab0c8619f42bd80a900062b4a003c0050156007c32180011546237c46d801b18d62f0c43d8879107e2114419800f096e005458583bb13d22d74af68b6908b60204345820502b60c5c2858467000e4d4424c8748802b00140008aa3003631ac83b800f8156007c5e1887910662034298800115ce258c0528497187e083418c84cc800b007c32182f3000200141f78aa315ce1b9400a8ab705ca2b645e184f70922003c61f802710f621e447a93170e7e12bc09087a5160a2c2c30f839713d627cc96783bf14ba00244bd92fd03ae046433f80b904c90056002952702420fbc0008ae7003e2b64007cbc32566266a002d22b001e1bac32181b100022adc55182e92656549c0218075058a29dc0c78369000a05ac56c8af3133245dc2af849b0f5200c42148b0a801f00040078015178621e49158aa315e60b94249931702910056915800115b1003e0008079154606c41c782ed05d60b7c3758079068200045e1887321ba42fc0b5811914ba003c4208a76801f06c40008e3b160a003c1e48b0a801f2f0c43d8845106a008c9fb845f072e00d485f85750d0202b2000c01f0e3a00640d8802900020d04007866517860de443d8873107e42842b8804f152a0b7c36083c9217e15d454e816b008e1b6c8308119076a019c52385d91c762fea007c00100520064179801f001e00ac01b834115262a5403e8a470dba159427b86f70922194438c801d002900ae1a0870f03621c74549802b1536015c20083c900aa2a7403382e680af291c1e490bf153a05ac24a8119032a2a82015c5df148e1e8c0478a60801f015c00082e506da0d0400c871d0056003cb5e85df18f100ae02b8001003e006417985df0055015e000801f00320bcc02b803700570cac5268a4f0aca00aa02bc01900520004087836d0682003c58182e7079202fa01bc001068200a4387871d080201541bd807e800300dc5478029003206c400f82e926562a4c530804f00ae2a845b58001265629840d882e9009e015c550871d18d619b444e88a1152a159437b81c3016e2e02027c5310e3a006c1bc838f152900de00c804f265600dc533916b110a1d0c96a8ad103e2427c5264037803e0064995871d00b200dc35180a0806f016400c932b003e016c02b803714d206a437b405b80b2007c014801926561b7c179871d0572016c2ea808b0abe039495f8085005616242c5805d10661e3457288b909d211aa02dc0bb00ee022a02cc02900324cac174853103621c741c7801b000342fc86085750002016406c404f8052006400f8aa700b6159455483c91562013c43990a122c60da4871802880b70bcc0158aa9127a46b44428743009f4b5484f8aaf0bbe2922015c6df01ca203404292bf22e21bdc868899b02660a92014c0110032007c014834106c600ac0278529152e0db41728b6d030a2b6c007c00f2165013e1a0801f0e3a0b1c972928311ae2a44442807d261e019c47e402b95262b34526836d0b8623f455c888501361d0c96a8ad08053007c027802b151e1b7c014402b809e006400f932b0056298436f885d14cd00ae00c932b005624bc9dc952710160ba402782c7003e1bd438e866d00ae28040b5931527c60d6c1b48005049a23f441d8279110a15f43a192d500b640347bf9021207a01cc10e814d0216526202dc0190aba0334568404f803200ac5558a97265629ac8b5886500ad00ae00c871d00562aac54b801b15e24cac04f800b14d645ac4428743009e2bb4030811c809f4cac535916b110a1d0c17485cd15d607c484f8a508057006400f871d18d600ac02790e725a605ac1b4881a809f4cac38e8c6b10ba2a4c5338a4d06e219445fc402b8e3a31ac014c85d154d006638e802b005200644b780f28033007c02d802b0032013c38b887300be2a3c17086df07922aa42b280d109222a9a02fc05b05c6007c49a802b0032013c38b88730e3a0f2454a86dd0aca03442488146809f0064015805b003e2d6c1b0805f154a013c1bc969d1551013e06396850016013c09d83130bc2019202fc70f24e221cc850840107922aa44a481c300aa19b45314019805600640124047893a5ae4a134019805200ac02d8129008e00ac02d8019235a2214005874324e21c5c96a8361155e04ec5524019808e1b6c2d8802b00b6007c2af85650802017c00c90bf0aa6190c554848f2cfd017e02d809d003e10042b2870f008e00ac38e8aa921825a740c98aa524e213c443d87f7108a017c3278aa7003e157c33480b308c216340a980ab056a2abc4f58a230111017e02a8066808f00ac02d8ab1126a2a72014c01f00b600ac163801100521c4c43990a1235a189c1b084648053183c309864f0c8600a40058361009a2a92015c02b008e016c02f8a9700b6011c015805f003e0b1c035837300fd01ae3138a9501da299c3368a4706ca45bc36d90771539017e00f86df00be0b1c313853d02d64624036806b14d101b636f853d0b5a14dc17086170cda00a41b28a4c80d7290c60983650cd2)) (q (ReplayFast.packedGroup 4 0x14c21887088003000c00080070002000c5518005001229dc000800b156e018c155400b80022b6400f966100a2071c57380d317862b2427b8130801300048d88063002100160008003000a001e0928010800b00040018005156e001c005800115e6007c5e1887b0fee190c0198ac908c257fc058884504ea00c45c2831306222c140118b0a800f00040018005156e090c388800b007a01ec01f8012800b000404e8a8c800700040028003000e029c55b400786820014001800b00020044004803d25a200b40348011001200f4005809514ee0dec038828716ae0e0a002c003000a002c96392ab087e00ba002d22b0006014c005801f009a00145728ac7000e2bc42b092e515ad001e0018053000a2c24215857901ba06440c6927712c205bc15c852520150016001805301f202fc001800b000a012407c801f000e17bc01c803b002e2aba003c00b009a014c07c812f0db2002c04a864f24e250cc43d887910fa142c27f850d107e20cc3a288b511721f3c53489c724ee039c0758404800b000c02480530016007c54e8aa1000a48ac54a823510d201343a19271152100162f7803900762a6a001c003000a02ac0078c07000e007c00a80a5178603e4055887910661bec2f980be802b03e40e2400f800e0054007800501f22f0c001801f038a) (q (ReplayFast.packedGroup 1 0x1c2aa88791066002c5b589250041002e32180f915262a9cac2804515a209cc533400786c2001c2818aa68013024c00040078082314c49240058002) (ReplayFast.packedGroup 0 0x340018001000a03e401240058006001400080f9003e012c00486430156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32648 : (runProg 6 (evenMask 217) (s32648,get4 s32648 0) p32648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h79 h91 h92 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s32648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R Z7619 u46 46),(R u1 Z4 1)⟩,⟨Z922,Z4651,Z922,Z922⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5382,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2681,Z6354,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z167 68),Z3880,(R (R Z7826 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z4943 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2067,Z5555,Z2067,Z2067⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6630,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z387,Z4178,Z387,Z387⟩,⟨(R Z1311 u58 58),(R (R Z5043 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2253,(R Z5780 u106 106),Z2253,Z2253⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4390,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5198 u106 106),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2459,Z6046,Z2459,Z2459⟩,⟨Z3443,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7682 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4680,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z5407,Z1963,Z1963⟩,⟨(R (R u53 Z2736 53) u61 61),Z6422,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R Z5665 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z6685 u64 64) u128 128),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4238,Z440,Z440⟩,⟨Z1351,Z5074,Z1351,Z1351⟩,⟨Z2285,Z5808,Z2285,Z2285⟩,⟨Z3231,(R (R Z7030 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4498,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1734,Z5254,Z1734,Z1734⟩,⟨Z2498,(R Z6130 u94 94),Z2498,Z2498⟩,⟨Z3505,Z7418,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z4726,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2009 103),(R Z5474 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2754 53),(R Z6486 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z264,(R (R Z4094 u15 15) u79 79),Z264,Z264⟩,⟨(R Z1203 u32 32),(R (R Z4996 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z6759,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4290,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,Z5130,Z1447,Z1447⟩,⟨Z2322,Z5839,Z2322,Z2322⟩,⟨Z3323,(R (R Z7117 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z811,(R Z4579 u106 106),Z811,Z811⟩,⟨Z1799,Z5294,Z1799,Z1799⟩,⟨Z2576,Z6222,Z2576,Z2576⟩,⟨Z3577,Z7496,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3839,(R (R Z7792 u46 46) u116 116),(R u4 Z147 4)⟩,⟨Z1098,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1098,Z1098⟩,⟨Z2044,(R Z5500 u91 91),Z2044,Z2044⟩,⟨Z2806,(R (R Z6553 u46 46) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4120 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R (R Z5024 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z5757 u106 106),Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R Z6836 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4334 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 Z1507 62),Z5164,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z5974,Z2402,Z2402⟩,⟨Z3385,(R Z7205 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z888,Z4612,Z888,Z888⟩,⟨(R u4 Z1838 4),Z5331,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,(R Z6306 u92 92),Z2659,Z2659⟩,⟨Z3613,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R Z7625 u116 116),(R u1 Z9 1)⟩,⟨Z938,Z4658,Z938,Z938⟩,⟨Z1924,Z5390,Z1924,Z1924⟩,⟨Z2690,Z6374,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z172 68),Z3884,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z4948 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2072,Z5563,Z2072,Z2072⟩,⟨Z2878,(R Z6646 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z396 1),Z4192,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z5048 u15 15) u79 79),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2258,Z5789,Z2258,Z2258⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R Z6945 u64 64) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4402,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),Z5203,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6062 u94 94),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3471,(R (R Z7331 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7691 u92 92) u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4690,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1968,Z5412,Z1968,Z1968⟩,⟨(R u117 Z2740 117),(R Z6442 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4067 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,(R (R Z4970 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2138,(R Z5671 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2926 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4244,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1363,Z5084,Z1363,Z1363⟩,⟨(R Z2291 u106 106),Z5818,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7038,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R Z4554 u106 106),Z758,Z758⟩,⟨Z1750,(R Z5271 u106 106),Z1750,Z1750⟩,⟨(R Z2505 u128 128),(R Z6162 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3538,(R (R (R Z7443 u64 64) u92 92) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3801,(R (R (R Z7753 u64 64) u94 94) u128 128),Z88⟩,⟨(R u117 Z1064 117),(R (R Z4907 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2013 103),(R Z5480 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6498 u92 92),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z277,(R (R Z4104 u15 15) u79 79),Z277,Z277⟩,⟨(R u96 Z1210 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2208,Z5693,Z2208,Z2208⟩,⟨(R u121 Z2944 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4300,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1459,Z5137,Z1459,Z1459⟩,⟨Z2336,Z5847,Z2336,Z2336⟩,⟨Z3351,(R (R (R Z7127 u64 64) u92 92) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z833,Z4590,Z833,Z833⟩,⟨(R u103 Z1808 103),Z5300,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2606,Z6234,Z2606,Z2606⟩,⟨Z3585,(R (R Z7511 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3859,Z7797,(R u4 Z154 4)⟩,⟨Z1105,(R (R Z4928 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z2052 u39 39),(R Z5507 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2817 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4134,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R Z5029 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R Z5762 u106 106),Z2236,Z2236⟩,⟨(R u121 Z3027 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4346 u91 91),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1553,Z5168,Z1553,Z1553⟩,⟨Z2428,(R Z5990 u94 94),Z2428,Z2428⟩,⟨Z3413,(R (R Z7237 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z899,Z4624,Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5353 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2663 u116 116),Z6318,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3637,(R (R Z7577 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u1 Z14 1)⟩,⟨Z966,Z4670,Z966,Z966⟩,⟨(R Z1948 u46 46),Z5396,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),Z6390,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3935 u106 106),(R (R (R Z7848 u64 64) u116 116) u128 128),(R u1 Z176 1)⟩,⟨Z1155,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z5568,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2885 u64 64),Z6662,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4214 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R (R Z5055 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2266,Z5795,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4474 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),(R Z5216 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z6086 u46 46),Z2481,Z2481⟩,⟨Z3485,(R (R Z7369 u64 64) u128 128),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R (R Z7708 u46 46) u92 92),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4698,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,(R Z5428 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2745 117),(R Z6450 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R (R (R Z4082 u15 15) u79 79) u106 106),Z228,Z228⟩,⟨Z1180,(R (R Z4974 u15 15) u79 79),Z1180,Z1180⟩,⟨(R (R Z2159 u46 46) u58 58),Z5675,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2930 121),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1398,(R Z5096 u91 91),Z1398,Z1398⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R Z3258 u128 128),(R Z7071 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4564 u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1763 u106 106),Z5278,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3546,(R (R Z7467 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z4913 u15 15) u79 79),Z1076,Z1076⟩,⟨(R u103 Z2023 103),(R Z5487 u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6514 u92 92),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4108 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1217 96),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2216,Z5698,Z2216,Z2216⟩,⟨(R u121 Z2981 121),(R Z6808 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4309,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,(R Z5151 u106 106),Z1485,Z1485⟩,⟨Z2346,Z5861,Z2346,Z2346⟩,⟨Z3357,(R (R Z7162 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4599,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5306,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2610 u116 116),Z6270,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3591,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3868,(R Z7806 u116 116),(R u68 Z159 68)⟩,⟨Z1118,(R (R Z4932 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u103 Z2057 103),Z5531,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2834 117),(R Z6585 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4158,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5033 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,(R Z5768 u106 106),Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R (R Z6862 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4354 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1571,Z5177,Z1571,Z1571⟩,⟨Z2433,Z6018,Z2433,Z2433⟩,⟨Z3420,(R Z7261 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z908,Z4632,Z908,Z908⟩,⟨Z1871,Z5359,Z1871,Z1871⟩,⟨Z2669,(R Z6333 u46 46),Z2669,Z2669⟩,⟨Z3647,(R Z7592 u94 94),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z7666 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,Z4676,Z970,Z970⟩,⟨Z1957,Z5402,Z1957,Z1957⟩,⟨(R u53 Z2728 53),Z6402,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4058 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1160,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1160,Z1160⟩,⟨(R u57 Z2100 57),Z5576,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z6673 u46 46),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4226,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1344,Z5068,Z1344,Z1344⟩,⟨Z2274,Z5801,Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7015 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4486,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1717,Z5234,Z1717,Z1717⟩,⟨Z2487,Z6110,Z2487,Z2487⟩,⟨Z3495,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R (R Z7723 u46 46) u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4707,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1976,(R (R Z5464 u91 91) u106 106),Z1976,Z1976⟩,⟨(R u117 Z2750 117),Z6470,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,(R (R Z4087 u15 15) u79 79),Z251,Z251⟩,⟨Z1186,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1186,Z1186⟩,⟨Z2191,Z5681,Z2191,Z2191⟩,⟨(R u121 Z2934 121),Z6740,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z517,Z4278,Z517,Z517⟩,⟨(R Z1415 u32 32),Z5112,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5831,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3263,Z7089,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z797 78),(R Z4572 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1788 u39 39),Z5289,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6210,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R (R Z7786 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R (R Z4917 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u103 Z2027 103),(R Z5493 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2785 117),(R Z6533 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4112 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2221,Z5704,Z2221,Z2221⟩,⟨(R u57 Z3003 57),Z6821,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4314 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),Z5158,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2383 78),Z5958,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3376,(R (R Z7187 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z865,Z4604,Z865,Z865⟩,⟨(R u4 Z1833 4),(R Z5320 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,(R (R Z6292 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3599,(R Z7553 u46 46),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R Z7819 u46 46),(R u68 Z163 68)⟩,⟨Z1125,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1125,Z1125⟩,⟨(R u103 Z2062 103),(R Z5548 u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6602,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4166,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R (R Z5038 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2244,(R Z5774 u106 106),Z2244,Z2244⟩,⟨Z3072,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z631 78),(R Z4368 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1594,Z5189,Z1594,Z1594⟩,⟨(R u103 Z2441 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3427,(R (R Z7277 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z915,Z4640,Z915,Z915⟩,⟨(R u117 Z1903 117),(R Z5375 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,(R (R Z6345 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3677,Z7607,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R (R Z7622 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z926,Z4652,Z926,Z926⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5383,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2683,(R Z6358 u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z168 68),Z3881,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1130,(R (R Z4944 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2068,Z5556,Z2068,Z2068⟩,⟨Z2859,Z6634,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4180,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1313 u58 58),(R (R Z5044 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2254,(R Z5782 u106 106),Z2254,Z2254⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R Z6931 u64 64) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z644,Z4394,Z644,Z644⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5200,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2461,Z6050,Z2461,Z2461⟩,⟨Z3445,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4682,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,Z5408,Z1964,Z1964⟩,⟨(R u117 Z2737 117),Z6426,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1165,Z1165⟩,⟨(R u121 Z2126 121),(R Z5666 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4241,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1355,(R Z5078 u106 106),Z1355,Z1355⟩,⟨Z2287,Z5811,Z2287,Z2287⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4502,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1735,Z5255,Z1735,Z1735⟩,⟨Z2502,Z6146,Z2502,Z2502⟩,⟨Z3527,(R (R Z7422 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,(R (R (R (R Z7732 u64 64) u92 92) u116 116) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4904 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2010 103),(R Z5476 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6489 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4096 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1207 u32 32),(R (R Z4997 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2200,Z5688,Z2200,Z2200⟩,⟨(R u121 Z2941 121),Z6761,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4291,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1448,Z5131,Z1448,Z1448⟩,⟨Z2323,Z5842,Z2323,Z2323⟩,⟨Z3331,(R Z7122 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R Z4580 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1802 103),Z5297,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2581 u58 58),(R Z6226 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3581,(R (R Z7500 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3840,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1099,(R (R Z4923 u15 15) u79 79),Z1099,Z1099⟩,⟨Z2045,(R Z5502 u91 91),Z2045,Z2045⟩,⟨(R u53 Z2807 53),(R (R Z6554 u46 46) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4122,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R Z5025 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z5758 u106 106),Z2230,Z2230⟩,⟨(R u57 Z3014 57),(R (R Z6837 u92 92) u116 116),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4338 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u62 Z1509 62),Z5165,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2404,Z5978,Z2404,Z2404⟩,⟨Z3386,(R (R Z7214 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z890,Z4618,Z890,Z890⟩,⟨(R u68 Z1848 68),Z5333,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2660 u116 116),(R Z6309 u94 94),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3620,(R (R (R Z7566 u64 64) u116 116) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R (R Z7626 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z941,Z4660,Z941,Z941⟩,⟨Z1931,Z5392,Z1931,Z1931⟩,⟨Z2691,Z6378,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R (R Z7841 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1137,(R (R Z4949 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2073,Z5565,Z2073,Z2073⟩,⟨(R Z2880 u64 64),(R (R Z6650 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4194 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5050 u15 15) u79 79),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2259,Z5790,Z2259,Z2259⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R Z6958 u64 64) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4406,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1672 1),Z5204,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6074,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3472,(R (R Z7342 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R (R Z7692 u92 92) u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1969,Z5414,Z1969,Z1969⟩,⟨(R u117 Z2741 117),(R (R Z6445 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4068 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,(R (R Z4971 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2140,Z5672,Z2140,Z2140⟩,⟨(R u57 Z2927 57),(R Z6702 u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4250,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1365,Z5087,Z1365,Z1365⟩,⟨(R Z2292 u106 106),Z5819,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3237 u61 61),(R Z7042 u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4556 u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1760 u106 106),(R Z5273 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3539,(R Z7447 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4909 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2014 103),(R Z5481 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2759 53),(R Z6501 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R (R Z4105 u15 15) u79 79),Z281,Z281⟩,⟨Z1212,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1212,Z1212⟩,⟨Z2210,Z5694,Z2210,Z2210⟩,⟨(R u121 Z2945 121),(R Z6795 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4302,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u61 61),(R Z5148 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2342,Z5849,Z2342,Z2342⟩,⟨Z3352,(R Z7131 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4591,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨(R Z2607 u116 116),Z6242,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3586,(R (R Z7512 u92 92) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,(R Z7801 u116 116),(R u4 Z156 4)⟩,⟨Z1108,(R (R Z4929 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z2053 u39 39),Z5523,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2819 53),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4135,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z5030 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R Z5764 u106 106),Z2237,Z2237⟩,⟨(R u121 Z3028 121),(R (R Z6855 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z599,(R Z4348 u91 91),Z599,Z599⟩,⟨Z1564,Z5171,Z1564,Z1564⟩,⟨(R u103 Z2429 103),Z6002,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3415,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z901,Z4626,Z901,Z901⟩,⟨(R u68 Z1859 68),Z5354,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,Z6322,Z2665,Z2665⟩,⟨Z3641,(R (R Z7586 u92 92) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R (R Z7641 u92 92) u116 116),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),Z4671,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),Z5397,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),(R Z6394 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4050 u15 15) u79 79),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1156,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1156,Z1156⟩,⟨(R u57 Z2089 57),Z5571,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2895,(R Z6666 u116 116),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z418 65),(R Z4216 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5057,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2267,Z5796,Z2267,Z2267⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4478,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),(R Z5219 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R Z6094 u116 116),Z2482,Z2482⟩,⟨Z3489,(R (R Z7387 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R (R (R Z7711 u64 64) u92 92) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4700,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R (R Z5444 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R Z6454 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z244,(R (R (R Z4084 u15 15) u79 79) u106 106),Z244,Z244⟩,⟨Z1181,(R (R Z4975 u15 15) u79 79),Z1181,Z1181⟩,⟨(R (R Z2161 u46 46) u58 58),Z5676,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2931 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z509,Z4266,Z509,Z509⟩,⟨Z1403,(R Z5101 u91 91),Z1403,Z1403⟩,⟨Z2308,Z5824,Z2308,Z2308⟩,⟨(R Z3259 u128 128),Z7076,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4566 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1764 u106 106),Z5285,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6190 u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3547,(R (R Z7473 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R Z4914 u15 15) u79 79),Z1079,Z1079⟩,⟨(R u103 Z2024 103),(R Z5488 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2780 117),(R (R Z6526 u92 92) u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4109 u15 15) u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1219 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2217,Z5699,Z2217,Z2217⟩,⟨(R u57 Z3000 57),Z6813,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4310,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R Z5153 u106 106),Z1487,Z1487⟩,⟨Z2347,Z5865,Z2347,Z2347⟩,⟨Z3359,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z5309,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6274,Z2611,Z2611⟩,⟨Z3593,(R Z7525 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R (R Z7811 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1121,(R (R Z4933 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u103 Z2058 103),(R Z5542 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6594 u116 116),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4160,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R (R Z5035 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2241,(R Z5769 u106 106),Z2241,Z2241⟩,⟨(R Z3050 u91 91),(R (R Z6868 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4356 u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1581 96),Z5179,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2435 103),(R Z6022 u116 116),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3422,(R (R Z7264 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z911,Z4634,Z911,Z911⟩,⟨(R u53 Z1879 53),Z5360,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2671,(R Z6334 u46 46),Z2671,Z2671⟩,⟨Z3649,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7672 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4677,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z5403,Z1959,Z1959⟩,⟨(R u53 Z2729 53),(R Z6406 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4060 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1161,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1161,Z1161⟩,⟨(R u57 Z2102 57),Z5583,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2908 u116 116),(R Z6674 u46 46),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4228,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,Z5069,Z1346,Z1346⟩,⟨Z2275,Z5802,Z2275,Z2275⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7021 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 Z696 78),Z4488,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1720,(R Z5248 u106 106),Z1720,Z1720⟩,⟨Z2491,Z6114,Z2491,Z2491⟩,⟨Z3496,Z7405,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z4708,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2005 103),(R (R Z5465 u91 91) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2751 117),Z6473,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4088 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1192,(R (R Z4993 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2193,Z5682,Z2193,Z2193⟩,⟨(R u121 Z2935 121),Z6745,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4282,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1418,Z5114,Z1418,Z1418⟩,⟨(R (R Z2318 u46 46) u61 61),Z5832,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,(R Z7091 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4574 u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1789,Z5291,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6214,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R (R Z7487 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3833,(R Z7787 u46 46),(R u4 Z144 4)⟩,⟨Z1088,(R (R Z4918 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u103 Z2028 103),(R Z5494 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2786 117),(R Z6534 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4117 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2222,(R Z5753 u106 106),Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R (R Z6828 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4322 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z5159,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2389 78),Z5962,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3378,(R Z7191 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z882,Z4606,Z882,Z882⟩,⟨(R u4 Z1834 4),(R Z5322 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6294,Z2635,Z2635⟩,⟨Z3601,(R (R Z7556 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R Z7821 u116 116),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),(R (R Z4938 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2064 103),(R Z5550 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2845 117),Z6606,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4170,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R (R Z5039 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2245,(R Z5775 u106 106),Z2245,Z2245⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z6882 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4374,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5191,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u103 Z2444 103),Z6030,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3428,(R (R Z7282 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z916,Z4646,Z916,Z916⟩,⟨(R u117 Z1905 117),(R Z5376 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,(R (R Z6346 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3690,(R Z7608 u46 46),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z7623 u46 46),(R u1 Z7 1)⟩,⟨Z932,Z4654,Z932,Z932⟩,⟨(R u117 Z1914 117),Z5386,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,(R Z6362 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z170 68),Z3882,(R (R (R Z7832 u64 64) u116 116) u128 128),(R u68 Z170 68)⟩,⟨Z1132,(R (R Z4945 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2070,Z5559,Z2070,Z2070⟩,⟨Z2865,(R Z6638 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),Z4186,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R Z5046 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2255,(R Z5783 u106 106),Z2255,Z2255⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6935 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z645,Z4396,Z645,Z645⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5201,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2463,Z6054,Z2463,Z2463⟩,⟨Z3469,(R (R Z7306 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R (R Z7686 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4683,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,Z5409,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z6430,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4065 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,(R (R Z4967 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u121 Z2128 121),(R Z5667 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),(R Z6690 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4242,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,Z5079,Z1358,Z1358⟩,⟨(R Z2289 u106 106),Z5813,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7035 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4510,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1736,(R Z5268 u106 106),Z1736,Z1736⟩,⟨(R Z2503 u128 128),Z6150,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3531,(R (R Z7433 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4905 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2011 103),(R Z5477 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2756 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4098 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1208 u32 32),(R (R Z4998 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2202,Z5689,Z2202,Z2202⟩,⟨(R u121 Z2942 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4294,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1450,Z5132,Z1450,Z1450⟩,⟨Z2325,Z5843,Z2325,Z2325⟩,⟨Z3337,(R Z7123 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),(R Z4586 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 Z1803 103),Z5298,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2582 u58 58),(R (R Z6230 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3582,(R Z7501 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R (R Z7795 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1101,(R (R Z4925 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2046,(R Z5503 u91 91),Z2046,Z2046⟩,⟨(R u53 Z2808 53),(R (R Z6562 u94 94) u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4126,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5026 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z5760 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3015 57),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4342 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u62 Z1518 62),Z5166,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2407,Z5982,Z2407,Z2407⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨Z895,Z4619,Z895,Z895⟩,⟨(R u68 Z1851 68),Z5336,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2661 u116 116),(R Z6310 u94 94),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3633,(R Z7567 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7627 u46 46),(R u1 Z12 1)⟩,⟨Z942,Z4662,Z942,Z942⟩,⟨Z1937,Z5393,Z1937,Z1937⟩,⟨Z2692,Z6382,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z174 68),(R Z3914 u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1146,(R (R Z4951 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2082,Z5566,Z2082,Z2082⟩,⟨(R Z2881 u64 64),Z6654,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4198,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5051 u15 15) u79 79),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2261,Z5791,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6966,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4410,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),Z5207,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6078,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3473,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4694,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1970,(R Z5424 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2742 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4074 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z4972 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2151,Z5673,Z2151,Z2151⟩,⟨(R u57 Z2928 57),(R (R Z6706 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4252,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1367,(R Z5088 u91 91),Z1367,Z1367⟩,⟨Z2293,Z5820,Z2293,Z2293⟩,⟨Z3256,(R (R Z7052 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4560 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1761,(R Z5274 u106 106),Z1761,Z1761⟩,⟨Z2507,Z6174,Z2507,Z2507⟩,⟨Z3540,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3805,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R Z5482 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2760 53),(R Z6506 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4106 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2212,Z5695,Z2212,Z2212⟩,⟨(R u121 Z2974 121),Z6800,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4303,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1472 u61 61),(R Z5149 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨Z3353,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4592,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨(R Z2608 u116 116),Z6246,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3587,(R Z7516 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R (R Z7802 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1114,(R (R Z4930 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z2055 u39 39),Z5525,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2821 53),Z6578,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R Z5031 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,(R Z5765 u106 106),Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z6857,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z618,(R Z4350 u91 91),Z618,Z618⟩,⟨Z1566,Z5173,Z1566,Z1566⟩,⟨Z2430,Z6006,Z2430,Z2430⟩,⟨Z3417,(R Z7252 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z903,Z4628,Z903,Z903⟩,⟨(R u68 Z1862 68),Z5355,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,Z6326,Z2667,Z2667⟩,⟨Z3642,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R (R (R Z7642 u64 64) u92 92) u128 128),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),Z4672,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1951,Z5398,Z1951,Z1951⟩,⟨(R u53 Z2725 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4054 u15 15) u79 79),(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),(R u1 Z186 1)⟩,⟨Z1157,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1157,Z1157⟩,⟨(R u57 Z2093 57),Z5572,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2901,(R (R Z6669 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z424 65),Z4218,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1342,(R Z5058 u91 91),Z1342,Z1342⟩,⟨Z2268,Z5797,Z2268,Z2268⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4480,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z5229,Z1706,Z1706⟩,⟨Z2484,(R (R Z6098 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3491,(R (R Z7391 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R (R (R Z7717 u64 64) u92 92) u128 128),(R u65 Z34 65)⟩,⟨Z1023,Z4705,Z1023,Z1023⟩,⟨Z1974,(R Z5448 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z6462,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4085 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1182,(R (R Z4976 u15 15) u79 79),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z5679,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2932 121),Z6731,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4274 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1404,Z5108,Z1404,Z1404⟩,⟨Z2310,Z5827,Z2310,Z2310⟩,⟨(R Z3260 u128 128),Z7077,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4567 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6194 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3548,(R (R Z7478 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R (R Z7775 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R Z4915 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u103 Z2025 103),(R Z5489 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2782 117),(R (R (R Z6529 u64 64) u92 92) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4110 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2219,Z5701,Z2219,Z2219⟩,⟨(R u57 Z3001 57),Z6815,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4311,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),(R Z5156 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2376,Z5867,Z2376,Z2376⟩,⟨Z3373,(R (R Z7171 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z859,Z4602,Z859,Z859⟩,⟨(R u4 Z1828 4),Z5311,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,(R Z6286 u116 116),Z2613,Z2613⟩,⟨Z3594,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),(R (R Z4934 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2059 103),(R Z5543 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2836 117),(R (R Z6597 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4162,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1291,(R (R Z5036 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2242,(R Z5770 u106 106),Z2242,Z2242⟩,⟨Z3052,(R (R Z6873 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4358 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1583 96),Z5182,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2438 103),(R (R Z6025 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3424,(R Z7268 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z913,Z4636,Z913,Z913⟩,⟨(R u53 Z1888 53),Z5362,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2673,Z6338,Z2673,Z2673⟩,⟨Z3651,(R Z7601 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R (R Z7677 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4678,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z5404,Z1961,Z1961⟩,⟨(R u53 Z2731 53),(R Z6410 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1162,Z1162⟩,⟨(R u121 Z2121 121),(R Z5663 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2909 u128 128),Z6678,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4230,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,Z5070,Z1347,Z1347⟩,⟨Z2276,Z5803,Z2276,Z2276⟩,⟨Z3211,(R Z7023 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4494,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1726,Z5249,Z1726,Z1726⟩,⟨Z2493,Z6122,Z2493,Z2493⟩,⟨Z3498,(R (R Z7410 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R (R Z7727 u46 46) u92 92),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),Z4718,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2007 103),(R (R Z5470 u91 91) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4090 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1195,(R (R Z4994 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2194,Z5683,Z2194,Z2194⟩,⟨(R u121 Z2936 121),(R Z6746 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z523,Z4286,Z523,Z523⟩,⟨(R Z1419 u32 32),(R Z5128 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5834,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,(R (R Z7094 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4576 u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1790 u39 39),Z5292,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6217 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,(R Z7789 u116 116),(R u4 Z145 4)⟩,⟨Z1090,(R (R Z4920 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u103 Z2029 103),(R Z5495 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2789 117),(R Z6542 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4118 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1231,(R (R Z5022 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2223,(R Z5755 u106 106),Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z6831 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4324 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5160,Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u126 126),Z5966,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3382,Z7196,Z3382,Z3382⟩⟩,⟨⟨Z885,Z4608,Z885,Z885⟩,⟨(R u4 Z1836 4),(R Z5326 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z6298,Z2639,Z2639⟩,⟨Z3602,(R Z7557 u46 46),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3878,(R (R Z7822 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),(R (R Z4940 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2065 103),Z5551,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6622 u116 116),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4174,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R (R Z5041 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2247,(R Z5776 u106 106),Z2247,Z2247⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z6883 u64 64) u116 116) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4382 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1640 96),Z5194,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2450 u79 79),Z6034,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3430,(R (R Z7286 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z917,Z4647,Z917,Z917⟩,⟨(R u117 Z1907 117),(R Z5378 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,(R (R Z6348 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3691,(R (R Z7611 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,Z7624,(R u1 Z8 1)⟩,⟨Z935,Z4656,Z935,Z935⟩,⟨(R u117 Z1917 117),Z5389,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2689,Z6366,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z171 68),Z3883,(R (R Z7836 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z4947 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2071,Z5560,Z2071,Z2071⟩,⟨Z2875,Z6642,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z395 1),Z4190,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1334,(R (R Z5047 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2256,(R Z5785 u106 106),Z2256,Z2256⟩,⟨(R (R Z3102 u92 92) u116 116),Z6943,(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨(R Z651 u79 79),Z4398,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1659,Z5202,Z1659,Z1659⟩,⟨Z2472,(R Z6058 u92 92),Z2472,Z2472⟩,⟨Z3470,(R (R Z7319 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R (R (R Z7687 u64 64) u116 116) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4684,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,Z5411,Z1966,Z1966⟩,⟨(R u117 Z2739 117),Z6438,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4066 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1172,Z1172⟩,⟨(R Z2131 u106 106),(R Z5668 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z464,Z4243,Z464,Z464⟩,⟨Z1361,Z5080,Z1361,Z1361⟩,⟨(R Z2290 u106 106),Z5817,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7036 u64 64) u116 116) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4512,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1744,(R Z5270 u106 106),Z1744,Z1744⟩,⟨(R Z2504 u128 128),(R Z6154 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3534,(R Z7439 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2012 103),(R Z5478 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2757 53),(R (R Z6494 u92 92) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4102 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1209,(R (R Z4999 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2207,Z5692,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4298,Z546,Z546⟩,⟨Z1453,Z5134,Z1453,Z1453⟩,⟨Z2334,Z5846,Z2334,Z2334⟩,⟨Z3341,(R (R Z7124 u46 46) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),Z4589,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5299,Z1805,Z1805⟩,⟨(R Z2585 u58 58),(R (R Z6232 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3583,(R Z7510 u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3858,(R (R (R Z7796 u64 64) u116 116) u128 128),(R u4 Z153 4)⟩,⟨Z1103,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1103,Z1103⟩,⟨Z2050,(R Z5505 u91 91),Z2050,Z2050⟩,⟨(R u53 Z2810 53),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4130 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R (R Z5028 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,(R Z5761 u106 106),Z2235,Z2235⟩,⟨(R u121 Z3026 121),(R Z6845 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4344 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5167,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2413,(R Z5986 u92 92),Z2413,Z2413⟩,⟨Z3412,(R (R Z7226 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z897,Z4622,Z897,Z897⟩,⟨(R u68 Z1853 68),Z5339,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2662 u116 116),Z6314,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3635,(R Z7576 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z4669,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),Z5394,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6386 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z175,(R Z3915 u91 91),(R (R Z7847 u64 64) u128 128),Z175⟩,⟨Z1151,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1151,Z1151⟩,⟨Z2083,Z5567,Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R Z6658 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4206,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1338 u92 92),(R (R Z5053 u15 15) u79 79),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2264,Z5792,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4418,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R Z5215 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6082,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3475,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4696,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,(R Z5425 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,(R (R Z4076 u15 15) u79 79),Z225,Z225⟩,⟨Z1179,(R (R Z4973 u15 15) u79 79),Z1179,Z1179⟩,⟨(R (R Z2157 u46 46) u58 58),Z5674,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z6709 u64 64) u116 116) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4254 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1396,(R Z5095 u91 91),Z1396,Z1396⟩,⟨(R Z2294 u106 106),Z5822,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3257,(R (R Z7067 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4562 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1762 u106 106),Z5277,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3545,Z7463,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R (R Z4912 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u103 Z2021 103),(R Z5485 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6510 u92 92),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4107 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1216 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2213,Z5697,Z2213,Z2213⟩,⟨(R u121 Z2976 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4304,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1473 u61 61),(R Z5150 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨Z3355,(R (R Z7144 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5304,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2609 u116 116),(R Z6254 u94 94),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3589,(R (R Z7520 u92 92) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R Z7804 u46 46),(R u4 Z158 4)⟩,⟨Z1115,(R (R Z4931 u15 15) u79 79),Z1115,Z1115⟩,⟨Z2056,Z5526,Z2056,Z2056⟩,⟨(R u117 Z2833 117),Z6581,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4150 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5032 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z5767 u106 106),Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z6861 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z619,(R Z4352 u91 91),Z619,Z619⟩,⟨Z1568,Z5174,Z1568,Z1568⟩,⟨(R u103 Z2432 103),Z6010,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3418,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z905,Z4630,Z905,Z905⟩,⟨(R Z1865 u116 116),Z5356,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2668,Z6330,Z2668,Z2668⟩,⟨Z3644,(R Z7589 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4674,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,Z5399,Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4056 u15 15) u79 79),(R (R (R Z7852 u64 64) u116 116) u128 128),(R u1 Z188 1)⟩,⟨Z1158,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1158,Z1158⟩,⟨(R u57 Z2095 57),Z5573,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1343,Z5066,Z1343,Z1343⟩,⟨Z2273,Z5798,Z2273,Z2273⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7008 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4482,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1712,Z5232,Z1712,Z1712⟩,⟨Z2485,(R (R Z6100 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3493,(R (R Z7396 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3782,(R (R (R Z7722 u64 64) u92 92) u128 128),Z35⟩,⟨(R u53 Z1027 53),Z4706,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,(R Z5451 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z6466,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4086 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1185,(R (R Z4978 u15 15) u79 79),Z1185,Z1185⟩,⟨Z2189,Z5680,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6737 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4275 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1410,Z5109,Z1410,Z1410⟩,⟨Z2313,Z5828,Z2313,Z2313⟩,⟨(R Z3261 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4570 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1787 u39 39),Z5288,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6206,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,(R (R Z7482 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R (R Z7781 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,(R (R Z4916 u15 15) u79 79),Z1084,Z1084⟩,⟨(R u103 Z2026 103),(R Z5490 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2783 117),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z334,(R (R Z4111 u15 15) u79 79),Z334,Z334⟩,⟨(R u96 Z1223 96),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2220,Z5702,Z2220,Z2220⟩,⟨(R u57 Z3002 57),(R (R Z6817 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4312,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),Z5157,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2378 78),Z5954,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3375,(R (R (R Z7172 u64 64) u116 116) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z864,Z4603,Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z5313 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,(R (R Z6290 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3596,(R (R Z7538 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R (R (R Z7817 u64 64) u116 116) u128 128),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),(R (R Z4936 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2061 103),(R Z5544 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2843 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4164,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z5037 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2243,(R Z5773 u106 106),Z2243,Z2243⟩,⟨Z3060,(R (R Z6877 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4366 u91 91),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1588 96),Z5186,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,(R (R Z6026 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3425,(R (R Z7271 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z914,Z4638,Z914,Z914⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5374 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2674,(R Z6342 u116 116),Z2674,Z2674⟩,⟨Z3675,(R (R Z7604 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R (R Z7681 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4679,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,Z5405,Z1962,Z1962⟩,⟨(R u53 Z2732 53),Z6418,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z5664 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2910 u116 116) u128 128),(R Z6682 u116 116),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4234,Z436,Z436⟩,⟨Z1349,(R Z5073 u91 91),Z1349,Z1349⟩,⟨Z2278,Z5806,Z2278,Z2278⟩,⟨Z3230,(R (R Z7026 u64 64) u128 128),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z700 78),Z4496,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1729,Z5251,Z1729,Z1729⟩,⟨Z2495,(R Z6126 u92 92),Z2495,Z2495⟩,⟨Z3501,Z7417,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z4720,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2008 103),(R (R Z5472 u91 91) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2753,(R Z6478 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4092 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1198,(R (R Z4995 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2196,Z5684,Z2196,Z2196⟩,⟨(R u121 Z2937 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4288,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1420 u32 32),Z5129,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5838,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R (R Z7106 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z803 96),(R Z4578 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1797 103),Z5293,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2560,(R Z6218 u46 46),Z2560,Z2560⟩,⟨Z3575,(R Z7491 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3837,(R (R Z7790 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1093,(R (R Z4921 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2030,(R Z5498 u91 91),Z2030,Z2030⟩,⟨(R Z2805 u126 126),(R Z6546 u94 94),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4119 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5023 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2224,(R Z5756 u106 106),Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R Z6834 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4330 u91 91) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z5161,Z1505,Z1505⟩,⟨Z2401,Z5970,Z2401,Z2401⟩,⟨Z3384,(R (R Z7201 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z887,Z4610,Z887,Z887⟩,⟨(R u4 Z1837 4),(R Z5330 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6302,Z2658,Z2658⟩,⟨Z3603,(R (R Z7560 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,(R Z7825 u116 116),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2066 103),Z5552,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2847 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4176,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1310 u58 58),(R (R Z5042 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2248,(R Z5779 u106 106),Z2248,Z2248⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4386,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5196,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨Z3441,(R Z7287 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z919,Z4650,Z919,Z919⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5379 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2680,Z6350,Z2680,Z2680⟩,⟨Z3692,(R (R Z7617 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32648 ok32648)
