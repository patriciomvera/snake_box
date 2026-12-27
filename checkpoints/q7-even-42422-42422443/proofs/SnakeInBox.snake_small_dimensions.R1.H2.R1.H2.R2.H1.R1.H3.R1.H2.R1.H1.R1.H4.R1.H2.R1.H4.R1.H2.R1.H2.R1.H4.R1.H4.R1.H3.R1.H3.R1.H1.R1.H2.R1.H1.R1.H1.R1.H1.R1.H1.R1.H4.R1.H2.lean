import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036682245) (lf 828753595062485030) (lf 90117)) (node (lf 1515689) (lf 10603560990) (lf 1515689) (lf 1515689)) (node (lf 62128917192781) (lf 12482723894) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 13959454800) (lf 2056419) (lf 2056419))) (node (node (lf 1812045835) (lf 113258623778868) (lf 114361826410556) (lf 1812045835)) (node (lf 93091568025198314593337380) (lf 1116988373152940076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 139650460008506) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703804) (lf 999913475881435148) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013723795) (lf 16644087928) (lf 12013723795) (lf 12013723795)) (node (lf 69823216607263) (lf 927837185984856110) (lf 69823216607263) (lf 69823216607263)) (node (lf 13134604257418382426148) (lf 9150621006130030886998) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440941) (lf 828743699457835028) (lf 3440941) (lf 3440941))) (node (node (lf 1288063580369010710) (lf 112155286749212) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 13758980235) (lf 9371972905825460846638) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 1022408384944848918) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 6125057707475405668378) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204359) (lf 10604306462) (lf 114360350015526) (lf 1204359)) (node (lf 33538124849165) (lf 10603626526) (lf 33538124849165) (lf 33538124849165)) (node (lf 8855446076609772716176) (lf 1008919572671742006) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2040053) (lf 7674485122781442850828) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 1089590) (lf 1818686) (lf 81000833945388945089052676)) (node (lf 66524279136309) (lf 126450682740780) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 117661435084876) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 990876589946519566) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301523) (lf 1135032459349426276) (lf 87421443301523) (lf 87421443301523)) (node (lf 11953832472922519257092) (lf 1080959575597170734) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 139653278580836) (lf 16577781927) (lf 16577781927)) (node (lf 3522869) (lf 990906277163565076) (lf 3522869) (lf 3522869))) (node (node (lf 1843345) (lf 1144016568389681180) (lf 1843345) (lf 1843345)) (node (lf 121510062301381) (lf 927843783054671924) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 1022420480512458788) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 882790193923866650) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1613957) (lf 112155286667271) (lf 11811668016) (lf 1613957)) (node (lf 131403519221903) (lf 8264979101420431556638) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482309) (lf 1035951066443415606) (lf 16443482309) (lf 16443482309)) (node (lf 16712130791) (lf 693631312589963276) (lf 16712130791) (lf 16712130791))) (node (node (lf 113811198828687) (lf 1144016568860000314) (lf 14899871824) (lf 113811198828687)) (node (lf 94905178124558541550600218) (lf 1117004865827602476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976598687) (lf 117661569302606) (lf 122609976598687) (lf 122609976598687)) (node (lf 3326221) (lf 101164599672846) (lf 3326221) (lf 3326221))) (node (node (lf 1253527) (lf 1080950779503951900) (lf 1253527) (lf 1253527)) (node (lf 118211393167559) (lf 8412634127599762243630) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711983273) (lf 9298240000213807661152) (lf 16711983273) (lf 16711983273)) (node (lf 3547567) (lf 7674593214670058078230) (lf 3547567) (lf 3547567))) (node (node (lf 92370051022980) (lf 14362001436) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695823) (lf 963883575726948404) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1022425978875985968) (lf 16040911055) (lf 16040911055)) (node (lf 3441021) (lf 6789149506826970382372) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253511) (lf 95666571739182) (lf 7674737348549831868472) (lf 1253511)) (node (lf 11879702673) (lf 131951999451166) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 7896134307331279798330) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 990893082486964236) (lf 2056315) (lf 2056315))) (node (node (lf 14026940559) (lf 1135020364721520718) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860061) (lf 15301640236) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321437) (lf 8855464089352839921742) (lf 15101321437) (lf 15101321437)) (node (lf 3277079) (lf 675621312126959636) (lf 3277079) (lf 3277079))) (node (node (lf 102265185853586) (lf 95661135872028) (lf 102265185853586) (lf 102265185853586)) (node (lf 5973286981) (lf 8855401021365870575662) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 124809469067276) (lf 1941731) (lf 1941731)) (node (lf 3457359) (lf 103364159832086) (lf 3457359) (lf 3457359))) (node (node (lf 1384489) (lf 1035951066443415580) (lf 1384489) (lf 1384489)) (node (lf 131406606491847) (lf 15435874356) (lf 131406606491847) (lf 131406606491847)) (node (lf 16174948529) (lf 124807857881150) (lf 16174948529) (lf 16174948529)) (node (lf 8925904924) (lf 122056797044772) (lf 8925904924) (lf 8925904924))))) (node (node (node (node (lf 548871) (lf 136348502523932) (lf 846767993571999782) (lf 548871)) (node (lf 3959808043) (lf 783713200071098398) (lf 3959808043) (lf 3959808043)) (node (lf 114912858316945) (lf 1116994970222805046) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859763) (lf 124809469689944) (lf 1859763) (lf 1859763))) (node (node (lf 11476770955) (lf 123151745187845) (lf 122058944577598) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 112155286732844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526963769369) (lf 8855464078357723643962) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 122060555780108) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 17046683653) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548465) (lf 1026916379263402030) (lf 1548465) (lf 1548465)) (node (lf 15369543845) (lf 9372026971011221946454) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 846758097967349780) (lf 3359023) (lf 3359023))) (node (node (lf 14966579355) (lf 123151745204252) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1022431474689376278) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 91269800181786) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 1116979577932939294) (lf 14899527718) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 837756396002263070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 1026938369496236086) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 112159649513604) (lf 125353251864630) (lf 114362363281476) (lf 112159649513604)) (node (lf 11511025036863824265240) (lf 927843783054671916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9150593986187843141784) (lf 125358016593996) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3383707) (lf 999889286759481358) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 1144040758115811430) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125907840311491) (lf 7527109347266800336942) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128805) (lf 139653412798566) (lf 16175128805) (lf 16175128805)) (node (lf 3211577) (lf 122060555845652) (lf 3211577) (lf 3211577))) (node (node (lf 11208532131) (lf 1035940071326973980) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 1026922976333217844) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 124809469263908) (lf 7584210991) (lf 7584210991)) (node (lf 3252619) (lf 120956614328346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 1105964) (lf 999913478297354288) (lf 581639)) (node (lf 8781442908838841073806) (lf 7896134291938117009438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990910679371776148) (lf 1080989262411497526) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577781975) (lf 6936714439023520940044) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574581174406) (lf 13690830855) (lf 1818844) (lf 7600842271574581174406)) (node (lf 103916399583387) (lf 1008919572671741996) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926440472734) (lf 9150548944137946316878) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260687) (lf 120955809021966) (lf 3260687) (lf 3260687))) (node (node (lf 12416393365) (lf 3624239132) (lf 12416393365) (lf 12416393365)) (node (lf 127008023044291) (lf 113261375242286) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664420122792) (lf 9372081021903331885156) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3162439) (lf 6789194535126662774806) (lf 3162439) (lf 3162439))) (node (node (lf 125355601207428) (lf 1080981565829988380) (lf 125355601207428) (lf 125355601207428)) (node (lf 12322920480632667160590) (lf 1080977167783411764) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 124809469362224) (lf 16040714415) (lf 16040714415)) (node (lf 3359103) (lf 91270471270436) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1253509) (lf 963865986829303854) (lf 114361557975096) (lf 1253509)) (node (lf 1080961229026295952) (lf 9371954882630858309662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976631495) (lf 8855364999165921312826) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 7969840193544191967244) (lf 2072827) (lf 2072827))) (node (node (lf 1450129) (lf 1135024762768031830) (lf 1450129) (lf 1450129)) (node (lf 68723570745373) (lf 16912449580) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305049) (lf 123159664394326) (lf 15101305049) (lf 15101305049)) (node (lf 3277083) (lf 7674539170375017906196) (lf 3277083) (lf 3277083))) (node (node (lf 33537051025429) (lf 1035923578652311580) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564270279) (lf 125356003328046) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1022431474152505358) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 7305793441184017317910) (lf 3211609) (lf 3211609))) (node (node (lf 3288670245) (lf 1144039658134208540) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297862) (lf 17046683700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 14898978878) (lf 974899) (lf 974899)) (node (lf 102263507337244) (lf 999913477492047908) (lf 102263507337244) (lf 102263507337244))))) (node (node (node (node (lf 286739) (lf 86870344433694) (lf 120957419634726) (lf 286739)) (node (lf 12550758563) (lf 7895990176750040891422) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353741) (lf 963882476215304246) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389599349) (lf 2056412) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624270987) (lf 126452763508788) (lf 972891874627551294) (lf 13624270987)) (node (lf 65424767508503) (lf 123151745187884) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 9372080998813587701818) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884832075838) (lf 999880490666328078) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10182836929063844724740) (lf 1035951068658057312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4765294659) (lf 837765192095285294) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 131956428636256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522863) (lf 936830091722735636) (lf 3522863) (lf 3522863))) (node (node (lf 122606218076311) (lf 139646432886812) (lf 122606218076311) (lf 122606218076311)) (node (lf 12248998395249496195084) (lf 113254932594740) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 16845553686) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 828746997992718362) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 3490021381) (lf 101166881374256) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 10603642910) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352149) (lf 1135024762163740726) (lf 14564352149) (lf 14564352149)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 81604190059559036492267526) (lf 12483354682) (lf 990910678565584966) (lf 81604190059559036492267526)) (node (lf 16711622825) (lf 1080966172666970156) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 138552156323916) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 999890386271125518) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 86864371630108) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 8412553062806469427246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175128777) (lf 138555109113976) (lf 16175128777) (lf 16175128777)) (node (lf 3359035) (lf 999883789738131478) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 13825064988) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 927853678659469364) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 124805710331942) (lf 8523735119) (lf 8523735119)) (node (lf 3449251) (lf 999907979262738458) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 125353251864620) (lf 14765391920) (lf 1630343)) (node (lf 1450033) (lf 117658348077086) (lf 1450033) (lf 1450033)) (node (lf 1098999269854576788) (lf 1144052852273938486) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13872496543863466033208) (lf 6936723446222775697420) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 9224218816401005428890) (lf 14362001452) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144036915261587614) (lf 126457662455886) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3195157) (lf 107761669537806) (lf 3195157) (lf 3195157))) (node (node (lf 14564139161) (lf 117653515894812) (lf 14564139161) (lf 14564139161)) (node (lf 8486466154191170060422) (lf 8855364992568851546158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664285675688) (lf 1022407284762116108) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3375437) (lf 96767089967126) (lf 3375437) (lf 3375437))) (node (node (lf 96218610196643) (lf 15033171996) (lf 96218610196643) (lf 96218610196643)) (node (lf 122609573945543) (lf 14362001460) (lf 122609573945543) (lf 122609573945543)) (node (lf 1657386792662171728) (lf 1022420481854636088) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3473791) (lf 96768029491236) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1384593) (lf 1008901983103090734) (lf 14899675192) (lf 1384593)) (node (lf 3959873587) (lf 95661135872044) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 8855401027962940342330) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756268) (lf 936825693676224524) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 15301640197) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148511) (lf 1144037459110920236) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 136353804124246) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 747678906165018644) (lf 3490079) (lf 3490079))) (node (node (lf 1279055281468424204) (lf 102258474123292) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1646789) (lf 138550143057966) (lf 1646789) (lf 1646789)) (node (lf 1859787) (lf 1022407285298987028) (lf 1859787) (lf 1859787)) (node (lf 3375457) (lf 999907978994302998) (lf 3375457) (lf 3375457))) (node (node (lf 11879653543) (lf 1144046255204073500) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125265038) (lf 1135030259721961524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056437) (lf 15235317828) (lf 2056437) (lf 2056437)) (node (lf 113254932381701) (lf 14899511332) (lf 113254932381701) (lf 113254932381701))))) (node (node (node (node (lf 1204357) (lf 963857187447488517) (lf 7674737338654227218470) (lf 1204357)) (node (lf 33538393350181) (lf 9297942726354516951070) (lf 33538393350181) (lf 33538393350181)) (node (lf 8855446076609906966728) (lf 1080976068271767606) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389566517) (lf 5534662810227242549260) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 138547525812276) (lf 122060286918718) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 112155286749228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930391) (lf 8486430127586663841868) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204511772894) (lf 7305586271203111387150) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 84022336846697872777953286) (lf 1144037459715145824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 11677384750) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 126459138850916) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 9932619796) (lf 3375413) (lf 3375413))) (node (node (lf 1302681) (lf 12482723868) (lf 1302681) (lf 1302681)) (node (lf 121510062301387) (lf 131948911968308) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 1022435873004388378) (lf 16980484325) (lf 16980484325)) (node (lf 3285391) (lf 846761396502233114) (lf 3285391) (lf 3285391)))) (node (node (node (lf 565253) (lf 8925921324) (lf 103365904662576) (lf 565253)) (node (lf 91277957943849737030778894) (lf 1144001175226859550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836757) (lf 16107044918) (lf 14832836757) (lf 14832836757)) (node (lf 7986798679) (lf 6936651388628737638412) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044522893318) (lf 1035930177802911802) (lf 14899789894) (lf 81605370723245044522893318)) (node (lf 34638710399003) (lf 13690830892) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025162911) (lf 9150611993433217990732) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195149) (lf 999895883829346318) (lf 3195149) (lf 3195149))) (node (node (lf 3825410069) (lf 918821190502694940) (lf 3825410069) (lf 3825410069)) (node (lf 98530627489893313900199942) (lf 9371783754641110941742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081637) (lf 9371972933313251541088) (lf 16712081637) (lf 16712081637)) (node (lf 3506491) (lf 7674584207470803320854) (lf 3506491) (lf 3506491))) (node (node (lf 55528357437477) (lf 1080977167783411740) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707800064226900869260) (lf 1026932871938015284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 15235072038) (lf 17114734831) (lf 17114734831)) (node (lf 3219847) (lf 118757591285786) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598057) (lf 136348368306220) (lf 936849882932035640) (lf 598057)) (node (lf 11215841098488869093392) (lf 9298122870339612098590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 8412634134196832010298) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114393) (lf 792710504392294412) (lf 16712114393) (lf 16712114393))) (node (node (lf 5436219409) (lf 13825515598) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504349) (lf 1117010363385823276) (lf 33539064504349) (lf 33539064504349)) (node (lf 23623114832) (lf 139651802185806) (lf 23623114832) (lf 23623114832)) (node (lf 3326229) (lf 122060555796494) (lf 3326229) (lf 3326229))) (node (node (lf 102815008776339) (lf 136347495268380) (lf 102815008776339) (lf 102815008776339)) (node (lf 4899528773) (lf 117659421818926) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 124803965501452) (lf 909355) (lf 909355)) (node (lf 3490125) (lf 990893083158052886) (lf 3490125) (lf 3490125))) (node (node (lf 8486285992611741450374) (lf 16643981340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945487) (lf 1117010363385823284) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194289) (lf 16845832248) (lf 16175194289) (lf 16175194289)) (node (lf 8925839388) (lf 846766894060372004) (lf 8925839388) (lf 8925839388)))) (node (node (node (lf 1646761) (lf 8925921332) (lf 107764756545596) (lf 1646761)) (node (lf 33538930286629) (lf 963865983540641836) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 126456320278586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347516) (lf 9395748876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 1144052852273938476) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859779) (lf 8855446079352376918102) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711))) (node (node (lf 17044242358287) (lf 123151745187868) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663051) (lf 9298167915131978907694) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 124809469132820) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 118757322850326) (lf 3490145) (lf 3490145))) (node (node (lf 12416524453) (lf 86864908615710) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 1144046255204073524) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 16845946950) (lf 2056439) (lf 2056439)) (node (lf 1089564) (lf 990888686185218086) (lf 1089564) (lf 1089564)))))) (node (node (node (node (node (lf 155653) (lf 125353251864604) (lf 7674674288259443916838) (lf 155653)) (node (lf 1400875) (lf 1080950779504066590) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1008908577555300406) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 15235416144) (lf 2056403) (lf 2056403))) (node (node (lf 1812062219) (lf 117653515960325) (lf 118759872987196) (lf 1812062219)) (node (lf 93091568025198314593337364) (lf 1144009971319816236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 8855446063959214129210) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054572732) (lf 114358605185036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 11732412989545260630046) (lf 963865983540690990) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678076771388835266596) (lf 9298194958719975735382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 990893083023835156) (lf 3457325) (lf 3457325))) (node (node (lf 1288063580368977934) (lf 113254932594716) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 13893198019) (lf 8855473078959908634670) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 1022413882503069718) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 990882088310046746) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 1008893186875850782) (lf 118758396592166) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 1080950779504132126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1761491) (lf 1135020364117164086) (lf 1761491) (lf 1761491)) (node (lf 16980549861) (lf 990869992742436876) (lf 16980549861) (lf 16980549861))) (node (node (lf 81000834017446539126980612) (lf 1105974) (lf 999907982081310788) (lf 81000834017446539126980612)) (node (lf 66524279136297) (lf 138546787041324) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 8855401037858544992332) (lf 15101272217) (lf 15101272217)) (node (lf 3416479) (lf 999883789201260558) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 1144039658604183652) (lf 118207768879251) (lf 118207768879251)) (node (lf 11953940561512800755716) (lf 1116988373153005614) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15503777959) (lf 131956831289446) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 999913476418306068) (lf 3424567) (lf 3424567))) (node (node (lf 123155906756752) (lf 927853678659469340) (lf 123155906756752) (lf 123155906756752)) (node (lf 130306155323589) (lf 963872580610506804) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 1022424878559035428) (lf 7584211047) (lf 7584211047)) (node (lf 3482023) (lf 891797393312825370) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122887) (lf 113258623778860) (lf 107763951239216) (lf 122887)) (node (lf 131403384938639) (lf 8855274911780210950174) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832672917) (lf 1080987063388209206) (lf 14832672917) (lf 14832672917)) (node (lf 16712130775) (lf 990876589812301836) (lf 16712130775) (lf 16712130775))) (node (node (lf 6420178585566483398790) (lf 927853682484691020) (lf 122060556402776) (lf 6420178585566483398790)) (node (lf 94905178115550791936065562) (lf 1144026463994478636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699579551) (lf 8412679181188222074958) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 990895281644470286) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 1134993975837704220) (lf 12416393367) (lf 12416393367)) (node (lf 127008023060679) (lf 8855355985369596788782) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081609) (lf 9372026976508780085344) (lf 16712081609) (lf 16712081609)) (node (lf 3195205) (lf 990883187553255446) (lf 3195205) (lf 3195205))) (node (node (lf 1026913085091496068) (lf 1008923970718318620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523106831) (lf 13825065012) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1022431476434206768) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 6936723459416915230756) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384583) (lf 95666437537838) (lf 999907981276004408) (lf 1384583)) (node (lf 16174686383) (lf 136350046027806) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 113262180548666) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 101164465455116) (lf 1024123) (lf 1024123))) (node (node (lf 1187981) (lf 14362386518) (lf 1187981) (lf 1187981)) (node (lf 33538661785629) (lf 15435874348) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025179345) (lf 8855473096552094679118) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 7674521155976508391444) (lf 3293463) (lf 3293463))) (node (node (lf 102265185853578) (lf 927837185984806940) (lf 102265185853578) (lf 102265185853578)) (node (lf 5973352521) (lf 9150548926545760272430) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 15234859020) (lf 2056429) (lf 2056429)) (node (lf 3490127) (lf 936831191234363414) (lf 3490127) (lf 3490127))) (node (node (lf 2751782949) (lf 1080987063388209180) (lf 2751782949) (lf 2751782949)) (node (lf 122609439662223) (lf 16107044916) (lf 122609439662223) (lf 122609439662223)) (node (lf 1085498367919390896) (lf 114355853721662) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 9060122652) (lf 11006361636) (lf 9060122652) (lf 9060122652))))) (node (node (node (node (lf 155659) (lf 138547391594524) (lf 990895283255083046) (lf 155659)) (node (lf 11745452195) (lf 783713200205316126) (lf 11745452195) (lf 11745452195)) (node (lf 132505178595473) (lf 1135009369000722486) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 16846094424) (lf 1728691) (lf 1728691))) (node (node (lf 13624254603) (lf 125351036878853) (lf 936857579513495614) (lf 13624254603)) (node (lf 34638441930791) (lf 113254932578348) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 9371972912422530613306) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832141422) (lf 14765096972) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (node (lf 1515697) (lf 1035923578652360750) (lf 1515697) (lf 1515697)) (node (lf 130307497435301) (lf 9298276023513268551766) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408175) (lf 990895282047123476) (lf 3408175) (lf 3408175))) (node (node (lf 10671546511) (lf 131948911968284) (lf 10671546511) (lf 10671546511)) (node (lf 42336231399437) (lf 9372080992216517935150) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 124809334931478) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 792718200973688858) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 1144001175697211422) (lf 7674674293757002055728) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 918821190502891550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 1035945568885194806) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 6493920523659648335884) (lf 8523817079) (lf 8523817079))) (node (node (lf 112159850864772) (lf 138547391594550) (lf 14765555780) (lf 112159850864772)) (node (lf 94300641405253634983526424) (lf 963872580610506796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305037) (lf 126457528238156) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 90169483231246) (lf 3178761) (lf 3178761))) (node (node (lf 963853893275631750) (lf 1135039056419192944) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15369543875) (lf 7896044228741662457902) (lf 15369543875) (lf 15369543875)) (node (lf 16711999717) (lf 136355548954736) (lf 16711999717) (lf 16711999717)) (node (lf 3227961) (lf 14765162516) (lf 3227961) (lf 3227961))) (node (node (lf 11476967587) (lf 1080976068271767580) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 1080966172666970164) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 15235055652) (lf 8523735143) (lf 8523735143)) (node (lf 3375481) (lf 122056125956122) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1171591) (lf 123151745122309) (lf 114361021104176) (lf 1171591)) (node (lf 1071953480082866318) (lf 113260301500446) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269854691476) (lf 1135032458745249846) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574514024582) (lf 1035940073407561804) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1126003273486450858) (lf 1035941170838618156) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1144037465621446814) (lf 9371909873022863589454) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293455) (lf 122055320649742) (lf 3293455) (lf 3293455))) (node (node (lf 14563877013) (lf 102258474057756) (lf 14563877013) (lf 14563877013)) (node (lf 127008023109831) (lf 8265069182209072152622) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080990369708572840) (lf 9372026979807314968678) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3211591) (lf 6936768487716607623190) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 1117010363385823260) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 1117005965339246644) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 11811971120) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3383707) (lf 7674638258362913259556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 11677319173) (lf 118759604551736) (lf 1384581)) (node (lf 1466419) (lf 9372026940224896368670) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 117660227125306) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 990895281510252556) (lf 2089211) (lf 2089211))) (node (node (lf 1712273) (lf 15033171973) (lf 1712273) (lf 1712273)) (node (lf 16980091067) (lf 17046683692) (lf 16980091067) (lf 16980091067)) (node (lf 15101305041) (lf 125358687682646) (lf 15101305041) (lf 15101305041)) (node (lf 3391773) (lf 84672327663636) (lf 3391773) (lf 3391773))) (node (node (lf 33537051025421) (lf 1135002771930857500) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646791) (lf 126455514972206) (lf 1646791) (lf 1646791)) (node (lf 2056431) (lf 124809334865934) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 7674728322658879438870) (lf 3227993) (lf 3227993))) (node (node (lf 3825541157) (lf 1135033558256893980) (lf 3825541157) (lf 3825541157)) (node (lf 8191291231262545068174) (lf 1026943867054456884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 679987) (lf 15235530814) (lf 679987) (lf 679987)) (node (lf 102263641554972) (lf 114360215797796) (lf 102263641554972) (lf 102263641554972))))) (node (node (node (node (lf 548883) (lf 783713205641134110) (lf 122056931262502) (lf 548883)) (node (lf 12550758539) (lf 95668115193886) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556881) (lf 13690830902) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131109) (lf 1859806) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476885643) (lf 131948911951877) (lf 120960238354494) (lf 11476885643)) (node (lf 34638307581975) (lf 131948911951916) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 7896134317226884448332) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 81373390077966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182836931263069331460) (lf 1080987064797626464) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 5570601027) (lf 918829986595913774) (lf 5570601027) (lf 5570601027)) (node (lf 65427854647335) (lf 136354475212896) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178801) (lf 972858889278570516) (lf 3178801) (lf 3178801))) (node (node (lf 122606218076303) (lf 918836583665713180) (lf 122606218076303) (lf 122606218076303)) (node (lf 12249124497688531386380) (lf 117653515976756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 137999044558874) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 7674674281662374150170) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106501) (lf 8925904940) (lf 846773491130138672) (lf 106501)) (node (lf 34637904994319) (lf 1008893184392478750) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787653) (lf 15033172022) (lf 14832787653) (lf 14832787653)) (node (lf 8523800679) (lf 81373255860236) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370651179753903570950) (lf 1008908580038639674) (lf 118760544075846) (lf 81605370651179753903570950)) (node (lf 16711622809) (lf 1135009369000722476) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 139651667968076) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449))) (node (node (lf 1677910037) (lf 86864908501020) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 8855274920576303972398) (lf 1630279) (lf 1630279)) (node (lf 16175128745) (lf 139654620758136) (lf 16175128745) (lf 16175128745)) (node (lf 3391803) (lf 84672461881366) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 1008919572671741980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960629901) (lf 963882476215304244) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 1022425978204897318) (lf 8523735087) (lf 8523735087)) (node (lf 3473785) (lf 108861986488346) (lf 3473785) (lf 3473785)))) (node (node (node (lf 598033) (lf 126452763508780) (lf 14899609648) (lf 598033)) (node (lf 62125695688749) (lf 8486466131094915432478) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 7600977394952135344186) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 747674508118507532) (lf 16712130777) (lf 16712130777))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 1126002723126591642) (lf 1008923970718318636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 131955220676686) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 108861181181966) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 360476) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093574) (lf 9150512897748741242926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 1022408384273760268) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 6936804516513626652694) (lf 3391821) (lf 3391821))) (node (node (lf 127005338443943) (lf 15301640220) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 1008923970718318644) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657386792662171696) (lf 1022424879901212728) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3506559) (lf 7674674287159932289060) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1646737) (lf 1026916379263352837) (lf 122058407657532) (lf 1646737)) (node (lf 12550824099) (lf 837765192095219756) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 9150548933142830039098) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 972854491232059404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812111379) (lf 15301910628) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 1080990361923141676) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 138552827412566) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 7674593213570546450452) (lf 3195173) (lf 3195173))) (node (node (lf 10478020865789331144716) (lf 113254932578332) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564335817) (lf 139649654702126) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 1022413882368851988) (lf 1859755) (lf 1859755)) (node (lf 3408225) (lf 108861718052886) (lf 3408225) (lf 3408225))) (node (node (lf 12416524455) (lf 1135043453861691420) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 1144037459110920244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007267) (lf 16845930564) (lf 2007267) (lf 2007267)) (node (lf 113258757996572) (lf 6936768496512700645414) (lf 113258757996572) (lf 113258757996572))))) (node (node (node (node (lf 1335429) (lf 963857187447488519) (lf 999907980068044838) (lf 1335429)) (node (lf 26941055082509) (lf 9371729702649489375262) (lf 26941055082509) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 1144026463994478646) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564533) (lf 6051171644292049518604) (lf 7852564533) (lf 7852564533))) (node (node (lf 24740957888523) (lf 139646903238708) (lf 14496235582) (lf 24740957888523)) (node (lf 93696104730988573316399126) (lf 113254932594732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043081) (lf 8855365009061525962828) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204511707358) (lf 7674521152677973508110) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 84023517438318590189256710) (lf 1035953267547095140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 1008901980485500974) (lf 14161600707) (lf 14161600707)) (node (lf 16577847527) (lf 131956697071716) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 107762072190996) (lf 3391797) (lf 3391797))) (node (node (lf 1302673) (lf 1008908577555300380) (lf 1302673) (lf 1302673)) (node (lf 114912724082829) (lf 138546787041332) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 124809469181978) (lf 15906676941) (lf 15906676941)) (node (lf 3375473) (lf 990895282449776666) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155205) (lf 102263507337260) (lf 936845484885524528) (lf 1155205)) (node (lf 97318524510375) (lf 7600896314765679738910) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443449541) (lf 16643981366) (lf 16443449541) (lf 16443449541)) (node (lf 7986798647) (lf 675616914080448524) (lf 7986798647) (lf 7986798647))) (node (node (lf 96217938927759) (lf 1080966174076698682) (lf 118761215164496) (lf 96217938927759)) (node (lf 33539064422427) (lf 1008918473160097836) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862863) (lf 9371972922318135263308) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 96766553096206) (lf 3244301) (lf 3244301))) (node (node (lf 5972893717) (lf 927828389891653660) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 7600977388355065577518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175112393) (lf 8855473106447699329120) (lf 16175112393) (lf 16175112393)) (node (lf 3522875) (lf 999889287296352278) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 1117005965339246620) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132620) (lf 1035940071326974004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194319) (lf 16845684774) (lf 16175194319) (lf 16175194319)) (node (lf 3375485) (lf 122060555894810) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594540) (lf 122058139222072) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 123155906297886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 8855355991966666555450) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114361) (lf 990888684440387596) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731956877) (lf 1008919575289135182) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 1135024762163740716) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769360) (lf 8486511193479468286030) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162391) (lf 14765113358) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776331) (lf 138546786959388) (lf 102815008776331) (lf 102815008776331)) (node (lf 5436416071) (lf 8265105211006091182126) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1022425976460066828) (lf 614443) (lf 614443)) (node (lf 3359055) (lf 999900282412793878) (lf 3359055) (lf 3359055))) (node (node (lf 1035920284480454790) (lf 16912449564) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609439695047) (lf 1135024762163740724) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191877809) (lf 1022435875286089788) (lf 132507191877809) (lf 132507191877809)) (node (lf 2953019399) (lf 999902482375606308) (lf 2953019399) (lf 2953019399)))) (node (node (node (lf 7379454317793767374980) (lf 102263507337268) (lf 999907981544439868) (lf 7379454317793767374980)) (node (lf 33538930286613) (lf 11677319212) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 131953878499386) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 7969885229540465754124) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013707411) (lf 16107217008) (lf 12013707411) (lf 12013707411)) (node (lf 34638307647519) (lf 95661135921198) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859747) (lf 9371954913417183887446) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 990888684977258516) (lf 3309863) (lf 3309863))) (node (node (lf 34636696870935) (lf 131948911951900) (lf 34636696870935) (lf 34636696870935)) (node (lf 5302231115) (lf 9371954891426951331886) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 15234924564) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 122060555862038) (lf 3514795) (lf 3514795))) (node (node (lf 1384613) (lf 86865042833438) (lf 1384613) (lf 1384613)) (node (lf 62128917192783) (lf 1144052852273938484) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 124809335406672) (lf 2023651) (lf 2023651)) (node (lf 1105948) (lf 999895885439959078) (lf 1105948) (lf 1105948)))))) (node (node (node (node (node (lf 548869) (lf 126452897726492) (lf 990893084231794726) (lf 548869)) (node (lf 3154485291) (lf 1116979577059901470) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573325) (lf 1026922976333217846) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 16846028880) (lf 2056371) (lf 2056371))) (node (node (lf 9597722763) (lf 425989) (lf 14765490236) (lf 9597722763)) (node (lf 93091568007182266614972436) (lf 3624304684) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769431) (lf 9298167921729048674362) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139548160517701820) (lf 999917873928011788) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 12685090993) (lf 11677368366) (lf 12685090993) (lf 12685090993)) (node (lf 15906676933) (lf 9371981935014948159574) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 999900282278576148) (lf 3506477) (lf 3506477))) (node (node (lf 10671579287) (lf 117653515976732) (lf 10671579287) (lf 10671579287)) (node (lf 13893197963) (lf 9298194936729743179822) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 1022418280549646358) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 90170288537626) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 1035914784640122910) (lf 122060555993126) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 1134993975837884446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 14362001462) (lf 1728707) (lf 1728707)) (node (lf 2072821) (lf 999877191997177868) (lf 2072821) (lf 2072821))) (node (node (lf 79174300680324) (lf 123154228576310) (lf 108864805060676) (lf 79174300680324)) (node (lf 66524279136281) (lf 139646432886828) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 9371909871923351961676) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 84671925010446) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532435) (lf 1144039658738401380) (lf 118208171532435) (lf 118208171532435)) (node (lf 13490495683) (lf 1135002771930923054) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 136354877866086) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 114359142055956) (lf 3473719) (lf 3473719))) (node (node (lf 1335331) (lf 13690830876) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 12482723892) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 1022431475628900388) (lf 8523751535) (lf 8523751535)) (node (lf 3539313) (lf 936833390257618970) (lf 3539313) (lf 3539313)))) (node (node (node (lf 188423) (lf 360453) (lf 999907980739133488) (lf 188423)) (node (lf 792729753094504590) (lf 9371783745845017919518) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443482261) (lf 1135030259721961526) (lf 16443482261) (lf 16443482261)) (node (lf 17114783975) (lf 84671790792716) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600770206283894702214) (lf 13690830853) (lf 14765719640) (lf 7600770206283894702214)) (node (lf 103916399648939) (lf 963883575726948396) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699514015) (lf 8486466157483194499150) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211535) (lf 999902480899211278) (lf 3211535) (lf 3211535))) (node (node (lf 14563877015) (lf 1144001175226662940) (lf 14563877015) (lf 14563877015)) (node (lf 118211393151171) (lf 9371864819434403758126) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712081577) (lf 9372081019704308629600) (lf 16712081577) (lf 16712081577)) (node (lf 3227973) (lf 999890386807996438) (lf 3227973) (lf 3227973))) (node (node (lf 1026913085091496068) (lf 1026938369496236060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920481182758551622) (lf 1008919572671742004) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718415) (lf 1022435874480783408) (lf 17114718415) (lf 17114718415)) (node (lf 3506557) (lf 747687702258040868) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646727) (lf 95666571755566) (lf 108863999754296) (lf 1646727)) (node (lf 16174686377) (lf 138549069316126) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 8265069188806141919290) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 846753699920838668) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 11879456909) (lf 11879456909)) (node (lf 68723570810925) (lf 16107044908) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321433) (lf 9298239990318203011150) (lf 15101321433) (lf 15101321433)) (node (lf 3326231) (lf 82473304375316) (lf 3326231) (lf 3326231))) (node (node (lf 102264984453258) (lf 11677319196) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490512069) (lf 9298122879135705120814) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 16845471756) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 122055857520662) (lf 3473751) (lf 3473751))) (node (node (lf 3288670247) (lf 1135030259721961500) (lf 3288670247) (lf 3288670247)) (node (lf 131405532684431) (lf 16643981364) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 124808529051710) (lf 974965) (lf 974965)) (node (lf 3624108037) (lf 107763145932836) (lf 3624108037) (lf 3624108037))))) (node (node (node (node (lf 286731) (lf 139646903238684) (lf 103365233573926) (lf 286731)) (node (lf 12550791339) (lf 6862972508620426952734) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556937) (lf 1144016568389681206) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056518695862450) (lf 15235530972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403045515) (lf 125353251864628) (lf 122059078811710) (lf 10403045515)) (node (lf 34638441930775) (lf 117653515960364) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495359512) (lf 9372026955618059157562) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 14899314700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83417800140907063963435012) (lf 17046757502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12617973936) (lf 1135002771930906670) (lf 12617973936) (lf 12617973936)) (node (lf 9003074083391570215076) (lf 125359358771296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440943) (lf 999902481301864468) (lf 3440943) (lf 3440943))) (node (node (lf 14966579351) (lf 136347495350300) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 102258474139700) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 124809469149206) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 990888685379911706) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 95666437472300) (lf 990893084902883376) (lf 1597587)) (node (lf 1433647) (lf 927828389891850270) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 1080981565829988406) (lf 14832836819) (lf 14832836819)) (node (lf 8121147495) (lf 666609714825691148) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 918836587491065914) (lf 14899773508) (lf 1171471)) (node (lf 11511308765289750265880) (lf 12482723884) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980386013) (lf 131955086458956) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 7674593210272011567118) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664902) (lf 1135043454465704056) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13758963909) (lf 102266258800686) (lf 13758963909) (lf 13758963909)) (node (lf 15504023753) (lf 138554572243056) (lf 15504023753) (lf 15504023753)) (node (lf 3277113) (lf 14899380244) (lf 3277113) (lf 3277113))) (node (node (lf 12013838499) (lf 1144026463994478620) (lf 12013838499) (lf 12013838499)) (node (lf 130306960629957) (lf 1135009369000722484) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 16845668388) (lf 7449927759) (lf 7449927759)) (node (lf 3408249) (lf 10335272986) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 123154228576300) (lf 118759067680816) (lf 1237127)) (node (lf 1071953480082833550) (lf 9150512888952648220702) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098997070428668052) (lf 1144046255204073526) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1693419988264583256) (lf 7305649320498383061004) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1080976069681348684) (lf 1187857) (lf 1187857)) (node (lf 1126003273486450842) (lf 1080977167783411756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621381278) (lf 123159127523406) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326223) (lf 9529966606) (lf 3326223) (lf 3326223))) (node (node (lf 1515673) (lf 112155286667292) (lf 1515673) (lf 1515673)) (node (lf 7896134315035445444742) (lf 8412643134799017001006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117019166727536808) (lf 1022398488668962828) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3260743) (lf 7674638250666331865110) (lf 3260743) (lf 3260743))) (node (node (lf 56628540203047) (lf 1135024762163740700) (lf 56628540203047) (lf 56628540203047)) (node (lf 122609573945547) (lf 1135020364117164084) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974385) (lf 15235153968) (lf 1974385) (lf 1974385)) (node (lf 3408255) (lf 990888686051000356) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1646725) (lf 11678031918) (lf 122060556140600) (lf 1646725)) (node (lf 3691421747) (lf 9372062969021915398174) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 8265105217603160948794) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056379) (lf 999902480764993548) (lf 2056379) (lf 2056379))) (node (node (lf 14027202705) (lf 15033475168) (lf 14027202705) (lf 14027202705)) (node (lf 16912982202) (lf 1080987063388209196) (lf 16912982202) (lf 16912982202)) (node (lf 15101272273) (lf 126458199326806) (lf 15101272273) (lf 15101272273)) (node (lf 3490077) (lf 6125057704176870785044) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 1144009971319816220) (lf 33537050976269) (lf 33537050976269)) (node (lf 14027399365) (lf 131953073193006) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 15234875406) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 107762206408726) (lf 3277145) (lf 3277145))) (node (node (lf 3825606697) (lf 1144040757645852700) (lf 3825606697) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 1035951066443415604) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 1859646) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 112155286536197) (lf 118758262374436) (lf 112155286536197) (lf 112155286536197))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870478733342) (lf 11140579366) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 8855220868584682405918) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178579089) (lf 1008918473160097846) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131061) (lf 2056414) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624369291) (lf 131950321729588) (lf 122059749982270) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 139646432870444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 113263388508236) (lf 16711885015) (lf 16711885015)) (node (lf 1148555360443678942) (lf 6051207674188580175886) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 83572884127876) (lf 1135030260326170720) (lf 83572884127876) (lf 83572884127876)) (node (lf 13356277955) (lf 927837185984872494) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 138553498501216) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244337) (lf 120956211675156) (lf 3244337) (lf 3244337))) (node (node (lf 122606218043535) (lf 927843783054671900) (lf 122606218043535) (lf 122606218043535)) (node (lf 12249124496039062568972) (lf 442420) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980517101) (lf 1022425977399590938) (lf 16980517101) (lf 16980517101)) (node (lf 3506539) (lf 990893083426488346) (lf 3506539) (lf 3506539)))) (node (node (node (lf 172037) (lf 9060122668) (lf 990895283926171696) (lf 172037)) (node (lf 34637770711055) (lf 1116979577059983390) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836805) (lf 15301640246) (lf 14832836805) (lf 14832836805)) (node (lf 8523800663) (lf 5682272791614206427148) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723237347941498886) (lf 1008908580172857402) (lf 122060556255302) (lf 81605370723237347941498886)) (node (lf 136351858360472) (lf 1144016568389681196) (lf 136351858360472) (lf 136351858360472)) (node (lf 123710025162959) (lf 8412724216084984234060) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326217) (lf 6936768483318561112078) (lf 3326217) (lf 3326217))) (node (node (lf 3825410071) (lf 86865042718748) (lf 3825410071) (lf 3825410071)) (node (lf 56630151028807) (lf 9150422825756193669166) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 139654889193596) (lf 16711999689) (lf 16711999689)) (node (lf 3440955) (lf 6125057705276382412822) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 1026933971449659420) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 13690830900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 1022431475763118118) (lf 7449731119) (lf 7449731119)) (node (lf 3506553) (lf 990906277566218266) (lf 3506553) (lf 3506553)))) (node (node (node (lf 335897) (lf 131948911886341) (lf 846777889176649784) (lf 335897)) (node (lf 62125695672361) (lf 8855401012569777553438) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 112162668904506) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130745) (lf 990883186882166796) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473613) (lf 963883579015348302) (lf 3288473613) (lf 3288473613)) (node (lf 1548349) (lf 1035945568885194796) (lf 1548349) (lf 1548349)) (node (lf 193520556769360) (lf 136353267253326) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 114358739402766) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 123151745122332) (lf 32437673631771) (lf 32437673631771)) (node (lf 8486466157489704943750) (lf 9298086850338686091310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 1022413881831981068) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 828744798969462806) (lf 3440973) (lf 3440973))) (node (node (lf 127005338427555) (lf 15435874332) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858267791) (lf 1035945568885194804) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 1022431476971077688) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539327) (lf 990893084097576996) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1384601) (lf 1026916381478387758) (lf 12616974396) (lf 1384601)) (node (lf 12550824083) (lf 918829986595848236) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 123157785346106) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756220) (lf 120955674804236) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 34638576082975) (lf 1135039055815114796) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876195) (lf 139652339056726) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 91269397528596) (lf 3309861) (lf 3309861))) (node (node (lf 1279055281468375052) (lf 117653515960348) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1712329) (lf 8412724199592309817390) (lf 1712329) (lf 1712329)) (node (lf 2056395) (lf 1022418280415428628) (lf 2056395) (lf 2056395)) (node (lf 3440993) (lf 999913476552523798) (lf 3440993) (lf 3440993))) (node (node (lf 1384615) (lf 1144052852273938460) (lf 1384615) (lf 1384615)) (node (lf 1712209) (lf 1144040757645852724) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 124809469542470) (lf 2007251) (lf 2007251)) (node (lf 117656804573212) (lf 792724798043455526) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1597573) (lf 10603446277) (lf 108862791794726) (lf 1597573)) (node (lf 33538393350157) (lf 86865042898974) (lf 33538393350157) (lf 33538393350157)) (node (lf 8855446076609906966672) (lf 963883575726948406) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980582645) (lf 6493893502061884063756) (lf 16980582645) (lf 16980582645))) (node (node (lf 42334217805837) (lf 117653515976709) (lf 14899970110) (lf 42334217805837)) (node (lf 1515577) (lf 117653515976748) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 9150512914241415659596) (lf 136903762043033) (lf 136903762043033)) (node (lf 1148555360443678942) (lf 999881590177972238) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 84023517546404981246148614) (lf 1080989263820882020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 1026916379263418414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 136354743648356) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 999907978860085268) (lf 3424565) (lf 3424565))) (node (node (lf 1843359) (lf 1026922976333217820) (lf 1843359) (lf 1843359)) (node (lf 112713566560397) (lf 139646432886836) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1022413883442593828) (lf 16980484301) (lf 16980484301)) (node (lf 3408241) (lf 999902481704517658) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1220741) (lf 112155286667269) (lf 120958090723376) (lf 1220741)) (node (lf 97318524510351) (lf 7896044219945569435678) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564237461) (lf 16912449590) (lf 14564237461) (lf 14564237461)) (node (lf 7986667575) (lf 999881590043754508) (lf 7986667575) (lf 7986667575))) (node (node (lf 113811198713999) (lf 1135009369605242938) (lf 122060556337232) (lf 113811198713999)) (node (lf 94905178124558541550665770) (lf 1035940071326973996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 9298239989218691383372) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260685) (lf 7674674275065304383502) (lf 3260685) (lf 3260685))) (node (node (lf 5973155865) (lf 10603446300) (lf 5973155865) (lf 5973155865)) (node (lf 98531217821732469624815622) (lf 112161863598126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175112361) (lf 9298194964217533874272) (lf 16175112361) (lf 16175112361)) (node (lf 3309887) (lf 90170020102166) (lf 3309887) (lf 3309887))) (node (node (lf 88253503491431971867082756) (lf 1135020364117164060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854107422429315212) (lf 1080976068271767604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 1022418282294476848) (lf 16175194287) (lf 16175194287)) (node (lf 3391869) (lf 14765211674) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1106053) (lf 139646903238700) (lf 12348538936) (lf 1106053)) (node (lf 11216124826914660876304) (lf 125354929586206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 9150503897146556252218) (lf 122610110881991) (lf 122610110881991)) (node (lf 16711884985) (lf 96766418878476) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187983) (lf 1035941172919189582) (lf 1187983) (lf 1187983)) (node (lf 33539064438813) (lf 1144031961552699436) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212121) (lf 8855446074954330406990) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 14899331086) (lf 3211543) (lf 3211543))) (node (node (lf 837756402512576650) (lf 139646432804892) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5973286983) (lf 8412679163596036030510) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 1022431474018287628) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408207) (lf 101165136543766) (lf 3408207) (lf 3408207))) (node (node (lf 1035923583082487942) (lf 17046683676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813078204559) (lf 15033172020) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177937) (lf 15235252284) (lf 16175177937) (lf 16175177937)) (node (lf 95666437472284) (lf 103365099356196) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1138699) (lf 112155286732805) (lf 108864268189756) (lf 1138699)) (node (lf 31339638464533) (lf 1035923578652311596) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 136351925076026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104127525053) (lf 108861046964236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161191059) (lf 16107233392) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672815) (lf 837765192095268910) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 9371972927815693402198) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 999895884231999508) (lf 3375405) (lf 3375405))) (node (node (lf 34636696870927) (lf 139646432870428) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893214411) (lf 8855464071760653877294) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1022401787874983958) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 14765178902) (lf 3375461) (lf 3375461))) (node (node (lf 12416589993) (lf 837756396002181150) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434513) (lf 918836583665713206) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023635) (lf 122059750137936) (lf 2023635) (lf 2023635)) (node (lf 123151744991237) (lf 96768163708966) (lf 123151744991237) (lf 123151744991237)))))) (node (node (node (node (node (lf 90119) (lf 131950321729564) (lf 101166210285606) (lf 90119)) (node (lf 3959791659) (lf 1144001175226777630) (lf 3959791659) (lf 3959791659)) (node (lf 132505178595533) (lf 1080966172666970166) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 124809335472216) (lf 1859795) (lf 1859795))) (node (node (lf 10403029131) (lf 1089588) (lf 14899707964) (lf 10403029131)) (node (lf 93091568025196665124454420) (lf 102258474123308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 9371954898024021098554) (lf 66526963769417) (lf 66526963769417)) (node (lf 9335178535360133824700) (lf 118756651761676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (node (lf 1548473) (lf 1008901980485484590) (lf 1548473) (lf 1548473)) (node (lf 15906676901) (lf 9298239994716249522262) (lf 15906676901) (lf 15906676901)) (node (lf 3522861) (lf 101165002326036) (lf 3522861) (lf 3522861))) (node (node (lf 10671579279) (lf 442396) (lf 10671579279) (lf 10671579279)) (node (lf 927853687049044106) (lf 9372026949020989390894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 1022424877619511318) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 747682204699901978) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 1080950780913909790) (lf 14765309990) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1144001175226843166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728659) (lf 1008923970718318646) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 78074720927756) (lf 2007269) (lf 2007269))) (node (node (lf 918813498284261508) (lf 123154362794038) (lf 999913479639531588) (lf 918813498284261508)) (node (lf 66524279119897) (lf 918836583665713196) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711884953) (lf 123158993305676) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 6936714440123032567822) (lf 3547567) (lf 3547567))) (node (node (lf 711652314142883974) (lf 1135033558861054054) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13758931139) (lf 1144009971319881774) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 138553901154406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 118757188632596) (lf 3178809) (lf 3178809))) (node (node (lf 2617548835) (lf 1008918473160097820) (lf 2617548835) (lf 2617548835)) (node (lf 130306960662733) (lf 1008908577555300404) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211023) (lf 1022435873675477028) (lf 7584211023) (lf 7584211023)) (node (lf 3424627) (lf 972862187813453850) (lf 3424627) (lf 3424627)))) (node (node (node (lf 319495) (lf 1089580) (lf 108863462883376) (lf 319495)) (node (lf 1071953480082866342) (lf 112160789856286) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098999269854691524) (lf 1144037459110920246) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114783959) (lf 6125057699778824273932) (lf 17114783959) (lf 17114783959))) (node (node (lf 7600842263877932630150) (lf 13691297868) (lf 14899937368) (lf 7600842263877932630150)) (node (lf 103916399648923) (lf 13825065004) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465621446862) (lf 8855401038958056620110) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244303) (lf 103363622961166) (lf 3244303) (lf 3244303))) (node (node (lf 1253525) (lf 3490021404) (lf 1253525) (lf 1253525)) (node (lf 127007486173379) (lf 7896134300734210031662) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117024664420122824) (lf 9372026978707803340900) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3342661) (lf 91269531746326) (lf 3342661) (lf 3342661))) (node (node (lf 125355399856260) (lf 1035945568885194780) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920481182758551566) (lf 1035941170838618164) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 124809335144496) (lf 17114718383) (lf 17114718383)) (node (lf 3539325) (lf 7674593222366639472676) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1187973) (lf 837765192095219717) (lf 999913478834225208) (lf 1187973)) (node (lf 16174686353) (lf 139648580960286) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 8412643141396086767674) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 7674692288364302270476) (lf 1007675) (lf 1007675))) (node (node (lf 14026940557) (lf 1080981567239487574) (lf 14026940557) (lf 14026940557)) (node (lf 68723570810909) (lf 16643981356) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 9372026966613175435342) (lf 15101321425) (lf 15101321425)) (node (lf 3162395) (lf 693635710636474388) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 1008901980485435420) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 123156980039726) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 1022413881966198798) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 10066837526) (lf 3178841) (lf 3178841))) (node (node (lf 3825541159) (lf 1144037459110920220) (lf 3825541159) (lf 3825541159)) (node (lf 131406606491791) (lf 16912449588) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 16846127166) (lf 958515) (lf 958515)) (node (lf 9060139036) (lf 108862657576996) (lf 9060139036) (lf 9060139036))))) (node (node (node (node (lf 548875) (lf 139647037456412) (lf 936839987327385638) (lf 548875)) (node (lf 11745452171) (lf 7527055295275178770462) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579145) (lf 927853678659469366) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 1859804) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 125353386082356) (lf 13288128574) (lf 11476787339)) (node (lf 31339772698647) (lf 426028) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297584074776) (lf 9372062984415078187066) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141374) (lf 990873291411587086) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10182728842672787832836) (lf 1026943869269082208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 1144009971319865390) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 126458870415456) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 103364025614356) (lf 3457327) (lf 3457327))) (node (node (lf 14966579343) (lf 138546787041308) (lf 14966579343) (lf 14966579343)) (node (lf 12249124497688531386436) (lf 112155286749236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 15234940950) (lf 8389500973) (lf 8389500973)) (node (lf 3359083) (lf 96767358402586) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 95666571690028) (lf 999900284157624368) (lf 1597603)) (node (lf 34637904994343) (lf 963857187447685150) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 1117010363385823286) (lf 14564352197) (lf 14564352197)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 43433863667727) (lf 12482723845) (lf 114362497499206) (lf 43433863667727)) (node (lf 11511308765289616048152) (lf 1008908577555300396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218701) (lf 136353133035596) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 990883187016384526) (lf 3227913) (lf 3227913))) (node (node (lf 963857191810515078) (lf 1144052852743716988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369609413) (lf 8264979110216524578862) (lf 15369609413) (lf 15369609413)) (node (lf 16712081639) (lf 139654083887216) (lf 16712081639) (lf 16712081639)) (node (lf 3309881) (lf 693636810148102166) (lf 3309881) (lf 3309881))) (node (node (lf 11476983971) (lf 963883575726948380) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 1144016568389681204) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1022413883576811558) (lf 7449927727) (lf 7449927727)) (node (lf 3424633) (lf 107762474844186) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 125351036813317) (lf 122060556075056) (lf 1368199)) (node (lf 1071952929991475342) (lf 9371873817837565493278) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269451923604) (lf 1144050653250650166) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1693419988264583224) (lf 90169349013516) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1140973581) (lf 1117004866700378188) (lf 1140973581) (lf 1140973581)) (node (lf 1126003273486385306) (lf 1135020364117164076) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9371954918370892693662) (lf 125358150811726) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178773) (lf 999906878945787918) (lf 3178773) (lf 3178773))) (node (node (lf 1777817) (lf 113254932512796) (lf 1777817) (lf 1777817)) (node (lf 8486430125394151096454) (lf 8486430111093989425198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664419893416) (lf 1022399588180606988) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3342663) (lf 999895884366217238) (lf 3342663) (lf 3342663))) (node (node (lf 88858040197222780681601030) (lf 1144031961552699420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300559) (lf 1144027563506122804) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 16845766704) (lf 62129722499121) (lf 62129722499121)) (node (lf 3441023) (lf 999895885305741348) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1253521) (lf 11678048302) (lf 14765457464) (lf 1253521)) (node (lf 3959857203) (lf 95661001654316) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 8412679170193105797178) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 103363488743436) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 34638576148527) (lf 1135030259721961516) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764496) (lf 131955757547606) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 90169885884436) (lf 3408159) (lf 3408159))) (node (node (lf 1279055281468424212) (lf 3624304668) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 14564270277) (lf 136351119769646) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 16845488142) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163))) (node (node (lf 11342766245) (lf 1135039055815114780) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 1080987063388209204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023669) (lf 2056254) (lf 2023669) (lf 2023669)) (node (lf 112159246352412) (lf 14765293604) (lf 112159246352412) (lf 112159246352412))))) (node (node (node (node (lf 1138821) (lf 927828393583034398) (lf 7674728331454972461094) (lf 1138821)) (node (lf 24741897609229) (lf 9150368773764572102686) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 1026932871938015286) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566565) (lf 5460875833932270125068) (lf 8389566565) (lf 8389566565))) (node (node (lf 7453250302387237781643) (lf 138547391594548) (lf 13959299134) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 102258474139692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 8412643151291691417676) (lf 14564384921) (lf 14564384921)) (node (lf 140204511772910) (lf 6124994650483552600078) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 47832447049751) (lf 1135030260460388448) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624713411) (lf 963865983540707374) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 139653010145376) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309873) (lf 122055723302932) (lf 3309873) (lf 3309873))) (node (node (lf 999886538786652302) (lf 963872580610506780) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12249124497688531337228) (lf 123151745204276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177933) (lf 1022431474957811738) (lf 16175177933) (lf 16175177933)) (node (lf 3539307) (lf 101165404979226) (lf 3539307) (lf 3539307)))) (node (node (node (lf 303109) (lf 3624239109) (lf 999902483180912688) (lf 303109)) (node (lf 91277957943850287122169894) (lf 1134993975837900830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482329) (lf 15435874358) (lf 16443482329) (lf 16443482329)) (node (lf 8523800631) (lf 6051207673089068548108) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590043142) (lf 1026922978548154426) (lf 14765572166) (lf 81605370723245044590043142)) (node (lf 1531963) (lf 963882476215304236) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 9371954907919625748556) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178765) (lf 990888684574605326) (lf 3178765) (lf 3178765))) (node (node (lf 5972893719) (lf 837756396002066460) (lf 5972893719) (lf 5972893719)) (node (lf 56630687948871) (lf 9297996778346138517550) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999657) (lf 8855464099248444571744) (lf 16711999657) (lf 16711999657)) (node (lf 3473723) (lf 6936714444521079078934) (lf 3473723) (lf 3473723))) (node (node (lf 29140078370853) (lf 1035941170838618140) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 1008918473160097844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 124809469280294) (lf 16175194343) (lf 16175194343)) (node (lf 3187075) (lf 114359544709146) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598041) (lf 131950321729580) (lf 103366441533496) (lf 598041)) (node (lf 62125695672337) (lf 9150548917749667250206) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419007622332438) (lf 8265060181606887161914) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775325369) (lf 91268860657676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 13825064965) (lf 5435957261) (lf 5435957261)) (node (lf 33539064504365) (lf 1080981565829988396) (lf 33539064504365) (lf 33539064504365)) (node (lf 23623114840) (lf 138552290541646) (lf 23623114840) (lf 23623114840)) (node (lf 3293461) (lf 118756785979406) (lf 3293461) (lf 3293461))) (node (node (lf 85231410240267290920763402) (lf 131948911886364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 9371873826633658515502) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022418279878557708) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 7674674279463350894614) (lf 3457357) (lf 3457357))) (node (node (lf 783718705347707014) (lf 16107044892) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 131406606508239) (lf 1080981565829988404) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194321) (lf 15235219512) (lf 16175194321) (lf 16175194321)) (node (lf 2953019397) (lf 101166076067876) (lf 2953019397) (lf 2953019397)))) (node (node (node (lf 1646745) (lf 1144009971790233646) (lf 7969876248729490063420) (lf 1646745)) (node (lf 102266595197074) (lf 927837185984806956) (lf 102266595197074) (lf 102266595197074)) (node (lf 8191327264458147414166) (lf 125356808634426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 122055186432012) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10134659219) (lf 15435874309) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 1144046255204073516) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 8486511197877514797142) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 792714902438805524) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 426012) (lf 1302559) (lf 1302559)) (node (lf 1777865) (lf 8855446057362144362542) (lf 1777865) (lf 1777865)) (node (lf 2056363) (lf 1022420479438716948) (lf 2056363) (lf 2056363)) (node (lf 3473761) (lf 114359276273686) (lf 3473761) (lf 3473761))) (node (node (lf 11879653541) (lf 783713199668428830) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 1135039055815114804) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 15235334214) (lf 2007219) (lf 2007219)) (node (lf 229381) (lf 7674638259462424887334) (lf 229381) (lf 229381))))) (node (node (node (node (lf 1138823) (lf 10604290078) (lf 999913477626265638) (lf 1138823)) (node (lf 59926672416781) (lf 837756396002246686) (lf 59926672416781) (lf 59926672416781)) (node (lf 8855446076609906933904) (lf 13825065014) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712114405) (lf 6936615359831718608908) (lf 16712114405) (lf 16712114405))) (node (node (lf 80999653353768227677749252) (lf 442373) (lf 1802302) (lf 80999653353768227677749252)) (node (lf 31339772813353) (lf 442412) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 9371873843126332932172) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 82472901722126) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279848181766) (lf 1117018060839911524) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613893) (lf 1035923578652377134) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 138553766936676) (lf 16040911015) (lf 16040911015)) (node (lf 3473717) (lf 108861583835156) (lf 3473717) (lf 3473717))) (node (node (lf 1843353) (lf 1080966172666970140) (lf 1843353) (lf 1843353)) (node (lf 121509793849485) (lf 918836583665713204) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366860) (lf 1022418281489170468) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3441009) (lf 103364428267546) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1351813) (lf 112159112134700) (lf 122057602351152) (lf 1351813)) (node (lf 97318524477583) (lf 102265185058846) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449493) (lf 17046683702) (lf 16443449493) (lf 16443449493)) (node (lf 17114800375) (lf 82472767504396) (lf 17114800375) (lf 17114800375))) (node (node (lf 113810124955787) (lf 1144016568389681157) (lf 14765654096) (lf 113810124955787)) (node (lf 94905178124558541550665754) (lf 1080976068271767596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579599) (lf 9372026965513663807564) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293453) (lf 999900281875922958) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 1008893184392282140) (lf 10268893333) (lf 10268893333)) (node (lf 127007083520195) (lf 8265060175009817395246) (lf 127007083520195) (lf 127007083520195)) (node (lf 16711983305) (lf 9371981940512506298464) (lf 16711983305) (lf 16711983305)) (node (lf 3350935) (lf 6936723451720333836310) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 1144027563506122780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898083468) (lf 1144026463994478644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 124806381420592) (lf 17114718439) (lf 17114718439)) (node (lf 3416479) (lf 14899429402) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 95666437521454) (lf 7674728341350577111096) (lf 1187975)) (node (lf 11879702697) (lf 126454441230366) (lf 11879702697) (lf 11879702697)) (node (lf 135804653084887) (lf 9371864826031473524794) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 828739301411323916) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456911) (lf 1080977169192976462) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860077) (lf 15033172012) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212113) (lf 9371954909019137376334) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 6936651393026784149524) (lf 3227927) (lf 3227927))) (node (node (lf 86871821664394) (lf 95661001654300) (lf 86871821664394) (lf 86871821664394)) (node (lf 5436416069) (lf 8486466139891008454702) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 1022435872064864268) (lf 1958125) (lf 1958125)) (node (lf 3440975) (lf 999902481436082198) (lf 3440975) (lf 3440975))) (node (node (lf 1035923583015338118) (lf 1026943867054456860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609439694991) (lf 15301640244) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057660081) (lf 16845865020) (lf 132507057660081) (lf 132507057660081)) (node (lf 95666571690012) (lf 936838887815757860) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1006739467) (lf 112159112134708) (lf 990906279847919676) (lf 1006739467)) (node (lf 33538661720085) (lf 1080959575597105196) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 138550948364346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 990906276626694156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403111059) (lf 16643981317) (lf 10403111059) (lf 10403111059)) (node (lf 69823216672799) (lf 918829986595897390) (lf 69823216672799) (lf 69823216672799)) (node (lf 13134604257418382426180) (lf 8855473100950141190230) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391789) (lf 96766955749396) (lf 3391789) (lf 3391789))) (node (node (lf 34636696838159) (lf 102258474139676) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758980291) (lf 9298185929530488422446) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 1022407285433204758) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 14899396630) (lf 3391845) (lf 3391845))) (node (node (lf 1450153) (lf 963857187447603230) (lf 1450153) (lf 1450153)) (node (lf 53331750395977) (lf 963872580610506806) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 124809469624400) (lf 2023603) (lf 2023603)) (node (lf 123154362794012) (lf 6936804525309719674918) (lf 123154362794012) (lf 123154362794012)))))))
set_option maxRecDepth 524288 in
private def p31662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f434647618f461d82883d1070e61473e13b860c9c0b199c10482ef057937ce3ea916e8f070a0438fc7830f461c7a380c7810f621c02465c56f0bc51e2e38787368ebf16e434b46618f161ec43af4417882e19842f088ca9b5b125423a48cb908e00ec01f88ca9acb1e8c3c148cb9b9e36b410d8d648cc3105c01d80410a5e19ac33085750cda0ee44828df311a6232c456883f0c6616ac8e9914c9be700ec0208e051be60e346b24d918b561452357c7a90d5e016a20bc5f10bf2150c2a2856b082e178c6c88dd89c171e043d887c09bf3050c03d4dd9a3ae36ec32f47b78ece1b6e3db86da9b7705348ea4d918ad615d4025805107da36ec32e8d911bb238146fc83c31add3766301804d00a217e423d88d51c1611546fc4d91809a36426ddc04d114636446dd828f1bb136ee0278dba90d3115446a44178a86105c2fc85f1239e197c2f091011c16373c30185f90aee15ac026804b009e01446c88d6f1b7609246fc847b0462115443446d18f721b4220bc417082a476a8efc2db155d477654a82db1569476e2598e10a39f476c20b840b092a19ac8e751db8cba17842a284a700f615ac0258577009e09240268dd91b9e36446b78dbb051e08c443251d981e2046a395c25b055a1cac38a47238f621c8a3d3c61b0bdb1ec43d385ec8e371efc38d476b8f521daa361c7b70d851ae63dc86b8a3af053c8eac0e900f5474e16f82db10654746075807aa39f131c70a48f591ea23cc03d51cda3761c7a358c05b0d621db28e5c04b049d2496491892500f5058e0a8807a82c3058c0128160a393099c132807a88a316f41254449889217d422851c786360c5422351c584ea09cc8b351058cd644128e1c66b0c8a16fc34b463d8cce0bcc3bc429b8c7a0a6a89fc669227d46768ce8696a383169c1fc855d0f220f123b1c77b0ec546fe3a0873aa37b1c948ddc7a30f1946e625e90d2a283199c17991408f93199c13882f105791a363e487310bd3199434685e9057946de87b87baa36b174c1288246a1e719b487951b38ea646c63df87728eb71f2c3ad513b89e644ea8d7c6330b561a2a8d6c0df01890a6e08b829aa3570cdc28a51a9832602340af50f3a1e60b2a340c5950d0143d62c8809d21e9469e20383eca34b0dc403d46e78f6e1b9a8d1c6b100b51cae3d4872aa34307ec2a747918f221efc3ae472f8ede1cba34dc66d0d35467e291854c8d531aa437e519d8bfe0b2a8cdc5a50d1546660a682b4a32f16f42f147938f26157234ac5b90d2946562de8246a327027474651918c8e1a52351c6a30f79463e336820d059d4636106857aa31703041f75189865e0ed28c3c42308f146162fb860b08951a463328690a30701cc03b81a2a30316e434d517f815e3b2a3bcc6370d1d1a963528778a2fb03fc097515b8b4a456a8bdc1cd202545e625990c8a2ef1894225514d8b1e45328bac425084e00c223ec66d0d390b4e33682d283a30744127447788fa17f423b51738b66199431b82fd0d190e161c28383006145c6388916f8cca18cc2d5868c8a3313cc28c516d89ee17041a586490a4d45ae73b816d20e545a627b84fb03b11e3e354878f0ab9459e1c0837f00614596016815ea2c745143e7516189f213ec018515f8c6a1a2a3abc7a30ead4576257859d0d09456e31b868aa2b3174c8abc7bd0f7e1e728aad0cf0f351c262c291430ba61c243e5879aa2a716948a8c6650d19453e2cd857aa29b19dc3dd86a90f921a2a8a5c0c122930834125514784a61752388d13d0f911a9e35387108e1b1c348a2c7b10f15450e1028253046d435686a855ca2770cdc28c46938d2644ec11b514184e20af2345c6650d1544fe25686250cfd44f63e587ba8e1f1e8c387513b8e1e1e8c3e8513983ae170c0ed5137809e075c2e1910ca26b0ab402d872d0d631e643585133862a0d3a0e1c03f03de070a07ec0fd01f61832052c5bd015602942cb808b041e15ea898c5ff0c1611d2897c4e70bc5116622c845f0c1944b601e814900f544ae291836b2235070e0d481c2a253166c2cb854a87b70f6c18c834ca24f432c893835306a20f4418a83b4a24f0d941b383b4a1970f6c86551258b820df42bd511b809e446a891c04f03e601ea890c0f90229447e0f682a8a23b03e40a48114a237076c0178350a23311b4234860ca22f0d9c1e8841ea22b01441b5807aa22713dc33586450c19444601d80a4a21f0c2c82046f38f721bca885c04f221544360f7804f0352076a885c1db003601ea884c04f03e20772003c00f000e000402d83390d561d263db87488e6719ac31f9104881b103403d46ef8e661efc37751078d521eec33c51058b8e1a5a881c6690b32188c340510185620acc03d50ff86ea01ea3aac7010eaa437c2ad8394a1fb1d642ae86a50f2943ee04e8e80a1f317241f950f78f961cc220ed0e909a9106620c8073083943d61fb837b072543ce2fb8680a1e30d1401850ef87ee136286fc59121bd4366278861b0b164362876c66d05d61a042b382caa1d71b7c3d486c6a1d3433c3b846838cd21a0a873c4f5065e1432872c6190b1e0b9433950e38f9a43863df8732a1bf027411450dd84de0af286dc6690d0143660dd8502a1af0fdc26a50d58f7e1e42869c66b0d35434613981daa19f1f2c3e450cd813a05c2865c31906a915261bd83370789151e2a380790a91) (ReplayFast.packedGroup 6 0x7fc2a5519d8202049a8a6c0ff024d097606c86ad0e2e09728a1c61f0a95449e242864ca1bb07dc0e0500183fe153a6ddc63f1b23171434e47cb81be03221f5c56d07d51efe18a83508f1b186c3c647b986f64702349c6650d251ec602591d28f5f198c8a6470984a61c22052c03b01491ea631c91aa8f4719ac8ce47a180a2449a2a4c5ad0a91137e1cc84de8f3313cc80047978cce43723cac04523b11e4e2798d908f0f07f46dd477f8b52450a0e8c20b03a11de633287788583199c16044ff89e213fa086c035021914562798514837f00dc0df41bd806e06f2190c0390641028e01980a2813f00cc04f40a18066028208ec0450239046e022811a823f011408f4119808a0462088c035022102c602180b0816b010c05a40b3808602ca05cc043017102de02180b6839f011c0e74113806a044a191c0390645043e01a810e8677012419d433d80920cf219cc04906711a3e332868e8dff1efc37f46eb8f7e1baa3a9c7bf0ea51dee3df877e8e9b1f2c3c346f98f321be235ec7990d791b263cc86c88e8b1e643a647418f521d1237bc7a90ded1b7e3d486de8da71ea436947218e821c82383c7410e0d1d663bd87588de31dec37846ed8ef61bb23c0c7a30f251dbe3d187a08e9f1ec43d7471d8f621c723a3c7b10f011cfe39f87468e871cfc3a7473d8ede1cf238bc76f0e2d1bee3b786fa8deb1dbc37a469f8f721a7a35ac7b90e8515763cb855c8d671e542ae405b8d6a016a356c6b300b51aae356805a8d431aac02d40158d42005234fc69f00291cee39d87410faa454228bc4f30a2d0af633382bc857f199c15f42c38cce0b0a338c6630ce119de33186768a0313c4280450389e2140a7fac0511fe90f2e02883ca9f8b012c7e251e18cd647823afc66b0ebd46b602591ac9247101c49148538b2e214a20bc669082d460633591808d0319a434046958cd61a5234dc5c70d3546463359190a26f07bc89b5139809e44e28f5c0e5222144ce0289132a29717248a5517d809a45f28aec66922b947a62d8915ea197014486543db80a20f6a88ec03d223944ae0fa912aa24300f489051e5810e44420ebc04f03ad076602781d883b7013c0ed41df809e077a1a8c05106a10d560288354869f01441a7434d80a20d321a9c05106a51a6633586988d2f19ac34b469d8cd61a720eec04f03b9434602790d0815300ec05441b389f606ca18ec4f90639045601e8114818f012c06340cb8096032a293c4f70a4d04a6026812882570134095412f809a04ba096c04d0259032602580c88187012c06140c580960312053c03b014d02ae01d80aa824f013409341c1807e07020e4c03f0391071601f81c4838f00fc0e3433180820cc2165c66d05950b3633682cc859f19b416742d18cda0b42872c66321c9143627a850c8d0f19a434346858cd21a1233fc6690cfd0f3e02583ce918300fc4605169809e45a23c8c7910ab9475610e82191c9d474e061808f012302442bd4f79890a3de28d8c35109f20c6c30651718c1a04248045107885210ac01850098ae615c404b9160870f00b4012838689bf0f3426f841aa00316ac28b43cf81c20f3c7e243cb87963fd618c834e9f8b02440624fc18096013c1244f818b1606ec1124f3580a211da1e3c37b07ee0f1a791c621094e197a78ececd04624052778c64308f217d432f4eed8c861884729c4950cbd391e211844c9be705140a1865e924716ec1be83ee9183018c01181c491533c8c74883c31e3921d6765909507864232277c18909dd218e00f802102bd214e2dd84070bc520362dd840b0bc50176036806b00ce01a4482805d0a5e218c406806d00d6019c034805d0a5e218c39989050a72214c43a88b71152246c491820705e64504448c73b0e8237ca43ac58f0e6621d4103890b1122450445048918c2e198c883487580da01ac033806910c61ccc33188b9118218cc2d5914c90a714e4429883b10a2217441c861705e645c429c91e510a1218e13185bd041a442c123485f907220b4177883a905713cc2d7863b10551cc630b820905ee1cc202ec41700ba241226dc4db0f7b46c43de482b839a145a406d1d310f60b9441d47318b661a36331868c8e1b04e489a46a9807a01048ea46738d521cc202ec05d00d6006c0eb852f007e00ec29c91e110c619cc38682e510be226c44882fd039a3f141108e528e1b00f401f882d10ba20cc42982fd039a3f1413f8ef08ce70174035801b03ae00ec01f8673101a18dc415885f111a22442d9820505fa13c40e68fc51ca6086c28b870d046d20ae02e806b0036075c01e803b007e20ac43a891b05fa07347e290091ca63bc410d827d1fea0c14800482b8b1e06ec136861900ba01ac00d81d7007e47a433c828105163f2233cc6630e421d043e38678901b00f401d803f10ee226c4918929037607347e28fc31dda391c17d882b101a059c7c08185060e3cd41468fc08ce7198c416885d1066214442985b30c6e18642c381cd0ce5218e454887910c620e42c381bb040a0b948f5822510c60174035801b03ae00fc8f4822f1f9147ae33187070e821f1c87251e9807e3f8a3c6c4f10efa1402339c67309e21f0c3d1878d0a2d479e30b91e58b0e478e3318672a3c318fc3af47038f461c0a8edcfdd1e1e09f482b51d58942112233ac6630ce9437610490dca27b06ec7e8468d8ce6)) (q (ReplayFast.packedGroup 6 0x19da946d28d0f9d4d3e3bd87ac8f4b1c1c3d2534d8ede174a9a5c2e914f54d262c08670a68f43a434553458b0218643385343865e113a8aad1550ba14b8e32c86530c19048e015802502464b8a0dec27d03794d060958103820604043064743810a036c88846cd8e861b3299fc1d50b86091a99ec0f102214a762af856d07710efe2a5929d0aa10ede1df8565076d0e7e1d9839f0af54cee139821105a14ce639786d6a62f0d64188810f262e0c8299bc03301ae1a821d1c50507460cc299ac5670af20eea999c02b004e0592998c14d01ba016a997c375084217742eb857a86471ad419184fd03911bd61b885970de94cb62c9854c8dcb1d0c37243f186220c821f5c3eb07e11b06190873f0d814cae2a7932980ea12a2993c0ed08414c9603784a8a6470ea4210532181ce107a98fc1190022073a98ec36b06a54c6e2f785fd08954c662af856d07754c5e39f86d8a62b053c254531380f201c420f51598b0245621cdc39b075615ea988c1eb006e011409a91a2a61f08041bb865d0aa14c36217843b0c194c2e1ea80c68deb141419846bf820a183202cc0f1021d015e0f781d680a7015c0298059037a1bd436b86bf26130434005809ea60f119409553058cba0ad2981c0f302ce043a980c3d108de0d3297fc087014d4bf6049815ea5f71bd436b52f980fe02cc05086b90d894bde08692cf02354bd63238696a5e701fc05a52f1810a036c06245e9a19e43dc2f452ef8f021cdc3e885e8a5db45448d2d0e3057943c688392e308ea04948785159a2b219c202dc0412349004e8d1805b0dc21d0c08e801306714bae2d98b66a5d3382c27f52e7810602ca972c6df02314b8e88384788f2718cc8b791630f251efe1b287bea5c31d3c3e752dfa1d2136296ec2e925b7163c33b52d98e2219da96bc0e301554b560a0812ca5a7037406452d1821a4b3e36886dca59b021c0af524381b602aa905d20b248634bc4eb82eb18720bfc83a92cb97c60b8c572520b9a5a05dc90552c98b664542921d28124850a0e38e828299470fdc651524382ee490a963c20d220a17fc16952c58c2219d2961c2cd059e17fc2b78696a583083416952bfa3464afa69bcbef1a6e06ec576468f8c561a3a95fc76d09194af62c68676a57703fc0944c5b98d20fdc62d52b98ade0b4a95bc1b5063e143295ac62b254d1a4e2d98692a5670ddc2a852b18376186c280477985fe1de2940c2eb24fe4a0486d52af85c20b6c4bd52ad83760a0294bc58d252d4aae5de83f717914aa635191e28d4f0b1c306455d815e0dec11c86a70ab94a9e33887110d1d482e9218a611872482c69782ff2141482e530920b05f61a6c5b6520ba54a34ac3188be315ca09b415090e50f821c8c86982950b8a482a8cec4950c42108c3218eed08f21834159919ca4fb1a6486985ff24f94a9631f8698a2f70bec8bd52a3810a00c2950c5c70d394a7e2c78670a53b1904293529b8b662e0a920c6192481490e2709242a417470c69181cb039a2db42e39105041a17fc127824724160b4a921d24314c14a6609f8126a48734b49218c391a5e0bfc3bc87cd0d46275c9488be2a52f163c55f5295a2c620aa8dec63b039a20ac8de8294a527084c167529185ce186433a5243a4862982947c1cd20294a2e30891fea48730e42598d2d13ae490c9458c7b02c20bc40aa8faca51734ac30891c31a4618b494582d50cea2f8c3e082a1251b1d3c327528b93ae2fdc5b682fb17c60b9c83a5289828a04b2943c0e307714a160f981dca50701c403a81a2a487470c335863f0c421a5c2b485c509923bb4211849505660ac4921921d06d6152a940c55f0ace1e8a93fc5ef0bee1a5c93ec56f05952fde2e3820d0f452bd65fb82e705c62bd25fbcbf705d22a4a93dc14d034601c415a52798896112493bc627066149d6211844aa4e7115485a527180de108215fc155057d49be0a081268583081c160526d8b9215ea935c44f029e0dbc25452698b560ba43d752678f7a135a932c7cd0d4619c2931c5870c2e19c2930c2c702c1032e04780caa4bf08441099174a4bb0224888525b829a01ea92cc6ed02e1495e92984d6a4ab19142df869ca4a71dcc3b886a3219e19c42a9868aa0cb419422a8f5ca4a31c448f1524f835a0702906c3150699136e8ff83f709b512be257920ca49b07d42a8524b8846111a924c1f503ad491e8f98331089a49160a4921aa487183423d81012465490617391e2a47f0c8439f805aa47b1664311867ea4771ea432687ab8e9a1eaa91cc08d018548de31084a50cbd48d635187aca467050c0935231805a0d3a917c3f7218148b60d09100a45708042a552298c26193a913c24b049a082c0ed46ad8e2e1ab2912c1490229488e10682caa44306ec3c6521f811a032a90ec4f5065e113490dc0fd02294866356871704b5485e7b38455213548562c791e2a4271a7c3625211823a1b6c350449d8c8601d424e91430cbd4626202837d0b3612ac8c4520f8b364622906c59d0cfd482e04691aca41302340625207880a0df41f452058c7e1a72901c26104be01ea900c5c721a547fe2c68670a3fb191c882454987ee15228fdc2eb220547e62cc913ea3ef167486d51918b8a46428fac485218d47ce2ce84b10cfd47c607581a2a3df117425451ed8d4a13528ecc5c509761a728e9c1ed226947060fb81c8a357) (ReplayFast.packedGroup 6 0x474602691d0845704e4115542981a650a29f3c0d327cd147e0fa851ea7b704dc9ed546783124f6297cc0cf25f14cc6100933087e30d741f85459826e4cf20dec1eb037948a63169228a82f0daca3343a386ea0e8a9fdc36b28b14fa60a793faa60b080498253d786e24fa29d9c1f5282d4e7e2bf939e8327064c9eb47a98b5a1ea2980c36726014bce06792f2a52f160494b47998c661e623cac1330f291c4e068825b27661c4a6b7c0431add4de62ce9378a41b0d9490643cb86ce0f2a20bc563082d44de0d49136a2670d9489954778b920304127473b85e61cec8a05475840e0bcc15e54738c8a4e8a932d2652725155e92893928aa718fc34a41fd8aa6155c976416383fa058aa38c1ff0aa151be07380aa80270d9c1e88352800b012422a8013000a000c370811ca8db011409b86aea8d7083c1218090a8d312ac26654678a460d3aa32c0e107b2064c90454638aca0fbaa30c5c907d9517e09e86ae801300e43a086af00120c82a2ec0e523c94bfe2b7857907e5044e13e81129ba3039c1d492fe812b07fc6e84093812a024c2bd545b81d61082a2cc51d07a60d3aa2bc45d0991015e0d48056a8ab0f64a29c0e1083551462dd837d289f165c2bd51d182824742a26c6470ebd08f611e80df0f61512e2fa85fd0cbd51261b3834ea27f165489f541fa5ce03d4a0f53258d861b6c059800b023109360399324848b09342b78244a88f18649c747a38b8e083412583090f4551163e18d650a0545360a0914ca88710748cd544181ba4822a1fc26308a150f607191e4a877165c0ff85e100b60ed2a1cc611271d50de88883b6a79b03c49e6405982660162a1ac46f0251123e8d1876d091d0aae15593d302311afe08386bea86301fca1854338a8e439e2cd90e6a863033c050542f834e073aa16c03906be468aa15c36900f550a604193e6a84f03749fc542582fa4f9aa11c18d034550861f1818f25e11b96372833ca83f43ac08c541d829e4f7228fc51f03b216f42a7541b8a1e076aa0cc02522214c160a89304a82f148c0ed540d82ce5032a0ac36b06a1504e0719110a823171c8e193ab048d503e06b838d0141503604080a0a817080403d54098232501e15693d38e5e1b8a9e6c13327a64f32a02c56507e54aee0c292baa80701fc06780b2a8030da41a653ff83f644529fec5c521a54fee1b984ed09514fe600c802100f54fde0d68276a7eb005c00f807aa6734ce408953f380de01cc21184a8862f0c5c19853f1822a188407e53ef8c8619041a853ed80920c4491f53eb8112022c2bd53e98a120cc28f9c235016107be0f791f2a7cf0f0c05953e582f208c405852e782f24b9a9e5c03527954f8e01a813b06c64f2a9f0c4ad26a94f7e211847ea7bb00ec071807aa3230d641888339097f0c8435a874a87cb12fc8c843dd87ba0f942bd423d847a09042bd53db88aa046a115c0f304fa0432111c2230aae08aa9ecc4e103454f5e1f19208a7ab108c24a862108994f4e967810e800b1d148d18005067143fe1b283e32419374607690fe9b3f00e41b091a29aeb020c058479393ce1e4c4f04d719ae2367c6e8827f1ae94f4613d813902194f3e09993cd81e204629e5d1a30daa043a6d0c0db010a030a6b4c0d901a235a26bbc4b1066135c66d08d7704f235c26d0c27b04fa3682984c6af0d561aec3689308a793007c02f80a6a77b0da49de53538afe4d4a9e3c6ed0e711ede08d87b709154f1606791a2a33f04fc8cf53b38d8602c26eac4f509f64eca38cd0f70e31374e6ea8dd3071a355a9e1c5fb0c0e13dc27c847b08f20f441a753c189ee13ec0ed53bf89ea13ec0e353bd89ee13e422e83508fbb1f743ef807aa7770e849dcc36d06614ede1b680e7074a10829dac1db048d4c8e0739322a76707e40e24d8d9bea382422a8d8ca76301dc03a854aa75f0dd42f080ed083d4eb62d2862b22a111ce1b584729adf01146b78e9e8d631ac4245511b8abe159c1254d6f8092011c7698eb30a46011c75980491da635bc6b693ad03b600ac0d893af08d6446c09553af80923b4c9d686210c4e0dac2a65307828a4c1a9d6c04703ea3aca8cfc0f7022911ce0fa919e88d711ac239860ca23701dc03a911aa75707cc0ed53a981ee04fc09551f383520702728c62523e538e672882931c712c2630c861716114e9e139821105954e960a38114a74749242934fd983f614327e1c40107f62cea79bcfd91f860a4c79b53a1829644829cfc61309fd40de31f86969fb739b47ed821b206d4a1e0759286a73b038c1dd539b8c564d1e9a384d6a733037491c45df8bbe176c2bd5397809a012c0cb53958a8a01ea9c9c63722a14e4622683af08954e3e928868a8f5313cc3d4538d8c3a1a0223ec5c5098a11f29c5d2350c994e263238698a477169c279923aa70f050c09653858e9a1eea9c1c7c327031dbc2e8537f8696192423a537d87ea17429bdc62521b54de62588684a6ef021c167512589ee44929bac3371ee54dce31091f2a6e31eec86791aea1cf189c873536f8c9a1eac28a536da2a2156415e536b8c9e4da63a7879ea6cf12ec6dd536583f607229b1c447089217f421392250cbd4d86212935f86e20cc29aec31f071d4d6e2d293598b0610042e85357840e0af29a9c5a50c564d4a9aac6250d054d4e8aa9150a6a3160433b534da69a1f429a5c5812696))) (q (q (ReplayFast.packedGroup 6 0x445403d804b07d5491e2ff9246a69f01c42a847838b164ac40dd8782a453162c958934f245155be16c82dd1529547e138951f1c0955b61788a1aaad70dd4a2a46958bde1a52a40c5b9290212baab4c8530991559e20885e2a877165ca1d85e28f93163c3e45565835e077aab1c5c723714f1e2cc94c8a36746cc26a473585e21cd2866c155057e4f1c86655618ce6437aaafc0c121f1557632384b70d310afe13882f1057d55262d3954787f61742aa2c5a30ba154e61778b0e8f230dec3c854d58c8e5352702c2711c094bde07892f6aa5f082415e54dd8c925512a3cc31506614d361fb8419212d0a8e31e934d054654e29d6c5bb07d94e7e1b9824d08354d6620085830ba94d4e2d285d0997b0fec65e47b7826e1eda9a6d54905c2254c16f9548919315b41de47358c2609c415081bb26ae0b5ca978734854b1854a3c42a385e60a949d687d10ede1694a6e93e126f20a8c4e8935913490a8e17982a5275a1f446b294dd26f24d34aae954726a64e7c200803911920a8aaaed4dd2205551e17982a5275a1f34870952515c14d3617982a5275a1f34870952529ba4ade9f08ade8bdb4adc86f42a5a9ba189434089d715ca551ca9242a385e64eb43e88d650f9e18c4138866709e2184c9a6928d26a64e7c2f680d9054a0a8c2018313247d556e309864caab310045d8555786de113aaaac31f089d554eaa98a9305b2255aaa9c2d705ba25eaaa8c6250d01553e899847aaa9b11e43249132aa9744cc22655498c621844a98537f89224dfaa6ec2d529ba1854aa454dd85aa0bcc138863129ba1d3ca3c9549951e51d4aa3d1bf0faa18f2aa2c34b08fd550e1fd84d4aa8316c45e45259840e4962a99c5b122a154c613882f303fa478ca989532a4b3169439d4739a4b21ce2586c2d9161954fe038806f056954f62b793a2aa770b7457455398f9a4384574952513b554de1298950aa6b0b8c1028253044d526610482dd013a094c15e8673293154ce0fe9250aa631eec2ac90f722811c260e687088f930b7c3e445578b4a155aa97c71d0501157617d84f30ab954b60378268aa570d1418e55298b4a16c466e5527829a068a141c2830f81549616e9474aa4717bc3af5521840e1ceaa8fc1cd0e6a1c8c14a551d8b2a098c2de85e3017654641ba80c1083502ee03880bb244d546e081812e8ecb52543b25519848a07d4913551786ea106aa7ac20929e915760e6855ca95b199c103837b295954560fa81dcaa27073428b551185424172a87c62b233554362d2915eaa17162c359550984c6214aa83c57f04a64ac4380c7011f011c7e0dd92b10e3e0a1a38cc26f040e06ec1618719050d541616c82dd1521540e1319196aa03539c74352ed85ee16cc10492eca9ff16142c18abaa9fb03042e4918b29f715e412546858b2a1a12a7cc2c329ef43dc3be54f58b6a0dec3c754f38d2e1a642e284c8a9e30dec86a54ef8b1e50e2a76c0d5243114662d58518a5930bdc96454eb81ba0312a74cbb717de0fe45e254e7a8de52a42f154e58c8e1832734c5950cfd1f2610387c89bb7433c37e413f9bb6531c7344129827e04a2a71c5b324a153860608244a9bf1d3ca5d54dd8e6a1f3c9b6518d8b7a4632051c07f019e028aa6dc36b08ed53662fa847ea9af11e423b8429069d53562618698a9a70b242bd54af8b2e101ca5754d1880e533e1be83b8a5a303c409992d09b2313146c854cda9464e8a34ec6470b8e1a723bbc76f0eed532e2cc850c8d3b130c34e54c9808200fc28647b181ba1ec23e3c7210f8d11ae028910708d60422a63d3eb015153160aa89dca987187ca4b54c1809e014429354bf839e1be437054bd839a1dfa28bc5a30c5a145a904d20904954b469688118a97718b432740158df600528e7c02d005e473aa5cc7b323761ea2a5bc4f30b5a1e02194c02f0652525aa5ac5a729611e963d285d4a9671cf437154b187f2174277dc37d1df552be1be83ba844f02742c88226a95b16443c04f8d839a1eaa77dc40507dd0ec677d8f8d02ce396a1cec39d076215eaa55d3eb014d52a607280aaa94f157c2b683b4a94b0dc42a851658b52174a7cac02922c93c0e9f591ea9cc33c0c7ca81671cc1528e02883490061528607391e48e9b1d343cd549f848e09142e49208a35b091c8d6824ea93b09cca4182d2a9373f642a747ab8c5a168c28b87ab0c9d52662c28226a92f14347ec81c0a92b46ec28c518b8b92462aa49c087015152463c7879aa91f073414a8237291b1c3c39254739fc6088473c412981ee04a2280c5870c2e14028dbc03100a251ca206c41308191f268f191b70f91522ea41933aa51b4a349d654898b2a1d7c2f790daa69b16942bf934d2759521e1b5834ca90b478c3888778a907009c015815ea90317bc34b536ba6d6174a9bbc58b0c3651e49a792b09c9302741718e48811302a40449376a8ff4b849d6547d8e0e1f1a928d25122a151ee13782d9057d4d5e13782d726ad51e615086310c9d15762da855ca1e31304878521d8c4e4872932c58124c9155e2c08556800b0d7400253ed86b24fb2155c135055548ee31c923aa36301448d847b98b061ee239dc6370e75507e0bc941ea84b034ca1254398c5650e29f2c08327c9048e0348122a53303dc94c532b86ee4caa24ec07709391c262d48708a8eb09c4a3a54738b7e51ca089c1390225) (ReplayFast.packedGroup 6 0x181c2f9832d089658e60a393f9022958de1d780aa9b0f13d427c836d1b0d29be5378e12ac5337fc1e18df4a5d3185c97452bb82824aea043c04d01fe021a537d6291be2181c2f98a6f2776112cb0cc4e30312581e075914d829e068a537d629015a37c42b486070ae613d427b84fb09f217cc0c4914d22660d943df93bd066212d49c881612506581c18383092c32071412595f32be2580c537514d831202b42b4857107da4534b17563589c21394225562f831217ec30384f509f217ccb1783312c6a11ec22584e1099158d62b88561086a13940a783bb2c67038c0d1563181d217ec2f981ff1b4a376403081a30616568ab17c6070be601cc03b836f28ce112aafcc60709ea13e42f983712bf158b694c847aac57051c0c491f0ac5337c42218e0eac4f06140d156258bf6181c026805108f521961498864a547012c9515623860e3622b10c2330e25587e2b0961e8e5b44441dc46f9826a0a3c0e782ad0df21cb20cac5fb0c0e1334263819508f5587e2f9867eac3b039c1d480aaaa3f13dc27c951eac3703740d156198ad215cc27b84fb27824a0c0c3824b03bd021e27d84f90076021aaf2c2010cba57920e7c1e7051e073ab0ac5690ae6583e025804f049d35266a48dd7187e37b414584f709f65854b0756178ba6455ca8556159a9258262b4857309ea13dcb09824704c657a62a385fb09ea13dc2f995e8a397582402785690ae6472cb04c6092c115316a628a66ac2713dc27d961183ea076ab02c5692c09583e0ef8db8ac0736e4b018deca77713d427c93baa88b161c30b944524c5583627b84fb2755582e22a848eac134b048b0c15902b64582b03c5730c120b2aa9cd539175d58162b98246ac0708bc6e655f7840217ec27a84f70be648ac6ec95f69a934efc2b9860909ea15842f9830721b60b2c6ee8d491b55477603b82b4992332448ee8af89923580c64882e91341580e16f82dd13e953de95894f726ad580607295ffa7ea4442afec3771b4b07fc8d24da39b4a35441c68da2abf715c427a856109f235dc1dd83309a9357ec6a48bfaabf7477417282df175d57e69c88330abef15a42b085e2abeb4e143d44d898bf617cc32f4d87874a0cc26a4cd4903762be26a7cd4f1b120e346c355f39b56373410d8d62abe336ac6eb827d1af545a60fa9168abdf13d427b95ed80e601c42a555eb88022bc2ae1c4f709f2570aaf4c65f06ee46aaaf3c3770a95541e1029506abcb0dd48d255e39fe2414c10d8e8c8a3346bc8b18518abc31b7c08f470b8312432237fc6ff0e15577e8258feb04363a0aa31c55f28c5577640582e3112d576e0709518abb3152433087a8abaf1634308938323fd4e562a19394a80b157ca0255d5a17a3b641e190b4aba7430485c83c31db947b61fd90c0a34f16ec028804b06fa469a792ce831f6e059c79247b5a3da1ed2aafc5b12b25462e8c5951f2abd4ffe25d92008f8f0b9ca85472985ce4a443e382868de700fc9ff41bf805a0d32008c139055e1ca436886f3022200440df552b809a014423f548da53211e2a15c4551efd1ce6028942a8e570df4193952a85830b7404e8739058108e614d948d04711bbe0f6872a83031bbc0c042c185ba0b02ae8c68d0fa1573e17593e0ab9b44cc23b4db789f6077c6db42378b5e08da2f3c2df040e0bdc2d985e6ab9702747365239818648e494947a58b0616a412987a5044d57262d3878b8eb21e2aa8fc36706a144ee31c913a8c7718eca8f43978f7619da1c8c3970aaa0e428d2c4f709ea1532346cd652561179e34695c90bce4692ae4d1510bca1a32a85c58123c54db631b936c8f1713c433382072a150c662938319290d08de1778e05039a1e2c11b55c784e60844169513b8b5a44ea3c8c58d2481021e04380308b13455caa443c789e216243c883c6a6df18bc19b85ad26dd449e3179126ab8b16dc9d155c386d60d3aa7ac66729e957060aa82c2a5d3161c9749262ab7f4fac8885441830e5102adec25322b156ee17f8b12a8ff18aca3f55b985463072aadcc1f0546318aa3fd47f2ab556de8679172a4a30bf492855b58b760fa2970d2e118fd4bbe04e8e8aa5c30a8c61e5035860228da49ac30105fa24d2551c2dd1545402e35192629d8718aca8792e12ab52cd681a8ec30462402a591cb2305e62cd23b2c6650b620dec97744578eca115aad9c2f3187556c62d28690aa6318dca9855af868a11faad6c2fd180956ae8dd8514ab53160428b93850ce1569e25e8698ab4b169c2d48b56ab471284ad0c6210cbd567ea878401083956761f4959b86d20d42accc31f088d565e08b8f7ca8170dd4a054dbb898a36eaacac3fb0b0213543de8670a37316e48dc55938c561a2aac8c6a30ced563e98c843525395636211849508f1562e1f483ed0182132a98fc1f1035e08ec0eb43c98ec20f2237bc6df0dee4c7aac4c07f0161561e09681270c86040aac2c1472241560e13a82d2ab031b540884755813a16443aa557f86fa101c1da557d804a01bc08a557b85c61e0aabcc48509b555de2cb92c10c1247148c65575841a4492936c20d24d914062808e0b24c5559e2cb9566884b11242128330aae703c49e5518d8cda4632194c59b06515276108949ca84b020ca1253e581a24f92091c061024554ce31a95328a3318cc28c54d18b2e5342958c58b25614cc60259330aae3)) (q (ReplayFast.packedGroup 6 0x17c0719170837315cc30484f7078244ccb14818905a6021c30385fb031a11ec05680410c0217cc091917100ca018c40287eb2c2a1fd43ee87e7066e0bbc6f04123abf2021e27b83c1226658a427a84e5010e1b14b1f408789ca10d42b8856109ea13e41b783310776021c071814f0bf615a42b986090ebe58fc1698d49092a50ec3f5880905461f9a043c4f72266021cb1740559be2015430393bb0be6112c091836d01d60f04276841f1b0e06e42a941c582664bda0dcc06301d60f0430385f3089613b420f85fb0ebe58546a495e5038a0c248d293bf092a58fc6b08dc91b5206e410d882e838b585403185730c1213d42b084fb0be61a1c16588b1038a35c443088351132223c2c582df0e611ade6b887e28aa7173430385f30896053c05680410bf61824300807b22e207848e48da702ee06240dc8d611b92104603f871282470db407583c109da107c0a78d872776589c02684f509f20cc41c483c1015a010480481231ac250c435b86c30dce10440928da68823033c03f83c1024602b4026900901de053c25485531a9204b40bb95891b3637ac17b8156837302b42b4857309ee092c6e482311b6d048e0c68d7c80ab37c46c384f7078244cc0568041028e015402680f70822402202acdf1087a13d427c836d06620e246c380eb09ee0f0489985fb0c0e11ec02a86bb2862048c6b040559be210f427b83c122660db46c38041037237d46b080551c1106e621e84f72266181c2fd847b06da03ac091c4e7083e1d7c263411389ce58aa02ac0cf00661dac0a380eb008602b42b4857306ba0154a368d8b1b0a37548918d7f1b0235e410082491b0601ec10d8231105d015602a81e106ba13d427b854d0c96590424640b590d202d46f884f509f206e41b693bb01d6361c19883890246356c97c81770225048e27a84f906da0cc427b9133080e10143df8d8701d64eec0568da7024606149e186c5892a151a0dcc0ad1be201042b4857109ea13dc1b881b900a244cc3df83ef096a1304941854d2bee3bb20dcc0ad0ad215c427a83ed136a15c42b480ad07da13d46f88371008217ec27b87f303721534afb8f231be20dc43f993dd2bf626f20dcc0ad0ad215cc0ff81f51b8236cc124823112c5027e35e809e816b21a46f881b90169104695d80eb0bf6181c21e847509ce589a05bc1332ae502d61998371016a033c06886c51b0e35e46aa40b589ea13e41b8833107120ccc05a86bb0d8e50c436293bb01d6361c6bc84111aaa1b2c05b81771b4d1b2e116823122d2354a362c4f509f20dc419880ad0ad215c436540b589ea13e41b8833107120ccc05685690ae202d40bb92f90d8a1b2e1f68d5d075e43c43f993dd03fe07d45378dc3046236d2362cd871ac502d627c84f506e20cc419980ad1ae6367405a807f14de4eec07581138822369a05ac0ad066636746b984f509f20dc41988389008602d436586c50e2e1ae40508a6f1b0e355408985cd04b6584c0f28d5282271b4c27a837109ee152c91581e103f6355c6a880370226362c6a6843d1abd369e87881a2882317ec27a84f70be6104427685472456197a537c4f509f20dc419885690ae215cc1f68d5d075e1fcc878896314de4f726cec371008258c26b9c371008208b48b48d731b6a08c4b188dc29ae70dc46b98d7989ea13dc6bc4d739ae608b48b48daf046636c26b9c6d3046208d46b985e11b7d362e1ae945e9ae713d41b885fb09ee17cc2a58547245646ac0fd8dbd1b3a044c6b9843d0cbd35e62f091aa937b4ba44de41b99be258dc6f888690ae20ccc2b480ad07ea0fb42fd81b91af210d46c5818909c21a5c2664d8b8bf6181c23a92bb1b1a26ba6bcc4f50ae2158427c83bb26bd06e62b883330ad202b41fa83ed1be21fcc02085612012362c0dc83bb1b3106e66f883330ae215a405683f507da1fcc02090091b1617ec30385f30c1218048b8894f01de034c02184350372357c704814109ea13ec0c6963b09c24a0c07481c51b8a086c6d341b98282253c27a84fb03720634b1d84e1250603a40e295f28373253c27a89b509f635e49f181e1037207146d44d8b866617ec303843d01ee11ec4d784431c0e11546c54d998c0e13d427c85f306620dbc2254d7d88c21322537c1f5049121a65378df12c8a383c2218df1015a383c6be88691b3215c49dd856907da17ecb2384e12c79591e6bc81671ac136662b893bb0ad235f41f684350bf6181c27a84f908ea11ec0c684e123060cc4a348d978bf636562b486969afb4eec02085690ae2181c30484f700a244cc3df900907de110c237810890d337c470793bb1b2e10d46cc80ad008217ec2b485710c0e182430084f509f217cc1f68d950786110cb2383312c9211ec8b888691af9592625585711be24eec2b483ed086a01042fd8607009a4024b248475024a1a5ca3456499b36063426456479be201042fd86070c1218042f9806500e601dc8b88d9b2c771384a1150f189ea13e403b807500de053cb1d8330824715cc2b88097008217ec30386090c0213d42b084f709f613e42f9805106ca1efc80483310776101420483d10246068c09290f1087a45c2091c14f024559166f8963781c658dc70756438b564e3ab20c4551b1d58fe2fd85692c7b1a5c263512f81c601042fd856909ea158427b83712bf258c40a381a3225e48acad18546ac77) (q (ReplayFast.packedGroup 6 0xd4412a85d30f36433c4124255807a00ec01f804104aa095c10c821d1c9638dc7148e4d06b202de02280b6902316242d2858f042e18840348067007e0104035806d111a14ac286910b0abe159c8da95910f39201e2c485a50b1e18dc17294468c7b209c31e82170d5212b493189048c7b209c45088ed0c7a1f4c3529263120a01a403381a31ca2231c408880721de2362408c2171ca2019c03684210a5e5472403c5c9042e3944463862109b2100447d85950bc60c2486d463d904a162431b82170c7a1de4345919b0b622044403852f117324ac8728894900f085c01d803f26e614bc45d880705d622540dd8e491199210e30b91fe9023210c408883b109a215a413c589114218dc4238217008200f49ea87bb219e2094470919b0b1218dc3dd90cf0f861c0c47391e911be18f43bc868b1176209c2ac914b04a222547c082e3100d2096034806700d601b488585890c6e1a2c8d788250b622372412c5890c7a1de48d788251172238e106947691c314bc10b48918b024e3a327c24b2272091210bc217120a211c48086110c9e4394443464f8b12240431587c10e9e22443274217842e01ac0368623227e1542140c2a104da0a02467c0452421085e4808217108e22849bb88868a0306ec28048bda1ae2296874955e909b098c8a546718696153210bc6710b121994033803b007e0104036884d1a26247c46786270a1a20a42be8d2b0842085c42c484d8b1222944878623105224544898611117a2132452c5890ce2019c01f804100da23cc31186270a1a20a42be8421114a234441f88cd0c2222f694f87bb219e543a452c665007600fc02088a5117a24ac10bc5a508023a0c7f590a91c0217441c58217292122f6315803d0082184494587c10e9e19348938481089a108c47148a590b6215c94585a508024e0a44cc5b1271d19c62c488a50ce22402440c2e5287119c601f90e71ca200ec02094d1117a23cc01f90e71132184433885010f76433caaf88430376220245ec92110b62384aaf87d11aca4ac444b48a5807e01ac03690e70aa120a601f80410c4e164c28645898b12242a411c8bd07791e9e27887a6903f06ec7244589914a16243998d55102e364440f481780d200f4020806d0bde35322c4cd550e66240446c88ed1aa224146ad8817008218442fe803f1aae14342be85930ce2162447d48179ab635444828733114a01a401e804100da113424084a90d3a191c414881710461844aca8d529ab7354448285ef0c4e23b46abc8f311b2498c3e1876f0b0e55243af88fa9aa71d7c41348a5914a01a4269806702ee068a459c4552321229645292c702ee006400b815e914b3554459884d1aa635543998d130c221f244524d539aa635546a889149aab00f40209105240217bc2fe89bd937a13742264d5389a624146a8c73300d200f4020806d0c4a44146a6c5fd0c8e12a42264a6f8c16113a4dec03d008226d62f785fd089d22f61be841e916f22dc31188bc9133161c2c788509123228444382a11201223e4558897054224b23c7c4f10f1e1bf47c04701a5620b5c38046238c464f1a434c89126ad21861b29478906b056413a92c0905f00cc02193c4845706f497d822a84b308c412c47f582fa35d238fc0d3285906e685383c3214502d605a871f0e8651bc1d481b90e2e02d23f5c3a9096506e66e380d11ad502d638f883510c21fd4417803b0c0e15cc30487eb016a042418381b890c3015418f85710ac20ed49218dfb01a635aa3fac8350e3e00ec0668055063e181c2f9844d029e13a40d180b50fea218413283772c0121863fa84f509ee57a241ac71f019a50649d2482f86161fd66b48d6701a6370a3f5c03b09f613e4951471f9ac61fac38f87f501aa033c6b380cd100a051c0d1818f1b91201602a831f0c0e17cc22647f58e2e1fd23f3c5fb0c0e1f9c23d47f58fea358a38fcd6301ae380c3f58d6301aa033c0668373029e1c5c6b3804b0e3e201420f882f272a01ac00b93c12c0a031a417c14f0bf6181c98a847f1013063c0d148058e2e358c06a80cf1ace0f646e447f581ae380a3f5c7eb09d6383a3f5cd6301ae37ec2708dfe8fcf0d9c9e147dd828e068a3b5c14727b11b9637287948e630ae44bf471f87aa13dc27c94488e2f0dd46bc46d386220ce2365d4bf02311b1687593ce8d0f186c38f4601930a0a8c4cb408785ba2e3202ac055010d048e100912c810f37c419881230bf615a43038d6d01ba384c0c7808703460f8c0a0847b0aa71a5c26543319c1e06562708e12824710f421a8d99032a048c2768d6b1b4e063c70641958ae21584075939c816b13ec27c804b010a02d2091c435087a366402085690ae2158427b84fb09f20eec09184e509221efc1f48d6d0096021497880b5816a00c2091c0e3029e13ec27c8d6d0096021401881a3016b181c304818b030e0422043c18f01ba17ec27b9133019244140ca405590d202d427b8df1078244cc2fd85690ae2181c27a856109f20154b148087087a051c221837106620eec0718123284611ecb1e412386e2021c221843d09ee0f0489996290ac215c427a84f906620eec0ce912e810f13dc1e091332c52181c2f98087089613840918d97099906e61658160824713dc1e091332c5202b402085fb0c0e182430085f3031a06242a98123037201848b845538bf6181c30486010be6) (ReplayFast.packedGroup 6 0x21de7be81791db5202e211849510151ab62af856507d909660f286ad04b121b6028804d092a190c23d485f9ee20f0c7ba485d86e20cbc2a6422b834e08aa1efc3e707be15ea42dc16927a12166230928890af0374a1148518286049c09684710205211e02a8d59071a379241fc017220103261e780c9018a107c20d808f0b7a513a41dc01728150ce68c184a8801f1b243a280b3001e0ce241cc57f0b02312a419c13904fa0aa2416c033019e1a823bfc11929660c0a37fc20504a61dfc37f82269053108c3218dac904f01cc038854e8cc3145433083c4902f005ca25820124b5202e310844a9007169c3b794b08ff3079c14787e9855a4f4c08f47d9846608c4808479d9d6e3abc1178ec88f1f109c0af42258b0a08141298224807f09b4150803e8f1b00a401681648d530384985469186c20c82311ca6914660bcc52045df826e046a278c40107f2319204ac20d048d01b600b81ff00f501ae00b809480d3005c0268df880cf1194983802d06a1017614693ce80831c0c3e186768037081416e82270ce6381200bc5df2386005c00d804100d601b42a5854f206e157ca61403d8af20ee201dd235054900769ab81bb21ee1e3200bc03d007601742cb855f0a72188c00b801d00d2019c035806d0a5e40dc43b892f10ba249446984f1125100f601e80410bbe46043af85ef0bfa26f440b463da8fa437a311c017113618f431191c30d2222342c994c88d2301ac03684fd0a9918f600b91e1113513c633182050b5e13c2311c5ef002e1d7c44d45e9a07239741108fd08b13082411b403f8c364ab201dc8871ca21fe431188f3007600fc42388c7037616222efc0171215095e0e6913a837306e4767421f85ba06ecab09356842f0bdc3cb401984e2526200bc5e9043e085c43685b30032216400b825705d620e212bc61d00ce00ec020806d21b639bc83c859d107e0e3484082570841005e00b821f0bd2006442c861d10da085c31e88570afe1a4435485b3007a00ec02082d504fe436c7198f1b0b3a20fc416838d22a9005e00c803d007600fc7778e4f002e3f740b687d8802f087c00c80170fb1006643682170d221aa410f863d040a162c0dd85df00311aa644a825310651a4610b821f00ce00740358269007600fc35488331fa23974110903905d61a4443d46a980ce085c00e806b04d2087c01e803f0d523f4477f827f20720bac42f90408d5321b410b821f0c7a019c00e806b04d200fc89e463d80ce007403582690c4600f401f891d10a222341298fd11dfe18f413e9039060e40c231ec03d0076088413f8e2a8bd301ac10b806d043e188c3258550843f17a410f8217003a019c01f806b04d23f422f4c827042e24ac2f4886c843f209c10b892b10da087c2f4c25310b50e2e0b38f8e843f209c44b882710b617a44138217125621b42d98665003a019c01d804100d608142c281bb04d224848218e5d1b96187c10f863d0f3a23441c590d48bd3209c10b892b10da16cc01e892d0c561aa477f85e9112e185413e936a8d53019c10b801d00d609a22f4c827042e24ac2c2885a843f53242be85d2842f209c4238217112e087c0dd88291241087e10b8827101601a4033803d007600fc7778e4f02ce3e147f794671fe1085e10b884710da209c01d85df043e086c73782eb0bd206ec45b82f71cf117a643685b30d5221ea10fc847042e177c4368205007600fc7278fdd043e0bac00c887b05ee3f8a00cc03f1fba0bac311886d0b66005c40187e905ee17a43c6401785d600ec01f8e4f007a3bbc00c801702ce05947c245df807600fc8ea4379843a393a10bc2170bbe0b541bc938d00d201ac41d82b50f1d20ee01e803f04f209ec777478f807a00fc7eb827f1e0d177e10b886d108e00ec01f887905fa51ca1bcc827042e5774423421790da211c10285cd104e0de42ef8217124214a43c789268fc309bc976478f904e24b431588970b6622ac44782fd04da523a2efc82706f2225c423803f0376177c1848fd08bbf00fc7ee4379aaa221b4311882705d60de444688b704de4bb43158633123e14bc48d43798cca21b42d98847040a0bac01d803f0082162c1bc887f0bbe06ec3c78e4f07163f922efc86d040a16cc3f0887b1076089a1bcc01d0036005c423866510da16cc102859505d6085433488870b1600ec01f804103761e3c7e88dab06f2177c1dc487f90da08142d9887f115a3e0441dc2f70bd21bf2348c86d05ee16cc34887cd21c21e5c44348399076082439d8838905b007445d882c91b3100485d48cda69217948cd48b9880242fa436c01d10d913c6172858d09e206ec46690d921ca1f0c38188b90f0123363a387c121c922ee8b9883891730e2c11448a18c6a4e3a413c8a1003a21b444391730f9a1a8c8728846904b466c408c7112691201e2d282ff24c91aa6a9088788c7b00fc020859b0a19162604e8e4e803b01a4033806b00da18f4450801d0c4623d212bc4ad0d510956128914a842f248429c892a803b01a40208217007a4f54310863d0b12019c01f806b00da007447489210a721434295892b0abe159c2be910b0b4a091c12885d30f36433c8af401d908e18f400e82550f9a085c412852b042e14bc48e4255842e1a8c87288b90a72223200ec58f00d200640208217007a4f54095863d0b12007403685a5100e2044174888d0a56))))) (q (q (q (ReplayFast.packedGroup 6 0x8a40b389e691270b8c55a488b85d65542407c27502b20b3201fd28117d20bac881803e8e43313460d8401188d194657b95eb15850c9615086310ca100fe9408aeb187e00fc30e82eb21b6159c9d382cb0bfe200492482750c161a0c1928029003e1f5c44583711aed0c9617593a7038e1c840dd9281064a013440782e31e6d0c9601f82eb0c3a436c2b382cb04ea182c2ff93a70abe47dc9c68031064a1f5e3eb830c864b0ac49128325111621841df488ba44a1974226480185d6187486d8567059609d430585ff059e4e9c2af888b02b62004123824f009600c43eb87ed244a0c9619284a508992006175861d21b6159c165804f100207d4868480185d614d4400819b107d222e30e90db0ace157c431815f011a092c127825f0fda14d40ed4721a502348201fd2810e42348469989dd05c600fa390d28115d500fe95887850e4200fc61f48898b3a39bca379080910b46b4046824e90fb01dc93848738d5a178a433c5830802551242ac8112a19213eaab844a909712542488d12908b16ac2d2929a906f54e417982fd15f91ee607893d0832703740c946fd89e60cdc3dc46f78b4e0fec37e46c1a81e0e3436046cb8c3a43b2005c1e50dee1b1c058800b001a1b2a418c18d0251200632092230bee0c3429b853512591ff61b383d528a51fde22e84c68eb32df43ac8c488fe32eac55892b119111fb6130883f0fad1f965d582e3133d1f5e30e888f0cbd1dde73b82211fc11d662d993928e5316542f147058c4a11322f6c37508410056023801503c50e4604e87570e0617b41c846fd89aa1ddc2e845038336066403d439584a645921bfc37f063909ae08a802b038108962cd866d0af6084c194803082e700cc01c8e6f210a0ebc83c4041850a1c1416a804102e6240a101c2252b6e1bf20b9c037006a140c0b9858f0fae20c430c883704da1ca20b9c20302e600dc01a826b0c320e548f187c10e3a1f941368286872b00cc01a92410f8a1bb40ba426b8a72224a0b9c033006e00d442788011116439430c87c30f821f14381871d0dda08a41438173040a09aa101c033006e00d42e686770f861f1438186ed072a080c3ac884f1002222c11281730c321ca4135c87302a609ac96042038cee1f1437687c30e0600cc01b8035107a21f43f682290c32080c39447598fe2166c3ac47f1806600dc01a888910961ff430c90e50f861f043e287030e3a1bb41148287040705cc101826b02a60b4a3acc03900aa00dc33b87c30f8a1c0c3b786ed2a921d643eb87f1044a0df447089648eb300cc01a8174808323dc38282d51206010442247558b024b64a86404180821564103820510ce1ccc45f86330f5d01062c78033006e01021cac033006e00e42c686770f861d5c38183950ab608a4425889d10a91c16175937305aa22bc3fb8885108a00dc01c87050eaa2312382c207006e00e43a390d911d6231447890df0e0a1d6444e853911f1227601980391abd220e31084a110d718fc32f481d9c7e3a1c22a8e7c8e5709d41c2471b8f52458c8f442859ac2240c47f8d631ace0a143958908850b23c4484853f0c3e23dc01c805526ce35a446b863f0e66187c250865f103a0a7443588830f521e2444f871b0509220e44e82fb113a220c6b5c26d237935a631f93670cd6126425b94d71be6561a6b3c8ff1ac623c429c88f911ee18cc8cd87cd0d4616046b34285806e00d414e88850c320a12480c2fd1201358e6b08d631205359e3fb924111090a1613682849ac700dc01c94449ac335848fc88f09ac3211401a93e105aa0bac44288af04de1a1a6afc4010721161e6ed91508a07161c8f38e0b006e00e430b8502808301041144d5d82f604d414688f527a6447a6adc0f502f6055a6acc28f25a1355e0ee81df00f200bc1a74017802e472a6aac01722c1354e00b95f69aa3005c9ca4739802e1ce26a6c0172aed312e00b95709813005ca66446b802e11aa5d4c0172945103600b840c9647005c8db4a69802e47420b1c01702c528ce00b925e937b005c883499d802e480a497c017245924b600b8dd89257005c8eb4787802e1e1a494c0172389249e00b91c8870b005c1c24925802e459a490c01722e9247e00b9122923b005c88a4031802e00c203dc01700f5246e3368160920307344804915843a086470d49139cde086c7ee490f96460bf417b8c089217181caaa8054920b19aca724901a276458ca9948fb8c0e17f430185f52a3523d609a811891e706247ca4339829e0ce210fc207043d23b60248d8a8df3079c37c48e98c264dba473c61b2af51a1e2c5868691c319b4936471f80861c7a380c2070e01237e0a0942291bb0504b1d43198ada0c623e3c6190f8d234e30895a88c770bbc31d471985ae1c62086c1330219216e079885a8da70d64369406786d2019a0f1c1e3285d1cae31f95a6885310a439548d18b4a5692463c0cf2b1121b6211886c917701147bf48b7830e4e62456c625248d22ae16e90cc8f07186c3c1489b860245fa38cc61b0e31225e315928c800b04dc002489580724fb2447c01706ee07fc8eb410d81e20432446c0f92351221e4439075220622345d281bb1fc607240fc81f783ee0c32446cba905c62672443d07522064e9c0e38fe328e60864820945d10ff0b3416785f70ace436a43dc2e905ca25f215fc2e1057d21e6030805f0345) (ReplayFast.packedGroup 6 0x15842af91030d06060433480ad0c86125421193f1089a0dc46bb9331245600a4016802f22363022056c61d23ee0c340fb92d721b6157c81b9103030202b441e830d05660ac42af9037099606340c7819b2236235c27f8a0d122a3ad47a58ff3046a0a4c57d4915922a08cc57d8f37043638e257dcb2715f62c745908b172ba25432506c8d7056e283248ac9151d4e086c70f483d907a303ca9383c78182446a056c2b7061a0ac496b855f206e159c263883d2a4e303429a8c0f048e446c0ed80ad28820f1c017835516810f1e263841916860f1c5ff833723da348a607c2b711ae3f6c506ca0d05ba20dc4b74c0d85660ac441f93f927ea30160b29396907b0adc0cd80dd0f06446c46b883d1fb507de88181c9056207da5ffccd917fb0bcc60f43c7878e30741798cca878f0f1c2d885ad1a090f1e3338bfd05e633f465283c715b92ff63338c1118522a741e3c207078d2d0e5a18b7d066e309c1798cfa96fb30841798cde968731041798d3e968341ec15c8fb0962331acaec8c62957f00fc6464abd988e0bc46434abba03e419c7f486f91ee929d62b3855f2c1d28a65148afb06022872514c2fd05fe2822506c2d711ad23ae53982fd152d235e46b88ea921b00e401b80331c9521264248c87188e0bbc5bd484990922cbc17e8c0290930bdc1798b1a8e03440c30e91f7052e2edc62b870119691e9e42487830f4e221e3c18c0d060228a2424c84110022bec53881bb1639210659c8a0d05fe2c4241ec83d10022ce417f8a0c907b2bec53882d716212006179956c8f4f0bf417d8a448f070bdc17782f51471199632094c10a4e0dac41f44ff83ba14d448f43138626100e11b82f318250c4e11b831305fa100c27f461b89ea21a227fcbfd220608dc14b93a7182e071c4c081bb05c63f72189c237052e06041898b2916860bac2c291031626456c5a090cf2441100e1758bfc86270c4c1758c54862708dc14b861d21b6440c2af85670626200462c81bb1fba0b8c4c9431383de072412f8246852f0a545538a99007e0bf44008a74852b2a6417982ef0f0508de11b87cd21c20a549ab8ab8852b08dc3e8829504da2a645fe8d6505d6440c9588c16852b08dc3e891bb0f9e212455d8aa7007e0bac332910315322b8431b861b0f4e0a542ff864124462af44158a74852b00fc54c86370c3a0bac86d857d2206060455f85a50f9e1c8c3e8876f1aca221c14e8297052a2b8441e8abf10824c3c27f85d30ba20c4c0f280d90806426c09b923e910f18743e986a50cbe120426b484998aa0bac44342958c6e0a5211bc849046e228c6594869a47a166430e866910d1228e2e2903690d3197c216843525c6530c0d6850c9093060442486372b623062424c18122a632b211bcca703022ae442482d7040e4d5c87b8869193616144518c9f0e662cec9108253192e14ac64c8237181d228e0c08c9b0b4a54846074869957206044248869030232b465983fb0b4e1ccc59e858526ae1cdc3b7914690932124451803f18a9228e0c088698b6256c48a88637183121260c08c9b18a656c401f478395861ccc53a41818f0621240c088a3271a14bc8f08be917c20b548b787cd21c223e2424ca8f0303228c3c1886929ee254c9c682d511461e0c43494f70b2a14bc42481811dda150c14e8305107e24342de95db2a0506060c088a3227e478426390a0830321a43c1938d114653dc42485950f7a2df477688a30f0621a4a7b818115a12df62a18b7c83032a7c500815528f6045c0c04b7d860a203441f4af784e22e52555c1eb0e192a9607980f11e5d09de016802f04ed24365718a7b0c762a7a484d3f527f20592481d3dd003e504a47cc20726ae45045ca48698a7221a247bc7d5259121a643491e11a4121a62978d1911461e0c570886917bd23c660281cd16611e0e29c8782918b2e941368c008f333f84809905b1eca1be60d386f88f071e0c9c682eb118a09b45d24783a71a0bac2978c7911460b5430e88f711e21e6432f829d11f2240c8de8b8d0f063012481cafd0f062cc247cca97237a29ca3ccc52f11e24e341758c79114618fc640916f0fa235948dd879911f223fc9588a97105629ca47fcafd039a2e3247ccc0510562cc2478c8f726ca1654a8182630b7a08b42a18545271a14bc451864b00821734334951900961d0c070883f1aa204c43be8a6911e21ff4a2a8fe1211a40fc82d8e77117642640f580d506ba486247bc8ff04c64e3417588b10a5e31e44518595092a129c47c8d51101a45bc3e88d65237623dc3d48aab18de4ac45d148ffa71a0bac4588543094e249c9c682eb1162129c6a884950a5e31e4451859511f245bc40687d11aca46ec47b87a917fe20ac59548f9a71a0bac329875f190123de5548ba12562319a478c5430b7a098ca8195192a1210540258d51107e58240cc80c8918b4e341758c009147228c46248eb954a0bbc54148d785ee0bcc53848a391ae23ac17982f911461ef451848eb91ae4e3417588b118020bfc3de8a3e91af47849c682eb190239448f08cb313ba243461f88ab0f7a299a462d1e115d64e3417588bf955a0bcc54f48af8ace0b3a44fc7d30d4a43ba44ec2d90fc11ef60cc819b1aa11e1617587d68efb06840cf8d508e0f13643de8676858734e401f8c8715e2081c13782d70b1606ec95886870efa1e1487b87070586)) (q (ReplayFast.packedGroup 6 0x31667838f191dd63bd47938e931dca0a2c09e941e98a70a3ca0f48a38996228c26440b782ce02da626c64b060e30a2606cc09181a4b52624ca5b188331d40aa89d0981b06340328c17063e01547288c0905d6060430e8669181a31248cf8c4098934d7c9b0802d169e04ac32093b09883192c27e8c29a0e23fc4796801183d609f40084c178a124d92543c41912f630a460b8b9f122a43ec5434c29977e464c54a4c17982e2e5460cc2f30c6e45443e690e12a4a2a3a60bc5a52a8125ee16a896f12f625c44be9259128d30567448fbb02ce3ca20b2c237151205945cf4c0f951e1f8453d4c0d856619549a04c0980ca0c1c7764bb1892a108c321919f27e256345bec47b0982570a5a7c31f26be01548e742c182aa0b025a0c31319652cc61be85c107d92c76104873a82cb05945de46cb8b22134c20c8ce107ee43d42d8837b1bfa43f2341c04f03ea01ea32bc0c1244d15f60cd807a82cb2efc2d29521171d019630e910321b6060432b8683163a4f840328d0d1a3610044e982e3013a2222032cb1d0d061b2c58e868302ca019430e90db0afa00744cc803f231e25944c395d122e52c7695b818115ca195c032861d21b615f42af8401163a40dc5754b1dab622b263e888af8ede4d4a3bbc5a50b6629fa2c3d5350c6e161a365c2e30376440c9b28fdc8d072a3c0c08be30cae187486d93e117ba25dc200809d0d062e9416e88888d07059430e88af21b5195e032861d23ee2ed49f0823682cb4f840b286cb0902019430e90db0abe47dc0c08bdd176a2f8c2008657206e2fa232bc41d2b61059630e86830d9610e48fb949300ca059432b84dd0159195e32b861d23ee524c0328777046d059688181c7004e00ac0d681648eef2b7c4e882e3013a399232bc6cb00ca187486d8561220647dc34186690eee195c21c9493085a18340568abd835a071a32bc77700ca18748fb86830d9610e4a4991030cae02b48e0830c954f2b8463b8c351a360b5c92c47a784de23123bbc7770d12134c3658189092a132a3bbc03f00ca18748fb84d3046e524c86d855f02c2062490289dd15d60b8cae546cba7c21ddc30e86cb21b6159c0c4816125021e9c16549e3846e2ec24d9c2371511269e2d485a70b462d3a496c34b068248aa3bbc61d22061b2c15881c9223a47dca498065015b3c5c8398e7702da3c5c8398fe10eee02b247fd16b1e2d006e5b98d2f19662bac00d8c3e91e72e945478bb5172a2c1400c8be28037094c00d48f1992a333c5e1881f158d22b65bb83f916951b2e0c091030c3a197c32093b12896448445681812206187432f864123560c320b2c6cb02c91fe6263818f0d591fb622a87f88faf10041fb89b88f0b278c4d383f913651c0617e89648ccb2df460a83f91885188e1fc8ac886f3188c17c8abc852b27744cc82f3130d01969f0806483ef138484341d9952a0bfc4fc40ad84fe251a032c0ad0c3a436c2af9103030207fc032854b0c8253044964065815a07dc30e91f725ae0604039807706ae07641bb837506d60dc448680650caa460c14a90571fba4204737907920fa420c0f580d7071a0124188813d247d0a561bc861d21b615943418295030e519ca3090c10302554c30e90db0abe40dc332840107f22df2332c1812aa60adc05682510c3a47dc14b870105ae0b741fd897280cb02b4032830b0fad093e0ed824e852b0ae40fb861d23ee4b5c3328e451f5e3edc110838d052919967ee82b91f090de6056861d21b6159c881818106f229d433282cb0bfe182c13a87ed0f0a489498788ad86e21132332c0ad061602b41bc82610c3a436c53a81f723ee4b5c2af90370aca440c0c087d70c8619048d585ed06d61994ac589148ccb3a0c7f5908120d2088413c8a8686f3060430e91f7015a0de40fb92d721b6157c81b85672206199416585ff115a018c1588784915b060405687e581d209a2332c849078e1f9462f8c8b0cca2ad23f2c8eb09fe06ec7f58fdd0fca0b8c200899289ff56b459843c7906e2e320ecc07303b10de6075932703b301e413440ad8c3a47dc3418181015a03ac27585ec815b02b418682b30562187486d8379224207640cd81870312061488d84ff078d20f6321958c83b30c341598379224202b4158861d21b6159c2b086830cd2561c0b093a7059609d441e84e10342057c04693f50a6a446c0ec83c6907b187486d85670abe40dc18682b3015a0de40b082cb274e1584334958722420ac40d180dd2236075c3d383c79dba414c8148f7f078e3cb23d3d1830c16187486d8561220619a426588f3092a22b21e3c233052603c4099817f0efd0de6056830d056607dc30e91f721b6157c81b85672206060416783c706f24f840d180dd22361e9c7c243c78ace0b3c96b855f206e067441e83c7175e317c6458665903e26821e3c19b033a159c167830d05660ac42af95df122a0f1c27f866518f22a9c3568333235e14643e888ff0d1a23c2553c18f141b3f6c8ea9052922b13c462d8c8289e313c462b83fb18a520f65538ab5156223ac557911b0802063c8604379815a187486d855f206e0de44fe8ab505fe2a5a1bcc61d21b61584334830d0566561c05681f723ee4b5c2af903722061a0c41e81a301ba446c3d38fd106f23f7241ec4e11fb620f450f82e3126d20f60bd8f4f1e76086c71e40ada7c20c34159861d21b6) (ReplayFast.packedGroup 6 0x1d64a4c8b74880701941758c0f1a722fcc64389e7043e2bc2115ce5100ca0bac16a818104562bac3bb8aad14f62c7454f422b82ca019417582d5030208ac1618b2d18f626641c3c20508021e92161c16500ca0bac16a818111f246fc3ea916f2b62348c5f189d70a56087c553422b80ca0bac0c0801b9902006c4ee401d982e09dc40e8e510302007416195ed10d209dc60b822b058718742cc94c30c3600ac2fe8653274a1132115c18104ee20749d8822b03450aae0158114845701947288277103a007496b830903020bac60b861d04561994252854b03ea09140c780c116822a1a115c181276239440328277103a00740b2829725ae0c2417587a705aa042c08a802b2c2209140c780c1150e0c4c3438cba803b0b0c0328309182e09dc40e8e5105d6060430e864b003a512c22386650cfa4e948cf814700565844a6193650456091406e85ed0ca2068a115c277103a39440c0822b01d617b2115c18100ca0bac72882770f4e0b0c30e8c17003a512c223867d0cca4e9401594c311d64d94b088c09005a505401281472242467c32f85fb0c524b5c18482d516521fb43f88845070e53141e090a10556100482c8fdf03d608aa155c799170d08ae82c903b2122403c7b1908b18b60a3c002401d8586394403292d7061206041758277103a1e9c60b864b0ca6129c252861b0a964d9403881e103ea4a0c2f68403003a045432888eb02ee019418481810c9608ac4238401212a41647ef8f11201e3d8c0c4827d154a0a3c15548479812019417582d5030231ec3ccd52f1a5e46fc60d88f684571e640c48b29045610045b6401d9ca209dc032881d0586194c2538c170c364d940c084a50a9607d494180710bda100c18482eb0c960074328c22d048a063c4bd8798803b019430e8277094e194c3348c171ca24b5c161881d0c360604252854b03ea01c42f6928302ee4d94201884727e21afc18487ed108a007446b8d2f0802577a00ecb29045610043288bf91a8e164400e422ba0b23f7c788903b1ce2403c0b3821b0455211603282eb05aa06045d78ab519162ce4a838abe8fdb302403282eb05aa060460d884511d61fb447948eb8302302403282eb15762bec5964847981203bc0c09609108e374c6a78abb15f60a3409a877e8807019496b830918120bac0c0861d0cd204ac0c6818b00ce040c12283eb1a92211c6d18a8715762bec27f81bb11d50b0e728806525ae0c2460b8277103a302417581810c3a19a42018b4f0cca194c25384a50586186c2a5812b00e2040c2f68c0c8ccb512c22642c3903a3944329861b094a152c03885ed250607d4161936525ae192c60c866512bd306660c8c1b8c6e18cc31a8c2a981b58246064b4f9ca2019413b881d0806305c17581810c3a467c0a38115224200ac07d84272c22306c5a785fb2c3e10e432f4b4f903a045421380fb0056187433493f125c618a4223867d29862d3a60dce5100ca4b5c1848c1704ee207460482eb030218743258669045a582497184470cfa530c9b28c49033617b4122818f0cca1e6260bc30700c93036424884696232c4462a4c0796d62db45ac86fd16912bde61b8c39184a1bf460f48c5976a2cf460982ef046d080e63d8b2d1802080c64047a78f4e2bdc4624b4f98320b0e1618bf2965709bc57b4b299f423e941c68e40903b187425684a126c509de728806505d6060430e866900224d7c9b0802d103a09dc25684a12b46112c32093b10229207632a8b4e8c471004311427798de0194728801126be00a4054802f005a0dc418b936110c2303460b831f00aa0bac0c0861d0c9619a413b8b4f25c618a4320854b23564ec403881f5022a108498d9283103a059414b8869048a063c0608c291fe206ec543486982ca21a45398b4506262bfa539c2ef05ee306a434c06505d6301c594481d80ca02a460482eb0302192c434866512f62aec57d8965165629cc04e881c95f7235c57d82f316e52aee55d8c0780ca0bac16a8181078e2ffc6038abf2a0e322a603c4ff05fa541c6034bff91d62ad255dc2ef05ee30fa4bdc22d048a063c0608abb122a0fdc5ff46658c9621241168245031e030455d8a87122a0b0c179866490d3019433e82eb0302192c334895f042a1fc42bd85a110d1257e1168245031e1e623f8c0650cfa0bac16a81810cd208542bd85a111e6257c3f6d1510fa21f346b2876f21c24d6c3f687f092bf257c4b6895d13e2541c4f4495f80363202479c06505d60604479897a82cb019417582d50302059244dc93312fa25cc44d895e98df3944008936100ca0bac30e86690c7e2d3a633c2530b11316639b8c4d09e6343a626d4ad199931262658c491f7d3066424884510d1303e8fc8d1690d3345c8a887d10e0621a44cd8ba719062abca9a8b2e90d345443e690e105aa1fb44bd8c19172d1fb69ab8c0e880701941758bb7196e100c62b4011a47a10d40328e510a5630243df84430a8247e427e8c0d182e0c7c02a83710302313418388690c7e132c26383c103120c2400840df81be01ea008c64b0fda0334055842118b2004406b80d301b2063c70e401198b63f2c008902a98b70354068818f1c41316662c8e3101aa3be262cc0d701b238aa3f6c1770c964b5c0cc819b031e442c62c87ed1fae398c8358f97206241940b3821b12a11fb600881391e7a3f247f387ed1fd9))) (q (q (ReplayFast.packedGroup 6 0x1663ca92cf00b123ae1b48465028b051425448d7807248fa469ca0d045523162ba85630cd212cc21a9286917f19ac26546c186be0c4436046cd8ac215c41dc46bb878650a436686d28143035c35086af0d861aeca0183f701412296452902d03d23f52452c1eb03da3f3244fd00703ca40c2434c19108e9211e0f881d6855304cc146805d27a60aa2422c80f031220ee9498030903b207451582fd141d207618095ba8fe30af45de47ed9a5610041fd8c9c8e57192423d4231a44623849d3872a801708c400547d599b631945a5863b18411e964de847a8f3318fc6dd8697098616fc1a94797a17e3a2c1c690aa8f033aec1e190468eef3a4c1e18f1e8ecb07ac0f68fd08bd317a43b1d1d512251d867838e931dd63b9477a813518a50e2e1c58e5c8eb33a7c0c68edc8e770a8c4f84725864e00c211cc1cd066e08e2387c1cd11a51bfe388929e8d971e7caa446b38c225652343c4b32109195e1788990897712ec9fe4651913e557a00bc01711c1188e2c193808c3b053430dc0eb107517b687b90cf04e20bcc9b645e78b1e179a2dac20705be1cea2add29522e50f26211849308990a6e07c92cc847302bc2da829b04721c942ad83c88b0f04d4078827b022115f61b69326835706ac0e045198ad615d41f645098ae215a41f6433b87865094366833a89ff00d49844403808a4c9405980010d41048e028836b02450c4e28481c285872294aa142bd98720a84695429780ea54b213bc5c92b1508de2e486568457235c5ff41818362076a0b2c981135a0bcc4c940bb85de2642008c01104ee207200cc63f11461a62008c019002230244514019a54a006460480110996428200ccc17057a006200ec21b140500666048011099601941758669003a4d9427b86411e4604b49f88f2d0032006e7bf828d20e1006626581611fe23dfc8388fbf02f609f450e40119ca2302403282eb030200443998019057a08ac05d801b098e059411b8297122a430214bc2f317fa48bc6194237990234bc14a8cd91a42345c87a837b2b910596659806505d60c4c5cf82f3171d02ee0088e5100ca060420c85c90182059432080ba8457006403280110e660bac45f8aea803339440c080191366006c20c90970c462bb41fb8acc8037004439981650c82007200cc0111ca201940c080190b9203040b28641003602ee18492270176080e03c842082cb172403281650a6a53041838f230a6e15f20b2c7330039006e00880190e6603042e48e511812019431486410612092c05d82450af202ac0e581ef2b160ccc00d8fdf1ce2086c81d401b9ca2019417582d50302006c2018165040616942d58d3a840730cc8a890e328e9059628c8c788037059403282eb0302100463d8181058634ba00cc01900221ccc7288c0900ca0bac0c08419212e24542638165057a199c1038de917864d5c39b801b08021f5c697821f0d95006e66f95291899006600887331ca2302403282d503020f0420c8019040e425c26381651bd20fdc2c88765080500660c08e510782106403282eb00310046728806505d6060400d84ff0832004400cc915212d0046008801b0456060472884ff0832019430e8203046e0a5c4f1858712e62e4400c8bc88b0f4d5c39b870f0b0e26dc4dc94bd1305161e137949919a50a5e10382d51676258c5808b51043e4d5c2009093169a1cdc33e8390846f060420c8c09052e161c2f6823715fd17b62d684f3040e199c2c8837b295a1acc39b876326ae152458145878302106414b82070cce161c4b48b830b220dec1fb90f5134e378c87e422ba38608aa14bc2070cce019416a85b5052e161c2c8837b07ee378c3c094f50e6e1d449ab8e0521ea25ba2c3c06505aa060411b8b8f177a2eec92c91c3177d0a5e604806505aa06041048237171e319c5de420989e616d410386670b220deca5686b30e6e1d8c9ab8e050a922e4a101c6670302394400d80111812019416a89b304062a3c14b837b14f608243cb87370ec252dc2a4858315ad0a5e27f829714ed13fe00d80111b7608aa14bca9f00ca0b5400d8e511366080c54787970e6e46ec41542038406006c008822b238636ec565420380360044728818107824d3200dc0111ca2302403282eb00360a5c55688d7238636ec10184ff2bb229f41778aa089ff29e41778a9c840729dc1778a9a8037006c0088e51181201941758203238636ec5888c788407006c15e806505d60b540c08845078e13fc0dd8202857b14ac00e401b9ca2302403282eb03020af46dd801b15f614ac2c3401b85ee006a2c3c2bd1b76007215ece51040e302403282eb0302231415e852b2386006c17b8afa857b199c60382ef15ed004603282eb002231d45b382ef18650046728801108062b7c6dd91c300ca0bac16a81810c3a0af4102858718f2266c6018c8318ae073437f44039ca2100c65b45878cce30240c09037238616842c38bb7178a2fb45f786fd17a5161e11b8c5926ad0af65bd8b2f160e259c59f90371b76081c9ab821f115a157c39b839116e900463448e5102ca08ac201806505d606040088b2f13362e9c6018c83155e16a42c340119ca20594115840316562b7c03282d5040e0af48df87d50022259c4c486372591004603282d5040e0af48df87d50e6e1c0c0c090df036a004469b85ed293206ec58340118c3a1664008850c8bdb) (ReplayFast.packedGroup 6 0x2d32386c0350e1915fe2bf858515c1179e51389f9144a287c2f38a089847203c08a4c219d1e388c0b38ea0965f009c8884839a4ba0b3a00ac839087200524d1c3772936151a00ac015219120e62e689a3002a495441c92d7165d138e271875897fb034c06c8eba8eb32b2c3ac4bc58ad24c3421b8064965f00549fe8bc5165e053c0748bfd09d2068a5fec015178a1a642fe92550bde268c2e6884f20012f1600a925506a6480459789a30b9a4fa4969833909d2127c58e85cd24aa153c0fa92012ba61e748288e8b1fde086c53b45058a0a151a5a8c37318512d0606a80d720952c465888698965f268c0a7819d13c52c6ead38b11a1a617fc95c4aab83d6079c7e44aa79f7a3cac0b38e8a93470054952450da49e14324b4c1ab0af5230e430831707d9005627288c3002a0ce2461c4a1118524e606b80d901a6387248bc15b119309cc01840158312005211cc2fb0471230e00a8189003120e61bb854f03f650ca3ecd1c3154d1e663eb86f8802b139400a4727826604e47ae45d386fa5182278c765113d13762f48930855b059c0b48e6e802b0054a79863f067101b62fd839f16a1005600a8c3680cb157c46440158c7e441425284c500ca17343cc8697031a063c00a80410cba0c340ff8268808315b42af80eb01c601b200ac63f0d2e16fc2d0856d0abe25a488284a7094a192c0bb8e510902173416a8c23060e137420f8683061213c41dc80412bfe07842a081fb0ba62b2c41c87d911860ab482c8ebd20be3e4c8308fd30466020c07a8311034e0052156c135055a1c9c36d93cf023203d477448c39df22cbc81582a920751f6675690191fee3f1c80b90030fb23bca41cc9691e9a3dac7b78ee31eae3a6c79c87d986b203445554759a09640848348f770fb23b522e9c17711621d643eb8839168219dc3e187c50ede1a942e984d7163608bc78e475992d21d645888f5d1dca1be4069870c91633f2477a9015200e3d1c2a5c27d055113c62e68435065e152c0fd84f08017034400547d981a204d400547d785260a3c82e46f99ece3d1c1458f5c89e31e747f7906f204e1be47be44ddabda0cbc943406d97fa4a1a032c06d09ba30dc03684dd0fb2019425944e39daa3edc0bc8f7680db139403685cd09c61f6419c84c52586427c8428fbd217e0ae4278406d89421294253806d0fb21734629932701d20c2c550903711be17143eb48779272162643b8fbc80db129c25284a10fb24d543ec806d0346038c8428fbd02d63a2a036c7330b9a36ec0cd841923864b0c6298251184201b45e288b11346230c48b88ad05c216244534c538cba0c3249cc939117224fa626c43f16e931260a589e2986f053c4f144e386e6138c614c87d09511f6627287d90b9a470c99547d98fb210e43ec863f0cd6052c70793f09847052c31f866b0d2e15a49f84c2181ca4f240364c1983f6493a3ecc7d90c7e1284a794a03965e280a5dfc53700f51f660cd84a7094a1a0c32e80ab0c7e44146dd84a1002212cc0c785cd0832063418487d7183222b43cec7d90f3a2efc81e4c199e4239fc0b38fb497072e0c21b842d086a1b343064b8392162e0a57bd25d073d0e16a41886302be0e1457b4777858a084c1088776982f0df49074c0f826a2eea01ec56700793036125911b00790e061c08096818b439c062920e863304e444a4151973e0542062c1ef0631023e04780c49817094c4a44c0993f6094c5054c078ac215c41da4bff8ac215c41de4bfd886a4c625fcc9250e4a2ce241dd3a7101e20ea5e9c21300612f167da907f02d639fa5dfc2351ff12ef631786310c5a30aa5ddc28f001525a60228968928700bc0ed415182a20ad249bc93712660b6c4a14bb785b20b9c6054b9f80f24ca206fc1ff01bd1f663ec879c971f4ef428449a3918624423ebc7851596261a053d437014d1e162e687850fae0fec4d1435386d20d4a5c1d30d076d2dd60a5921a96a30e744da408f804e023c9da4b139626100458d4b4f87f62e5a5a6c27500612d0662283fb18452cfe7a9905505263ffa59dc02b03bd1fb63f68d12967300c4490831c965f3be4815827d1f952cae2c0938316531864a854b2380f2072258ec377234100e601a8039006638ba4b4c04912d12c461ad835f1ed12c062e694e907f6556257fc035006e00cc7144afb851a09f45424af7811a0fba576c36923dd242e2f9890a95972b2c82c8f63051e403a565cacb1eae0a2c7a04acb851a0a4c8014abf851a0a4c8024a6f8bee29ba55dc34f09f2473a552c04515492ad62a7854703f6532a1c1c3ef07d60e0c1a84aa78b8e489a416c82d0d864bca552c04700863a5a550c04f03e201ea461c40107f6230a434c86908f52a6e06b80cf1da901760bd805c950f373c6e6860c94fb1b5435e940c9407280c77c40df8096037a507c04f00f5073e0d381ce941b20045934a03a0563d346ac8ff68eef248422781090e491d863bb876093e3081c37e49e386ee12a24dcc5810c22585a4dbc371062a2184295834e9047208c21049b38ac615d41dd49ad8fda43024c0c1ed1301269e33585bf01262c8a4c9c5050b3d260609c9339055d02461078091049122b62e68fc3115a2cfa4bdc3a527ad25ce028836500f525a60218e9892c703c408e495fa41a0d3418dc31b089d244e073842091f303d46ae48f78b2e55fa479c4a908a6)) (q (ReplayFast.packedGroup 6 0x1ca2539cb4514e6317a544c27d04362a2258acc451a7a156c5bc4b138b36525a070c1092b8e2f4c16940c981c20322578c5bd2a312ad66a28bf315e2311c30890e5246a0c92537c5bb07e529ae69892e11a69290e150863a942b0a8c62248eb8b2e23aa003c3590786001a11ec23d07d9280e4778926937f012c02883ea9347290c17b8a14932b31ec5b68e05187123ae94e85e2882308cc20848d18f3a21c2462d2d71d1520061808b328d1b1a343e147cb98f60bcc61c4799991a29ac17a8b86848309043e5450d99962c541fd8c9e892f0a34783447f8926125c9fa443b88763132051c3090145119e40082fd1081028e2e680a308ce10d42f9856109ee12544d144678a1a028c2118495086e173423f914d104e1924233447f8b9a028c28688c506ee516c18384390846053c0bb8187031206140cd83770d0609143ac847f08c60fac667905288ff1a0c122952b08fe01ec37981e11162212c3cc8b12918b0c1c28680a3087210d42118495086e053c1bb85cd137e19242338177030e06240c2819b0d06002a425cd3920a5173e13e8fd08a1b028c21a8423092a10dc2e683070b9e453494188272566192428684b3086e4534462860d2386037402f8ce12506053c8f88439086a010401e859b21ce30342bd9125035a075c494946927ee040467d800a8b9f028c21a8495086e0ddc2e685cf0c9226fc55a45cf86ee053c0cd868302ee0c1c0518439086a108c21b85cd11d60634260818f194a09142e784b3136614349b28a031a7e138a2e7c8eb098253541bb814f03361a0c0c7824511a21734652845d031a0c1c0518439086a108c24a843705aa12041c484b1137e149c271856b0c1a3064873855103c20c6469c85cf132a29bc24a884b07f62d4a4cacb5707f62dea475c377029e066c18380a30872108ca95807b03f623e41bb814f0336108ca95807b03f6078434194d5060e028c21c84950b9a23ac0c58b4b28b632d4ae984b3048a26cc17589951e4a34fe1c58ccf9a7222b2665c40116292d2e1bb814f0d06062c122849511d610e421a85cd09020e248738ccf1996574c46883191a722d4c5ab939b169534e678e822f04663aca18cd03120963bfc823904317fa0c62154d0311ea23bfc15490409a6f499c33b433b86b60cea68ccf191cf2059c7d6438b87163bfa682cfa51ce2059c7884cfb99f633f667e817b02fa3a7a67ecea502fe3cca67dcecd1ece05e47d64ab5956a12ca2b1c5630aea0ee2598c34b166126fe2a3859b13451436334867d0c1a3f642864995937e26ec4ca82a313051e163a191e5032d1abe3ca800f0dc1001e6b786af000e1a84363874901661b4c768442983de3ff2051ce0f0b9a10a424a8423014645349418827256619243138466814717342148495229a209c3248cfb0b9a1254214914d25064acc06e8cfd2c0e108c6708b89014623ac1f5878499fb117c2308429029e33848f8914d01ba33ec051c453014533ee7088c4c99c3038c8a64cdf9c8a38fc0bd8e7899b73c64775817b1dc9332e9598ccb0a8d333e2a392b32626332e0fa916c90ef427c7be817f1db5028e0518aa710ed028e1c4858919963a2c82880a31db5332e79587951ef918162fb8604922f056448b4b1b897a2c6a462c4e91189316e06c8c5a90030bbc40043958b0a0e5242bc14110ad32de2c09548906707ac4194c8f82664cf25c7cb8f191d258e09989629777051cb19446b83f2070212cc02b08d5011e02382588cc316b43304b7f8b46575a58accdf07f232da489ce4504363e12353ce8d04363fc2233c6a702c110a61838467085210fc385ce111c1e2dd2214c493092e10a4385891301c63cac83781390d062c540429110962b427c813828b20a208bc85f80d902ee32d476d824517763df40c684652ba62c52537cec328722dfa4d9ce510155244e24984290e16173407393b7122629bc7288b4d05d910a6214843f1c22383c5ba846788be432222cc45f16e910ee2b18575077910a638581770b9a125c2498495033610a421d87851e562a9c65a88f303163df221dc43b031e432221dc5cd0e16066c21483b7064e26cc99a84231712394424a8493070210ec2338ccb170510ee2e6870b033610a499a8381076e0c9c21d84951ca226cc2118b891216124c0cb8459199715440318a248853242c24a84930846329421084c11ca22e24214818b29ba151a214c4c1272e10a41be819708ce119497f83f3070215ac0328a25261932ee4ac894b054625223c2d0bf154e1e120d9c1fb036532d626083eb08ca065a652c373193b03ac20f4c9b858a15ea64cc5ef29b132267968c8920e1325e3c6834e981741047a8828d20612b2e2918d5694071e145658a0318162582647c5710ad20fba353c66d0d4d1ae633682c71aaa1832051c6dd0dc21ae436480a304a6231a645c28d05163d0a47cd0711e5a23e4644c27d1fe131be795906f20a23df484f8fbd1fde319e079827d1ab929f606b8a7c91f341c48298fbf214223e47bf46058c0a18245ba400b9efe3cb48388edd2142414c8148133051a002a632caf104a62dea3bbc77705a531662e494fb28c1313e9f7831513692e263139342921f243c5c48c8f05de313a5c4c90f1711315e27c84f70ae215a4ace4c538abe159c1234c29930e0a8c4cc4b4da4ba0b4a356c37d0d5a0ed2512c2ed2b8e) (q (ReplayFast.packedGroup 6 0x6cc1b980eb083e516c1be93e9063a4a940a7939700f615140cb80670cb11e4e11982351ff519661b993a91092274484e9323194915160d98373029e03ac18e939700f60784a2d8389083e4fa4952818b01820f54424905b207e3d9484681350e8639dc06a8895211210d484e443b8ad2547c1f94067a9c243e40e9806683670c740a7819b0366460421d89e306ee1514625443b8366066c18e814f087619640c38ccf13c614bc3fc8d508cb3053c9cb87bd13c510ee21d8c368b971c4c76c443b83660c742e581870f7a0144453891911b610ec45a45cb8366066c18e855b829e15069cb8d508367066c18e814f13c61964329837710e219b40d98c57137e312c9a0888f03f614dc1868b7511f2061c16391b107d506ce438879306ee053c4f1819b0d06194c32c831d10ea061c0ad855b111e01ec18682450a8214dc16482c70d72172c1a981b3124121d60a789e303360ddc438866d0ca6196418e9397111e01ec65a8b7503f64d0447c48718f260c7443889bf111e53f443a48718f260ddc0a7819b0d060c7443881870ab6223c122887590924282438c79306ee053c4f1819b063a4e5c03d853706a631d48508b4321711e4e00a8d108eef0044252899d0d5b100c42490728c0b15ac2ba83ee8ab70144ae988da89bf013c12287f888770bcc43a44379f323c240b38e64884341047b38ecd20ba303c80a43a5a236465a18ec31d061a23bc447431d8312063c0c6814f061210dc9f480eb06e618842ad84df063a131c1e683d1074a194c4b383ab11de108435695c70eee09d404b8bf888432ffc21e843a875710844688d50874b10dc0c493e909be0c7426383d7029e0c241b9855b01d618843c98871074a0eac4728605169a21246f688491bde56fa472c90b2b7e180c227487181d64f243de84208f2717e42fd839a89bf00548f08d10863b10dc9f480eb06e6137cb0e842d087210d40a783090ab606340088189098e0f5c1e884b3063a0e9c47786ad0cda038465a8c9a8d5b212468c89d08ab700440758189031e156c1224437886e053c4f1819b0612063c1228189029e00442adc9670bfe4b041764437831e35e447286ad061206240a7819b0ab6278c2638b8f05aa00442598435086e12941c483b310a61e4c4b388710cda571c5a682c5120257fc58991250b420f840f08d110afe2fc418c8d3918ca2c2460d938e90e312cc4298d1110920b546f789010b42170468b8849183634542c088708f2700443148d111a2e1bce68a919b0b024b622adc19b1af2131c47286ad061206240c7818d029e05dc4f18011096610d41be929d07da0ccc39c81e10ca6259c37985370f26156c458838b045e2d9a3c9cd190f25240657b80aa91cb10e43564871a2a21f34351867717e11ab66bc86ad10e2131c184818f048a053c62c8aed06d2313c0cd896690e3063c6bc8309029e21c426385c918b2092c57685770ca63132438cb8f098d1ab66bc84c70d5a35e40c7814f171e21c432989e290e3313433688491bcd0c6eacd87bf06351fe648888e5114e246446d890110e11ab60c486ad0612063c0cd8d7d029e278c0a787f912cf48dc34147f98f3a2a9c4b346ad9af2063c26387f9087a1ab4a5392d68ff31fe46bec6530bfa17bc93547f99af2131c0c78d7d0d5b35fc0c784c7171e038c0a7931515da0dbc3fc85190d5a52aa6bfc0e3029e4b5c1be83ed0e7214dcacd87bf005250da6becd790312131c0c7818d0ad60f8496b8b8f06121ab49868c1918dd35e600a8d1123c230da6bbc0cf283d35ce0f381ed1ff91b3602a831f0d9935c651982d2812f084c04b4425884a45da6b6cbe5090a2f426b4d18f2471359e27a86270d7d2ffe02a831f17fd35866b08d5d02f63a7229ec53d0a7601ea6b1c0810106389a6b0c17d1ab9357e041817d2c4135767658fab02f23d926accfbb1ef605ec84e4d57a6760b3c1098bf89a8b0dc4341488785f6221a537c28d11e90c5e18b8a6e95df27445778a9185ce0ba45484c038c32201a520c2a318650de61bc8c8714820bfc60149e18cf20a1a2adc9e71312259c2ad89e097e32c546a24aef95de27941718bf08807355c20182e523bd355e5f88ba705be2a42201caef05ae3212002c28d0009000e99284030d421b1c00192e48737039c1cd4d559d862b821cdd46f24ba0e6a6a7d0c51efa115485b4d4783de06aca3b4d438bfa111a537c86114dd34fe17f82f912fd267eaa9899e928b554c55882e3175524d64b289351289252e4a582f31291338631a863713092ede2c0858512b52e364fa887b12b928365db8b8c934701cc9a7450d8a1a268a40ecab105ca2eaa400c40110391e664008798836706cc1df487d9ef60a4c8124841941a210241bca29106e2e72101c87d2a7e080c15a4945928a0bec4c84ccf841a50fa59bc1d504912c3630892b492d725ac5868b36999718d431b8c26997f14346a14415882a103c03d4a15942a32122b2c5650ada178a65ac5730c1235541694ca59f563c5c0b38e76847b16ec203823d10a5327e3a180a928de022c1f7473b8e7634aa62fcaad013a31524c5c4b3086a534239dc99f0e76262a623cfbf1d1a059c7964c0d98aa0a8c6094bd38546261a5bdcf151f52059c73a4a15942a35125a5cd4319060a8c6214b4593120a8c4cd49a3997e0fdc673480193460be44004b338b76) (ReplayFast.packedGroup 6 0x54d45b841d180220744392887b17d2088c6408d3515d632cc103879111de18f2111cd350f221f0c3818aeb19662a5447790df04460814128914b16e523be0dd85391a4107460e888ee868f4e9c8c788352296238c911815b04be245c868834717f107460088d3515d62fa469790e50f861dbc1ca8b73018217243468d210756439c0e88d4682a3013c31081510cbe190489593b100d609da477c01110f60ff426984b311de34bc6598a9508022bb6735946f20fd2a565768aea91df004458482ec90f723bc43d82e715292c26584830922952c2616a83fd16e60e1e5758d2f070e32ca2e7c5cf206102a6054957d01552c1e01383aa95f316ec3a18923193d2bb604e8cb295bf342c1508c30959f00bc1a848918c6a2242561d1c706a92ade12b8d229523164c2f14791a1ca1e445614a4185ce0ba45464a038f22439455b49bf9c7239924c5d1e91243557c67849198f9a1a8c488c8db25224b6c54748f98c6e3092477cbfb05c62be2472cbcd05c62b3a46dc2e905ce2a3a468cbdb05c62b6a45ac5c3049516666588cb3176a2cf460985810c6a0b9c2cc48a7854630e2448c62b0c6e30ba43ac01117c9085e64a91e90f9a438459e8217176921c61058b3690473a2c842816d1e55037e1b580de902317f422647f98c2219320a1c14326811f56315889c8eef56e4664462d8a521ea469345d1aabe1c4496245158a6601ea1fec19d01110cd62c086110c5a542c4dc87c30f8246ec3b7874f0a2e14542e894bb0c9a079419a83fd027a1ac239bc3f916fd17b61518c24872f18dc1cb41d58b860754293439784e20b8417981fd8bda07f41cb44f385ce12961708ba481132744033c08900ce4a0404485ad18ea022427991c323c2344c5de95050c2e12946744617a302098c0c78af089e7022427985ad898a4ff2279c5ad00ce31d46888d0f199a13cc2d187f90f12199c7288adf29fe329c10394f08b5b470c04440679a2a2a440448067102202243ea863f1a26184430b87770ce912966878c33199a12945b383370b5a0734a4a8736902313148c047d580ce1d7c04446178112019c322875e80cf019c688447daa261d341ca406780ce344c23e8d148757166c1d5447d97ba1f1c3e0874f0c2d019e6888d1500ce022431f847d0b021f54401c5bf206d1f566748bdd199a343cafa92408eef1f0c8dd87f8880743dc25240679a2a019c6898d1108061844a8587c10e9e2f7430bc2a5186512962528b6680cf022420180670c4218fc39991c31b22197c14e87d51006185c3bb8c8316ee310c31d8d3a8c2f185c5d34803990a2de469e863b18891dde3e387c323761ddc3d48d0e811302244e847bd8bfe197a044c0891a2d16f610685bd04c63f046a64725a34e1ef2108c66d080e214ca2891eb04221c9401e443b85d60b342fb86808113022421d888b19d210ec0448adf100608342de8ccf04c6452c1238743098e07bcaf143ab865e0eaa401cadf15de4bac31a868b0f9a345435192da8757189ca4b4089875610ec17591fb274e4de404481c715be2f74653881f1a190eae6888aef0755166630c9250872316641c846ad8b06200a330c3370cc110ee63a8d1708761ab23fccce91a1e1ea4666443b802210ea3bbcc2716b620ac67b46f381822bc230bcb97160e18ec5f6443b98ea345468b843b0c2e14e4356461785c2185ca988c328d5b29046894633a3ce478c2c78ae08877345c21d8d13169610ec6898633190a194e30888112a1d18ce21d8d13142a10ec689861105c218ca21dcd1718ea34443298d150876169434587cd0d460b849a846538ca6320c6368c852a1a1f3435187c7174d194e3298d4118860b84a98861917dd194e66585a50d161f3435184031a2a1f1c8f3852b17d518ce2d28ccb1121185e30c861717d5156e2e38094873b02ac888839b073e0e742cb808b07691516308938b258915060a584a889bf19b45ba44a59c0a30ca21dc6350c6633da1e9c0272272092a1d5cce90c6a1bca1d3c439210906ce21c90c882a3129c252899c817f416c05f8f6480cf06cc0a88066863b182c6b841b38cba019e0a7831d03664fa4075837300ce0e9c2a0818714064fa4667837300224a94075814f294244841e98407131614e418b89b512ce0eaa1e9c0eb27d2053c29784df1aa10e9e0d993e900ce004418e92a5074e0c2413186ac874f06cc9f48067074e4aec0c3831d254a05dc1e943f39cf2410406a842087a714bc9998af103be21243fc43a780ce06cc9f4831d01d6156a05fc28f2025019e0d993e906e60c740a7945b00ce0c241d380bf101e4e9c0ad83d300a201aa1e9c8ef17f10e9e1d3801f004230121d3d2a50eed019e0d9837301d6107ca2d837d27d2188418e814f00ce19b405f818708760fcc1e98739061a0b24890857b074e14dc18d43f3a7d20dcc075841f28b60df421d866d0c42501418682c72942194c306930d085a0ef205fc66d06e603ac20f93e90c42053c9cb8cb5017e065c9a0812b0bfe190401682d32b364bfa05fd5c706e603ac20f945b031602fc1ea874317f2248413a810905a610e421e85671045019e0d9837301d6107ca2d837d063a4fa4952814f02ee019c0c392bb0f1a15141f987390a6e566a1f9c84926660df41f985c103be1fe6765905b207e3d94809865981a2303a2a2d4e121f2462c0e9873880cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e22e9c2630b6b0bb41864391802e0ff42da839103a2335c698861523d21f3c3a78485064a30f22dac3911a6915fe1fb91b321e90e460e8801707fa18641c8863524a64a443dd90cf23d2335424284d687230ff40e8861925221f043a78d33090a0c9461f42278ede32da111c3fb1655074600b81d1044633cc00b81d104464a443dd90cf044e16c447c868a844f4a443dd90cf235e33b4113852f198d089e8ad8c1c8447088c1c882270e36349a239c3f719790e4611182270a5e0ff469685b123d21f443b7852b0afe551a113ccd70447186442a92910f76433c8d791e919a214bc66941d199ea074400b8d3525221f0c8dd8cd90f5234a20e8cd35002e0ff494887c30ede074466c42118b020fec38341d1996e14bc697415186a62b0a00bc5ad002d04fe30a83248243214c1338265234e19b465a945104264974a6894af00b60844519844302b209d40908108802f054400b813f03a2222c678822319e907465e88cf503a22b441718227044634ac6399259185d089e175937883a333d40e88cf1044717b463541d195a247ec17592d7274e071c650881f19d504fe09f801702a233d44688ad119e218ac111840719e607443d780c104c6174c2d594e119da14a4239422387fa234467a8ad119e218ac269822305da1a1a111c84d03a333cc5018b58827f005c0a88cf5027e2f645ed865317ad04fe00b815119ea04fc315861519de2094679413f9a1634ac30c88911049005e0a8813f002e074416a955107fa088c11382d52aa1089e16c82e315ce2ab4572848523f635520e8c1d107fa054400b82270b7635b47288595122e539c74388e31cdd089e0e883fd02a204fc00b8223951e2f946b68be30b4a5434761959f0b0a1f445ef8bb50ede12c448c41d187fa054409f80170c6a134c0e884850c2a088c1c885bb0e4a39442ca94e70b6a19343e5867518be027411347cb91c6440a392c595090a540c1fa87b5224d19362da8725113a2cf45b4809d0c991c9662f8c770c9b3a1c0dd8b9f0392393a2dacaad113a29ea1c8c3fd02a204fc00b822303a20ff413b8615090a18d4a8685b50f9d09de4538c7a8447222c8fd82eb274e071c0e89379090a4b5c1118cad15ca207c68d42239d86567c65441d18c6a088c13b8d2b072254240e843918b2a16eca738ae718fa32bc04e95b31cf109dea8682770fa21dbc2d28ae72ba2161425889191a3909dea8687d118fa2b9c65795d1040e189420083911a39088e8fd82eb274e071c9bc92d715ce347440f8cae8417184492b401787fa054409f801717ca2f9c3088276802f005c0a8813f04160ff453584850c6a088a00bc151027e082c1fe84850c6a005c426864d16e216cc9a3464d8c2a121431a938b252116d63a7864c8447185492b401782a204fc10583fd090a134c111837d0c2a121413b8d2d2a1a3b0c3e88d1f0ede166c00b896a84ef121431a9256844712cc862819913c5082e1fe84d315ce0b8c2da82ed04460304343837d0e4a34ac1318451080e53841058277075611ca392c7551a6116d657382e30b6a34ac426863515ce34c45018b6e8b6b54343e686a3165234c209fc13f1ca22fa41fe815110f616d209fc15107fa1f2c09f8be8870f0fd4599413f807e34cc39284850cd235242698a950faa18943408d2f19660e1c2008b7311121724a63813f16a2399a3eac7d5112616ec471c30927d21ca2449c4d3049a02ac5a88e831966100469747d59a66121454a92d71d0d1f2e1fe84d325ae12cc3d6ca951d151c96ab788928ceb1654a8045b59a6618bc24286150c9a1eb435186751a690d1e6358b590faa33c2113c89d1679088e31a81d198fa22745b7415184461c941138cef0022089c0e881510b4a2b446798c6b0b6a30920a8c22307fa0df42698347002e29d40a84599a05e3f3c13e8efc868f074411380110b4a2b445e88cf316b21864ade42278446074400883fd044e166431a84d311fa2f8c6968ae50c32163c95381510f95089e008950d0f9a1a8c488950d0f9a1a8c2cc87c70f9a438400883fd09a62ba4483822702a30df400b914b11c6166c1a3830502a1166600886350b322bd45b68d2d15ca280e2d987ae8b330044501859894831f34351891192222f9a501d50d0f9a1a8c3e8876f00221f1c4b5cae9072a2dc248cd37d182d23be4b582e705c22bf2111c3fd0446004426984b315a2328404e88c4844700441fe81d10446134c25988ef05da280c96b89189407134c259863d210923be26984b325ae23bc48cce8b122f2ed404e8a8e91df4b5c42688ef09a612cc7458cb1013a2ba2477c63525221eec86791af0d1616cc2978b6a91a3290446848a18c7a54ec5d647919d1a05b49d28f2c8c7b0b8c16c82e71565095681490711dba19647bf422380220ff426984b30446095467782ed19e629045688ca10802027457642558446074412a8be31a5a18d494b86190f964a9a12ac5992a1a1f3435190e125222ba4113cc7f2a4a30f2111c1d1044633bc1fe8cf317a2169450187c30f761dbc8678227229609449ac915b1821089e5018ca10f861c0c568953516b1088e0e8822317c62bd46969297252218643e188a10e0632b457285590b66089c12a8b6c8447088c2cccbe712325432111c3fd2a1a1f3435187d10ede1c0c2d2929115d2088c8a5825126b232c2111c5a50b32) (ReplayFast.packedGroup 6 0x1fa6211847a8fc3344c9628a148bdb17b48998d568fab192429894c10a66140a3e7c2cd059e17fc01e84352a9d1f2e3da85f508991ed621a95cc8be3201422685f127d51ece09e81370f651d4609c87508f6712244878f548f1704f409b8f488eef19b4a6947759a262ad42a28b148eab08cc90c4001806a00cc0008e2d1c2e58847154751826a3b7a390c1350e4110ae960820d048a22d40c04109885609d4084474da74e203c01889bd2b5d1c961db94a70e863bea2fac5ef0bea11e2114ce6b04523e6a390c28d0fd11ace68986b3054230ca38dc36306b642c2326d1e5107118f65d481de894b228431e84a48bdb00f41dc82cb125217fc305952a883f19341a343d58bda0d1a171c2e304550f1e1ea841e85c70b7417183c687bb29cc4248721080232341778b86842b031c10a83dc8e0f015c89b91488e0714d45df46cb86c60d7c83b46b39a262fcc5cb82a3174d19d616c82e3152d19363f6850d122a18ac16c87e1054622b4590463580c6018415a462d85da289407045ed85b20b8c2f6461795ca0fec56345ed955e25141fd8aa8835b2af40d68b128b172e445a78b988aff247423d455583f607021e9c24501c6504c92e83d28a1b143465f4549a33e10e423c44d586d62aea1a3c34729d1107e1b3841e808f034402343919f3a3c340b38e6c868f134c58092aa864f1114108432581ca2bda114c1671e15085e7838f9702ce398a073c0e71f3d08460a3921a84134d940fd859b12d107460a393f0827f062440793a7059e20ec6ab89250ace084c193941307724a1c88b40e7855a3c3a054c1bb0b1608a2052d1450aaa1b2a00bc1d10152005c89f8066802f02a40e880a5027e005c00891c329120b5430b8cf1250239440738bc117662e8c5468b03172608245ea40e798d62d646128a4319d90296054813f03a2005c26984c71ca2222c008866917a233046508cf5042e0fdc7468e1321820d1c07380a481530ff40e88e51002e04fc10884d30832430405482c383124b5c79240a989a6005c20c813f042202a4741821795a2027465042118422324c2008cc684230fec651413f842204fc43a81d08423085c0e88e51002e0ff41088011027e16549bd82c30ebe17ec33485b9298e46048e1848509aa15fc009891717c20cdc73d42c389a6131c61b91f4842f074410b91c307fa12142698211002e0c9210bc3fd027e084410b8e5103a1085e1618be8827f074400883fd0422085c94091c3027e0e44a4482d50c2e394463e8d25195e2b9c61d8b6f04130bbc1044391a386004469592810022394463e86671a4a32bc4f88ae6827f0ff410b801703a208448e18391291216e4728813f07ea152209fc3fd027e08422bfc5b90a930c2439444d583a216e4a44801111c504fe24284d50eea1d3c09f8c130afe2a7a1c8c48509a60c967288419064a152424290bb06a60e422a4c3f719590e4685783371a450c961fd80152175085e10b81d100220ff410884d3002e131c7288419135a12141618aeb0afe32ca161c485117a0b0c656421783a2222c0e883fd0422005c0088e51064a14a410b8d330b6232bc63e837b15ce34743c590f4842f394419284f70b2a19a42db94c709a6131c00884850c2a085c45e83f7152a3a149cf8e80864b39440088325195e57646924325890a185410b88bd15d643d43a8875b0a9234a210bce51196616549bd82d51ca21c9410b8c5484af12141924211802e2f0c0e882111ca200441fe801719aa12140e891c32502005c6688c6305b2095c60f8617054218ec5a44257992a134c6698419002a2362108c0171786074472881d104220ff400b82570c5e1854242839119b2318c44e872516910e4600b8cd9192a567c669425780223352108c1d1002e47ec17593a726f2071c96b88f083a308440e88bd084474d248ab8cb683a308445f3821103a20ff4111839104ae2f945f086112972449a12bc73323c22c145f18be1172a095c3a68cb6872316fc32290370ebe2f946b686b317c5088e00b8bc304230844679821104460b9c67892c50f8230943a782a484470b9c00b83fd03a2084466091e1206e16841118cee842307441c8821107fa17b46988615090a18d469388e92476347c6968c3d064a1ecc8dd862c8c6b19143af8d2d07f6121430a8c3d0f6a0c922f6c3fd23c24a9439991c31a5a2dc461e8d2707f6073419b95152042004c80e421183a20e441fe92910f821d3c3e191bb05ce084432686750c6a1d7c31485ed0f52349231ad2910f821d3c31a8d2a8ceb1864322875f1a5612141928c388c9b47843998b6d1872470c55b421184220ff21c8c01719ae074400b83fd25221f043a7864d07224a42326ccd50c6b18bc2f6c4850ff10e463e191bb0e66470c60f8cd110562d220e8c1d117a207445f381d1002e0ff41c885ed148247a22f6c1d117d10e465e786350bda2f243268391179519362978a8b24d22f1a2f6c75505d22a2a2acc6112af10e46308848524ad07461c88cf3002e07441c8855919ea4a443dd90cf13161ddc6304559a5221eec8678cf50ab2262c8d788d51992331465a862b2a1e1a2c66385b30b2e2d1c8c6820d106a098c99f89248ab333d494887bb219e24841fe8cf525221eec86791af0f861c0c1738cc9192617b4662862b0d162b142ac90df037614a466145ed9926134c66384190966)) (q (ReplayFast.packedGroup 6 0x1f82193c5671dda11142218327292e19242a344158732005c0cc811501de467c229817705da129473790391ec2415c06a804503da04d4842811b0872110c37090831b3e41e21ccc199022a0d96012941285572b9c1298b6e824307740ef80750555008e334843f0872587c22c40039ca21062000c001030a0e6400b800306ca0994133819906121a042fa87391931000e090802300a20da40018199124d000e00083990242008c00b846308b60c340ce805106d2140c001949303c2061c2e6817709660fce8288edb1d16104484f400380a20da428181870b2e248c299834f1fea000c01484f90eee19b416386b928262f12011c365002e0484248839927be19248bc80170242066424989270046099477683ab0a990eee78c8e7902da41d21b2c001030e0e64090819906ee066c34193a102ee002a18bcd3920823ff411a8eba82430e6400080172b0a06640cd818708ee01442fa842324ea113423c83650c92249c09085cf0a7a0c5a1ccc18900010d06321944b08f5001e7b98f6d1d3e001c7bb432d892a3bc2090c4230f96207a001c853192d000600b800104ca098c133800300961d0c1848199031e062c281874d024255442014121822a124c01284770682031a001c00104ce098c0cc83f300020c24aa88001000652a40cc819d0612048461184b3104504860ce84a50d0d000e728801700020e640cc830904ca000c19684030242203c2cb8017077601340c684150bd90eee00b85970bc20b3430582cf0af21f3c1dd4403894a039a196c0030002504c133819904ca580400b8597084611fc19685d90be1000e00b800103320674184826704c60994a6a8177233e04541358c23032e3bb4010802527f21294201841523d60d5c249832d0d9a158c1db832708da2a9473790752106420482b8ec71ec241f45558a9b10aa1ecc1e1800287e744242988aa0824b55442594001802e04940ce843b033600040c58199031e0fcc210c743188d0fce2ca8669022a3944312802b004a19fc21c854908ee17ec3fe9503042900060928001073b18947344001802e0494186819b033219ec000839d0d0635141e4439dac2619a49d2832700561fb2000c017073a06740cd92d70002545c2608197233e311a000c017024a0e64186867b073a4b5c21d86690b9a2ccc1f9801708a605dc6b782170716311c0b78f251ae6316c0c6846904b600043b087150e4e1b7c90c879506b63dca1f9c125061a19ec2ca93a5088600aca4b81c709e2005c09293a500560c3433d8595073a110ca4b81c7233e065c39485690cd20c9c236843925ae10ec2e694d508a605dc486824507e61d641158939081e34e4489825b1abe1c547698ed711da3b02207d0471d76410c35d8f8e873b3944092409b95021c8404d416f9a720e2a092c125031e05bc8644319a13e409c83790511d163fbc145822f043629c2092c30d03360494b09839d0332049418c816f0b9a05dc1d84319822a0c6441a85d287630ec4730439d900a0bb492e866d2b8e0e742db81de86330454015888903ad04960b781250632065c8cf8c14876b159c4654125802e0c340b7819b033217340bb8319272e065c09282ed0cda571c65a92d724ba504c492839d0b2e01f42eb83b500b607843ce85cb209d0e662db87d4863305bc0c6887482df005c0ce819b033212cc42985b502de4e5c18c8399081e14543fc8c468733165c42985e3253a15bc2db958f226644c416943198b6a05bc9cb8cb52b8e005c0ce819b09660eac18682d50b7a19b42cb885307123bb4a6a87850e861fac1d78b4d282624048cf88910bee00a42d085b7079215341a781e12ba60c645aa8a7716ae53bc5a9416f8b6a571c00b819d09660eac2de88531dda53540c7818d02de0ddc21c845f0fee10d408495c5084223ac1cc80971672018c2a64421833a005c0cd84b30b6a16f4ae3816f08be214ca6a87f72b8a077c0c7818d0756071c21c8199086a0ddc1c485cd02ee1faca0995ff00fa0784162c2a90eb20c6406c87130ec2108474f8eab1d4a319c760416f831a16d4ae38017033a12cc1d581c7061a16f433682b70b2e214c77685cd02ee1ed42f183f50fd61f9c1d0840f07321f54924854d0af60784162816f02eb346445882a9042e08bc1458b1882df06340c7830d05aa005c0ce8eed29aa114c0bb810b274a111419380ef223218a40b783f30eea13543db8e9f1ea2357c799416f921a0c3416a817702dd026e0ba809b0436588474a41759c32357c71a416f87e613643b986eb02ea05bc3bf904d1abe3b5a3bfc4d50efe1e2c09e8d5f1d811dfe552877f1a7253b23bfcf511d76302c7fe82350efd1ed633684230ade15a42db82d30bee17fc23d82112a950c6669c83188cb3403432c90388b9f108c23c86490bea11dc42987b5089a0dac3fc42a98552173c77f44039092100a448c5e30b6e5452444c53303bd21d60bb87e19efa409c83790510cb23b6a201cd130fc21eec86784030d1e321a26ac35d06c24292234c46d08d213522a4c4230a91215659f828d05163cfa426cc4d230d209629181de889f108c22744bf957e322c7ac433d86220d6425f833c903f17d493a474d859a17fc1678213231e4e5c0cb874d018d0ec65bd83b1184207b46af962100fe390a402d25d08a113ce2798a6a8ff3467c21c93a5246211da3f6c6492c21) (ReplayFast.packedGroup 6 0x3d848ed83b327d605e42e485e682b3394417641498356453c0e4413b88460454918847a816312cc252822880d30d2c395401786f220041ee4009804a48942f84001802e0024058819b00020ac441e882906d601a2090c83b02b600c2084ce5125ad02c6000814d00c7080415a40098312005c004849500020c1c00b80010012018c321814d031a0b34158819b0c1615fa031c0b10012005c2608001031a066c03140b1802e00240008149176219a417684a51bbd002600b80010162002431a810905d621fa084c46108be32d409081090972130426187f7060e355c2598096824310fc26f40b1802e00040c683070162002499d82cd0c6a21142fb85ff0c1611ec18a844c801302c40008017060e0c2c0c7814d0012130c15a81f3048a039c1718d1881630004183814d0012308c0009225005611ac00b84b9060e0c2c0c7814d0982130c15a81f3048a02c49bd8e510b2a080c2f4841f0456425a058c4a520ea17a41154009802e002400080e32826080423f4009a5ae39440009413004e11ac071830710720c2c96b807d0242129404b83890e8605dcb0e83af1d8e41d4787903921063f7484090790466034c058813b06c607a400486c6827f54fc055412180020d94912406390da018c29a883e81bf08048ee855080c7190c21193d5092a553a01cc293200d007eac28822800729bc87587f4800306740018309002e007c2298177007200040c2818728ba0eec06f806302b21e42031c309002e5354252806305c629d49bd40dfa0ae3b1c7b08e6f1e1e033c03f828d0f2a1b8c370872f0d9220cc8f98fdd03de4032000c03900060c240cd801f000220e462340018006007c01c80df03164e5c18481990002005ca6a812101ce346425282e31ca218949bd899d079215f4792946307a90486001801f0072037c0c58309295247ac7288027094a437482b8ec71f3e476c7ee8f0f012e03cc0f5813902221fac1d786d521021c7c83c40dfa72e0c240cd8017032e1d0c0738d190e9a018e00b81990612535425282e31ca218948819355133a0f2421a81208073000c1848199002e3bb400f8001233e5614611819700c619a431291030071018e8cf801f0006005c25290850872037c23b401f80060c24001801f1ca252a49bd8567002e130425c800108320624167806301ce0f5416140638002007c0088625002e440c33480398422151a00fc18900060c240cd8017098212e4000801f0072463c41c826901ce018c9898aef11b604fc792847311c900e600f80171dda0624001830929aa00e427980e68073005c25c80030612062400f94d51dda025c259818d031e130400084530fd60ebc25291eb20ae3b1c7b08f9f20ea42040b99079004e1acc3a880d301ea0a3430b835f21ba162c46781b71fb9007e00b8003098212e49d78017003e066408a80ef0056000c1848c23031a063c22984a521ba421482b8ec71ec241d473790811fba110c0678135051a00cc0f588cf08721b2a00fc199022a00948f5800280170cbc313844c800f4b5c5534003803e001c0cd89b3000600e400f8007033a005c186800b0146066c24989b30c4a0bac001819902ee05d40c38909266607841f9867d086a3f640e38215055105d64d98c468017007c0cd8003002e001c4d98199001600e60c28c468017108c382817708ee25cc0fa8c47030e002a003c30d0336007c4d9800302ea05dc0c48017033a028c0c780011ca20ec421a8039002234ac26094d50fee10640c682eb08a634641c58217058607b462d850d122a0d1c17b82a3054e096c00395e10e2905d600f8e51033a000400b818f061a066c21182eb0022000c0cc94d50e0a05d46a2824482eb005c2608419083e0b0a090c42308ee2184382401f802e3bb40ba8001002e0c340ce82c5014604842da8187030a007c001817700162f8c3838c88858b005c0ce8121084612cc0008185003e000c2fa8479089a19241978546842b428476e84111d1904860908175803e4322090c5b52b8e005c0ce801f09660eac0e3842300020c34001819b188e04840518c8917c504865a685f7272103067c48ef502ce395a04bcf2b1f7a05a4842401f831216d4ae3818f003e452412285c32c21007e0c48003003e2a9c00f81890b6a571c0c6800325ae0eac0e38c6e803f067400b8189031a000c2da81092b8e063c0bb84b30756071c00f838b042e07b40ba804f124a025c31e8bf8803f000c00b819d096606242da95c70756071c1c4842329aa0c340c6818f0982066c0bb9413169a1fac1d7801f00fa17dc1e493910a061fdc05181e124920b12001c003002e04843128199022a03ec876819b2b0a467c000830d032e085406090c90cd21894108919f0872536c3fc4215ab0a467c0cb86690c4a084408a802500563bb410a923d0a8d0856334919f0cfa152421c85fb042a11da001c017024219a4312821103320454015818f000658441224319881e412a108c4f70c920842001c0010242067400b84c10006063c0cc811501f618948768e5100563bb4ac2919f29aa107c92484e28243005c0cc811501f600840159585233e066c0ce8001073210543368cb525820b4c193884d032e192409083c70aaa0c621e3d19f0872110c2598477078e00f2193c199022a1054ac280fb05a64b040108cb5002e19b4000802b233e05dc0c783272492))) (q (q (ReplayFast.packedGroup 6 0x26c1848307000a051c3ee811501ba09d41698567041a075c09d84450886525c2a840058002026c002801705d60c1c18482d5003e571c9418d19042e0e2c15880c1041a4b1c169810904ea49bc133828d1c7e3ccc0b38ee484cf28e44fd8a370b4a1eba060c1d718120a2c0604231888a486a002c005233e007c00081e98fba037467d413ba33e05ba002c0012506007c00b8005231e49ec04d80e78fca0c32002c01700024a0c00f95c703820c1c184809b042e0e2c68c8005041a0b4c13a926f19b6337c0b38f3312262bec7c24005860e007c00b821700024a0cae381c106121d948c1800524de039c13a92b8800b346467d8cdb19be037496983d907c6059c5a0914d07823ccc7dc80051f65039e96a847108de4e8c2a740b1875a264a04dc09b0b72007c00b800125021d7c2f785ff0bfa191c32292c32b8e0b4c2b3821323064a0c18492d5054e039c8f8854d00c2525c195862c813704ec00b801f01624cec00082cd059e026c2ff860b04ea084c13388df229a068c23d806100620d14266413b8002132a084c1090c6218dc5364109946a18ac51c40b1803e005c00095c723064a0c1848307038204240738d19042e0e2c3b280b101ba4534266801f002e00041ec83e3076a0b4c2ff860b08f6132a058d5c7199e33ec0eb88b11a7202c2073c147022a47c413a80e6821329a40a083b52b06049a073c3b505a5022ea918e68803f007c3048573002e0b2c1758e0f09661b342b485fb00020e2434b8055099a132c1e083d108a646446fb401f802e0004045801f23064a0c073810923f61542084c0170116007c0f4800101ce4a0c8c1958510c612cc93d810901d224ac0d182970f46488c26685f70c1604ec11841e984d222da084c08b0619039ea418f9510c619b401181e90b2e042404984cd00620df41188275116e039a134d1a904ea488a09dc3ad089904262cb91c3289a042409d40e7899a132c20394d101ce4eb20f4c88b09650756075911682b30b9c17489f8824b3c840b68e7e81374a0c8cc830c803f007c045c01700020bac8c192830136022c259948307561542073c4412231022e1848017011651041f388b70592091c0f783c1000203748a6885703265194183909f20de43143b28e8b1efa42fc85b80d70009022e04d80012506460c0ac809b060e0c2400092832306561400b82c70cda427c83780e7218a049409e8d6f1e563a2c8288edb217e00d454d81ed04660d8c8d1882d0eaa1db41e083fb0116122a092d45b04d229a464e837d02921d947be8f2b10ee152c7f740e7a30656148a69619262a117c07380a317061e5c3f8409b802e0b24175866d0002049404d84b2824b00048c19585024a1d7c32385ef0bfa4c542254125861200049419183002e0b24092804b28ca03740c98857116e510404683e7054e4534123852103aa1e9426541258b9a0c1c184800125060494a4188df038222940f44327a02a1f5c7b342e380f20ad2162ca1913ee286ca778a1681cf0c7c02a80e704990b0e1838822857b0ea420c42b1857a288a153d32d0bc509a61eb8c9c84cb2a247f7424f804e070211ec5e30b6e15320f4c87707e505ce290854682b749e41b8844881cf117c98640b18516282a045c453099d005e00b830b0115026ea28813a8117022c00080170612460c94180b101360584073408b802e03a400092830136022c8e187432222497413480270b8e093a045c001002e03a446f8309250602c404d8161099a444492e80ab04d2009c04585c921ba056c33491f70b3a17cc2bd40b1802e000407487dc8137005c000826504ce026c0b9830911be45340588597027652bc20394d10d9a07a426588bf238604220f4c85d086601a20b9c0010046005c13391110156165c18481730cd207a43404173861212946ef830904ce444405585971bba4faa084d4d106fa1efc11e409b8002005c13387dc802f005c000927a804716e42dd84cc802f026c0b980172386209a00bc1090136008c0b9800101d6037426584cd02c23c9468c882706962cc462c80170f3105ce04d8001061a0bb42ca880d02771324a2684cc8047026c0378115084e03ec09d830d05da18940119113104d008e04d806f061a0bb409d8115084e467c00084cd0996008c03488268277026c037811501f6109c8cf807300020c3417685950c4a203473484c9099a10e43239113027505be2c487e0824b03ac2b280dd00e201cc26684cb101a4eb42c986708137000404d9283230604940acd1c30a9d02c6aa8800102c202c2092c09b0b72056446f800125060a9c0848161042e0494176872923863464a8b83d92a32077467e816f142e282c1508a08824b0494411415982e600048c19283054e04240b0815901cf039c25291030aa105ce000817301370004941918311be453404d8001099a132c21180690a9d026e08482a7000213348a682b10cd2237c94184cb1666214c1ec83cd0fce4cbc0d584230b9a114c000816100d22bc40ee80010716085c68c8cfb1ae605bc04d88370542282a158c00102c20bb420142a780021f7212dc07704d508ae4fe8a0713f60a8c5024229a5ea1322108c5ef10210426108810905d9085667d8d39055108460008203836e0c320f4c5f327d506de071952682eb191c6ca890482e75134ab4415b8e86000417684a5012e377c6ee8ec71f3e) (ReplayFast.packedGroup 6 0xc2c122879d0b12204a222c5970b761114429454d8572356a2a5c17f05261b148f942df85c20b7c4984549896642fa29ec0051f7d143632f860f22b10cc61988c7f15d20b5c5f34509809a3cd227dc103025d13e6261808889ef168c4dc44f5839609442ad443b999e540c1e7843a89e7132c86444f184de081cae042fd85fa18dca7144e38c861884211840289bf470c4ea898712a6138c26f84f112ca0bbc38489d689e313c472889a489e347f427182071382137c27189d709be199c8fe84f113a20e24008801508021bf427985ad13b224f424282f1213513ce4dd8419090a42ea278d1fd09be4ffc4e089d70dfa26c226fc4df23862752271d2811331137e271850f0b2a4a040088e5126f644fc26f82d513362624689897914862592271c50f0b2a4a042698e5126f6137c16a89651332126c4c3863b054225da26fc59504c64804a81956b15e10a0e30c90e505ca0a0a10fce5123f244fc250849109a6573c1fe84e3043e291c62a8ab919522ed465982f929ed087e24884a1095a47e472884df2b9e134c1fe913f09c64b5c3d684810922128425691f91ca2137cae784d307fa44fc271821f25ae4bbc5008aad15ce2b8417c947e843f34bc5308c7b195a2b945f1821f1a35138e00a8d2b1872298463d8ae517c61cd468d44dfa27e124426f801513ad137e25089d913ba47e489f848113ae3b0c4e944d58b4a2202007c0d30786003a267d4c519010bde0f9949e81770bdc4b680bb13410bde380897f05ee2582076c8410f0603b452243318cde129419844bf8f52297a24dc01113b111fe31c866081570dec3ab935c80130024055414980120522118c009046111e600487b08413002410441d1801207420a1c009028511ce004921a88e3002426f446980123132231c009134d0246004809088b70024a5542258012089222cc00910a10f7e00483de88af002447040c980120322222c0091e0511060049586887700248c6425980120962049c009012510ce004946a883f0024a28441580124fc2208c0090d7d040e0048102873f00241cf440f80124b8a07ec00901f91016004857a8807002430643f38b024d4a1f4c0090cda46721eec2db12ed0f5617d82a11ad50f4e17d928e82b305642e8427784ee34aa1e6cbd313b108e64ec86111332254c3e4898680db16bc19b8239022e07342f5806c82434e9c09043c985fe2c321e3c15914c9087e17c821e8777489407d82cc84ef09dc69743b38bee17fc2a48e468763298c3298a66873300249224365972a07345f0433192ee0b6c4cc4325a20a2592163c71126890b1632b89a0852f17dc3de41ad880a1c920cac1531ac1058e2fb81ac81db05dc44340c58936536a050c5c310e1010e02180a0816b305c062406d8c72115a030c5f900d9017e310866480ab2d1468940099c1e0024709402181da0dcc0b140098042065400495fd0e2e36948c18d97058900860ca84fb09ea071c00484f70a8e17ec2b485730c12158400285e32c3a0a5c3af82d31a9257cc65d400980120b1c0108364801302d402a831f180e00240258061171e017c1d987ff0fe61fbc1fb8dfa816b0b1c03080090872017c27a802101690b1e004804f00be15a42b983091f82580c3ef40b591821ada030c5f30bf6197c010c00900c2008402f83071baa1f8c08a83b080130024192814f058e02d4035830c864b3624163c14d0c36002619885f30bf6002432f42c589ee13e40c6818f064a505428484c68013383c18582c70be602d42b090db00121b3425940098ad2158402a831f0c0e002416242c789c215c46a9836b0ad20fa490282c7016a017c2b9860909ea0674b0682cb048e4e1c96989351b1a226c4e2899729ee254205ac64b0bf615a4303860909ee17ccb118481029e12541dd83f509da03ac183839912161f7418486970112259c9d48d491b7202d46c78c1b1bae2a1cb018135051e510c3774399860e588c1dd8373029e03ac03d830903f60e621ddd6230663197444783310732383a1d9c4e51c190e6621c8398876337746bd827f1b550cc62b484f50ac213dc2f18330873718e4b21439980be192c2fd86070c1217cc5438d7b1bae57c44c043658e2e0c321a3c0e3068b00040d1405f80be384a198c1fb2bcd017e000805f066217ec2b484950aa5017e2fd85f300be197a192c5fb0c0e2df2168c4550d75017e168807300be03ac6a942d1866217ec2f9865f0002549a163c5f30bf6197c303962508ea0dac6a942c58ad215842f195ef2221039617489f68157039419280aa802f293400b8a2c856300a4a0a42978312460c94191a4832306440b042698b720a9a133c6110445085e25f909e842b1be4146803882770a347be409b8b722a4200bca3b0546293a002c09b000a15cc3048017287a0b4a04dc017000a007c09d809b042a17dc8fb92d6842b0b4410994128277026c17580168137026c00f8005002e038c41c40e79ae6227a04dc01701360014336800123864b5c0738109a3064a0c2a7409b802e001404d82d5003e19b400087432b8e2eec94181b701c60c2446f81c1120233ec2d0913907a613c410a82c481cf16e42cb839b1e06178a060c45d2759026e0008017000a007c43c8bbb23064a0c071941d230a2d3200fd43d000b026c00f801700024a0c002918f24f6039a002c0012506460c00f80172b8e)) (q (ReplayFast.packedGroup 6 0x4a0c135407f8ae200dc0218f51032e40e40d38e5d02da1374499827b2062549c88780cd01ba3aec03f854b0851069e0cb80370ae2080a0cbc0431ea203c401a80370ae24a0c18390312082302c53788150dc61b8439788331fa2065c037824f006e15c4183804318163d440789031208229bc371872f10663f448c18dcf1cba069c82581b71d7615ec06441b780863d440789031208229bc37086c900fe033c2a588c71ffa08b402b41a7806e0c1c0218c0b20623d44078904114de1b8c39788331fa21b8436486dd0da21cf407b904d006a04dc022836301ae468c07381a9034e3aec9818f8f116e08b418182b702c1069e03f93e7118e411c1168824832f1b2401b857123064a0c0218f5101ee413409b804523e2068c9ee904b019a037472e83631d76468c03f93e7118e039c823822d0352209207bc0431ea200dc2b8814f20a2065c81891f10346412c06e80e31d76397421c8eff01e2410453786e10d92500c07b9052832f15c401b905108723bfc0a780431ea2068c8c181b7221e0c1c06680dd1cba40e475d816d00fe1374479854b00223ff4383893681ef00dc2b883c128ae1e02059c0f7246501d628e83e1263901462188402806f414c0c78ebb208200dc7fe8245046a013e0008964806f014422980431ea2414c0c48f8f01ea063c75d804500ea05dc02780b3034e00bc0d280a1035208dc7e88355006e411c22a904d032e140a0d3c04f00ea140c02880431ea2069c826845506d6411a0d3d053031e01d40c48f8f1d7641041b9836f06d2412c82190470622506c19d419781060dcc1b7904b208650a41889212816702cc826814f009e414c820818f1d7606247c7807503ba143c0cd85030e720dcc1b790472096410c188833a8167014422980431ea21154823836b104a148c5674051a0a606247c7818f1d76020c0218f5101ea41040bb8051209a177c37086c9032e412c5fe942923e635d405990471ffa08b41e08aca832f0dd482980eb2082063c75d80750332140c5078ffd048a08d4437405180863d4482981892082063c75d807502ee053c0d3805101d6065a028c17720a606240c781a700ea06fc0288502837f414c0c7904b17fa010c7a881891d7605dc823831907fe0d6c357843d1dfd069e1b9836f06d20c620cbca0f00f63ff4122823510c901d603a83af1f1d01d60218f5101ea15c40df808900ea069c0a98196837f010c7a880f5037e01d482941978e86065a03ac17700863d44154813508a6046c37186fb00ea01c403c818f1d7641040fd86831fa23ff411a81ce837f010c7a880f50ae20aa414e81e102ee0d648269053181606fc3258485000a26121acc0431ea203d42b882a903c201e40bb93150c9606fe7a88135053a4104605940714dd069e1fa8e5d037e0d6415481e102ee3aec0218f51026a03d40d3882f0dc2142a0d3c0431ea204d4067807500e201e40d3904b06be0d8c821904d0d063ff4147941f0782483422e9052834f069c82183a120a106fe1d48ebb1ade010c7a880f5037e4b5c72e41bf85520e2c0df904a8717033c01982a900863d4409a81e102ee0e2c35086db0a150e2e1af838a87530d6415481e102ee15c492187fd1cba412c0198b4100863d448208045026a03d453786e1285a468c1c5d04306c6414421a904c86b305dc823838b075e3e3c15480431ea203d41d486e10d920d6472e90512486587475d942920950d6682883af1f1e00cc154904700863d4407a83a90dc204d41c5807100f215c41ac8b41019e106c75d857b87b2414a1acc04903c2468c1ae83588753010c7a881770a150d661ac904d086a410a1c5d051208e012415481e102ee0ea472e803300863d4409a838b20962d041ad91a3075e1b847c780f50a1729bc820438b8552010c7a88135075239741c490470742410c1c580cf07ea3aea1d7c18920a50ea61c483a9075e412c82190470552010c7a8813507160fd45fe43ff8f020fd60c790528717078444a42a9a062010c7a881f91fa201c403c8075123e3ff4183910f20720a4c000896f04fe3bfc88e8f8f18461cc20dfc1bf071639720dfc0750ae206fc8f841e387b203220dfc1bf00863d4409a81e100ea01e4075817703f61a0c7e88ffd051e078c7c780f502321b8c39788331dfe110c82841e382ee0a740219585055106fe82181a780ea15c48f880431ea2069c07a80f11f1e561477f41a782ee010c7a8807500f203ac3418ffd051e07ec7e881a7006604d402281190dc61b7437d872f03c620cc1168eff2b0a04547c780250102410434f823506223aec3549046808715c4021904b01d606fa1c5d61d20a1010e2b88043037f237c82940438afa3bfc2bd8307206204e482080a71f1e0fd401a81410ae201cc06e80e3033606fc75d8d631cba0e2c0be92f9127e24ec1c4838d08020ffc8218941008620342dd87650a16230a2bdc57b2072029c7c78141024e04041669041057215f477f8169133106fe1e0878120a650d423781be8afb4a642bdc18d20a515e61ba8682814f03fc0c2926e805300a4053457380f207841a6830f11ad15c682984e120a115a61c4838d292639722b1ccbb12b9093e12791108ac303c4988827d2b01156e75f90670786418a2a9c85f1d39142634a8680893306840cf807a86831df424c8509009a01441a084b909c2013c025804d10c6) (q (ReplayFast.packedGroup 6 0xdee52d87432506460c481814119f50cce4e8800514b6274415e83332506460c0a089031949080e336820286ab4a0c8c18141284e49ba199cd5d0e86329215ed2990fba03746ae410d8166460c941810d0c420a04237814114d2110428c84cc850333ec52d42039882364a086c9d1021a00149c4415d807a0e02086d44d1a220f94a6a86470cd618840898eed05660e642208e470fd2200c89940b3800a2742055d385242901564a989b1021a0ecc02a89db13b2261c1bd85a70c22160c9a487c30f821d5c3b7871d072617544bb821d04360a0202ac3f913ba01542508621021a0e242e680ab057a202c925815d0972190c2508eed136e02cc3f4415d81560e2402a84a102b902ae1d989b1021a160c05589cd159247a2055c9b1021a0e3c4e0405587f226c42d3810d00aa02ac240849504060ccc4e191e90d5a1f42199c3550bca136a101c5830dee279a055c05507f20ecc4d8810d04060f1419983f3139e190c3f48583071225f48cf9345083202ac3e143c586f6169c2c183c50eba1d6c3a986a30f360e4c33b85d5043a25721f9c33713da0fcc3e188430a5627a21f9c5a70c45080e02a89b1021a080c1c7d1e90fa21dbc1f94203871e270c2bf90cf04050e3e02a8621084626c41d9837b0b0627441c782030eae433c3e188cc80ab0ecc1fc810d13ea01544c792df22b51066259844887f30f5c95283d7022626c42c18419096e52d43cf914507f110661d9810d0712173420c854887f318fc31095a10cd60e2427089c10f520acc4ea84730a56112a1ebc9d9136204341eb85a72bad0f5e4ed83b389be00441d989d8857b0af427090c0876726c42d3810d0c461f44aaf89dc857b13ac20c410d87f226c204fc59b0765015602a89e480a700241eb82bc801b01140f5827d09fe043402986d5001a027a163c975058e15a44e642c7858e15fe8ad89848ad300444e5807f0c01080e200877109b105762118203233e05722afc7470f8218ca27dc4b526fd115e27d928925324c6a213c42704ea100a1d9c37d08ad0d2e84383499e5a05b4746407f8022222c8fd807f0a8d037e00089d680ff037c0ff86690c4a157c2118649080609d413982eb23f6222c008807f02420d241a592b310d10d2e8c7953d059d01fe8fd855f0cd2189421186490806222cae78011250215a4a5284471c8e0ecc03f834b099915a68fd888b00224aca06fc2eb23f6222c00880df0619157e17595cf26f6159c31291fb111600442b4855f2446182c06f830d04be5614a528c370899157e8fd82eb274e573c9bc937b0abe159c2b486250022561487685ff0c164e8c430844d06d24c522b4c2eb059d15661be91290809112e22593610891022e2ac808b09be171c86984ad0009022e91e91c30116151a2acc57f18fa31fc2c58c630ab231d490091c309c215a22c5cc7d0b164ffc63a458b8afe162c2d6838909a612cc2428453067243122c5c57f090a31fc30884db18c515fe8fe8c6a8ad331e41c4857f2ac6162c88293ff0bde05446008a3f0ad2318a2c5c129251204bc09688fb08961124016807724ed15fe34e84230922191c25b948d02b915f63e8950e8af723bc4b24571943e0a8c50e4569822e4dd21dac50b0769152e26f89dc8a2b0b4c166830907690fd6320853507ea568a082c64302090e3e1c48401071e12ccacc41058c423bb41cc880a8097012c082449980961262090c04b0241008602580208a17012c30e450380961c0a26ec04b0a0511c60258514863b012c18e40e180960382218c04b0ef9089602582248853012c40b441d80965072206c04b111d102e025840c80d7012c035405b8096016a1ffc04b13790fd6025892e87cf012c49543e180961e1a1c5c04b124900c6025803080f7012c03d4335809620fa049c09302bd012e025838b10410c662d3833480970c6402543af82fe3cc21d4c4e509d24322033c06714b50e2e00087fa86df3d1c80e845520450d66863942b21710d5620e868a867740341479056809b198c102855c8097012c0268cfa85530aa4822431982ee218a0aed31b24ea112423a862710c1041608288c902b90aa675c83c32091093e2cd949a848f39d472d822f1ca908de3648d74840711dc2fa84232a9a492a0e7c0dd01d2102c2dd807100e60a9c1a58872837f17248a441b7802200120d3c0051279065e06e87dc80ff11c4b1640558022137c4f3805512aa0bac881898913be01fc4bc4103a4de4b5432381028227125400a40f7800a4802073c005230101fe00893771a25010e2f78d42806f010c7a8807f006e3e3c0bd9040806f414c82880431ea2044c77f8133006e520c2b8928301ee411c07380eb1ba25864a3295271cba413475d9031019e0d742b081c11fa1039e0218f5102263bfc09980370ae2058407b904720960d6c07380dd0e86510445b95271cba0f9c10690311682091c2b081ef1fa1039e0218f5101ce01fa089c0f7208e010c7a88113111a110c21c904b208641343c08569116503de03f80431ea2064c073cebb02fe410203fc0431ea203dc8268137006e15c403f8eff028e2eec3ee91f11cba03748258ebb06c6065c81c83072062302cac281151f1e00b40778d7711ea0f043c086e1282e039c41741978ae200dc03f8eff1776397416a819702d656147c741978ae200dc03f8eff177613742b88037028e) (ReplayFast.packedGroup 6 0x3c4099836306c20d74060908120f241f428590570092047436e86d100ba476c647405da7ae25ec1d08822809300b47b08ddf051e06bc8064047a10a07dc4e8400f8092421c02e9081005a3d840358f0f026600d4022800f0236053c45b81892c663b1c069908528ce0584a41928301d201fc01b84b3086a0e2483c835f03ae40340f280470d560c8c2f4411b9f3e0174840806b1e1e053c08d8123068e0ab2091cf9f005a3d840358f0f01e204cc08793cd0d9e1b0c373893d031e3b1c83a808302320bbc6ad411b805a06447b0400f805a3d840a7800f02ee046c7cf81792c363b1a08dc00f029e42140168f6128ce41d406e817f1d8d003e007811b031224f208dc02d1ec201ac78780f10266003c08786cf0d86053c116805d21023e7c08c8ec701ba202208cc0d31ae9003e0358f0f001e3e7c04b82ad01c600040b3400f829e017484081890346037408c800f1d8d04660b08bf7099503fe00293ca801f00b47b0806b1e1e03c4099845308ba046c83e86e106b6003a02ec37301fe02047cf802d1ec201ac787814f01d6068c0bb88f320ea192c1b980eb029e01ec19a81e1005a3d840358f0f0266415c02e828d280d02067cf806b1e1e020404b41179cde374484240ffac32421a035c0212b0a3e7a010c02d1ec206440168f6101ea048c84080eb01fe01ac08b93e909da0dcc09883350232008418641178246420407580ff028e00b47b0908327b6421c83e84e706ce004c23881d48043048c840802d1ec20dcc0108117067501ae091908101d601ac7638137210901ae37081232102051c0e3806b2071071e0168f610d92048c84080eb028e4f942bc900c824703fcac28f9f02460334074803701ba3b1c0718e6f00660e9c8418363038e0f0403983c320fa0d34017802d1ec205e403882291aea4f9411681d7201908a609180e31cde03fcac28f9f019a03a401b80dd1d8e00cc1d3908306c6071c1e083c320fa483483c838d00e60d3418786c70e821a420e3c02d1ec205e407a92e70d8e1b7ca3693db03ca41f40c3d12b2019048e1d39085024608a209bc1c7210d048e8418363005a3d840228231026e061c73793370d8656147cf81792852048a0c3d085210600b47b095851f3e110c83c87431d8e05e40c38123a0fa051c0168f6106d62474091868303fe196482b4231a10a420cac28f9f028e00b47b081e1088641e448e907d030e08a68438ec7038f063c3b5418782f20b4207fd585210e061c07f907d210a11b40a38ddf046103fe7cf80ff20f20c440168f6101ea0e9c841836108a6071c2ef87b70dba1b8435a87450d221b4c1c483c107ee42040759516838f00b47b0817702f21f7406e8ec6832305ec83a418789c2421207fc443210902260448a5a805b00b484340ef855a3e7a040d61d055901262749084805b063442c818d005a012473780cf01ae0354763908120720f6412084e704521332016c02d1cde01261899084805b03fc82b9083027a029c1a78f9f02820634024907d08de061ca1a8831005a03bc7879301210201bc1c69079038e09349e5404981fe415c841813d06ba00cc024808123461b540538f9f031a4c0c94c8f0e8103029c7cf8081069e03fc82b814103da093481c82b100d6420207fc18d1bbe11642fb82bd069e03fc0c892fd05950d3e0c692991e1e3e7c04b82ad0627038c46e42bd857a3b1c0c6893d20ea05f40538f9e857b037446e908485631b0483c424da0ae07ac1268fdc8503192c002418786c603049809080826304c409a807b20ae07e40c3424da0ae079c189900c838f01246b790ff20f9061e0f9900d00f20f8401b807125060cd40009075045e25941228187031e1d0c8c792010bd2158a06dc507038d03061ae836120fa0c5483c406f94fa4c0a005c37d0c4e0cbc8c482810016180c226837700de5344203853915f21d0c06093ad22221174158406f8502189c197800b0c0611341bb856b0b363f641be854f27aa129c126807b299e036c1f683292829002e15e80770502166c313832f1fb2439c0d5841f0a9e129c005806f00ee10a215ec2810b36189c1978fd92312439c1be824d299e1d0c0d58329075607bc15e8149083e009c2e4911123d6209c9ea941507d6132c0008333862e2592126c375081201ea060c59b299e1d0c1be824f049a030457c42818b36189c1978fd905020dd42049638857b0df433585c504110a0619790e70b36189c7ec94cf04d601bc5839110840705dc0f141af862a4fec1d193b30a4606bc1e5840480b707fc02d416789d2453208bc1f107cd043652d82030666043408b864303a1045e52d8333021a228c15e410d82ce0ccc52d81170e86357408688a2822f045c0b38f2f1dce04cc01a804523060ccc32589d11c8205b47cc8fa9060e0c247c88f8b03da035414080dd229a3e9c1c08fa3069e3e1c147913506c60d847d28fa107421ff21a7d12b2766148c196802f07c60d3a1c0c133006a01141ae960a85030a040b3c33314b6080c0b3437b8bfe11ca08bc37b0666296c101811702cf05043108440822f460c3258a5b0406274414080dd0fba068ca93914d026232940f18d05070201140b38e2d1cbe39cc01a816906c610dc1848e5903da036408b870c82cf0114019816b02ce035c21b8f131e020c241b18ef723a607b408bc117091d0e0677081671c75))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc1678ecd1fc650f473c805d28e6033c0064075814e01d2022c04504c6011c8c1804b0612440c008947080970c240354045808e020401c830b20ba0c2400480450072025c05b827b00962ebc8e19109251e31e2025c27b143e18dc3bc87d30de2034c80a804b051e073496a818318f245b40578ba081a709440e58057108e1a4c7f1802b034a081493781bd1ece4bec2c340b7812e09ec09c8045007203a406980db00ae211c7f1802b03d649bc7b380b70dae1cbc15782a31921036e13d8139202a012c0f381cd014e4b549378fad004a216c06186d71d9a1cbc15782a317ea289c8b680af179d034e8e1910906ca405205bc4a50f71011605b857b008902de0238081a50618940404039861203a418580b701a6036c0048039014e49bc012810101860b348038f971d820ae411a8b2c80730c2c18480b701a6036c01c40efa4fe1034435403980723d72076c2fb05e22cb206dc84722124e9c8e1846701d9034e1848009016e025c18580d304fe3f5c0f790dd200e00ac149926f1eb9035e206829681a70c2418580d70d12034c0ec93a7231e4374a1e8fd70442398a06bc30b0612035c0238f5d0526401c11f8ec102fe289c9008733034d02de04b8309051a02dc022827b01ae036c9d3918f17ee4374a1e81d91e7a088471f40db861202dc04b804504f6035c131828d008e036c90091fd0e6600145f280ef05e224f2077cba717562e8c00a8f7881b7011404b827b01a5035e05392d5231e47f4069c0d305fe0bc45d740d3943e0bcc51340b7812e02dc13d8044816f0a2c1468309016e4e9c514884701ae0bec0698a2681af2c3c069d2c3014e3d1a05bc0b705de0bc450440b7965a0bec50f4097812e3c64185828b1e0d025e77a8097008e034c05b8f1881a703a40a08344816f07bc05b40c985de268205bc3090012025c0538eeb05720c2c783931f059e3bbc13c8970812f3c64772830b092d020618486810fc9012e0258f66808f011cac28309033e045407d82cd00b5011e023830900b74f84035404783fe126424f8309008e067c0ce80e9274e016c22484e124fa070432680ad069624d203ac2cd04ea49ba037d27d24fe58d2035c3310011019e7d681691e31017673c816d1e31014e531815518f9012e1479014808f0c249f08046809325144cf4047808a03a412f819f123a10340ce830906160cc49d39223231e2fdc86e80a70bfe182c14b943d2b0a11ec02388d1104613841ac4047927a2e3402380491292251c4ac82ff2a210126172947305fe25ba023c95b131e0bfca39404586120022014c315005100863a18fbd0042427a01acaad02aa2802010caa71d1605ac0108001233e3df4183817b20de0a34518402d8c86394a009c3770d05003e06e8147022a009413a92c1018500260078ddf00263b1c06980cf01a242047379039210e139c84280090bb6014a009c743001e39bc06b90811bbe421c0c783d909ce460c064400f808e134c0168f6100d63c3c0788133001e043c0009087000a012422988a2801f003c841802d1ec2012422a907d08a6004c840908706c601ac7878133006a01146ef86d52346012c82b856103ce07b47ee900d207206a4291882500ea036c865823b0809012e0168f61008a01ac78780350266003c841801321020d8c36a91a30092115483e8453061600dc0f281868093003c841804b1d8e00b47b0806b1e1e03c402e80490d9d01760168f6100d63c3c09980f1001e420c02384d3002642041b1908700963b1c08780050c9612343b380498db6046c2ef4013a10e011c269806700ba41f41b3800f210600b47b0806b1e1e03c409980451bbe03ac0ea841b071201242298483241a0d3400983db20f20c3c2db8573064201ec39f814d0db2044410491da8093017483e836700ce011c26980eb08360e240258ec7005a3d840358f0f01e204cc0248059021e05e436a8f9f0d7a50c408b4049808e134c02e907d03aa03ac0079083005a3d840358f0f01e204cc02280490102025c0c4952720ae07b42f0903880bb019c02384d3001e420c0168f6100d63c3c0788133008a0d7422a9087012e03ac02e907900de03bc1c483f10d6a1da405b40ef81d6106c000918280df00b47b0806b1e1e03c409993170712545a033c02d001e420c7b0806720fa11541e0806b1e1e01bc0759087008e134c0788133008a025c02e90790da61d2c3a486d10ece043c05bc2810919025e01a92bf0c9603fa037c00f21060d7483e806787a2421a025c04b210d01761b6806e8097011c269800f210601ac787802d1ec2377c025835706c6120c840804904060162025c04700ce42040c7805d011a22dc0b08f950096488a02ec0dd1f3e1d0c737805d06e201740358f0f005a3d8405b806f83c209340a6807a80cf134c6ef818f06ea078a02ec02d1ec201ac787813320f20e340374047801e420c0168f61008e0174843845520fa019c0358f0f2842064c0774067805a3b1c7b0811b00d601740238453210e019c2708097018350f4411405d808e003c841802d1ec201ac78780f1009201743db80c11d8e046e0bf9074818305dc0358743210e037441184e12a4d01760238049001e420c0168f6100d63c3c0998035008a1ac482b800f210600b47b0806b1e1e04cc24587670ed21b6c3688963053e5162024c00f210600b47b0806b1e1e) (ReplayFast.packedGroup 6 0x3400480370ec6017418b80d710f60bfc53840b1800a1384411401f82d60c1c058801f001205d419840b1816205ac10081732a7d05d688189a282e70c1c93e81692b0a00040088157001202e606b88ff017221ea058c16901fe05ac0d083070402055c0b49585274e0b0c000891b000a196c32a84110cba00440568f951146108c1d5844d125a57b40588463099900760b480a7060e08040ab801102c600040068c3915ea03fc9d3813908d605e40ba89bf1e6e482c00e416b840224720b1c169060e058c45b416982d20374183816b00120004198807519f6035a0b4c16902d60c1c0b94179987226fc79b817504362cd453f4175a0663d2c1498ff281730bfc05c417380020cc406b80751ad233ea0b5c3070002004415a93e1250505a6183800882af055c0b1c001001a03fc1068165056a058c09c824482cb01c417b41638002003415a801101ba058c0ab949f041a01aa0abc1570569058e15a8011027201aa0abc011231e01aa09dc1d72272452209cc00d274e075c0ed820d116a037429a807a826f3dec812828f20d904c65da8c13054232ba028c43f00a1048e88e83ba8243070c295910c823b4fbc32f401980020064224811789ca432200cc4490032053c00680372506460c8f88339083a113c1db87971046189c18381c920de3cac1328e8a8033202c250801909e50456197859b241e0ef41ba9320822704e490c410d821a276c08b854a815307bc054410d822e27744a981131382108c08e87c31aca25dc958810d13a5044e08a89d702262764308811713ba254c2c281210b5a06744d889d12a924da48934121927a254c08a89d7024252744bb83ab05ca2ca434689d28243044c11c4117822a275c4a9811313b239444ed86110b4a18ac2c28117271d044e08a81130242261c4eb915b13b9044e72889db022a275c4a980fd0c7e044cad081130c7e19ac39982b312ca25dc20a82e50892541c19789d28243254c00889db0f9a1a8c08ed0e512ed045607e8115295e04744ec84170889047607e8953023a0b54342811713b5047608a840701fa0df490789d30c26045420380fd06fa483c4e988f7063e254c4bb8e5121b2157c4ed411581fa04541ce89da822b254c2c789b1022a27742d880fd12ee0b9487287bb219e47a44e0811d2872276208ec6211016190c77684170731045607e85b9022a274408dc00d2acd0456a2689c123c227644d8859709a612143af9181238617f44ea87a111d20cdc4e990b3171214ec2a040fd896212ac4e880fd13b627744a9811513b2184494f87c10e9e046c893944d1381046e4a984b113b612ac4e8811513b2184494f87c10e9e1f0c3b7858f01fa27744eb9127138255241f289b0822b12c44ed80fd13ba18fc4a9873323c225944eb85a904a6044c286830b006d0436313832f21ce058c0ba40fd930e18dc08680fd1332254c08a87af022f0b944bb41158cda16942d985ab0b62275c4b289d51362165caba41118b66263430886ff2b25043e30889d8821b12c44ed40fd8962276c4c383dd05e609c431b81fc819314ac00540a9a90e149a04cc207019219cc054403581fa026404e80348207139c002403580023ef403f80348133561407e809901fe0bac41140ff8002058207ec389118903ee26981610f1a0ff427793b9249503ce1bc810c81df1a6426294f280d70bb403540db826a158206bc001078d034e2fb837a81930b5c27840b78cd6040a056c4e10965025e3368426810f12f427c4083801a0c32033c38b0449011e0128258803f0044035400d815a007c1848009001a011c26f898f00ce25ba023c01f008e0c24185808324fa03bc002408382c2007c1848009001a4b0c043801f0612002400684df0105007e00f809680cf0b944a4401f8612002400680b7003e019a05cca2901720b9c81a401f861602b407480470fba0c2405b8009001a0f1c326887b00ba0c0405c9223231e035c00f834881732c941738a28816f01fc1848009001a021e33a8087150902b60008097801a261a041c97f12de0b6c4c74067941a0b84551404b8846124c1a1872a8037006c850400d8612011c074800d028e068c611804b001a0c2418580112aa2440c3348147233e045401c862502e603f2024d09f027641ba01cc215064d003604b83090616002401c8067042a029c00681691f120a2c7cb400d801a0c2c01c8067042a029c1848009009202048c7870100fe2e32040d27d03124b0a024c309001a00e40338009016e0c24040826300920cc431290db23ee159c0b29477076502064b287010191019e00683090012000498f8067059602dc14a803880cf0c2c184800d012e03a40cc8aa106ae4c7c0f8800902ee06c406b8181108e143c131837700ce203c09082cf061e0cfc0c2818921720d643728f7e80cf182c1989103294a1c1201cc00d007206248504039810200e404b830900120c2c82e827b001a05dc02380671f5a03cc42d86cf0d861b9c0228f670522071422980b7214200240bb818f1d9a020c0ab82bb015902de26f8330815b072c12884c7078202e4349897c81030c2c0068327008b06348504039812e0c24004830b20ba09ec00680e9274e000401c8327014e20e486e9473128d00e6184931f03de0b3c0c4943d0159003604b8309061600e402293a700ea002482e87271ece0c9c98f8847047e)) (q (ReplayFast.packedGroup 6 0x7d4a0b82a7005e147a048c3052821022e94c8d1880fb06546ae83af1d4501562e6924c809f0154025c04b0002014a025c07f0096394400880230069012e029804f00fe00d4025857100fa0a840088005006a0e24344801104560274838813f1d1901f6518804b80fa012c01a82f9009e1a3c3e690e100a651ec5ca404b80a601fc03e83890022001454b809d009501f603f80350d1201f40b080f280fb01fc027803505461de43e986a501160e2403f807c811700d402784d9001a19441c3955a80fb013c01a8689002209dc62a84010afa160c457803480a7013c01a807f185100fe3918298806b00d44ee803f00ae014a01fc03f006a345a01fc03f000200442698161006a133c29e403589be01f4029803f006a300454f809d05ba00045ca8099146100d603e803524aa022c02984fd0022151c9009255009e142416a80a0806b014c01a84ad036d022e0298035095a0044002805300fa00fc556801101162cb492a8c7910561e243bd92b1174901f626f807d00a600fc0088001000a48040488c0114622c6454f82f50581024603e8011000a480492a809122060b540008053007e013c3d380a1174a31e45968a3f054203b48de40a1800202844558a211426290c52f40a1951e2b8c5218a7a81230004029803f18ee29744558ae080fb014c26f8057895a00d2029c03f00a6015c72884df18aa01f465482d5002247e400292552402304c65581310c762cf203ed10317720b640044053807e014c6408c5509fa004403e84df0122001492a8546812301f48ae84af05aa17bc8828b2d18f62e94a838aac80a7015c7288bb509be0004027826f00a60a844738ab880a72a64515815500a501f626f80112902039a02bce511965014e13792b1040e0b5ca7c404f9ca200444ec807f0022013c00280010121013e31280112b9e12b410f91f917ca126c0008035009e03ec0298c5d19721c640dd810b1f062c8c212404f802200d4560404ba5ae3a32011cc0d195d000e00180830002015c02580030012003401b94d5008a06640cd81770162013c48f821900460624050941300fa07bc7f18f3d1d563e142a6823301a208dc37440a183de4752011c037043a02c43c28e2723aa39e411981a912ca008c9d540578096000ca6a819905c6063c0cd8001033201ec0fc8045001a1e142f4804f92ba02e44ac404b800601140cd804b031e020c06283348097190c0018009033a0034000806301620484025801100a9012e7088fef03a209fc7954003860e3bb402b818f031206740008307008a00340bb80a109ba013c01b804b045a000c02ac0fd0965000e84f8fbd20de3df476d80f501a2000a025c00d009602c2027c0a109ba015c0c784c100025354022800d0332066c17580b1009e012e02581dc809f02c44ee81cb009e1cec4ec80552a1e1f448dd8517009639444d440a180f2015c0c78001001a06640cd86830161015e0cd8199001a0674022830700020cb402b80a108ee0dac0cd8199001a01140008307065a015ca6a82eb0ac61e1403d803703f61a9a050c2eb29aa05dc051873b0b2a0ddc312867f08e203f421c80a101761bcc20d950281433d9c4798f1880af0c1c022832d0002535422981771efe4284838801b026a264408f86e30e7a263c0bb82ed12920adc0888302809f04e412240458316003402b8245008a063406b804e80af0634095830700c6467c02b910d1911015e006818b031a0614022812b060e0664092919f00ae00dc000819b03a622d421581ab24ba1a9c050405780c6000402b815712c904969009255271204920abc157046616620abcebf1d2209f475441398af20e92095c18d025604e40958045030a0634006819b02ae075c0f9808282af015c59795c711a504e692a92850105008e45a8577004502864a5895c8047446c2e180a10c920d0c011837707fe11d2095c083031606140068199231e09140f9806b00220ad2092cb3b0255035e3c98eb1045e3ae205cc0b9001a0c1c004897701ae16541da90f313320a8c16b894881af1a2432580b9029a00341838037053a0ad4a9f81f903e6035c39d864d0ec6255a06bc9770c2a00349bd80370b3a314c96b8763112e1c044a440b9817200344e88307006e002406b807103c207e44bb86150662048c32691d515fe1f6c4ad862b24a6135c26c8653090e122412e40d78c96466205cc68900b706840ce893d00b624d406b8307001a05348c7820d0172059409c82b480b70c1c004805b274e25dc0918f1904fe11ac7f1405b860e016a07fcf1904fe3f8a06bcd3f058902e68c7820d293d02c61228332812305840298fbe80df4a6493a401d829a0072031c00112ed017600680368047083c04884330495007e18b8039141500760b4943d001a00741da81690402007c02e80630a72196c297854323c210c400895850002246c01184cd0ab202b42254063803e05a4ac283070161017632e84e50009007e00e8163001a460410083b508a205a4ac2830700ba0ad200ec30702d2561403180110402055c00e92a5003d0176008801f8012000405c401d82d203fc031801d060e08040ab801f02c605a4ac280010272017481b863f0ade1714165860b00de029c183800d23e2035c98c879d115a049483f40d7802202b4ac787e91145017618393a708d6018c100813902d2055c00881632b0a) (q (ReplayFast.packedGroup 6 0x2c427092fd01f2030200fc03f0976487c2ff86450c8e003449e801f2aca0b2418b800901ca04fa00fc2cb003e52740ef4085807e12ec32286470bfe4b0458d82cd05a6026cab28081003f003496a8307003d020696a8cfa807f191c01f80890c7e00fc4e8800502ee18fc3229181021100fe01f8081010a18fc4c38005218d00fe040803f0c7e121461d40858c8e0054040863f1872460400289868103020401f86450c7e191c0598091016e45f47ca949d010a4eac43e909c810b085c0ed8079173e0d4404240b7962202460598081007e18fc32380050122565c49e40b3816618fc002804e81672c4493e80810c8e45f43229283060e1a6c0694081810202be00080ad809e4322040c5ff0b5a191431f864701020014027818925820b4c4b282132aca024401c83052a7e031c18b40918bfa17bc9d4931b109e0512026d1ff21ca00d201fc647007e0134569804d0c8e17fc25d819d158a27fc54e809114f202bc17d8ecd013702fc90f82d28123013432385ff153a067425d86450b8e083491192c1240245f403884e1290602440ed8216809b19142ff804d0b8e0834960809b09760674a4180710153076c442407180e2097c904409b809a00fc31f80b32401013601f86450c7e191c0268c2719ee2d6c04482fb0e1233e40599180809b1914323804d1942067404d8b112906077c31f80a9015a12ec90f917d001a007401c8317162d026e04d819d09c212ec2f792d3016e21da056c9c9130a25944e5847d138d02a62dc811a813706743238a5080b300044e4404d807e191c02680890976013432380592372294202cc04d0136191431f864700b228445298a5708fa295202cc00100b1026e323819d145d013601f864719d205dc1c486450c8e12ec96b804d23021384a4e81df184a03ec5ac86630b22081404d89c70aba26ba04dc00d013a091a026c6450c7e191c02c8173009a30bc0b18c2b162e30b412984f6809b02740268e7905f605545af8b630e6e2d1a026c59101ae2d84663804d19fd016631f864707ae272201fc0a90c8a18fc32385ff007e016454f8ad915aa2b5c30885810e1e29e491182d5151a00ec8f14059815200fc322864700b24b743e1876f013633fc056839516bd026e04d80a900b24b743e1876f0c8a191c31480ad01b2168c133839510ce2d1c65080eb00162d7206cc0ad0152016401f92dd0f8646ec3238c2d10562d82056c05909a618fc07b409b8152016431f92dd0f8646ec26986450c8e30bc680882b01ee2d8a02cc63f0c8e272c3228647138e191c4c280a9007e0164323896508fa272202cc6110c8e17fc91182d5242a26144bb87c10542537a01fc5ff09a6191431f86472302001401f92c1199e098ca32898512ee272c4e3895101360a8491489c4807f18fc2699181000a191c4a8863f09a6460400280a90c8a191c31489cb12ca271c4c281cd007e0beca8a9014807f25dc150826d21ca0a0c3e08059007d02a6269863f0c8e04c405480ad0c2a05ac06c80d72302001408f40d98c8a191c06c81630c7e04c431485a30b0a3e343d5936b09ea0552075d26325d21f0c8c895aa81d3003429786f2810b3dec93990c2805300a40398147010a06842544085887210fc3858029094210e40cd808481a7077401c40858c7e13ca014c43d01a613a427680290f2e0edc00684e5010a051c1bb807b03f6578c4a64029810a034c0ce893d025210f427484ed09ca0a6c01480e925e201f2014c36900520d441a681ad0e861814a3185c108b503a63a183ea81a702143ee81b3031e003400980b0819f007404140858002059c08b914c80430edc0429436800f001c0a38e111f7a00848628d6f1db64b5c7458033019e034c201801d20de04f40ba807101d603a485f803706c607b48d186a10dc21b0c8cf8f7d0b1205bc07a93db023242dc116852503b905d60068179008a05d20bcc0211a8a05ba0bad299154d032e00e805a817f0834065406ba74e075c0359073207e02fc73b821d153d01ae03581751ebe3d3c7a28f5b043a0a2c54f417582fe3ae475f8ec5043a0a3454f406b9c7a05fc7124011802201aa0b9c01111a105ae0088ade82cb00445db4163802230c20acc0111709055e0088a5882ab00445b2413f8022286209cc01113e504c60088d0a825700444ed41258022256a090c011131d047e00889cc822300444f540fd802227ba07dc01119e503ce0088b2481db004462840e780222e2a06cc0111a05035e0088d0681a3004467240c5802234b205dc01105d902e60088b9a815b00445ed40a980222b6a050c0110b3d026600884b280af004407e80ac8027053c009404b8022299200bc4b509c2005c02580a7288221da025c4b9002e246c25b84b509c2299c525804b020a298a025c01102b2299200bc04b002e138402b8f7c80ff117c23440579f7a03d422984d309ce139485f90c506c61eda025c01709c200842c4401789c2005c7de80211db605f484f401789c20504006803709ce11bc230845309a6068400b864b003a42fc06c8503218a41bc010871b050a07b409e8d6f091d005e27084b9096e139c0d0814108de12d494c8127217e009408094eb216e3b6c55383c3169a005a011c62700450046008804a80a74ac461a4035821a2532011d0e7065202a2008c07f002200d402980571ca2008a017c36b0a46) (ReplayFast.packedGroup 6 0x189c30c806700a20a7433c828880a34c7402884c71a46031430c858f21ca40a485c87c30f76144c28891bb219e4e3c0358d0880a319b400f805110d5019e06286190a5600f403387890f9a4894441806b1a1246bc67f406b818a01ac673839b19c501ae3d491e91a95019e30c92a880b314ac01e80c50082016463c8bab18e22ac463487a90c3202aa02cc52b021600f487381b5018a01645f1858f0216439c0da861904de278202cc0c515262bcc5668ad70c3209bc14391cd0f510106957881c807b0044336832f0c4e00f432193d50a5610541cc849c807b004421190e703f60cbc313803d089a0104324825b0a9d010619784230c4e00f4226919f0cda487404b84030fd201dc139824f0a3a019a01ec66d0846439c0fd8627163a19249278402806f007c8824013a3c200dc01e8013008229548e18cff0c7e44145b08c2d2a2a0f4a020d1e1007a004c02c80378c7e004c01e9105001a00dc02080012a6e2592020c63f007a001ca7940138026010202bc073006d004e01e8012808318fc31095a100ae010401e9105238619ac036814300d608bc02e406d8cb6050ca8a836e80af00f431f86970b8a470c98e40418c7e44140038b67008218fc34b85a1220a470c02b8b2d00da01c41fd815916160b6c595407187f611fc05287a880db18fc88286970b8a2d22035d217211d015e01e863f000e53cc0008070808318fc88291e116d900f601e92a5098618fc34b85c5220a470c041928501064b4c00e8040807b001c95284c323c2470c01e40498a6e14d432083351e4601ea01ec30723064a0c8a1802c806702ec004402f85fe0bec5414025808a03749378025018500a62fb8297005a004a001c01300060ea40069305029e12548f881a32506037401481cf006601740178005127a015c43b402f874a00bc8508edd1efe05fc12a402f83ba00bc29093de8067004c2308465029e000c1d491f10346037498280e3019a028c02e8d6f1d1a41c485090c121723b7494c803303da0d6c11981131e5900a600683a90026000c941814f0346037401491f1092a028c2408d2b007a012423283eb2ba6337467380d10c56082a024c03d07524c1400980a3003630e201ec3a90026000c0a781a301ba12549f980a305aa1204230800513a224f407e8cfb00f2246c02b89ab00fe2e244d14029892a47f49c491c3000a0774058401982f63dfa009c0190052004c1d4814f03460374941800d0079010600680b0807b0044451949d0276091404840138032066c00680130092063c0584029875230da00cc00100320ea4451833880330ea419c8621029e068c07180dd23e200a404d8019007a19042e0809707de0e141be8099182900f60a791f1034603741f583390c42460c01483830636010404c40198032292c1d4833901364a940408621251200a4325814f034603748c191f1007a10b421a809900d60d4c2978a6080d70e24525814f0752068c07180dd019a4a0c8f8800d260a0dfc057855b0aa622a403681b903da02cc0789483112a502409d828f203500f64af95d4803300a401e842d085e006201ec029029e0ea48f881a301ba038c19c809b251202dca0080af1176192c0669283001a4c140369483027600f483681ed026e42f479490b506b61c3201ec00d01360ea419c9289029e068c06e9283005247c407180b7280201b4a41813b260a10d404c958f007a092405e926100d502f6336840e80db0ea460a843501320574070827300d902de1d4814f0346038c0148f95188d026e0b0809a816704d40998f04815f00347a78eb90552292c0bf903e8153428476e817f1efd026e1d4814f0346038c0148c468123212c4b2408f9b4233ea044c0ff0011021613080bd037d02060258089010a0202044ca5114ce292c8f487d1237612fa042c3f507610206528804b14b6292c04091e914cd020611387d080f3163469b405b80b6020a039c253153d01c600f832480930674057403fa1ca1f0c3b78394802b007c3af4007802a001c900826300e2139c01f40158092001cab18015220a021453040498976001c90084e1220a558c00a8c390bde5574335845729d60034013820f2822012200ac007220a17bc90084e12aba12ec8e195630cd617f42e39037002a111c039808501ba53ac7e2820f0a0a1012039d55d000e441425d91c32ac6007c2e3903714c601cc2698a531036055c5248819147a0b7c18c4073800e558c882920109c217bcaae80150976470c0a8866b08ae353a038c0072ac6171c8e184bb00e601e404787d8807f001c2e390372386178c13481f518a5001e0ce84bb007e1d7c00392d30109001e01f875f0bde4604272801f0bfa138422385b9001a24f40b09567000d00fe03891c32aba12ec61c803f14c101c6040800d00e10206aae8089097605dc969808122fa21da042d55d02ee0212044c4bb02ee4b4caae84e10d320216040801f02c101c60ce8a13006e094c500406d8c1609d41bf8030807f33bc5b68cd300da348a00fc03f033a021400f829d007e020c164807109761914323917d243e0034a4e81df00720c5c58c4071807e12ec32285c700e1007e042803f0976191400f85c7041a01c6ab18071293a02a200fc03f033a17fc01f84bb0c8e45f490f801f001a0224165830720ba3b040bf8f5c811300fc25d921f0c8a15bcab282c921a6)))) (q (q (ReplayFast.packedGroup 6 0x540d083a9033e083401a800b05aa006c012804b000e054ca41949f1f2a0224011803b288202341218031020e58449d9868309f600cc903950b06b21f1465086ed02e202740508a9e8077009403a4037819e002a013d49d0c9d006e00d80258002002a00dc00b003a5274106800d002a020c001801b011200a494182d30c9e0374a4f80492c21006ea4e801b0043002ca4e820d001a005433680050206021c270819f034217240df83df012a3514b088683004214b401380248037002c00e820d006a001cac285550036322405c4035808a026a009c06f01ce0bec076400b8256004c00580370d1200ec26580ac8027004c03189530b1e00fc16a803713b250e42d5803513a900fe01b868900b500d6009858f0016012c01b806112ee008c03c94850f863594029400b80762704008800d001600dc0ce89d1006a457c8f485b312ca452c4bb80231376253c87287c113061d3c12b40358016043c3e686a3253e1f343518034801725dc30c800b0f9a1a8c0264035a3fe00d2005c013006e00fc8af91e90b66259400589b0807f004c01d89770c3200dc670898512a2163c172889905fa26bc00589648077004c008898712ee00ec0398080807727644a9803b21c900de008801513b9004e009803712ee0b1ca8687cd0d464d14095403780ae0042009c011007e00dc009807b0126013c86484cd010a460c0d1914d11be549c21480690085024e03d803f293a00dc0098491011308340cf800d0196068414b850305a65844a4f407b80f600da01fc037007e004403dc19d010100fe008803f00af004c4ee403f80962594095830100ae25dc30c803f0aae2a7a02bc2d512ee522c02589650602015c041812321ba022202bc12b12ee1864025896500ae04aa01bc037002601ea01bc999006e0f344ee40818cda013c082407d814e001a03dc97702ca277409589d909aa254a03cc02323c501d6054804a80df0c0417f80f280af201c02b4051a60a020a023c4e1000d00de0098010804b00dc019807a80330b4c2b3856f041a11e2003c0192532001c2108fbf0126012a003d0a1008e001c00c8fbf00960144012809280a3012c028899880333efc025801921410096012820d0135014617c84ce808f01f40088075002201f4941918314d2385400192d507d2011c2fb8627005601e2023c31d2b8e460c941814114d20d54006929900de113404c83ad065e049c04d813b01020404023856f00a101f60258d59009601f40cb8743188e013a032c3cf00c902865468c0315b9026e053958324dd025e0bb8a29173a0bec5874093a14205f476e40918e862a9a043c4cd002e1342025c04b002a0042025c04b14cd014e0298a9e8097012c510893d252228c43e0874f0f8635940438a0114be4ac41528a5d0a56298a043c04b144224f49b8929080271734009400b81d2002a040c23d001501fe2e693b080f3145400540778876002a039c341001501c68ca800a80db56d4005406b8dea002a033c2a7001501962b2800a80c710c400540618a52002a02cc52f001501462e683be8087173424e40418b9a153a01ec539001500de299800a806714c4005402f8bba002a015c5cd0aa1009e2e680a08047184430c8be4802b0054009401f805e2a7a009c037004625940098007003e001434c40238026009c00f8023000e007c34c80050016009c264808700c601741168253055604944a786150445009e8e194d50016009c0258a6314be1c3c5184027803e001c34c8005238625dc013811102420f5409c4027930e275438789d880474764077400b801634440158cef007a34ac61c80c50c22008c01387c10e9e095c5f1400b818a30e40038d2f00822984019877900161f348058d1a8083134c01583fc80670314656858d000e34bc01e8c391a560f24530402b81be29840158c3913ae00f40198647000e0014a4e92552542348c0ef917b16d900f60098033818a2f8c4eb82e701be298461c8d2f0ef21c44013402b98f6554c01387bb21ee275c63d80c505c200ac61c8995057e1a74530402b98f630e40628d2f072e275a013c0c523ce4af468d800b1959008e0628be305ce275a005c041007a439c0fd832f001612ac4da84490942128c58e840b0169002e01e800b004615b42ba90e703f6070401381ab00820cbc2cd802b08920ddca098c9d076d00ae015804f073e0004965809309920e44a4e80ba8047008c87381fb0382009c005832f0b36189c019853f282632741dc40338b36093c41383750e59008e005803d0c4e0ca4a4390e703f607040158c1900820cbc1c480c50a1e14ac0328d2b098e385485c90ad067a008c2b6851b022a100c027842d000204bc1ac402387120cbc03284c70c4e0ca4a4390b90a1e42b419e862f1e5a439c0fd81ab0046018410889b51d1a1204027816d0a89002e1be90e703f6002c2e080328083010c064804321ce07ec02c854f0b820df4019c0c5029219b40208032808700f402890e703f60cbc31383890652521c02180590a9e143c03284c7217242b419e93a918920d62032c6450b7e008a02cd0e703f6096a021d0e703f6014401e825b0956439c0fd832f0a9e0164021814b04d5016625590e703f60704013832f004602d403284132221014602892cb021901465728be3018a163c02c90e703f6070401581ef183214ac085803d036a) (ReplayFast.packedGroup 4 0xac01380170036005404182d5004a002c025800500ba025c009801f04a61f1c3dd8501219e00b417f91af004614ac58f402d97022c9c30f852b005a545496a80388057009c00b801b002a0094025800b000a00f404b8013003e140461a82ff05f62e02013c01b004a001c02588b7004e02a200bc01700160004003804b003622dc0548017004f002c000807c80472a7c0298c350e8e541c3e0934a802f002c00b819d009613840cf801b025a008c45b88768047067c0ce800b002e04b4025801b011e1384025800b19f6003c553401b801a006a010c017000d006e012804b041a006c01a80212b0a07a2010c0370006009400d9283041a00d40108023004e01c403b8059128601aa013c20d006e002c00e801b006a000c010802300520b4c012928300565104013402b806e000c00d820d006a00840118025250617240428095034600ac024807e805714aca4e81da8047002c01291832506001401d800728820234011802b013e1e3c195809902b5008e012800b000a001c03b8f9500d5008600580250036460c941820d006a0084002803b000e0374a20949f0b92008c03b8065005e019c291806c8047083406e949f011a460c941866d008201540af85211acd008601b800b003a000c02f401b804a00541d4801b293a0224010401b806e)) (q (ReplayFast.packedGroup 2 0xc0284005802e002400580052141001e0bb8007008e004c67d801502ee003a00ac0910015004e003817700260084005401382ee4b52003c00b001205dc00380050cda007401482d30032084c67d9413011500260138023001205340c481690015002601183070036005402580090016004c174801e8047) (q (ReplayFast.packedGroup 1 0x1c7ca80050016007400b9183014e0034004866d0006561414b943d0aaa138c31088a3023a40fc7b2905b1e2e426473b8fe1211a03541ae80da8007) (ReplayFast.packedGroup 0 0xb0002012c0088177293a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31662 : (runProg 6 (evenMask 217) (s31662,get4 s31662 0) p31662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4025 u78 78),(R Z7579 u95 95),(R u1 Z4 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z4913 u45 45) u86 86) u109 109),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2044,(R (R (R Z5423 u45 45) u91 91) u109 109),Z2044,Z2044⟩,⟨(R u121 Z2939 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4270 u90 90),(R (R Z7758 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1310,(R Z5070 u86 86),Z1310,Z1310⟩,⟨Z2242,(R (R Z5565 u45 45) u109 109),Z2242,Z2242⟩,⟨(R Z3206 u128 128),(R Z6871 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4638 u45 45) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1573,(R Z5197 u90 90),Z1573,Z1573⟩,⟨(R Z2582 u52 52),Z5808,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3530,(R Z7119 u95 95),Z3530,Z3530⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4801 u78 78) u91 91),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u117 Z1907 117),Z5302,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6182,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,Z7307,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4092 u45 45) u109 109),(R (R Z7622 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1093,(R (R (R Z4944 u45 45) u90 90) u109 109),Z1093,Z1093⟩,⟨Z2082,(R Z5457 u91 91),Z2082,Z2082⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6725,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z250,(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z250⟩,⟨Z1398,(R (R Z5097 u86 86) u91 91),Z1398,Z1398⟩,⟨(R u106 Z2280 106),(R (R Z5672 u45 45) u109 109),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3325,(R Z6928 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z520,Z4686,Z520,Z520⟩,⟨(R Z1734 u42 42),(R Z5218 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2648 116),(R (R Z5827 u45 45) u109 109),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3570,(R Z7159 u46 46),Z3570,Z3570⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4825 u78 78),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1961,(R Z5329 u90 90),Z1961,Z1961⟩,⟨Z2806,Z6362,Z2806,Z2806⟩,⟨Z3829,(R Z7362 u95 95),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4143 u86 86),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1165,Z4972,Z1165,Z1165⟩,⟨(R u106 Z2179 106),(R Z5489 u91 91),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3027 121),(R Z6770 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z327,Z4418,(R (R (R Z7841 u47 47) u64 64) u128 128),Z327⟩,⟨Z1471,(R Z5135 u86 86),Z1471,Z1471⟩,⟨Z2445,(R (R Z5717 u45 45) u109 109),Z2445,Z2445⟩,⟨Z3380,(R (R Z6991 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4747 u78 78),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1796,Z5252,Z1796,Z1796⟩,⟨(R u116 Z2707 116),Z5848,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3620,Z7221,Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4868 u45 45) u78 78) u109 109),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1977,(R Z5364 u90 90),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z6466,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3876,Z7490,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4192 u90 90),Z7712,(R u68 Z161 68)⟩,⟨(R u96 Z1216 96),(R (R Z5032 u45 45) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2222,Z5533,Z2222,Z2222⟩,⟨Z3105,(R Z6835 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z367 68),Z4546,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1510,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1510,Z1510⟩,⟨(R u80 Z2484 80),Z5739,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3427,(R Z7044 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4769 u78 78) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u4 Z1833 4),Z5281,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z6018 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3684,(R (R Z7256 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z970,(R Z4884 u78 78),Z970,Z970⟩,⟨Z2020,(R (R (R Z5392 u45 45) u90 90) u109 109),Z2020,Z2020⟩,⟨(R u116 Z2904 116),(R Z6574 u95 95),(R u116 Z2904 116),(R u116 Z2904 116)⟩,⟨(R (R Z3986 u78 78) u90 90),(R (R Z7536 u47 47) u95 95),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4040 u78 78),(R Z7588 u95 95),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R Z4921 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2060,(R Z5428 u91 91),Z2060,Z2060⟩,⟨(R u121 Z2943 121),(R Z6678 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4285 u90 90),(R (R Z7773 u47 47) u95 95),(R u65 Z207 65)⟩,⟨Z1314,(R (R Z5076 u86 86) u90 90),Z1314,Z1314⟩,⟨Z2261,Z5573,Z2261,Z2261⟩,⟨Z3211,(R (R Z6878 u46 46) u47 47),Z3211,Z3211⟩⟩,⟨⟨Z436,(R (R Z4645 u45 45) u109 109),Z436,Z436⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5202 u90 90),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u116 Z2602 116),Z5813,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3536,(R Z7128 u95 95),Z3536,Z3536⟩⟩,⟨⟨(R u80 Z735 80),(R (R Z4806 u78 78) u91 91),(R u80 Z735 80),(R u80 Z735 80)⟩,⟨Z1924,Z5311,Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6210,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,(R (R Z7331 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4110,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1101,(R Z4952 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2123 121),(R Z5475 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4346 u91 91),(R (R Z7807 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1415 u32 32),(R Z5104 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2293,(R (R Z5681 u45 45) u109 109),Z2293,Z2293⟩,⟨Z3341,(R Z6956 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z541,Z4706,Z541,Z541⟩,⟨Z1744,Z5223,Z1744,Z1744⟩,⟨(R u116 Z2693 116),(R (R Z5831 u45 45) u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3582,(R (R Z7167 u46 46) u47 47),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z840 65),(R Z4844 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R Z5334 u90 90),Z1965,Z1965⟩,⟨(R u53 Z2810 53),(R Z6390 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3854,(R (R Z7366 u46 46) u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4160 u45 45) u86 86) u109 109),(R Z7675 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1178,Z5003,Z1178,Z1178⟩,⟨(R u106 Z2184 106),(R Z5495 u91 91),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3039 121),Z6796,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z332,(R (R Z4483 u45 45) u109 109),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z332⟩,⟨Z1481,(R Z5141 u86 86),Z1481,Z1481⟩,⟨(R Z2449 u109 109),Z5722,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3386,(R (R Z7005 u46 46) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1805,(R (R Z5260 u45 45) u109 109),Z1805,Z1805⟩,⟨(R u116 Z2714 116),Z5862,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4872 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2003 u47 47),(R Z5369 u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),(R Z6482 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3880,(R (R Z7500 u64 64) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4220,(R (R Z7722 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1231 u86 86),Z5041,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2226,Z5538,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6843,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z4614,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1520,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1520,Z1520⟩,⟨(R u80 Z2493 80),(R (R Z5789 u45 45) u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩,⟨⟨Z658,(R Z4779 u78 78),Z658,Z658⟩,⟨(R u68 Z1853 68),(R (R Z5286 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z6078,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,Z7265,Z3726,Z3726⟩⟩,⟨⟨(R u4 Z982 4),(R Z4893 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2024,(R (R (R Z5396 u45 45) u90 90) u109 109),Z2024,Z2024⟩,⟨(R u57 Z2922 57),(R (R Z6589 u47 47) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z3994 u78 78),(R Z7554 u47 47),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4050 u86 86),(R (R Z7601 u46 46) u95 95),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),Z4928,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2070,(R Z5445 u91 91),Z2070,Z2070⟩,⟨(R u57 Z2947 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4294 u90 90),(R Z7782 u95 95),(R u65 Z214 65)⟩,⟨Z1351,(R (R Z5081 u86 86) u90 90),Z1351,Z1351⟩,⟨(R u106 Z2269 106),Z5586,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6898 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4656,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u1 Z1663 1),(R Z5208 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R (R Z5819 u45 45) u109 109),Z2632,Z2632⟩,⟨Z3543,(R Z7139 u95 95),Z3543,Z3543⟩⟩,⟨⟨Z744,(R (R Z4812 u78 78) u91 91),Z744,Z744⟩,⟨(R Z1946 u46 46),(R (R Z5316 u90 90) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3803,(R Z7344 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4125 u86 86) u90 90),(R (R Z7642 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1135,(R (R (R Z4958 u45 45) u91 91) u109 109),Z1135,Z1135⟩,⟨(R u106 Z2166 106),(R Z5479 u91 91),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3003 57),Z6742,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z302,(R (R Z4392 u45 45) u109 109),(R Z7823 u46 46),Z302⟩,⟨(R u96 Z1438 96),(R Z5111 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2391 106),(R (R Z5685 u45 45) u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,(R Z6968 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z546,(R (R Z4733 u78 78) u86 86),Z546,Z546⟩,⟨Z1761,Z5229,Z1761,Z1761⟩,⟨(R u116 Z2698 116),(R (R Z5835 u45 45) u109 109),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3589,(R Z7185 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,(R Z5352 u90 90),Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R Z6414 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3861,(R Z7380 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4166 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,(R (R Z5021 u45 45) u109 109),Z1182,Z1182⟩,⟨(R u106 Z2188 106),(R Z5508 u91 91),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3075 u64 64),Z6808,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1498,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1498,Z1498⟩,⟨(R Z2453 u109 109),(R (R Z5727 u45 45) u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3413,(R (R Z7015 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4759 u78 78) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1815,Z5264,Z1815,Z1815⟩,⟨(R u116 Z2718 116),Z5974,(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3671,(R (R Z7237 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z944,(R (R (R Z4876 u45 45) u78 78) u109 109),Z944,Z944⟩,⟨Z2008,(R (R (R Z5382 u45 45) u90 90) u109 109),Z2008,Z2008⟩,⟨(R (R Z2880 u52 52) u64 64),Z6494,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,⟨Z3884,(R (R Z7511 u64 64) u128 128),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4228,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R (R Z5058 u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z5555,Z2234,Z2234⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6850 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4625 u45 45) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1565,(R Z5177 u86 86),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5793 u45 45) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7098 u95 95),Z3465,Z3465⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4785 u78 78) u90 90),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5290 u45 45) u109 109),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2747 117),Z6114,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3758,(R Z7275 u47 47),Z3758,Z3758⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4900 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2028,(R Z5401 u90 90),Z2028,Z2028⟩,⟨(R u121 Z2931 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4005 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z4005 u78 78),(R Z4005 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4085,Z7612,(R u65 Z21 65)⟩,⟨Z1087,Z4935,Z1087,Z1087⟩,⟨Z2077,(R Z5450 u91 91),Z2077,Z2077⟩,⟨(R u57 Z2953 57),Z6714,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z228,(R Z4308 u90 90),(R (R Z7788 u47 47) u95 95),Z228⟩,⟨Z1365,(R (R Z5090 u86 86) u91 91),Z1365,Z1365⟩,⟨Z2274,Z5658,Z2274,Z2274⟩,⟨(R (R Z3260 u95 95) u128 128),Z6910,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z514,Z4672,Z514,Z514⟩,⟨(R u65 Z1698 65),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R (R Z5823 u45 45) u109 109),Z2639,Z2639⟩,⟨Z3563,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1952,(R (R Z5323 u90 90) u91 91),Z1952,Z1952⟩,⟨(R u117 Z2784 117),Z6274,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3823,(R Z7353 u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4130 u86 86) u91 91),(R (R Z7651 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,(R Z4965 u91 91),Z1155,Z1155⟩,⟨(R u106 Z2175 106),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3013 57),Z6754,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z307,Z4402,(R (R (R Z7831 u47 47) u64 64) u128 128),Z307⟩,⟨Z1450,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1450,Z1450⟩,⟨Z2434,Z5695,Z2434,Z2434⟩,⟨Z3373,(R Z6979 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z560 4),(R Z4739 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨(R u116 Z2703 116),Z5842,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3595,Z7209,Z3595,Z3595⟩⟩,⟨⟨Z877,(R Z4855 u78 78),Z877,Z877⟩,⟨Z1973,(R Z5357 u90 90),Z1973,Z1973⟩,⟨(R u117 Z2834 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3868,(R (R Z7391 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4178 u86 86),(R Z7699 u95 95),(R u4 Z157 4)⟩,⟨(R Z1203 u32 32),Z5027,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z5526,Z2216,Z2216⟩,⟨(R u116 Z3092 116),(R Z6820 u95 95),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4522 u45 45) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1506,(R Z5162 u86 86),Z1506,Z1506⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z5731 u45 45) u109 109),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3420,(R (R Z7031 u46 46) u47 47),Z3420,Z3420⟩⟩,⟨⟨Z637,(R (R Z4765 u78 78) u86 86),Z637,Z637⟩,⟨(R u4 Z1822 4),(R (R Z5277 u45 45) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z5994 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3677,(R Z7244 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z966,(R (R (R Z4880 u45 45) u78 78) u109 109),Z966,Z966⟩,⟨Z2012,(R Z5387 u90 90),Z2012,Z2012⟩,⟨(R u116 Z2892 116),(R (R Z6532 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩,⟨(R (R Z3978 u78 78) u86 86),(R Z7522 u95 95),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4254 u90 90) u91 91),(R (R Z7747 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1299,(R Z5064 u86 86),Z1299,Z1299⟩,⟨Z2238,(R (R Z5561 u45 45) u109 109),Z2238,Z2238⟩,⟨(R Z3183 u46 46),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4633 u45 45) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1569,(R Z5192 u86 86),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5798,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩,⟨⟨Z716,(R (R Z4792 u78 78) u90 90),Z716,Z716⟩,⟨Z1871,Z5296,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z6158 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,(R (R Z7286 u64 64) u128 128),Z3762,Z3762⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4905 u86 86) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,(R Z5414 u90 90),Z2033,Z2033⟩,⟨(R u121 Z2935 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7574 u46 46),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R (R Z4018 u45 45) u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u78 78),Z7582,(R u1 Z5 1)⟩,⟨Z1023,(R Z4917 u86 86),Z1023,Z1023⟩,⟨Z2047,(R Z5424 u91 91),Z2047,Z2047⟩,⟨(R u121 Z2940 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4277 u90 90),(R (R Z7762 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1311,(R Z5072 u86 86),Z1311,Z1311⟩,⟨Z2247,Z5568,Z2247,Z2247⟩,⟨(R Z3207 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4641 u45 45) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1574 u32 32),(R Z5199 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2585,Z5809,Z2585,Z2585⟩,⟨Z3531,(R Z7124 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R Z4802 u78 78) u91 91),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u117 Z1909 117),Z5303,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z6186,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R Z7316 u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4094,(R (R Z7626 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1097,(R Z4948 u90 90),Z1097,Z1097⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5462 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2977 121),(R Z6727 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z251,(R (R (R Z4340 u45 45) u91 91) u109 109),(R Z7800 u47 47),Z251⟩,⟨Z1403,(R (R Z5100 u86 86) u91 91),Z1403,Z1403⟩,⟨(R u106 Z2281 106),Z5676,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3331,(R Z6929 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z523,Z4690,Z523,Z523⟩,⟨(R Z1738 u42 42),(R Z5219 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u116 Z2649 116),(R (R Z5828 u45 45) u109 109),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3575,(R Z7160 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4838 u78 78),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1962,(R Z5331 u90 90),Z1962,Z1962⟩,⟨(R u53 Z2807 53),Z6370,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3830,(R Z7363 u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4146 u86 86),(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1174,Z4975,Z1174,Z1174⟩,⟨(R u106 Z2180 106),(R Z5490 u91 91),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3028 121),(R Z6775 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z328,Z4472,(R (R Z7843 u46 46) u47 47),Z328⟩,⟨Z1472,(R Z5137 u86 86),Z1472,Z1472⟩,⟨Z2446,Z5719,Z2446,Z2446⟩,⟨Z3382,(R Z6997 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z580 68),(R Z4749 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1799,Z5254,Z1799,Z1799⟩,⟨(R u116 Z2709 116),Z5849,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3633,(R Z7223 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R Z913 u86 86),(R Z4869 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1984,(R (R (R Z5365 u45 45) u90 90) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z6470,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3877,Z7491,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4194 u91 91),(R Z7715 u47 47),(R u68 Z162 68)⟩,⟨(R u96 Z1217 96),(R (R Z5033 u45 45) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2223,(R (R Z5534 u45 45) u109 109),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4590 u45 45) u109 109),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1517,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1517,Z1517⟩,⟨Z2485,Z5743,Z2485,Z2485⟩,⟨Z3428,Z7047,Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4773 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u4 Z1836 4),Z5282,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3686,(R Z7259 u95 95),Z3686,Z3686⟩⟩,⟨⟨(R u4 Z973 4),(R Z4885 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2021,(R (R (R Z5393 u45 45) u90 90) u109 109),Z2021,Z2021⟩,⟨(R Z2909 u128 128),(R Z6577 u95 95),(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨(R (R Z3988 u78 78) u90 90),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u78 78),(R Z7593 u46 46),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R Z4922 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2066,(R Z5429 u91 91),Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4289 u90 90),(R Z7776 u95 95),(R u65 Z208 65)⟩,⟨Z1346,(R (R Z5077 u86 86) u90 90),Z1346,Z1346⟩,⟨(R Z2264 u42 42),Z5576,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4646 u45 45) u109 109),Z440,Z440⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5203 u90 90),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2605,Z5814,Z2605,Z2605⟩,⟨Z3538,(R Z7133 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z4809 u78 78) u91 91),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1931,Z5312,Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R Z6218 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,(R Z7334 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4118,Z7637,(R u65 Z31 65)⟩,⟨Z1102,(R Z4954 u91 91),Z1102,Z1102⟩,⟨(R u121 Z2125 121),(R Z5476 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),Z6736,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4362 u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1418,(R Z5106 u86 86),Z1418,Z1418⟩,⟨(R u106 Z2385 106),(R (R Z5682 u45 45) u109 109),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,(R (R Z6958 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z543 u91 91),Z4714,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u106 Z1746 106),Z5226,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2694 116),(R (R Z5832 u45 45) u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3583,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z843 65),(R Z4845 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R Z5336 u90 90),Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3858,(R (R Z7367 u47 47) u95 95),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4161 u86 86),(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1179 u95 95),(R (R Z5004 u45 45) u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2185 106),(R Z5497 u91 91),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3052,Z6798,Z3052,Z3052⟩⟩,⟨⟨Z333,Z4494,Z333,Z333⟩,⟨(R Z1495 u95 95),(R Z5143 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2450 u109 109),Z5724,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3388,(R (R Z7006 u47 47) u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4754 u78 78) u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1808,Z5261,Z1808,Z1808⟩,⟨(R u116 Z2715 116),Z5865,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3644,Z7228,Z3644,Z3644⟩⟩,⟨⟨Z917,(R Z4873 u78 78),Z917,Z917⟩,⟨Z2004,(R Z5370 u90 90),Z2004,Z2004⟩,⟨Z2857,(R (R Z6489 u64 64) u128 128),Z2857,Z2857⟩,⟨Z3881,Z7506,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4221 u45 45) u109 109),(R (R Z7726 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1235,Z5053,Z1235,Z1235⟩,⟨Z2230,(R (R Z5551 u45 45) u109 109),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z4621 u45 45) u109 109),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨(R u96 Z1530 96),(R (R (R Z5171 u45 45) u86 86) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u80 Z2495 80),(R (R Z5790 u45 45) u109 109),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3452,(R (R Z7067 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z660,(R Z4782 u78 78),Z660,Z660⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5287 u45 45) u109 109),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2743 117),(R Z6086 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,Z7266,Z3727,Z3727⟩⟩,⟨⟨(R u4 Z984 4),(R Z4896 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2025,(R Z5397 u90 90),Z2025,Z2025⟩,⟨(R u57 Z2928 57),(R (R Z6590 u47 47) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3996 u78 78),(R (R Z7556 u64 64) u128 128),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4056,(R (R Z7602 u47 47) u95 95),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R (R Z4929 u45 45) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2071,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2071,Z2071⟩,⟨(R u57 Z2948 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4297 u90 90),(R (R Z7783 u46 46) u95 95),(R u65 Z218 65)⟩,⟨Z1358,(R (R Z5084 u86 86) u90 90),Z1358,Z1358⟩,⟨(R u106 Z2270 106),Z5654,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3237 u47 47),(R (R Z6900 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z466 u42 42),Z4658,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u1 Z1668 1),(R Z5210 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2633,(R (R Z5820 u45 45) u109 109),Z2633,Z2633⟩,⟨Z3545,(R Z7140 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z746,(R Z4814 u78 78),Z746,Z746⟩,⟨(R Z1948 u46 46),(R (R Z5318 u90 90) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),(R Z6260 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3806,Z7347,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4126 u86 86) u90 90),(R Z7643 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,(R Z4959 u91 91),Z1137,Z1137⟩,⟨(R u106 Z2167 106),(R (R (R Z5481 u45 45) u91 91) u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3010 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z303,Z4394,(R (R Z7826 u64 64) u128 128),Z303⟩,⟨(R u96 Z1439 96),(R Z5113 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5686 u45 45) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3357,(R (R Z6970 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4735 u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,Z5231,Z1765,Z1765⟩,⟨(R u116 Z2699 116),(R (R Z5836 u45 45) u109 109),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3591,(R (R Z7187 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z859,(R Z4852 u78 78),Z859,Z859⟩,⟨Z1970,(R Z5354 u90 90),Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z6422,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3862,(R (R Z7382 u64 64) u128 128),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4170 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1186,Z5024,Z1186,Z1186⟩,⟨Z2189,Z5521,Z2189,Z2189⟩,⟨(R u116 Z3086 116),(R Z6809 u95 95),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1499 u95 95),(R Z5158 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,(R (R Z5728 u45 45) u109 109),Z2454,Z2454⟩,⟨Z3415,(R (R Z7021 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z599,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),Z599,Z599⟩,⟨Z1816,Z5265,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z5978,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,Z7238,Z3672,Z3672⟩⟩,⟨⟨Z950,(R (R (R Z4877 u45 45) u78 78) u109 109),Z950,Z950⟩,⟨Z2009,(R Z5383 u90 90),Z2009,Z2009⟩,⟨(R (R Z2881 u52 52) u64 64),Z6502,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,⟨Z3885,Z7516,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4229,(R (R Z7738 u47 47) u95 95),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),(R Z5059 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5556,Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R Z6851 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4626 u45 45) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R Z5183 u86 86),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5794 u45 45) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4788 u78 78) u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1862 68),(R (R Z5291 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z6122,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3759,(R (R Z7277 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4901 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,(R Z5402 u90 90),Z2029,Z2029⟩,⟨(R u121 Z2932 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4008 u78 78),Z7568,(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R Z7615 u47 47),(R u65 Z22 65)⟩,⟨Z1088,Z4936,Z1088,Z1088⟩,⟨Z2078,(R Z5453 u91 91),Z2078,Z2078⟩,⟨(R u57 Z2955 57),Z6717,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z236,(R Z4310 u90 90),(R (R (R Z7790 u64 64) u95 95) u128 128),Z236⟩,⟨Z1367,(R (R Z5091 u86 86) u91 91),Z1367,Z1367⟩,⟨Z2276,Z5659,Z2276,Z2276⟩,⟨(R (R Z3261 u95 95) u128 128),Z6911,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z515,Z4674,Z515,Z515⟩,⟨(R u65 Z1700 65),(R Z5215 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2644 116),(R (R Z5824 u45 45) u109 109),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3564,(R (R Z7151 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4819 u78 78),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨Z1954,(R (R Z5325 u90 90) u91 91),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z6282 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3826,(R Z7358 u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4134 u86 86),(R Z7654 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1156,Z4968,Z1156,Z1156⟩,⟨(R u106 Z2176 106),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3014 57),(R Z6755 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z315,Z4406,(R (R Z7836 u64 64) u128 128),Z315⟩,⟨Z1455,(R Z5131 u86 86),Z1455,Z1455⟩,⟨Z2435,Z5697,Z2435,Z2435⟩,⟨Z3375,(R (R Z6981 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z561 4),(R Z4740 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1788,Z5247,Z1788,Z1788⟩,⟨(R u116 Z2704 116),Z5843,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3596,(R Z7212 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z882,(R Z4856 u78 78),Z882,Z882⟩,⟨Z1974,(R Z5358 u90 90),Z1974,Z1974⟩,⟨(R u117 Z2835 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3873,(R (R Z7392 u46 46) u47 47),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4182 u86 86),(R (R Z7702 u47 47) u95 95),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R (R Z5029 u45 45) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,Z5528,Z2217,Z2217⟩,⟨(R u116 Z3093 116),(R Z6825 u46 46),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u68 Z361 68),Z4528,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,(R Z5163 u86 86),Z1507,Z1507⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5733,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3422,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z639,(R (R Z4766 u78 78) u86 86),Z639,Z639⟩,⟨(R u4 Z1825 4),Z5278,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6002,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3680,(R Z7245 u47 47),Z3680,Z3680⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4881 u45 45) u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2014,(R Z5388 u90 90),Z2014,Z2014⟩,⟨Z2895,Z6550,Z2895,Z2895⟩,⟨(R (R Z3979 u78 78) u86 86),(R Z7528 u47 47),(R (R Z3979 u78 78) u86 86),(R (R Z3979 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4258 u90 90),(R Z7751 u47 47),(R u68 Z174 68)⟩,⟨Z1300,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1300,Z1300⟩,⟨Z2239,(R (R Z5562 u45 45) u109 109),Z2239,Z2239⟩,⟨Z3203,Z6864,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4634 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1570,(R (R Z5193 u90 90) u91 91),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5801,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7114 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z717,(R (R Z4795 u78 78) u90 90),Z717,Z717⟩,⟨(R u53 Z1874 53),Z5297,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,(R (R Z7287 u46 46) u47 47),Z3763,Z3763⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4906 u86 86) u91 91),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2038,(R Z5417 u90 90),Z2038,Z2038⟩,⟨(R u121 Z2936 121),(R Z6658 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R (R Z4020 u45 45) u78 78) u109 109),(R Z7575 u47 47),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R (R Z4020 u45 45) u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4032 u78 78),(R Z7584 u46 46),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R Z4918 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2058,(R Z5425 u91 91),Z2058,Z2058⟩,⟨(R u121 Z2941 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4281 u45 45) u90 90) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1312,(R (R (R Z5073 u86 86) u90 90) u91 91),Z1312,Z1312⟩,⟨Z2248,Z5570,Z2248,Z2248⟩,⟨(R Z3208 u128 128),(R Z6875 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4642 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1643 96),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2598 116),Z5810,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3533,(R Z7125 u47 47),Z3533,Z3533⟩⟩,⟨⟨(R u80 Z732 80),(R (R Z4804 u78 78) u91 91),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R u117 Z1913 117),Z5305,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z6190,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3783,(R (R Z7319 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4102,(R (R Z7627 u46 46) u47 47),(R u65 Z28 65)⟩,⟨Z1098,(R Z4950 u90 90),Z1098,Z1098⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6728 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4342 u91 91),(R (R Z7802 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1404,(R (R Z5101 u86 86) u91 91),Z1404,Z1404⟩,⟨(R u106 Z2282 106),Z5679,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,(R (R Z6931 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z532,Z4692,Z532,Z532⟩,⟨(R u106 Z1740 106),(R Z5220 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2659,(R (R Z5829 u45 45) u109 109),Z2659,Z2659⟩,⟨Z3577,(R (R Z7162 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z811,(R (R (R Z4841 u45 45) u78 78) u109 109),Z811,Z811⟩,⟨Z1963,(R (R (R Z5332 u45 45) u90 90) u109 109),Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z6378,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3832,(R Z7364 u95 95),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4157 u45 45) u86 86) u109 109),(R Z7670 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1176 u95 95),Z4978,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2181 106),(R Z5492 u91 91),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z3036 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z329,(R (R Z4481 u45 45) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),Z329⟩,⟨Z1478,(R Z5139 u86 86),Z1478,Z1478⟩,⟨Z2447,Z5720,Z2447,Z2447⟩,⟨Z3384,(R Z6998 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z581 68),(R Z4750 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1802,Z5257,Z1802,Z1802⟩,⟨(R u116 Z2710 116),Z5852,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3635,(R Z7224 u47 47),Z3635,Z3635⟩⟩,⟨⟨(R Z914 u90 90),(R Z4870 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1998 u47 47),(R Z5366 u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2846 117),Z6474,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3878,(R Z7492 u95 95),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4196 u91 91),(R (R Z7717 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),(R (R Z5034 u45 45) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2224,Z5535,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6839 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4596,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1518,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1518,Z1518⟩,⟨(R u80 Z2487 80),Z5748,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3430,(R (R Z7052 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4776 u45 45) u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1848 68),Z5283,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R (R Z7262 u47 47) u95 95),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z976 4),(R Z4887 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2022,(R (R (R Z5394 u45 45) u90 90) u109 109),Z2022,Z2022⟩,⟨(R u57 Z2914 57),(R Z6578 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z3989 u78 78) u91 91),(R (R Z7545 u64 64) u128 128),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4046 u78 78),(R (R Z7596 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),Z4923,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2067,(R Z5430 u91 91),Z2067,Z2067⟩,⟨(R u121 Z2945 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4290 u90 90),(R (R Z7779 u47 47) u95 95),(R u65 Z212 65)⟩,⟨Z1347,(R (R Z5079 u86 86) u90 90),Z1347,Z1347⟩,⟨(R Z2266 u42 42),Z5583,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3233 u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z461,(R (R Z4648 u45 45) u109 109),Z461,Z461⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5206 u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2611,(R (R Z5817 u45 45) u109 109),Z2611,Z2611⟩,⟨Z3539,(R Z7134 u47 47),Z3539,Z3539⟩⟩,⟨⟨(R u80 Z738 80),(R (R Z4810 u78 78) u91 91),(R u80 Z738 80),(R u80 Z738 80)⟩,⟨Z1937,(R (R Z5313 u90 90) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z6222 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,(R Z7339 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u86 86),(R Z7639 u46 46),(R u65 Z32 65)⟩,⟨Z1129,(R Z4955 u91 91),Z1129,Z1129⟩,⟨(R u106 Z2163 106),(R Z5477 u91 91),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3001 57),(R Z6739 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z281,Z4374,(R (R (R Z7816 u47 47) u64 64) u128 128),Z281⟩,⟨(R Z1419 u32 32),(R (R (R Z5107 u45 45) u86 86) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2386 106),(R (R Z5683 u45 45) u109 109),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R Z544 u91 91),Z4722,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u106 Z1749 106),(R (R Z5227 u45 45) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 Z2695 116),(R (R Z5833 u45 45) u109 109),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3585,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z845 65),(R Z4848 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1967,(R Z5338 u90 90),Z1967,Z1967⟩,⟨(R u53 Z2818 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3859,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4162 u86 86),(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1180 u95 95),Z5009,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2186 106),(R Z5505 u91 91),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3073 u52 52) u64 64),Z6799,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4498,Z334,Z334⟩,⟨(R Z1496 u95 95),(R Z5144 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2451 u109 109),(R (R Z5725 u45 45) u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3390,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z4756 u78 78) u86 86),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1813,Z5262,Z1813,Z1813⟩,⟨(R u116 Z2716 116),Z5958,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩,⟨⟨Z935,(R Z4874 u78 78),Z935,Z935⟩,⟨Z2005,(R Z5371 u90 90),Z2005,Z2005⟩,⟨Z2859,(R (R Z6490 u64 64) u128 128),Z2859,Z2859⟩,⟨Z3882,(R Z7508 u46 46),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4222 u45 45) u109 109),(R (R Z7727 u46 46) u47 47),(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),Z5055,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z5552,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6845 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4622 u45 45) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5174 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u80 Z2498 80),(R (R Z5791 u45 45) u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3456,Z7082,Z3456,Z3456⟩⟩,⟨⟨Z669,(R Z4783 u78 78),Z669,Z669⟩,⟨(R u68 Z1857 68),(R (R Z5288 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R (R Z7271 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z987 4),(R Z4897 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2026,(R Z5398 u90 90),Z2026,Z2026⟩,⟨(R u57 Z2929 57),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4001 u78 78),(R (R Z7560 u64 64) u128 128),(R Z4001 u78 78),(R Z4001 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u91 91),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),Z4933,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2072,(R Z5447 u91 91),Z2072,Z2072⟩,⟨(R u57 Z2950 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4298 u90 90),(R (R Z7784 u47 47) u95 95),(R u65 Z219 65)⟩,⟨Z1363,(R (R Z5087 u86 86) u90 90),Z1363,Z1363⟩,⟨(R u106 Z2271 106),(R (R Z5655 u45 45) u109 109),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3258 u128 128),Z6903,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4666,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5211 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R (R Z5821 u45 45) u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3547,(R (R Z7141 u46 46) u95 95),Z3547,Z3547⟩⟩,⟨⟨Z749,(R Z4815 u78 78),Z749,Z749⟩,⟨(R Z1949 u46 46),(R (R (R (R Z5319 u45 45) u90 90) u91 91) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2781 117),Z6266,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3808,(R Z7349 u46 46),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4128 u86 86) u90 90),(R Z7648 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,(R Z4963 u91 91),Z1146,Z1146⟩,⟨(R u106 Z2173 106),(R (R (R Z5482 u45 45) u91 91) u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3011 57),Z6748,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z304,Z4396,(R (R Z7827 u46 46) u47 47),Z304⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5114 u86 86),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2432,Z5687,Z2432,Z2432⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4736 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1771,Z5232,Z1771,Z1771⟩,⟨(R u116 Z2700 116),(R (R Z5837 u45 45) u109 109),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3593,Z7202,Z3593,Z3593⟩⟩,⟨⟨Z864,(R Z4853 u78 78),Z864,Z864⟩,⟨Z1971,(R (R (R Z5355 u45 45) u90 90) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2822 53),Z6426,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3863,(R Z7384 u46 46),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4173 u86 86),(R Z7688 u95 95),(R u4 Z155 4)⟩,⟨Z1195,Z5025,Z1195,Z1195⟩,⟨Z2198,(R (R Z5524 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u116 Z3087 116),(R Z6814 u46 46),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u4 Z346 4),Z4520,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1500,(R Z5160 u86 86),Z1500,Z1500⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5729 u45 45) u109 109),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R (R Z7026 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z602,(R (R Z4761 u78 78) u86 86),Z602,Z602⟩,⟨Z1817,Z5266,Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z5982,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,(R Z7239 u95 95),Z3674,Z3674⟩⟩,⟨⟨Z956,(R (R (R Z4878 u45 45) u78 78) u109 109),Z956,Z956⟩,⟨Z2010,(R Z5385 u90 90),Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z6510,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3886,(R Z7518 u46 46),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4230,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),(R Z5061 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,(R (R Z5559 u45 45) u109 109),Z2236,Z2236⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6852 u46 46) u95 95),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4628 u45 45) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1567,(R Z5188 u86 86),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5795 u45 45) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R (R Z7106 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4790 u78 78) u90 90),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5292,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2749 117),Z6126,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3760,(R Z7280 u47 47),Z3760,Z3760⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R Z4903 u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2030,(R Z5411 u90 90),Z2030,Z2030⟩,⟨(R u121 Z2933 121),(R Z6642 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4016 u78 78),(R Z7569 u95 95),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4089 u45 45) u109 109),(R (R Z7617 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1090,(R (R Z4937 u90 90) u91 91),Z1090,Z1090⟩,⟨Z2080,(R Z5455 u91 91),Z2080,Z2080⟩,⟨(R u121 Z2973 121),Z6719,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z248,(R Z4333 u91 91),(R (R (R Z7791 u46 46) u47 47) u95 95),Z248⟩,⟨Z1394,(R (R Z5093 u86 86) u91 91),Z1394,Z1394⟩,⟨Z2278,Z5660,Z2278,Z2278⟩,⟨(R Z3263 u95 95),(R Z6914 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z517,Z4678,Z517,Z517⟩,⟨Z1706,(R Z5216 u91 91),Z1706,Z1706⟩,⟨(R u116 Z2645 116),(R (R Z5825 u45 45) u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3566,(R Z7155 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4820 u78 78),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1957,(R (R Z5326 u90 90) u91 91),Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z6354,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3827,(R Z7359 u47 47),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4141 u86 86),(R (R Z7656 u46 46) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,Z4970,Z1158,Z1158⟩,⟨(R u106 Z2177 106),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3015 57),(R Z6761 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z317,Z4414,(R (R Z7837 u46 46) u47 47),Z317⟩,⟨Z1469,(R Z5133 u86 86),Z1469,Z1469⟩,⟨Z2437,Z5703,Z2437,Z2437⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1789,(R (R Z5250 u45 45) u109 109),Z1789,Z1789⟩,⟨(R u116 Z2705 116),Z5845,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3611,(R (R Z7214 u64 64) u128 128),Z3611,Z3611⟩⟩,⟨⟨Z885,(R Z4857 u78 78),Z885,Z885⟩,⟨Z1975,(R Z5359 u90 90),Z1975,Z1975⟩,⟨(R u117 Z2836 117),Z6450,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3874,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4186 u86 86),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 Z159 68)⟩,⟨(R Z1208 u32 32),(R (R Z5030 u45 45) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,Z5529,Z2220,Z2220⟩,⟨(R u116 Z3098 116),(R (R Z6828 u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z4534,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1508,(R Z5164 u86 86),Z1508,Z1508⟩,⟨Z2481,Z5734,Z2481,Z2481⟩,⟨Z3424,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4767 u78 78) u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1827 4),Z5279,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6006,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3682,(R (R Z7247 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4882 u45 45) u78 78) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2016,(R (R (R Z5390 u45 45) u90 90) u109 109),Z2016,Z2016⟩,⟨(R u116 Z2897 116),(R (R Z6566 u64 64) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨(R Z3982 u78 78),(R (R Z7530 u64 64) u128 128),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨Z175,(R Z4265 u90 90),(R (R Z7753 u64 64) u128 128),Z175⟩,⟨Z1302,(R Z5068 u86 86),Z1302,Z1302⟩,⟨Z2240,(R (R Z5563 u45 45) u109 109),Z2240,Z2240⟩,⟨Z3204,(R (R Z6868 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4636 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1571,(R Z5194 u90 90),Z1571,Z1571⟩,⟨Z2560,Z5806,Z2560,Z2560⟩,⟨Z3527,(R Z7115 u47 47),Z3527,Z3527⟩⟩,⟨⟨Z719,(R (R Z4798 u78 78) u90 90),Z719,Z719⟩,⟨(R u117 Z1900 117),Z5299,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z6170,Z2753,Z2753⟩,⟨Z3775,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4907 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2040,(R Z5419 u91 91),Z2040,Z2040⟩,⟨(R u121 Z2937 121),(R Z6661 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4021 u78 78),(R (R Z7577 u64 64) u128 128),(R Z4021 u78 78),(R Z4021 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4034 u78 78),(R (R Z7587 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R Z4920 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2059,(R Z5427 u91 91),Z2059,Z2059⟩,⟨(R u121 Z2942 121),(R Z6674 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4282 u45 45) u90 90) u109 109),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1313,(R (R Z5074 u86 86) u90 90),Z1313,Z1313⟩,⟨Z2259,Z5571,Z2259,Z2259⟩,⟨Z3209,(R (R Z6877 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4644 u45 45) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5201 u90 90),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u116 Z2599 116),Z5812,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3534,(R (R Z7127 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z733 80),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R Z1919 u109 109),Z5309,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),Z6202,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,(R Z7323 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4106,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1100,(R Z4951 u90 90),Z1100,Z1100⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5474 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4344 u91 91),(R Z7805 u47 47),(R Z277 u86 86)⟩,⟨Z1410,(R Z5103 u86 86),Z1410,Z1410⟩,⟨(R u106 Z2284 106),(R (R Z5680 u45 45) u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩,⟨⟨(R Z540 u91 91),Z4702,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u106 Z1743 106),(R Z5221 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,(R (R Z5830 u45 45) u109 109),Z2665,Z2665⟩,⟨Z3581,(R (R Z7166 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z814 1),(R Z4842 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1964,(R Z5333 u90 90),Z1964,Z1964⟩,⟨(R u53 Z2809 53),Z6382,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3837,(R Z7365 u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4158 u45 45) u86 86) u109 109),(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1177 u95 95),(R (R Z4994 u45 45) u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2183 106),(R Z5493 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3037 121),Z6793,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z330,(R (R Z4482 u45 45) u109 109),(R (R (R Z7847 u47 47) u64 64) u128 128),Z330⟩,⟨Z1479,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1479,Z1479⟩,⟨(R Z2448 u109 109),Z5721,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3385,(R (R Z7000 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1803,Z5259,Z1803,Z1803⟩,⟨(R u116 Z2713 116),Z5859,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3641,(R (R Z7226 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4871 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2001 u47 47),(R Z5368 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),(R Z6478 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3879,Z7495,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4197,(R Z7720 u47 47),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),(R (R Z5035 u45 45) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2225,Z5536,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6842,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4606,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1519,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1519,Z1519⟩,⟨(R u80 Z2489 80),Z5749,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3441,(R Z7059 u95 95),Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4777 u78 78),Z657,Z657⟩,⟨(R u68 Z1851 68),(R (R Z5285 u45 45) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6054,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z978 4),(R Z4888 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2023,(R (R (R Z5395 u45 45) u90 90) u109 109),Z2023,Z2023⟩,⟨(R u57 Z2918 57),(R (R Z6588 u46 46) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7551 u64 64) u128 128),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4048 u78 78),(R Z7599 u95 95),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),Z4925,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2068,(R Z5443 u91 91),Z2068,Z2068⟩,⟨Z2946,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z213 65),(R Z4292 u90 90),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u65 Z213 65)⟩,⟨Z1349,(R (R (R (R Z5080 u45 45) u86 86) u90 90) u109 109),Z1349,Z1349⟩,⟨Z2267,Z5585,Z2267,Z2267⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6897 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4650,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1659,(R Z5207 u90 90),Z1659,Z1659⟩,⟨Z2613,(R (R Z5818 u45 45) u109 109),Z2613,Z2613⟩,⟨Z3540,(R (R Z7136 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u80 Z740 80),(R (R Z4811 u78 78) u91 91),(R u80 Z740 80),(R u80 Z740 80)⟩,⟨(R Z1945 u46 46),(R (R Z5315 u90 90) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3801,(R (R Z7342 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u86 86),(R Z7640 u47 47),(R u65 Z33 65)⟩,⟨Z1134,(R Z4957 u91 91),Z1134,Z1134⟩,⟨(R u106 Z2164 106),(R Z5478 u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3002 57),Z6740,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z301,(R (R Z4389 u45 45) u109 109),(R (R Z7822 u64 64) u128 128),Z301⟩,⟨(R Z1420 u32 32),(R Z5108 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2388,(R (R Z5684 u45 45) u109 109),Z2388,Z2388⟩,⟨Z3353,(R Z6967 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u91 91),Z4730,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u106 Z1755 106),Z5228,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2697 116),(R (R Z5834 u45 45) u109 109),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3586,(R Z7179 u95 95),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z849 65),(R Z4850 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,(R Z5339 u90 90),Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z6402,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3860,(R (R Z7376 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4165 u86 86),(R (R Z7682 u46 46) u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1181 u95 95),Z5011,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2187 106),(R Z5507 u91 91),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4502,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1497 u95 95),(R Z5146 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2452,(R (R Z5726 u45 45) u109 109),Z2452,Z2452⟩,⟨Z3412,(R Z7013 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z4757 u78 78) u86 86),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1814,Z5263,Z1814,Z1814⟩,⟨(R u116 Z2717 116),Z5962,(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3651,(R Z7235 u47 47),Z3651,Z3651⟩⟩,⟨⟨Z938,(R Z4875 u78 78),Z938,Z938⟩,⟨Z2007,(R Z5372 u90 90),Z2007,Z2007⟩,⟨Z2875,(R (R Z6492 u64 64) u128 128),Z2875,Z2875⟩,⟨Z3883,(R Z7509 u47 47),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4224 u45 45) u109 109),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R (R Z5057 u86 86) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z5553,Z2233,Z2233⟩,⟨Z3158,(R (R Z6847 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z387,(R (R Z4624 u45 45) u109 109),Z387,Z387⟩,⟨Z1564,(R Z5176 u86 86),Z1564,Z1564⟩,⟨(R Z2501 u128 128),(R (R Z5792 u45 45) u109 109),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3462,(R (R Z7094 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u68 Z1859 68),(R (R Z5289 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,Z7272,Z3756,Z3756⟩⟩,⟨⟨(R u68 Z999 68),(R Z4899 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2027,(R Z5399 u90 90),Z2027,Z2027⟩,⟨(R u121 Z2930 121),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4004 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4078,Z7606,(R u65 Z20 65)⟩,⟨Z1082,Z4934,Z1082,Z1082⟩,⟨Z2076,(R Z5448 u91 91),Z2076,Z2076⟩,⟨(R u57 Z2951 57),Z6713,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z225,(R Z4306 u90 90),(R (R (R Z7786 u64 64) u95 95) u128 128),Z225⟩,⟨Z1364,(R (R Z5088 u86 86) u91 91),Z1364,Z1364⟩,⟨(R u106 Z2272 106),Z5657,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6904,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R u65 Z1692 65),(R Z5213 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R (R Z5822 u45 45) u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3550,(R (R Z7142 u47 47) u95 95),Z3550,Z3550⟩⟩,⟨⟨(R Z757 u95 95),(R Z4817 u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R Z1950 u46 46),(R (R Z5320 u90 90) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2782 117),Z6270,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3809,(R (R Z7352 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4129 u86 86) u91 91),(R Z7649 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,(R Z4964 u91 91),Z1151,Z1151⟩,⟨(R u106 Z2174 106),(R (R (R Z5483 u45 45) u91 91) u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3012 57),Z6750,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z306,Z4398,(R (R (R Z7829 u46 46) u64 64) u128 128),Z306⟩,⟨Z1447,(R Z5129 u86 86),Z1447,Z1447⟩,⟨Z2433,Z5692,Z2433,Z2433⟩,⟨Z3372,(R Z6978 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z555 4),(R Z4737 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1782,Z5233,Z1782,Z1782⟩,⟨(R u116 Z2701 116),Z5839,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3594,Z7205,Z3594,Z3594⟩⟩,⟨⟨Z875,(R Z4854 u78 78),Z875,Z875⟩,⟨Z1972,(R Z5356 u90 90),Z1972,Z1972⟩,⟨(R u117 Z2833 117),(R Z6438 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3866,(R (R Z7387 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4174 u86 86),(R (R Z7696 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1198,Z5026,Z1198,Z1198⟩,⟨(R Z2215 u47 47),Z5525,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3088,(R (R Z6817 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4521 u45 45) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1505,(R Z5161 u86 86),Z1505,Z1505⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R Z5730 u45 45) u109 109),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3418,(R (R Z7030 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z620,(R (R Z4764 u78 78) u86 86),Z620,Z620⟩,⟨Z1818,Z5267,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z5986,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,Z7242,Z3675,Z3675⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4879 u45 45) u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2011,(R Z5386 u90 90),Z2011,Z2011⟩,⟨(R u116 Z2891 116),(R (R Z6530 u64 64) u128 128),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨(R (R Z3977 u78 78) u86 86),(R (R Z7521 u64 64) u128 128),(R (R Z3977 u78 78) u86 86),(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4250,Z7743,(R u68 Z172 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5062 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2237,(R (R Z5560 u45 45) u109 109),Z2237,Z2237⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6853 u47 47) u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4629 u45 45) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R Z5189 u86 86),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5797,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7109 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),Z705,Z705⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5294,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2750 117),Z6130,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3761,(R (R Z7282 u64 64) u128 128),Z3761,Z3761⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4904 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,(R Z5413 u90 90),Z2032,Z2032⟩,⟨(R u121 Z2934 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R (R Z4017 u45 45) u78 78) u109 109),Z7572,(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R (R Z4017 u45 45) u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4090 u45 45) u109 109),(R Z7620 u47 47),(R u65 Z24 65)⟩,⟨Z1092,(R Z4938 u90 90),Z1092,Z1092⟩,⟨Z2081,(R (R (R Z5456 u45 45) u91 91) u109 109),Z2081,Z2081⟩,⟨(R u121 Z2974 121),Z6721,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z249,(R (R (R Z4337 u45 45) u91 91) u109 109),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z249⟩,⟨Z1396,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1396,Z1396⟩,⟨(R u106 Z2279 106),Z5662,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3319,(R (R Z6916 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z518,Z4682,Z518,Z518⟩,⟨Z1712,(R Z5217 u91 91),Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R (R Z5826 u45 45) u109 109),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3568,(R (R Z7157 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4822 u78 78),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1959,(R Z5328 u90 90),Z1959,Z1959⟩,⟨(R Z2805 u86 86),Z6358,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3828,(R (R Z7361 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4142 u86 86),(R (R Z7657 u47 47) u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,(R (R Z4971 u45 45) u109 109),Z1161,Z1161⟩,⟨(R u106 Z2178 106),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3026 121),(R (R Z6763 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z322,Z4417,(R (R (R Z7839 u46 46) u64 64) u128 128),Z322⟩,⟨Z1470,(R Z5134 u86 86),Z1470,Z1470⟩,⟨Z2444,Z5704,Z2444,Z2444⟩,⟨Z3378,(R Z6989 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z574 68),(R Z4744 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1794,Z5251,Z1794,Z1794⟩,⟨(R u116 Z2706 116),Z5846,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3613,Z7217,Z3613,Z3613⟩⟩,⟨⟨Z888,(R Z4858 u78 78),Z888,Z888⟩,⟨Z1976,(R Z5362 u90 90),Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R Z6458 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3875,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4190 u90 90),Z7706,(R u68 Z160 68)⟩,⟨(R u96 Z1213 96),(R (R Z5031 u45 45) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2221,Z5531,Z2221,Z2221⟩,⟨(R Z3101 u128 128),(R Z6830 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4538,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1509,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1509,Z1509⟩,⟨Z2482,Z5737,Z2482,Z2482⟩,⟨Z3425,Z7043,Z3425,Z3425⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4768 u78 78) u90 90),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u4 Z1831 4),Z5280,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6010,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3683,(R Z7254 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R Z969 u91 91),(R Z4883 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2018,(R (R (R Z5391 u45 45) u90 90) u109 109),Z2018,Z2018⟩,⟨Z2901,(R (R Z6568 u64 64) u128 128),Z2901,Z2901⟩,⟨(R Z3984 u78 78),(R Z7533 u95 95),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4266 u90 90),(R Z7755 u46 46),(R u1 Z176 1)⟩,⟨Z1305,(R Z5069 u86 86),Z1305,Z1305⟩,⟨Z2241,(R (R Z5564 u45 45) u109 109),Z2241,Z2241⟩,⟨(R Z3205 u128 128),(R Z6870 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4637 u45 45) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1572,(R Z5196 u90 90),Z1572,Z1572⟩,⟨(R Z2581 u52 52),Z5807,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3528,(R (R Z7117 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z722,(R (R Z4799 u78 78) u91 91),Z722,Z722⟩,⟨(R u117 Z1903 117),Z5301,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z6178,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R Z4912 u86 86),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2041,(R Z5422 u91 91),Z2041,Z2041⟩,⟨(R u121 Z2938 121),(R Z6662 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4024 u78 78),Z7578,(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31662 ok31662)
