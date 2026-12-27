import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 1144052852273938460) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 1022401787203895308) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248886961) (lf 1153040261392826382) (lf 17248886961) (lf 17248886961))) (node (node (lf 2885787659) (lf 138547525812252) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 927840484922605620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745555) (lf 124807187480602) (lf 745555) (lf 745555)) (node (lf 1040507) (lf 140752253567002) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 1135020364721520718) (lf 10403094675) (lf 10403094675)) (node (lf 16577257623) (lf 8486529196882861523002) (lf 16577257623) (lf 16577257623)) (node (lf 8523620447) (lf 1022431476971077688) (lf 8523620447) (lf 8523620447)) (node (lf 3211535) (lf 990906279042613296) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868939) (lf 918833285130780700) (lf 120409073868939) (lf 120409073868939)) (node (lf 55531042054213) (lf 1035941172046774350) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 17181925470) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 1153040265822011472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 8412634126500250615852) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 140752723214348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395718072385586) (lf 7969822183543728963604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 80999653353768227677749252) (lf 1144008872278605868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450157) (lf 981883682867068980) (lf 1450157) (lf 1450157)) (node (lf 5973270551) (lf 124805307678752) (lf 5973270551) (lf 5973270551)) (node (lf 141304224522429) (lf 1044938478381236256) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980732527781374738436) (lf 1008926169741606919) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115755) (lf 9371873843126332932172) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890961617) (lf 15235514556) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 120958627856440) (lf 3195163) (lf 3195163))) (node (node (lf 10738679958) (lf 1035930175722176540) (lf 10738679958) (lf 10738679958)) (node (lf 98531217785703672605851654) (lf 1144037459110920276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 846773496364531724) (lf 15638241481) (lf 15638241481)) (lf 3490125))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 1400995) (lf 8412697176895033917484) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 140752723230734) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 140752253517844) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187983) (lf 927843783054671879) (lf 1187983) (lf 1187983)) (node (lf 1466531) (lf 8265060181606887161914) (lf 1466531) (lf 1466531)) (node (lf 15034163352) (lf 1022424878559035428) (lf 15034163352) (lf 15034163352)) (node (lf 140754603163894) (lf 990893084097576996) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 3825410071) (lf 1144037459715145824) (lf 3825410071) (lf 3825410071)) (node (lf 139100905971885) (lf 9371954907919625748556) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 1022431477776384068) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 114361826525264) (lf 3260709) (lf 3260709))) (node (node (lf 3422904355) (lf 1026933971449659420) (lf 3422904355) (lf 3422904355)) (node (lf 7047094345) (lf 8486529214475047567450) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 990899679556829196) (lf 1941707) (lf 1941707)) (lf 3359063))) (node (node (node (lf 1384583) (lf 8926167068) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 9371981911925203976236) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 1022405086409916438) (lf 123709085573325) (lf 123709085573325)) (node (lf 991351) (lf 846773497304055834) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 112159112495180) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1026922976333430842) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224362949183415074970) (lf 124807187660848) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 828759094768107568) (lf 3449251) (lf 3449251))) (node (node (lf 14563942553) (lf 138546787581959) (lf 14563942553) (lf 14563942553)) (node (lf 175925618933792) (lf 1144027563506171982) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 140752723771472) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 14764720190) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 1135026961187029020) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996939) (lf 1144037459111116896) (lf 5167996939) (lf 5167996939)) (node (lf 1941709) (lf 1153012773601722382) (lf 1941709) (lf 1941709)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 8412526040109193527340) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531337228) (lf 1022413881831981068) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140753327947952) (lf 990874391325884436) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 10403029131) (lf 139647037456412) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 8486430114392524308532) (lf 11476983951) (lf 11476983951)) (node (lf 48933972369477) (lf 1022435873004388378) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089211) (lf 990888685782564896) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 119855693643860) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 1035930176930496570) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451407) (lf 140752723574840) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 120958090985520) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 1008905279020367900) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 1144027563506466894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 846758103201513484) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 120960775340120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 3375485) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 8043708252224643252268) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 1022408384407977998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 120958896734228) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 98964972666932) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8486511179185817124916) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557378146326) (lf 1022435873407041568) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 9445872513900345131228) (lf 140748226281504) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83572884127876) (lf 119855693889626) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 1035940071327039564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890896033) (lf 127555966140515) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 114361826410558) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 927853678659469340) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 1144039658134208596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 7969822179145682452492) (lf 893027) (lf 893027)) (lf 3457359))) (node (node (node (lf 139271) (lf 98959536390149) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 9371927868729675431980) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 1022408384810631188) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566565) (lf 846773497035620374) (lf 8389566565) (lf 8389566565))) (node (node (lf 13892706443) (lf 1008908580172857402) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 9298077849736501100602) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 124809335046180) (lf 1794139) (lf 1794139)) (node (lf 141304359002337) (lf 120958896865316) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 5972893717) (lf 125352379449351) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198956) (lf 1035940072535146572) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 1044959921273897028) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 140751985410136) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 1144027563506122780) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1035947769116541018) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1153035863212032012) (lf 2056395) (lf 2056395)) (lf 3490135))) (node (node (node (lf 1384581) (lf 119855827861532) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 7600896326860307644468) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206735) (lf 1022424877619511318) (lf 15101206735) (lf 15101206735)) (node (lf 2089207) (lf 972880883940524058) (lf 2089207) (lf 2089207))) (node (node (lf 14026940559) (lf 1144026464464650316) (lf 14026940559) (lf 14026940559)) (node (lf 134702859460773) (lf 1144016568389894202) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766861) (lf 1022431476434206768) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 891816092124102704) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397643) (lf 1144052852743716988) (lf 32437539397643) (lf 32437539397643)) (node (lf 13356277955) (lf 981897976518230094) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 124809066037336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277113) (lf 8560262135479863541828) (lf 3277113) (lf 3277113))) (node (node (lf 8412490009117514285188) (lf 123153356161052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 9371981942711529554020) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 103363622977550) (lf 15906676909) (lf 15906676909)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 8264979109117012951084) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 124803965501452) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 6789140490831622602772) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 927836090164428844) (lf 11476885643) (lf 11476885643)) (node (lf 11812520078) (lf 981883680853753908) (lf 11812520078) (lf 11812520078)) (node (lf 12544308436063486623812) (lf 1044959918455324698) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065756268) (lf 990893083829141536) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7748434236364146507923) (lf 126452763508820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 1144016568390189114) (lf 3825639449) (lf 3825639449)) (node (lf 53332690018337) (lf 124807724630084) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 1153049059767681072) (lf 3277077) (lf 3277077))) (node (node (lf 1279038238836817932) (lf 1135006070465789980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 918844288368394372) (lf 1035947767908483156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500754985) (lf 990873291277369356) (lf 66527500754985) (lf 66527500754985)) (lf 3342661))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 3020251171) (lf 9371873825534146887724) (lf 3020251171) (lf 3020251171)) (node (lf 44535523106831) (lf 124807187382286) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023603) (lf 7969876226739257507860) (lf 2023603) (lf 2023603))) (node (node (lf 918828891447050372) (lf 1035926879268028468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187603) (lf 1026919679140855860) (lf 3557187603) (lf 3557187603)) (node (lf 8120901717) (lf 1044959918857977888) (lf 8120901717) (lf 8120901717)) (node (lf 9335178535360133824700) (lf 972865486751203360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 1144034161046044762) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450858) (lf 8265123241897275113548) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 141302345441441) (lf 17181925564) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211553) (lf 17181409342) (lf 3211553) (lf 3211553))) (node (node (lf 6509830169) (lf 1026932871938015260) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 138546787582036) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 972880883000999948) (lf 909411) (lf 909411)) (lf 3260753))) (node (node (node (lf 204817) (lf 102258473926661) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 9298167914032467279916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1022425976996937748) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 103364160110614) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214731791) (lf 1135009369739460666) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 8265069188806141919290) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388194831515674) (lf 1022424878693253158) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 140748494979108) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 126452763656294) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 1144026463994839116) (lf 4228325425) (lf 4228325425)) (node (lf 1876069) (lf 124809335324742) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 17181409374) (lf 3375405) (lf 3375405))) (node (node (lf 55528894308389) (lf 126450682986524) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012101) (lf 1144034160576233562) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 120955675066380) (lf 8389501029) (lf 8389501029)) (lf 3473755))) (node (node (node (lf 1646737) (lf 126452897726492) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 9371783757939645825076) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206733) (lf 124809334931478) (lf 15101206733) (lf 15101206733)) (node (lf 66527500640313) (lf 120956614328346) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11879587985) (lf 981897977390645326) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 981886981401952314) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553499295962) (lf 1044959919931719728) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293449) (lf 103365904941104) (lf 3293449) (lf 3293449))) (node (node (lf 10404224881745549475850) (lf 918828887084204060) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161600707) (lf 8486511193479468286030) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 140754334449752) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440955) (lf 140750642462788) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 125352379449372) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 1135033558257041510) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 140750105985038) (lf 8523735143) (lf 8523735143)) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 7600977387255553949740) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 1022435872064864268) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 6789194534027151147028) (lf 974931) (lf 974931))) (node (node (lf 42333143932939) (lf 1026915282100977708) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288702993) (lf 1135006070466052148) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486509076) (lf 1022413883174158368) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436586065756268) (lf 936852087324147744) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46731190542357) (lf 139646903238740) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 8265069198701746569292) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738332016672) (lf 124808529936464) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227927) (lf 101161378496568) (lf 3227927) (lf 3227927))) (node (node (lf 10805764239) (lf 102260219002908) (lf 10805764239) (lf 10805764239)) (node (lf 1026932878649892996) (lf 1026943867054456916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751456828358694338600) (lf 990876589812301836) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342663))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 1417387) (lf 94566053740588) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929465414) (lf 1022435872199081998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859763) (lf 990910675210141716) (lf 1859763) (lf 1859763))) (node (node (lf 9961593089371192508422) (lf 1144013270325116980) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482931) (lf 9372080995515052818484) (lf 1482931) (lf 1482931)) (node (lf 66526426865689) (lf 1022413883442593828) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902529086) (lf 140748226543648) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237139) (lf 123154228772960) (lf 1237139) (lf 1237139)) (node (lf 1126002723126591642) (lf 9298140910026889052236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214430691488) (lf 15235514430) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3359011) (lf 972886383780364358) (lf 3359011) (lf 3359011))) (node (node (lf 15100813457) (lf 1144026463994478620) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 8486511200076538052698) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 972854491232059404) (lf 811051) (lf 811051)) (lf 3424597))) (node (node (node (lf 598057) (lf 112155286536197) (lf 598057) (lf 598057)) (node (lf 11068532857727317475340) (lf 9298185928430976794668) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 124809334915092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547829) (lf 1153040261929697302) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 981896877879017548) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 9298086856935755857978) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 1044959919260631078) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 140750106181670) (lf 3260675) (lf 3260675))) (node (node (lf 10805780629) (lf 1144040757645852679) (lf 10805780629) (lf 10805780629)) (node (lf 1441185969377509408) (lf 1026933971449708622) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280612) (lf 1022435876628267088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 120960238354494) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414891845003001860) (lf 1008926169741606940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 9371972933313251541088) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1153002877996924942) (lf 8389500973) (lf 8389500973)) (lf 3375457))) (node (node (node (lf 7379454317793767374980) (lf 9060679708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 8265060178308352278580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8265082710607389065360) (lf 1022405086678351898) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 113643491687329514818043960) (lf 990910675612794906) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1543675923) (lf 1026933973798649934) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 8486511182484352008250) (lf 12416508055) (lf 12416508055)) (node (lf 6510338139) (lf 124807187726392) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 96763331985456) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 1026915279751708700) (lf 12550627467) (lf 12550627467)) (node (lf 46734412128323) (lf 8486529207877977800782) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214755541699262988326) (lf 17181728988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3350935) (lf 120959567380550) (lf 3350935) (lf 3350935))) (node (node (lf 1324114368157466630) (lf 1135033558256893980) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14698504331) (lf 16845865059) (lf 14698504331) (lf 14698504331)) (node (lf 15906709681) (lf 1153030365788028942) (lf 15906709681) (lf 15906709681)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 1892519) (lf 7600869300864496861228) (lf 1892519) (lf 1892519)) (node (lf 12248998395249496195084) (lf 1022405085738827788) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638077617) (lf 120955809284110) (lf 15638077617) (lf 15638077617))) (node (node (lf 1812062219) (lf 139646432673797) (lf 1812062219) (lf 1812062219)) (node (lf 11879669927) (lf 8043708256622689763380) (lf 11879669927) (lf 11879669927)) (node (lf 14698569923) (lf 1022424877887946778) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 140747823890458) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 1135020364855738446) (lf 12013707411) (lf 12013707411)) (node (lf 101167016493206) (lf 1026922977675739194) (lf 101167016493206) (lf 101167016493206)) (node (lf 69825498701903) (lf 1022435875017654328) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 1153035865627951152) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 927840484519739420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042086981) (lf 9298194954321929224270) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013067185963206) (lf 140753059471464) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3424579) (lf 120960238469200) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 918828890037256236) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1022399588314824718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 1153022669609173012) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 837768495663366196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450153) (lf 9298140896832749518900) (lf 1450153) (lf 1450153)) (node (lf 6375923735) (lf 1022424878290599968) (lf 6375923735) (lf 6375923735)) (node (lf 139104664527037) (lf 140750106132512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83418980840614172431630340) (lf 1008926172358901850) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576115739) (lf 981896874993287244) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345474265) (lf 16846127292) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244315) (lf 140752253812792) (lf 3244315) (lf 3244315))) (node (node (lf 10738679950) (lf 102262634922012) (lf 10738679950) (lf 10738679950)) (node (lf 127007486173379) (lf 1035953265466703956) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 7969786150348663422988) (lf 15638241449) (lf 15638241449)) (lf 3359055))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 1532075) (lf 8486484153190006341676) (lf 1532075) (lf 1532075)) (node (lf 114912858267791) (lf 140754333843470) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131109) (lf 140747421237268) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892722831) (lf 927843786880041018) (lf 13892722831) (lf 13892722831)) (node (lf 1466515) (lf 8412634134196832010298) (lf 1466515) (lf 1466515)) (node (lf 14564262040) (lf 1022425978070679588) (lf 14564262040) (lf 14564262040)) (node (lf 17181958394) (lf 1153022670682914852) (lf 17181958394) (lf 17181958394))) (node (node (lf 5972893719) (lf 1035953267547095140) (lf 5972893719) (lf 5972893719)) (node (lf 103916332548268) (lf 1026932873280389196) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 1022435875822960708) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 140751448539216) (lf 3309861) (lf 3309861))) (node (node (lf 87650737709102135901454371) (lf 1035941170838618140) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159881) (lf 1026940569861783642) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 882782499087351820) (lf 1941675) (lf 1941675)) (lf 3408215))) (node (node (node (lf 1646727) (lf 5637373959) (lf 1646727) (lf 1646727)) (node (lf 103915460059301) (lf 1135001672419835948) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448525) (lf 1022407285433204758) (lf 14027448525) (lf 14027448525)) (node (lf 8523800679) (lf 990888685379911706) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956877) (lf 1135019265209892940) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 1035930175722389562) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020317460381850) (lf 138001327194160) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 1153022671488221232) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 139646903238776) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 8265123242996786741326) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 120960775381080) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 17181671486) (lf 3473717) (lf 3473717))) (node (node (lf 99517413531813) (lf 1144034160575987740) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107553867) (lf 9372081019704308629600) (lf 6107553867) (lf 6107553867)) (node (lf 1941677) (lf 846773496498749454) (lf 1941677) (lf 1941677)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 9371756731943835041836) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082885) (lf 1022418279878557708) (lf 114912724082885) (lf 114912724082885)) (node (lf 129757943038128) (lf 990876590349172756) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 11476770955) (lf 810742499852582956) (lf 11476770955) (lf 11476770955)) (node (lf 11812552870) (lf 927840487338524724) (lf 11812552870) (lf 11812552870)) (node (lf 48933972369429) (lf 124809334964250) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 792721501656055840) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 123154228576340) (lf 14161207443) (lf 14161207443)) (node (lf 135252279607446) (lf 9298194943326812946490) (lf 135252279607446) (lf 135252279607446)) (node (lf 8523604047) (lf 12617277502) (lf 8523604047) (lf 8523604047)) (node (lf 3178773) (lf 1044956071641022512) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 1026919677798285340) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904068) (lf 9372081009808703979598) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 140752254074968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 8265069181109560524844) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 1022413881966198798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 103364025892884) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 98961684070407) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1008905280631341108) (lf 1466419) (lf 1466419)) (node (lf 12618104422855913029654) (lf 124809335013408) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 9445872513900345131196) (lf 990906277968871456) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810731505810817156) (lf 1135026961791287386) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 112158239785036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474209) (lf 127558584074344) (lf 141302345474209) (lf 141302345474209)) (node (lf 3490077) (lf 118759872987198) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 112155823800348) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177416278150) (lf 126451891093588) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007725) (lf 990893082486964236) (lf 1007725) (lf 1007725)) (lf 3178833))) (node (node (node (lf 204807) (lf 98964972404764) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 114363102478478) (lf 103364025933844) (lf 114363102478478) (lf 114363102478478)) (node (lf 8389566549) (lf 990888685111476246) (lf 8389566549) (lf 8389566549))) (node (node (lf 1695887) (lf 1026922978548154426) (lf 1695887) (lf 1695887)) (node (lf 31339638579221) (lf 9371864826031473524794) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844703002698) (lf 1044959919126413348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067233) (lf 140750106165284) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825475609) (lf 1144039658134208517) (lf 3825475609) (lf 3825475609)) (node (lf 1135011022429913260) (lf 9298194953222417596492) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 140752723673156) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 14765490270) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 119852807913500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 9298194960918998990938) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 990910674673270796) (lf 1663147) (lf 1663147)) (lf 3359067))) (node (node (node (lf 1646725) (lf 123154228576284) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 837768492375031860) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573265) (lf 1022425977131155478) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023655) (lf 120958896783386) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 1144026463994478599) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 8265123232001670463546) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218701) (lf 1022435874480783408) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211529) (lf 936852088397889584) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1144052852273938439) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 9298140911126400680014) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 1044959922616074328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326265) (lf 1153040265016705092) (lf 3326265) (lf 3326265))) (node (node (lf 8412526037914533249156) (lf 1135030259721961500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 1135032458745413732) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 972880883135217678) (lf 16980484301) (lf 16980484301)) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 8412553061706957799468) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1022424876948422668) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 846766899831537684) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 94566926155820) (lf 13624369291) (lf 13624369291)) (node (lf 11409866894) (lf 1008905279020630068) (lf 11409866894) (lf 11409866894)) (node (lf 12544308436063486623764) (lf 140752723329050) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 828750298675085344) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1220629) (lf 8926462036) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9372080998813587701818) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 108864268427334) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326229) (lf 120958897029176) (lf 3326229) (lf 3326229))) (node (node (lf 1279039888305586188) (lf 1144013269854748700) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412634141899923931268) (lf 119854821228628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 666609716973174796) (lf 66527500738633) (lf 66527500738633)) (lf 3162439))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 981879282807242796) (lf 3959791659) (lf 3959791659)) (node (lf 61029271347279) (lf 1022424877082640398) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056419) (lf 990899680093700116) (lf 2056419) (lf 2056419))) (node (node (lf 918828891648401540) (lf 98964972961844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840803) (lf 9371972909123995729972) (lf 3959840803) (lf 3959840803)) (node (lf 8120967257) (lf 140752723378208) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 1153040262600785952) (lf 2089087) (lf 2089087))) (node (node (lf 1252013892092182534) (lf 1144034161180262490) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1126003273486450842) (lf 8412697194487219961932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345375905) (lf 124807723647038) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244321) (lf 972885284268736580) (lf 3244321) (lf 3244321))) (node (node (lf 6509830161) (lf 1035940071326973980) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 139646433427540) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 120958896668684) (lf 909387) (lf 909387)) (lf 3342673))) (node (node (node (lf 335889) (lf 102263507337244) (lf 335889) (lf 335889)) (node (lf 11068262641749675245580) (lf 9371954890327439704108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412365) (lf 1022431474555158548) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 140750106050582) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 8412643141396086767674) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825607806998102042) (lf 1022425978204897318) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3187075) (lf 846773498109362214) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 1135033558861054054) (lf 10805780631) (lf 10805780631)) (node (lf 4228325409) (lf 9372081008709192351820) (lf 4228325409) (lf 4228325409)) (node (lf 59930430971941) (lf 124807858077766) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440941) (lf 140753059151976) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 8053751836) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 9372081016405773746266) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 1044956069225103372) (lf 7315693645) (lf 7315693645)) (lf 3490139))) (node (node (node (lf 1384601) (lf 8053293061) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 7600977391653600460852) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 124804636852246) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466164312) (lf 990899680496353306) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027071633) (lf 981897977524863054) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 9298140900131284402234) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520908) (lf 140752723509296) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326217) (lf 1044938479454978096) (lf 3326217) (lf 3326217))) (node (node (lf 10404368996933625331722) (lf 94563637493788) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161633475) (lf 1008919574282502222) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 15235514462) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 990906280519008326) (lf 3473723) (lf 3473723))) (node (node (lf 1324080283297005574) (lf 1135032458745249820) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14698537163) (lf 1144040757646000230) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 120955809021966) (lf 7449927759) (lf 7449927759)) (lf 3424615)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 918828887621337132) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 124809334849548) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 846773496901402644) (lf 974899) (lf 974899))) (node (node (lf 24740957921293) (lf 1035922481221517356) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369121227708629008) (lf 1144013269855010868) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6376071239) (lf 1022418281220735008) (lf 6376071239) (lf 6376071239)) (node (lf 208915598835820) (lf 972880884343177248) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 46732801155093) (lf 139647037456468) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 8486430127586663841868) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 118759873077336) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277079) (lf 140749836894264) (lf 3277079) (lf 3277079))) (node (node (lf 10403111055) (lf 981886979388424220) (lf 10403111055) (lf 10403111055)) (node (lf 1630279) (lf 1035951066443415636) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 1153006176397639692) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375437))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1135001672419541036) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465358) (lf 124809334865934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1728691) (lf 972858889681436692) (lf 1728691) (lf 1728691))) (node (node (lf 1216014781417381894) (lf 918836587491065914) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12550840499) (lf 7600977394952135344186) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1022418281489170468) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 846773497975144484) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253401) (lf 123154362990688) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 9371927886321861476428) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214430625952) (lf 15234482238) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3424547) (lf 140750777450566) (lf 3424547) (lf 3424547))) (node (node (lf 123156108083344) (lf 113255335444508) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286981) (lf 1008926171352268890) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 120955674804236) (lf 614443) (lf 614443)) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 112155286536199) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532859376786243596) (lf 9371972904725949218860) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502292496) (lf 124804502634516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 140747555454998) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 1008918475643289676) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 9371873833230728282170) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020867820241098) (lf 140752723427366) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293443) (lf 846777896827027504) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 1144040758250029158) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 1035941170838667342) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 124809335406672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195187) (lf 120960775290942) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414894044227608580) (lf 1026940568519524380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5302231115) (lf 1035951067651424352) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 675618015739559950) (lf 7315497005) (lf 7315497005)) (lf 3408225))) (node (node (node (lf 1138699) (lf 138546786828293) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8412634130898297126964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1022413882771505178) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 972862188216320026) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1812111379) (lf 1035941172919189582) (lf 1812111379) (lf 1812111379)) (node (lf 16577405095) (lf 1008908579166224442) (lf 16577405095) (lf 16577405095)) (node (lf 53332690034767) (lf 124806918291512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 140749300023344) (lf 3260685) (lf 3260685))) (node (node (lf 14698111115) (lf 94566053412892) (lf 14698111115) (lf 14698111115)) (node (lf 55531042021443) (lf 1026933972792016974) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 17181925596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375425) (lf 140750776680518) (lf 3375425) (lf 3375425))) (node (node (lf 1384615) (lf 1144040757645852700) (lf 1384615) (lf 1384615)) (node (lf 8043708269824413548682) (lf 1022395190134030348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248919729) (lf 990906276760911886) (lf 17248919729) (lf 17248919729)) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8043591158634331406380) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1022407284762116108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248690353) (lf 140747018584078) (lf 17248690353) (lf 17248690353))) (node (node (lf 5033385995) (lf 139646903238684) (lf 5033385995) (lf 5033385995)) (node (lf 11879669903) (lf 8265069185507607035956) (lf 11879669903) (lf 11879669903)) (node (lf 14698569875) (lf 1022425977399590938) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 846773497706709024) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 1144027563976278094) (lf 14161191059) (lf 14161191059)) (node (lf 135252279705766) (lf 9298185936127558189114) (lf 135252279705766) (lf 135252279705766)) (node (lf 6376087631) (lf 124809335210040) (lf 6376087631) (lf 6376087631)) (node (lf 3260687) (lf 990910677089189936) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 98961684070428) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 9371981930616901648462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108013067185963174) (lf 990869992742436876) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490115) (lf 140752254009424) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 9371864818334892130348) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1022405085873045518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 103364025630740) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 918833288956182580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450129) (lf 9371927873127721943092) (lf 1450129) (lf 1450129)) (node (lf 12618104422856315781190) (lf 1022425977802244128) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 139104664395965) (lf 120957016981536) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99516071190675) (lf 1026940570734198874) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 1008918473160163404) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961569) (lf 12617277534) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277083) (lf 140749837156408) (lf 3277083) (lf 3277083))) (node (node (lf 10738647182) (lf 1135009369000722460) (lf 10738647182) (lf 10738647182)) (node (lf 927851487757353094) (lf 125352379449428) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1049465172316979368) (lf 990888684440387596) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408207))) (node (node (node (lf 1368199) (lf 94560953008135) (lf 1368199) (lf 1368199)) (node (lf 1400971) (lf 981879284820557868) (lf 1400971) (lf 1400971)) (node (lf 113813078204559) (lf 1022405086275698708) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 990876590483390486) (lf 8121131093) (lf 8121131093))) (node (node (lf 1171595) (lf 102263507550266) (lf 1171595) (lf 1171595)) (node (lf 12550824099) (lf 8486421110491804434490) (lf 12550824099) (lf 12550824099)) (node (lf 123159866572952) (lf 1022431475628900388) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114808566) (lf 103365099372580) (lf 17114808566) (lf 17114808566))) (node (node (lf 2214797333) (lf 1035953267681312868) (lf 2214797333) (lf 2214797333)) (node (lf 1135011022429913260) (lf 9298185946023162839116) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811075) (lf 124809335308356) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 120960776110168) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 113257751363612) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9298185953719744233562) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1153029266142167052) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 1187973) (lf 9060384796) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 1144008871808794668) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 103364160151574) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040503) (lf 1153018271965249562) (lf 1040503) (lf 1040503))) (node (node (lf 10805715087) (lf 1135019265344110668) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 102262635135034) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977997) (lf 124806381420592) (lf 123709890977997) (lf 123709890977997)) (node (lf 3547567) (lf 103365904678960) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576596) (lf 139647037456504) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 8412697195586731589710) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 124809335472216) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506485) (lf 17180639294) (lf 3506485) (lf 3506485))) (node (node (lf 125906229502117) (lf 1026943867054456860) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107521091) (lf 1035953266674679908) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 1153018271159943182) (lf 16980484325) (lf 16980484325)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 7527109346167288709164) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 103363489062924) (lf 121510062301387) (lf 121510062301387)) (node (lf 140753327751344) (lf 846764700808249364) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 13624254603) (lf 837764097616855084) (lf 13624254603) (lf 13624254603)) (node (lf 96768433111182) (lf 9298086853637220974644) (lf 96768433111182) (lf 96768433111182)) (node (lf 46734814781461) (lf 138003474497562) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 1153018272367902752) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 123154362794068) (lf 12013756563) (lf 12013756563)) (node (lf 135251876954262) (lf 9371981919621785370682) (lf 135251876954262) (lf 135251876954262)) (node (lf 1843297) (lf 15235252286) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 140752253747248) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635348) (lf 1035926877187244060) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1008926169741606996) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 7305577262904345001996) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260741) (lf 140751984640088) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 8412643133699505373228) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 1022418280012775438) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 140750106034196) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 981883683739484212) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 9298167918430513791028) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 138003474546720) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 1153035864554209312) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 98966046916740) (lf 1135026961925505114) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104749883086422042) (lf 1135019264605585484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441489) (lf 17181409379) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 14765490238) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 981896874993221660) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 1135033558256894036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893003) (lf 103363488759820) (lf 893003) (lf 893003)) (lf 3211601))) (node (node (node (lf 204805) (lf 98959536390151) (lf 204805) (lf 204805)) (node (lf 26941055131685) (lf 8486511174787770613804) (lf 26941055131685) (lf 26941055131685)) (node (lf 114363102445710) (lf 124807187431444) (lf 114363102445710) (lf 114363102445710)) (node (lf 8389566517) (lf 1153018271696814102) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 102263507845178) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 927843783457488954) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002650) (lf 140752723410980) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249050849) (lf 990910676283883556) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972959257) (lf 1144039658604183652) (lf 5972959257) (lf 5972959257)) (node (lf 138551150149804) (lf 9371981929517390020684) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859779) (lf 1022431477910601798) (lf 1859779) (lf 1859779)) (node (lf 3326247) (lf 127558114312296) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 123151745450012) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9371981937213971415130) (lf 14027399365) (lf 14027399365)) (node (lf 1126029664382959786) (lf 972854491634925580) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3391835))) (node (node (node (lf 1253521) (lf 125353251864604) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 8043618184630142189620) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448465) (lf 1022431474689376278) (lf 14027448465) (lf 14027448465)) (node (lf 66528440295513) (lf 103364428546074) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879456909) (lf 1144026464598868044) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 8412697184591615311930) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232520908) (lf 124809335144496) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227913) (lf 972880885416919088) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 1144052852877934716) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 9371927887421373104206) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 140751984681048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 120959433162820) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113556504708) (lf 1144037459110920220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 1144039658134372452) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 120958896685070) (lf 16980484269) (lf 16980484269)) (lf 3539301)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 837764096744439852) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 1022425976460066828) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 990882087907393556) (lf 958515) (lf 958515))) (node (node (lf 7453250302387237781643) (lf 981879285692973100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1026919677798547508) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1022407286104293408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208915598884980) (lf 1153022670414479392) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 46731190509587) (lf 8053751815) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120639513) (lf 927853679062138956) (lf 8120639513) (lf 8120639513)) (node (lf 53332287299617) (lf 124807858847814) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 140750106329144) (lf 3162391) (lf 3162391))) (node (node (lf 10805797015) (lf 918836583665713180) (lf 10805797015) (lf 10805797015)) (node (lf 1026930679425286276) (lf 1135026961187029076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 990874390789013516) (lf 66527500738601) (lf 66527500738601)) (lf 3211591))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (node (lf 3020251147) (lf 1008900880974118956) (lf 3020251147) (lf 3020251147)) (node (lf 52232238784527) (lf 1022425976594284558) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056403) (lf 882786897133862932) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 98964099989511) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 9371981916323250487348) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 140754333990944) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 120957017243680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893331) (lf 1035951066443415557) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486385306) (lf 8486484170782192386124) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1153045214430691536) (lf 124808529051710) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277089) (lf 120959433932868) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164750401552) (lf 112158239719452) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286983) (lf 1144052852273938516) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 103363489021964) (lf 909355) (lf 909355)) (lf 3375445))) (node (node (node (lf 598033) (lf 102258473926663) (lf 598033) (lf 598033)) (node (lf 11068532859376786292772) (lf 8486529189186280128556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502292552) (lf 1022435872601735188) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549861) (lf 120956345892886) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 8486430117691059191866) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733439179) (lf 1022431475763118118) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 1153018272770555942) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 1144040757645852677) (lf 12416393367) (lf 12416393367)) (node (lf 4228259873) (lf 981897974504915022) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 1044959921408114758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 120959432949822) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 138546787287068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 8486529217773582450784) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 140752253452300) (lf 7315693613) (lf 7315693613)) (lf 3539291))) (node (node (node (lf 1646745) (lf 8926461980) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 918833285667848244) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1044959918186889238) (lf 15101206729) (lf 15101206729)) (node (lf 13872496543863466164280) (lf 1153029267081691162) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14027202705) (lf 1008919575154917454) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 9371927876426256826426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553297944780) (lf 140754334122032) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178765) (lf 140750106263600) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 981879282806915100) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 9298167932724164952142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 127558584336488) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 1153035867104346182) (lf 3506491) (lf 3506491))) (node (node (lf 10847144904496058220550) (lf 1144039658134208540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 9372081023002843512934) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 1153029266276384782) (lf 8523735119) (lf 8523735119)) (lf 3457383)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 8043699245025388494892) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 124803965763596) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 990888684977258516) (lf 811059) (lf 811059))) (node (node (lf 42334217707533) (lf 94566926450732) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 8265123228703135580212) (lf 11879686313) (lf 11879686313)) (node (lf 7986733145) (lf 103364831240224) (lf 7986733145) (lf 7986733145)) (node (lf 141304224719037) (lf 120958896832544) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46732801187861) (lf 1008926169741606917) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 927853681478058060) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401457250336) (lf 124809066807384) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 972878680890736696) (lf 3293463) (lf 3293463))) (node (node (lf 87971266216078) (lf 1008908577555300380) (lf 87971266216078) (lf 87971266216078)) (node (lf 5302181955) (lf 123153356161108) (lf 5302181955) (lf 5302181955)) (node (lf 15638257893) (lf 846764700271378444) (lf 15638257893) (lf 15638257893)) (lf 3440973))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1144008871808499756) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 124804099981326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056518695862450) (lf 1153040261795479572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1216014781350232070) (lf 927843783054671877) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12148170899) (lf 918836584202731578) (lf 12148170899) (lf 12148170899)) (node (lf 15034163400) (lf 103365099675684) (lf 15034163400) (lf 15034163400)) (node (lf 14093884496544365527102) (lf 1153018272636338212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677910037) (lf 1144037459580928096) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021045) (lf 1008918474770874444) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214162190496) (lf 127558583386174) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178789) (lf 972891881338503248) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 981897974504865820) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 9298167939321234718810) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 140746884104204) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490133))) (node (node (node (lf 1187975) (lf 113258757996572) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1035922480349102124) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1044959918052671508) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 846764701210902554) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 1026932874152804428) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 981886979388637242) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126020867820241050) (lf 1022418282294476848) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326211) (lf 7969822198936891752496) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 138546787581957) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652512) (lf 113257751412814) (lf 175926021652512) (lf 175926021652512)) (node (lf 130307766132901) (lf 124808529166416) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375413) (lf 118753564753982) (lf 3375413) (lf 3375413))) (node (node (lf 95119098552483) (lf 1035947767908483100) (lf 95119098552483) (lf 95119098552483)) (node (lf 5167996995) (lf 9371981940512506298464) (lf 5167996995) (lf 5167996995)) (node (lf 1941733) (lf 1153003977508569102) (lf 1941733) (lf 1941733)) (lf 3440993))) (node (node (node (lf 1006739467) (lf 138547391594524) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 918833288083767348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 696403) (lf 1022418280818081818) (lf 696403) (lf 696403)) (node (lf 13872496542763149099064) (lf 1153040262198132762) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127763) (lf 1035941173053407310) (lf 1812127763) (lf 1812127763)) (node (lf 16577405079) (lf 9298167921729048674362) (lf 16577405079) (lf 16577405079)) (node (lf 69825498701915) (lf 1022424879901212728) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 1153029268558086192) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 1144008871808172060) (lf 14698373275) (lf 14698373275)) (node (lf 46734412161093) (lf 9298185947122674466894) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 127558583386206) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 990910679236673616) (lf 3408193) (lf 3408193))) (node (node (lf 15503532199) (lf 138546787581980) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 1022398488668962828) (lf 1679437) (lf 1679437)) (node (lf 15906513073) (lf 1153035863346249742) (lf 15906513073) (lf 15906513073)) (lf 3359083))))) (node (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 8264952087519248678956) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 1022408384273760268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140753327947984) (lf 1153049057485979662) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9597722763) (lf 139646432673799) (lf 9597722763) (lf 9597722763)) (node (lf 11879637135) (lf 8412643138097551884340) (lf 11879637135) (lf 11879637135)) (node (lf 119860928987282) (lf 1022431474957811738) (lf 119860928987282) (lf 119860928987282)) (node (lf 2072827) (lf 7969786161343779700768) (lf 2072827) (lf 2072827))) (node (node (lf 10403111059) (lf 1144027564110495822) (lf 10403111059) (lf 10403111059)) (node (lf 135252279705750) (lf 9371972912422530613306) (lf 135252279705750) (lf 135252279705750)) (node (lf 8523604059) (lf 1044959920468590648) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 1153040263674527792) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 981883680853491740) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 1135020364117508174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 6789068428839538032652) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178821) (lf 140751447769168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 927836086876094508) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1022407284896333838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 972880883537870868) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136398098436) (lf 927840488210939956) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686313) (lf 8412724202890844700724) (lf 11879686313) (lf 11879686313)) (node (lf 12618104422856315781142) (lf 1022431475360464928) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 139104127525053) (lf 87967238963232) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 810731505810817156) (lf 1026940570868416602) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 1026932871938080844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474257) (lf 15235252318) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 107764756545598) (lf 3375389) (lf 3375389))) (node (node (lf 10335993998) (lf 1144016568389681180) (lf 10335993998) (lf 10335993998)) (node (lf 8486430125394151096454) (lf 1135032458745249876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1153018271025725452) (lf 909421) (lf 909421)) (lf 3440975))) (node (node (node (lf 1630343) (lf 94567060045852) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 9298140892434703007788) (lf 12550758563) (lf 12550758563)) (node (lf 114363102478534) (lf 1022407285298987028) (lf 114363102478534) (lf 114363102478534)) (node (lf 8121131061) (lf 990879889018322966) (lf 8121131061) (lf 8121131061))) (node (node (lf 13892706443) (lf 1008908580038639674) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 918836586618650682) (lf 12550824083) (lf 12550824083)) (node (lf 123159866572952) (lf 1022435873675477028) (lf 123159866572952) (lf 123159866572952)) (node (lf 17249067261) (lf 972880884611612708) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410069) (lf 125353252028516) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198964) (lf 9371972922318135263308) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 124807723860036) (lf 811043) (lf 811043)) (node (lf 3211559) (lf 118759873036376) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 1135020364117164060) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 9371972930014716657754) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 990906276626694156) (lf 1859755) (lf 1859755)) (lf 3473751))) (node (node (node (lf 1253509) (lf 119855693643804) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 9372080991117006307372) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448521) (lf 124807187447830) (lf 14027448521) (lf 14027448521)) (node (lf 974951) (lf 990893083426488346) (lf 974951) (lf 974951))) (node (node (lf 11879456911) (lf 1144026463994478597) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 1135009369000935482) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218715) (lf 1022424879364341808) (lf 139103322218715) (lf 139103322218715)) (node (lf 3383707) (lf 882808892869345328) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1144052852273938437) (lf 1269787) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 8486484171881704013902) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229124) (lf 118753900347480) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 972885277960503364) (lf 3522869) (lf 3522869))) (node (node (lf 6641602578041397330052) (lf 1035951066443415580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107521035) (lf 9298194966416557129828) (lf 6107521035) (lf 6107521035)) (node (lf 15906676941) (lf 1153022669206519822) (lf 15906676941) (lf 15906676941)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 8043618180232095678508) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 124807187365900) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753059315888) (lf 990879888884105236) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 10403045515) (lf 918828890909671468) (lf 10403045515) (lf 10403045515)) (node (lf 11812552846) (lf 9371873829932193398836) (lf 11812552846) (lf 11812552846)) (node (lf 48933972254741) (lf 124804905287706) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072701) (lf 7969822190140798730272) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 125353251864660) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1135009369001230394) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 107764756799556) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 140749300285488) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635340) (lf 98964099989532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 1026940568519524436) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 7969660049559096819724) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293509) (lf 17181671518) (lf 3293509) (lf 3293509)))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 927836089292013612) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 103363623280654) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023635) (lf 120956211675156) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 1026919680013271092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 9371954894725486215220) (lf 3557187619) (lf 3557187619)) (node (lf 6510288981) (lf 124805307940896) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 990910676015448096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98966248267908) (lf 1144034160575987717) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399648923) (lf 1144026463994544204) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622460577) (lf 17181728956) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 12617236542) (lf 3178785) (lf 3178785))) (node (node (lf 6509830173) (lf 1008918473160097820) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 1144040757645852756) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 891816089708183564) (lf 892971) (lf 892971)) (lf 3244369))) (node (node (node (lf 335877) (lf 98965106622492) (lf 335877) (lf 335877)) (node (lf 24741897609229) (lf 1008900882584829996) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813011087502) (lf 1022424877485293588) (lf 113813011087502) (lf 113813011087502)) (node (lf 7852564565) (lf 120958896750614) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 8043708259921224646714) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844702937114) (lf 103365233893414) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304291885280) (lf 1153040262869221412) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5973155865) (lf 1144039658134208519) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 1135019264605880396) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1022435875957178438) (lf 1859747) (lf 1859747)) (node (lf 3162411) (lf 17181671612) (lf 3162411) (lf 3162411))) (node (node (lf 55528357437477) (lf 125351037141020) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 1135026961187274842) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1153040261258608652) (lf 1941613) (lf 1941613)) (lf 3440987))) (node (node (node (lf 1384593) (lf 125353386082332) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 8264979113515059462196) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432137) (lf 1022435872735952918) (lf 14027432137) (lf 14027432137)) (node (lf 66528440295481) (lf 140750106083354) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14026940557) (lf 113258623828046) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 8486484160886587736122) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123160135155916) (lf 138003474677808) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260681) (lf 120958896963632) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707979) (lf 837764092583575580) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624729795) (lf 8412724217184495861838) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 140752723837016) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 140752253911108) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113757855876) (lf 1035953265466703900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758980235) (lf 9372081021903331885156) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 103363623239694) (lf 15906480301) (lf 15906480301)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 9371783753541599313964) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1022431474018287628) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 1153011674492731412) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 1026915281966759980) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 98964100251700) (lf 3288703017) (lf 3288703017)) (node (lf 12544308434414017740820) (lf 1022408385615937568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915598884972) (lf 103364830937120) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 46732801122323) (lf 138547391594580) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511308765289616048152) (lf 8043708269816829296716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401457315920) (lf 114361826566224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 120958627594296) (lf 3211543) (lf 3211543))) (node (node (lf 10805797007) (lf 927843783054671900) (lf 10805797007) (lf 10805797007)) (node (lf 1026932878448541828) (lf 1144034160575987796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282128667113555558440) (lf 846761401736445964) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227975))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 10994520700901422022666) (lf 1026915279752036396) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232104501263) (lf 1022431474152505358) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859795) (lf 1153029266679037972) (lf 1859795) (lf 1859795))) (node (node (lf 1215980696489771014) (lf 1135006071070359604) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11289668610479358230546) (lf 1144013269855305780) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526426865737) (lf 1022408385884373028) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 140752253616160) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253527) (lf 1035951066443415559) (lf 1253527) (lf 1253527)) (node (lf 9224218816401005428890) (lf 981896877006602316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013430876934635680) (lf 124809065988158) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326241) (lf 140750643232836) (lf 3326241) (lf 3326241))) (node (node (lf 15100813465) (lf 1135019264605519900) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 8412724223781565628506) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 140750105968652) (lf 811083) (lf 811083)) (lf 3391829))) (node (node (node (lf 335897) (lf 102263641554972) (lf 335897) (lf 335897)) (node (lf 11068532859376786292748) (lf 1026915281094344748) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553310987325458780586000) (lf 120956211978260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549813) (lf 1153030366324899862) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731789) (lf 927853682350473292) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741415444) (lf 927843785873408058) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510733439131) (lf 124809335062566) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 103365233590310) (lf 3227907) (lf 3227907))) (node (node (lf 14563877015) (lf 1144040758115811430) (lf 14563877015) (lf 14563877015)) (node (lf 3825606689) (lf 1008919572671791182) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 140752723689542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 107758448312382) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 139646433132572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 1026943868396666976) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 140746884366348) (lf 8389501005) (lf 8389501005)) (lf 3318163))) (node (node (node (lf 1646761) (lf 8053293063) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 8043699249423435006004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 140752723296278) (lf 15101206673) (lf 15101206673)) (node (lf 13872496543863466033208) (lf 990900780007997466) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1204243) (lf 1026933973664432206) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 8412724206189379584058) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553499295948) (lf 103366441852984) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195149) (lf 120958090723376) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1008900880973791260) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9371954909019137376334) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 17181671523) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 1153040265150922822) (lf 3522875) (lf 3522875))) (node (node (lf 1324114368224616454) (lf 126451891093532) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14698504387) (lf 1144052852273938552) (lf 14698504387) (lf 14698504387)) (node (lf 17248919785) (lf 990900779202691086) (lf 17248919785) (lf 17248919785)) (lf 3211625)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 8265060173910305767468) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 1044959917515800588) (lf 130306960629901) (lf 130306960629901)) (node (lf 679987) (lf 1153018271562596372) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 1135001673023848492) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 8412697181293080428596) (lf 11879686289) (lf 11879686289)) (node (lf 6376071191) (lf 124807187529760) (lf 6376071191) (lf 6376071191)) (node (lf 141304224653533) (lf 103364831199264) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83417800140907063963435012) (lf 1008926172224684122) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 9298086866831360507980) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 14765490275) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162395) (lf 1153040264211398712) (lf 3162395) (lf 3162395))) (node (node (lf 87971266216078) (lf 1026922976333217820) (lf 87971266216078) (lf 87971266216078)) (node (lf 6912860231) (lf 1135030259721961556) (lf 6912860231) (lf 6912860231)) (node (lf 15638257833) (lf 990879888347234316) (lf 15638257833) (lf 15638257833)) (lf 3457357))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 8265123224305089069100) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300615) (lf 1044959917650018318) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 120956211937300) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 927843786745823290) (lf 9731956875) (lf 9731956875)) (node (lf 1532083) (lf 8043699252721969889338) (lf 1532083) (lf 1532083)) (node (lf 123159866572952) (lf 124807187562532) (lf 123159866572952) (lf 123159866572952)) (node (lf 115457101795695841518534718) (lf 846777896021721124) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214797335) (lf 1144037459110920199) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021037) (lf 9298167931624653324364) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 1022425980218163268) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 120960239239248) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 1008919572671741980) (lf 2885984291) (lf 2885984291)) (node (lf 5973352521) (lf 9371954915616207143002) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 7305793435686459179020) (lf 1941731) (lf 1941731)) (lf 3539285))) (node (node (node (lf 1253511) (lf 5637373957) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 9298194935630231552044) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632368042000) (lf 140752723279892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147495) (lf 990879889286758426) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 1035940073407561804) (lf 5436088337) (lf 5436088337)) (node (lf 134702859493557) (lf 1008908577555513402) (lf 134702859493557) (lf 134702859493557)) (node (lf 1126020867820175514) (lf 103365904982064) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3416479) (lf 990893084902883376) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 138547391594616) (lf 12416458905) (lf 12416458905)) (node (lf 175926021586976) (lf 1135020364117213262) (lf 175926021586976) (lf 175926021586976)) (node (lf 134705812644037) (lf 1044959922079203408) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391797) (lf 140751984590910) (lf 3391797) (lf 3391797))) (node (node (lf 99517413499043) (lf 119854821228572) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107537483) (lf 1135030259722158176) (lf 6107537483) (lf 6107537483)) (node (lf 2072813) (lf 1153011674090078222) (lf 2072813) (lf 2072813)) (lf 3490145))) (node (node (node (lf 1812045835) (lf 138546786828295) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 9371864822732938641460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 103364428587034) (lf 6107603027) (lf 6107603027)) (node (lf 1024123) (lf 120956614590490) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 113258624122958) (lf 10134659219) (lf 10134659219)) (node (lf 12013854871) (lf 9371954898024021098554) (lf 12013854871) (lf 12013854871)) (node (lf 6510338127) (lf 1022425979412856888) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 1153030368069730352) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 837768490630152220) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 9371972923417646891086) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 17181728862) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 972891875030270032) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 139646433427484) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 1022399588180606988) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248886993) (lf 972855591146553358) (lf 17248886993) (lf 17248886993)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p35756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a884c7b3036a1de439b510788ba436686c805aa20b19242e8854105e607342ac869322071f9c40f882ea203055403c4715904a1c52872c15f21c9203e416880f0c4143be0da90ef0e311c36413870ca1ff43a437550fd89f2141c2828b76a1f7142c5b150f989fe2db2814cbe30a0e2ef237bd0290ded43de23b8078a1eb010c022830ca1e71944408c81f102218823afc82d0ebd43c639786ff904a1bfa877c8170e6543b6283850b16d5410633384a5208215d2875c7ad21d3209c37b50e782c243960788078a1c7010c0228308a1c303cc03c4927924e249403c50df8f6a124a86ec5290375436e02d845f21b31bb440b87aea1af010414950d581d201e2869c16300f11f4e3328507090213343e987e10eea210419585b50d7d43461378348a19f08cc19550cd85420a3a865c141029e129a800cf9f0c964002864c32b0eee134a863c371074942de34590b709b9431685684e10b9a1214241823f0476009a861c5d90d2d430616382c507dd1b0634486c08eef1ddc3c087d4a17f14747f2cfe50f951f1640f87c4a17b03d403c4fff8d0a05ac7ff50bb8f021dda3fac80b0fe920de41b876d0d731a0435c861b064d42e67f48828a16f18bc36250b5890213e426550b38d1a1aac3158330a16320b43ed50438a86410a857c6630be21ada856c5c50c6e138282dc39f0ae91f7e3ef905aa15708a418e50a9813e429e1c18406a14b0fa421050a387a201e238fc8250e3d1bbe377805aa14320ec35b509f8902129a84ec5810b49426e09b8078a133178430346e78dce1ada401c8030b791ab627386ad0c52136a84bc68d0c760b14163906309c540f624180268dbf1b7c41546e78d0620dc41d86e70dbe20a43e6903d0b5a1a5a84ac24320d5424e0b384c0a123178c2388426a09f1a0c1ef85d7209d423e12185cca11b0fbc2e6508b847a415a844c3e9210f032c225508590721f2a82dc683099e13342d9905aa1071a8475c46bd8d021af2801c5f50d791e8e7f287a28fbf19fc41b883b0dce1b7c41487cd20051b8e37187de9f4f1a347d35081849205e482b507f8d423d9283ec4af094d130634682bf066512f625e8075098141ee3468f92a0f30fd41f880268d231a04348904520ef1a0433185f10d7115ee2a1857aa0eb0fa482850738bae1a6e325869aa0e31b1c36047fd8dce1ff42de506f8bc60a8413c506d8dc61f4a835c2bf20d3059c19cc68d0671419e28483e30bea1a0430886130d6e3f8c2655065905a1f32831c3f7004d418611e8fb887df0fbc1f580269fc73f8c3e6505f81260dcc0878026a0bb1fcc41e505b8c321ada82cc54d0a9e009a82bc68d057e0ce282ac6650a161ada3cfc80b0f3d414e27585eb0d5d1b4e36986ff017141462f78006a09f20ec36f87cd106e1b9c41486910c26132a826c6810d71412e2a486550bca15a2824c0cb208f090c1475045a06a20da3f9c81f0fe51ffe3ff85bca0870e7c2bd50418fea202c3e3503f8b7a1f444058802a07b1a0c26586130d2940ee23e84a48d6f1a0435b503982c60c7281bc7cb206b20e4414503381fe04aa377c8090ddd40c6161863d02160c1a817c369074d0bde01a821b038a07aa176c2ed0c560bda816c0f1037502ae018826f015540ae3869029904e1cc2813c105020618f2027c053009e01fc050502585760cc2811c0b301561784810c08d048a173280fc2b9060d3e5e3358f96a03b07140f481e70cb20bc280dc1c503d1406617882ed0cb2089c2d25017808e0dbc1f483a4a02b0f141e38420800f1a3411e85cc8003001c000848f070909d60188275083602ba10fc045043e01e2093c101024d404e080815b024d404611c85ef201f0fb42e6500d808e0f2c03c500b806204041708126a013401c05685ef04f1401e01880aa8e7f209c39f4793904a1e4a802c6e70d3320a434c5003899a133c30990018b5a1a627ffc32d0c3e13427fec1d30dc13fee34385e50caa1aaa7fcc3d500f13fde32586810cca11f47f986991feb20a4373876d101a0c9c2dc86209fe716a42d78621064e204440f87709f7b03fc096479d8d163ef2370c3830c9e027c2a0855b0fce1b843a9879d1f6a3fc62dd84069fdf01b425f48058f4216f437188049fdb11f425784a49fd705dc0bd80269fd320e43b64fe79f82145a7f2c8390fb13f8e36f883a9fc33e642714f299e4e36b41ff8f289fbf114c28e4fdd9e5e1a847b04fdb8a023d927ecc3491e613f5e04f8dbc9fa71a2c0be8fd29fa31a347e84fb58bb63ed27d9c5410ca217547d94fd58d1a3f4e15f8fd184860ce27e7c2bb05e93f3625785168acf15242b34fcb8e32205c3814fc9839a0a5412a4fc78d160fb42704fc58d0217d41f186b70c32132a7e1c6870bd60fb4358862909c11dfe421835f0dcb1b943bf4fc19f3a1f627dfc6970b5e0c9a7dec3f309b53eee32685d90d253ee634682bf06613ebe19486151f5d3ede41d876f905a1dba7dac09f04b13e9e15f8fa69f67074c2ad4fb188a6145a7d7c32b0b5e1a4a7d6c6810f961f3437386df105220ec34885a70d6d3eae37f88250f553ea63468fa784860cc23ffc82d0ffd3e9632085d70d253e8e25986611f43191c18986769f3f1a0c23f84ca9f3b20e441b4f9b813e063a7ccc483090a009a7cbc54b0406161a7cac36f07593e4e33486c49f2313fc1ed839f0871) (ReplayFast.packedGroup 6 0x45f60b184c6a2f7190c2c58674a2f31ee43e751778dd61d2c0f95175890212c47cf9173894a1f143e751718b1640d62e99034a0e341c47f0516f83ca0bba8b6c83b20ca3f828b5c5d90d2545a61c18f6e903f419436f881ea2cf0e0c257847d0c9e12428b2c6d50e01458e32a8566a2c317ac354515f8b821aa28aec3df0fcd3f967f2851aa2b7155c8acc49122af1ef43f5515589de1aa28a9c5d70d2545462f584e90d51453e81b8694900f114c40351458c82442a89dc4b11f19442e2eb90cf206e1a4a882c3f309ce136a87fc7a90fa143962598f8ca19f1204864c3df0995431627284daa187088c0f750b587c6132a838c49120b71ecc3e750418c8a12d433950358706155a811c4b30ce51e9e3d3901d8f8a1292804c369075140062c586729fff1b4436e4ff3896219ca7f0c3df1f3d3f1601490fe9f7f19fc8824faf8d1643127c8c685219120e633f8fbe905b152489d48278a864102412c3df1ffd1f4e34287d2903f19fc800481d8062408a40bc68b1fc1205601a901c902700c480445ab8b563fca406c67f1f5d202e333905a8d5b1a2c35646e18bb61b82404c5091f89201e2f98f909007150c8a248018a86442a3fdc22921c91fe634090348fdf1a1486747e78d0642d23f2c67f21851a26344907080030eec00045798a8615e2195c6850655155e2a08556823f00ac08f45758a8615d20ebc02d03ad076601681d883ab00b40ea4387805e0e1a1c2c02f07090e260178388814b00a405240a180520282051c0290145029e01480a6826700ec09941238056048a05bc039016d02e601c80b8817b00e405e40bb807202ea0fac03d03e907ce01e81f283f300f40fc438b805e0e2a0edc02d03b507de01e81f6824300ac09043a1807e0e8235dc6810d7515de2a185768f6f20b43db47e1905a1f9239dc8390e751bc641c86f08f8320e43f747b190721f0236cc8090db11e36404878c8e8320243a046fb90121bea382c8090e091e5e40487b08daf205c36b478b902e1e2a3a4c8170e911c6640b87188e1f205c3874781902e1e5a3b3c7810ecd1d5e3c087568e5b1e0439646f38fc21bca3e4c7e10f911ef63f087bc8f431f843d0472b8fc21caa3ebc80b10050d9e40f83668387207c0e147b9903e20723b0c81f0ec11ece40f87b88f23207c3f347798ef21e423ccc7790ff51e263bc87b28f0b1de43cc47838fae1fe23acc7d70eb11d2e3eb874a8e871f5c3a142b7904e0ada36ac8270da91d6e41387888e43209c3904237904a08da368c8250da11d1641287448c432054310474f9026188239dc80d0c4116f640385bc8e7320042de43678f060d9a379c78506cd0ade3ad82b6846f1d3c11b41c38e76070a378c7390385016e379805a8dd71bc402d46e98dd6016a36ec6e900b5003636e800c8db31b6400646db8db6003236bc6d700191b5636a800ca29b0e0c2e9864f080e025c13f81cd0ab51f3641d882d0f9a134a801c68120050c9e342832686531a14194432d8d0a0cb234bc67f0d2d3e9633f8fa48d7f1a0435f44cf8d06133a269c68309a5132e34184ca899b1a0c26644d18d0613422acc5410ab1156e2a0855a9ffb176c7fe50b18bc642c2899c463226544be2f0912ea253178489450c7808e431a866c239219902ae07680aaa06700cc819502f808e40ba829c68720a541562fa9054a04b1a34812501b8436406a809c0332025049e019812684eb03bc13a500b82b6402a1d4c04707510eb602383ac874f011c1d343a5808e0e921d5c04707553e560238f948d871a2436146c58d121b127c9c6891f2507a601a81e889bf1a2c26f44dd8d161372271c68b09c5136e34584da89c31a2c2704fc389d23f0a058c031016102b601880ac8397153c0e543758a9a0dd2096c033025904a601981288b0f152c2c34fbd80663ef2057c031015d02ce01880b2825700cc095412f806604ba2b4c5490ad116162a585848b07152c2c141e7806a079a0f7c03503dd07ae01a81ea83db00d40f64393806e0e4a1c8c03707210e5e01b8396872b00dc1ca4399806e0e62198c68d06610cce3468332866b1a3419a43378d1a0cda7ddc67f1f7515ae2a4856a8adb15242b646b18d0e1ac2357c6870d5d1aae34386aa8d531a1c354513d8cfe44f288cc5e3223142b634590ac8da31b44006514b875215341b8863ca2933a8c78a83571de9451e1b983fb0036121a8a2c5f10aed450e1418304a2830104022828ca27f17540e98254a27b1a0c3408bd2a277153c2e381eb04f542c615490b0a27339940c38da6a26f05840dd5135830a062c6cc513387d2112a898ce3f03163742739c3831c6639cc0c48dc0a25f118c30650b188da18323b6c67f0ed920ae858882a906f19fc41b46998c92174433f8698a25b19242e886938cfe1a4a895c7630eab202c3aa5129806200dc238842aa24f0f8c7cf5125873e354a891c46908991a5633f8694a24311a430650358902141c26648378d2640d441b47a990161ea2802c5070d6d39766cb8d9d031239726cbc1850316365a3b6d0050ed9447e15682d0a23b0b443f4c7e910161d8a88dc34905e9446601880350542445e11c827aa22b1f9c40f8752a2270d1c13f4cd9840e336287fc05b21fe029a888c4690c0d443e12182928f971f2c41c87d90a2d443640587e88da700e4369510b8be215d2376c8170dda)) (q (ReplayFast.packedGroup 6 0x4d862e582470492205a9afc0f1226d4d7625e8f8ca6b7059c267535987064c8a9abc15f0639207e23f8509103d4c2e9858818a6ab1c1439253538bbe0cf490c53518cca12048da534fa0da210482a534d8d961b0a9a5c5e108e2181a405c54310154d2681b84d0a68f419485a53458d2640dc85a53438d423aba9a0c693267f45fc33947c18f8220a284bc4e307f2425a99ed1a1209940163329004a3273dc48c98f8ca6773e748575339a176210c82653378d7220a434a51c1a3821fc299ac3f3088d19a63348688a623175418981d326214cce0be84c0a6631d7c40d532fa09a16d4193448b8ec21ee440882d3091619da996c313223d4cae2ce8606a65319c4248474f8fae1d3a993d10d0fa14c969908406a647155c20093218f421faa98fc22703dd4c761e88398a6371b348b05319869e08cc94d5317a0da20cc34b531584660c9a852c46121494c4e15d8fcf05de056c094528ba51620f2988c5590cea4c3e3f0881aa61b04c480f530b9f3a1ada984cfc10d6d47b62f491eca5834b041c85307a02e1732982c10b021218f2981c3e925ad4c063c28708a5ff4bd436e442b891e108e07c8122883f10ac2e084228827107c20985cca213037c8848456a5fb0ec41b2812125a60e1297dc15902514be62b981f4a5ef037c39981b4a5eb1c5409952f38052036c36e52f18afa0ea2977c5c30b96109a976c15f01ca428a000c00101454bae0c58120a5d303ec0c2812082570b8409552e78a46148430652e58cb215b23acc48f06ca0e1214dc6eb0eb20a6a971c5151f194b860af81baa5bf0f2c1d552dd82c24b4496dc07103754b6625984af14714b5e2f7920ca5ab128c72c52d38ef21c4a968c16109894b3e3bd835c8da7020c36952cd81fe04a2965c0eb226d4b261db86eca58f19a436486c0a58b19ac1018584a58717042e58278883717b432b86b08617103c20d85cc86070c2c3188302a58312fc23083a4a57f03e409052bd857218f20e4c1c903d54aee29084bea573089c010902705d64ade2b081eaa56b047c00280a0a567040409452b18ac60e52957c41507214ab604480aca5570764954c1f50e8a1cf2953c70b0e8a07d2952c07d0172028c8748700a54717a42e682650ad14a86161802688b7116c381529f8abe0e5235ccf9d1fd21ae23bec77d0ef61dbc7ce86b8861318e43168308a53b1a1430b87d70ee620fc35c46178c2e187494dd04d25333edc193529781de02b294ac3f309c54a4e11181eaa52308940f450a3806e428a947c3bf0a2a037c883528d8f6e206a945c7b90ce94a2628391c2a50f2f5c2578ba4a50b193c3288643152d4a0e33084b309f21292940cf471e7a144c74d527f8b4e413293ec73b103149ee30d8326a4f303f4099527782b60b7418e5275810602e222dc7190265115622a805508b549ce3358586a4e30efc6af526f837a07d2936c7430dd549ae2c584b1173149a65f0858b17b1499e037806d06394996240847d172d498e9318ab70ca62eca931c6450c8e2a6a8cec64d23394986331907720ba2002804c3c52011497e3dc883ca4bb06f40ea525b84d607a292cc6490d21495e01b8031084949567af8f1f06a23c1a929c6bd1f821472255c39b095549460ae812ea49f411434a524d895e0474925c47d0925492607580b2a48f08042c352458e1a1c5a921c0e30165490608e82d2a47f190434a523d8c9645aa91dc4af0a3548e62e99204a46f0ab4194523587be101a919c11d092d1c9e8428726a463197435d522f8fba146a916c203061948ae06d845f245343ac05252278bae1a5a912c6190b66132a911c1cd05ad48862f686aaa43f074c3288558a43b186c35f521b8c961a5290cc6570d55485e32f8810a42b07fc1f75213847209f2908c239051d483e32c863ca41b08e42e6520b83a60b42904c38d0849481e23f84cca40b0e0c2ad520383ca0bd2900c32f0c7947fe83c85cca2df19648b751fd8f6e20ea8fdc6590acd47e62db84caa3ef021c01351f582d61f4a8f9c64d0d2547c625884a6a3df12c424851ed83ca15a28f5c2bb066547a61248334a3cf193434a51e58e7620a28f1c6ed0e05478603984c6a0fb11f483e51df81d610928eec0710725476e3718822a3b30e8c013518b88fa462a8ebc1e50bd215b28eac5ad0d25474e19e86b0a3a30ab419651cf88fa12428e6c665095e1aec8e5cfc10a35472632584af0d2a20ac28d42cb8f661ee44088493059619da8e3c3c10432436686c8458a38b41b442086baa387197432091b4a3831b7c34951bf8c921a4a8dec23d204946ee23f881ea18b0fb486251b98c96199425791b7a35a146a8dacfad099616b42d991b38d26411435b51a78ca6204240fc64b103e3eb4265883b234d46c6259851aa35f1e043d751ad8fb61f6436f8f9d23571a4c2d386b6a3533e7426591a78b661ada8d2c64f08fa12443dd87b5221a1ec42ab84a5234716241cd8582a3434114349519f8392079a8cec11d092e1a4c8cdc7bd106546661b483a4a1731a4c85c8328a32f174c257864f08fa0e0c24884010f3e1eea8cac643090212c48c0516189d6458205fc245017e0a3a8c9c48f1c8546468368841215d463e83284caa31b0e143bc805aa31712c425251898bca195435451878ce646163e08818a307179c1c78566a2c717948b15181870641c28bfc6df1035) (ReplayFast.packedGroup 6 0xc1a819c159025d34e65958b290b162c9a5dbcbb70acb15946844bb7854e17b469c8bb70c4e1b3430386a90a424f0a5dbcbb7206634e415385490bda1b3430491ed18be09bc4f8818b184140ce5db82a702961b348195395820204b2819c341054e1434313824b22c204bc096806d003604040568c931842061c06b807f01421bde37b81b48613153c17b81eb00e640cc1844d39854e1b3469c85490a9616941158cf29a730f541538bd58bda1b34150860c854f0d042f68d39054e4e545dbcaa7196515963508d04854f34e415383410a92152c2f68bb7216232547038cb10aca2f542aa8ca3154e181c9e3c3cd274d2a9e3508caa8acb34e42f68341176e15947038cb1054e0cfc2a4858b19662bdc3508aa69c0f15242a5822d0b4a01d418e4d398682171c2f68d391c0e42c49cfc2a104f542c62a4854f216147b631385ed273e1aa2703c565054e47b44f28d3903520d0470386a1054233ca4f2c5490a96279c2c589e49c0f06a470393c4a3db47b49e74d39a3da0a9c2b2833f068217b413793cf1a721a843044d398a92189c3548d390b162bdc553c6c724d20d3c5534d398a962be43638d3917b94ee67f4875ca7431a849b551ed854e15941a085c50a92152c2f693a10b4a01d41ea83d1063a47b4350860d04de10949e393b914f14f1e6b08d4b07fe30828f6c6270d5218048f653a1a78e1a849d053c7845608b48f653b7803602b29c7c98d0b16262a6fac55519450a9e25e82a6905b00fc01d8c6a854f37d42b28341054e01d403b83d5063a4f1a153cdf50aca15242a582a7105a17fc9d085a4905b12d441686051add20b62f693c8854f4e3c2f683411bea20b42b293b727964f349e7867100e601a42e385ed054e18243508d05043e0a2a9e7cd750d42360a9e6d3cd1be94f2e6fa93cb1ad64f362ff93a0a79717b42c482a7279318243508d64a76f15342a483950a96153c0f585a5096632a46a18cc71ad615540d789cea71f17b41a08df5105a15942a4854b176e44dc0dd807500e616949e186a1096635926fac565068215242a585ed276e2edc9c78df5226e06ec03a80730b4a4f1e9e386a127854f1e6ba93c59aca19c468253c39b064f066b786711a114ee61898d08a76f17b49db93b90a92152c303860d054e4efe1eb85a4a7734edc2f686a127724ef6150860a93df06bc4f753bb8186112a9dcc5490a9618041eb85a5045a4daa9dbd3a30d424ed665593b39ab614546b253b1865a16ec26853af8a92153c11381eaa2b7174c1c1915aa75b352c2478d6ea75713e49d4c48109990aa6154860ca74f15242a68394905b019403780ef01ea20b29d2c3d727454e5e3c186eaa71b06bc659484b9096213c03c4565a71a1a842b285490bda4e5c4f885490a964e7c9d085a500e201d41eb83d503764e8e6b78d610a2a32ca9d0c06f00e60a9c11681bb19e54e7e2a4854d0c0e18246c18269199a15546a5939d882a4e6e1e68392a72f17b41a08565271a1a840d7939719654e66153822d0c114e362b2833f0682189c2f686a90d8e4e344ff89a31a730d3c69c538da72e4e32871c62d0c72438a700c0331c014e5e5db9395a71e37d49c9c1bb02a64e463168639060d4e3e032806703754e360d78caaa717056c097538990761dbc19453879a0e0d5c67853858a9215341e78394a6d732ac8f6cd0506ae33b2703ccab1836062c0c38c5926d6322a5dbce0702be01940dd4aa78b8a18dc2a4854b15ee2a9c4f28bd520ee20ec3b7923702ce05ac2708bb6a24b03bc23c50fb82f605dc82c50b1844a07aa84ec6b321fa43ea679ccb31a120d5c6794c739aa635a42508c729c0f37d49704e018202022482c4df580de03c4075882c9bcf01bc0dd4de18faa42ec1944565867e2bec4f483411556152c5ed862d0b8a18dc6ee868917c21594350907709b620ec5dd876f02d648da2b2c54b0b8e15242a685ed1bbe37842b283cb0b4a0e9c153860d08860a326f0c62d0d122f842a58bdb0bda37845b9850b224937862e285c70a92152c858844f088e180c1ea84630b4a089c13d80870159377e15086089bbb0d3c7c98be09bb319543584c438cb247b24a4c50115d524561e5909c85d700ec1758ddc8acb08842b248ab8bd2159a2b2c3cb0b490bae01e8de1007e37e462182f91bce159432c93831c0222ac1e583c51c0e0bac6fa48ab8cb200f46f0803f1bf222d46fa909d1c0e0bae3388949122a377c24782eb1bb1159601f8df90aca4e0c70045659f7a376401e8de105f2379c621803f1bf222ac2478df5078a1592455c03d1bc222ac1678ddf05ee15847038671122915967de8dd9188600fc6fc8369116a157c2b28e06a13b088484e49498ce215544a448b586d20e522b2cc43007a378417c8de70ce2245445a848f059e37d46ef856507294e0e0ab937f8792130a621c03d1bc200fc6fc80431886310418082ff05f240c431e8371090e4dfc8a583ad078e4e061f9844aa6ff00f41018de0a6fb1cc4386811ea6f707140f3537981da401a941c48125054dde15f93758cd60c1a9b9c1eb05ee089c2c25371858a091c198536f8ada089c2b3536d8bde09fa9b5c15d024d4da607680f50849477e07991dea61312d432e93090a354d9e2fe85cca6c3010c02081a6a12f05f484b9360a6cb05f49b1c3ed09ca137a9b0c17d26c20ce284bc63b212d))) (q (q (ReplayFast.packedGroup 6 0x51be1fe83ff28db02b46d0546b8216008498282d9256d51a6247946787223b9aa32c2b9241d518e1b483c50721518620b8478a8bf036c1ff80a2a8bb01fc0515245845a01e2686c13d248a3432a2dc0cf07fe10d4952545980fa033c05c54578bba1822a2ac0f928aa048c16492672291515638587151a19514e04380e3015951462968ef4a89f089c806544d8a623bd2a25c3b908ad5126116831ca88f0224409542182025082964c03f25915116008801700f1510e007801500f10b8e813812885b30b8c16c863ca8830ecc2178456a56b43a495a543f86d60e4aa1ec41d0721463601f8365231950ee11685a4a5d30514974501385ba404aa1cc43501714ac61e892b0a6f7086c9bd5437886202e2153c02b054d50d60158149077e0a9aa19c3650ae60e82052c07d07fe0292154c5e3055150c60719006a85f00c40758078a4530ee406a83ff00fa48a422c444188821732a16c66108fa191433b88190f6212a2a15c6410d2550a61a782330d71106e1a0841a850b0a142e6425b81f60b3c08f425384a616bc12d54278ac20bdaa12c74b03e943be09f80fd21de04caa11c52b0d421b3aa10c15d02513fbe0388feea83f081c0de81d8a83b08b41128568a48b4914090502b836a40ac0904ff981ea3fe2a0dc02f07761bba957c3cd255d506604180b69b2f0b949c54d899b2e3622a0bc27904fe03b405654158b8e15242a793ef015a01bc07681eb04f150462508c748fc31f843f8540d811e41629f7c5c727dd501e27786b0a7fb4ffc67c53f781a230da9f9cf9d0d754fbe13f929304f94f969668c60a50f31140a48ca89a2b04f4686c0f902653366316863903320c3265bd3f71a920ee46af4c67996e336466549e5829a051462a42a78dde1c4409041b1854e06c49f9940f27de18e42e382a71a2a0cdc2a685490bda189c3588c67072a34349f981b104d60bbc4f293f519f249446958c81197e344468e85550ce22c0c0b58bc309ce4a1a68ac2a70b8e17b49f28d1504fe088c13e4d158bda171c15393e500e601bc03086270d62319c9c78089255a41642758107098e152c2a683a91a294f962f68627054e1ac463381b127ca010c023805d00be4ff495684eb098e34529fec05f002e17b431382a70b8e18e42a4854f04fe50240f553e58a9217b431382a70362171c31c854f280e4ff403680ed27c94ff62f682a70362189c3588c6727e606a42e3938f00f24ff404492ad1c0241642758107097a05929fec13b0bda0a9c0d8854d0a92189c63383951a1a4fcc2e3938f0c72153c13f81eb05920bc4080815d20b2023c67c8d2b1a22303c68e8c310786086401780d70ce200e49fe538f806a00c413f4c679a1a4fcc0d885ed0c4e0a9c35885c70c7215242a7806300d601c403a8077075e5034a038c67271e4f9613f81eb25660bc29c7c26b1c0218e431382ef24db34ac67c93ff271d319ea03824b1a5633e410c814b282209ac04492ad1c0232fc82c841d08324f949ff81071a223464633855501be00ec9365411a5664f8aa03c5c70c7215242a7862704fa09e47009406a81b4fcc0d882a719f2503415393f328224fd403a81b10c4e18e46408187181e09ac177812ea82350444f2c2a71a1a4fcc2f686270d5634ac366860513ca34642898d26a82701fc0505411854e4fcc0d8940e9a1b34349f9540f99f250361ab8ce0a52715242a79292a8170574263540982520bc296dc07525b5501e17881eaa80b0c1c966c1512599500e078940182b206ea9f9c2a127e54ffe62682cf197d4ff63778769062d4fce2f68627054e1aac35885c704fa4fcc64f852b02b203ac0dd53f38bda171c15382790362189c31c85490a9e0bc40f5806f00e6189c35586cd0376327a686c6270bda0a9c35586011a194fae09c9058836306c42a58549045a16941eb86270bda0a9c35585c70c020f2c35893eb279e343667083551a194ef620c80ac836317b42e382a70c4e1ac435593eb193e4fbc2f68627054e1aac35886cd27e606c49de538f8a92152c9c7898ea7f715242a693e6996f084c1068cb6a4db49b40ed53f9805e00b466053f787820ef46a041b18b8e181420c80ef04f24ab485882e1059206c49facc4d030a32020d8c0ef015a021c95689e5036206cc6268ce1190230c4015821701f600e408f870b0e221bfc3779275075e10b489253f3854e34aa9f8c15b25654fbe2f682a70b8e0a8413e53ed81ae037c60b49e593ca27a295ac70d25694fae0af852b037603c4075827ca7d3006c09453e7883a0e5a68acd1518ce128468e53e5805600bc62753e3981e062c62653cf994a4f3c65453e185c242c29efcd5f0a2a35aa9eec54b0a9a4f6e1e383a8a7b3346428a8d1ca7af35a46548caf0a1e329a6b4cd691ab214446ae4d698a2a144c6b453d598aa145462953d38dde1cd40da53c99946061464142a786820a9c70385ed2792377a2b2c0750ac94f3e24d8caea79b126c6aa4bb7893635422b2c07706390a9e15386270bda2edc2b285310a4a1aa22b2c2a70d9a4f3c2f68627054e2edc9e88d590aca0d048b093cca7a314cc29486a8a79f15945db82a70682189c2f68451279245846b793cda79a06546bf849f18ed4f3681985490a9a0e5c6a58c5f1926123c30393af199a1834167826f130a062461053cb93a62e4c0b58ae4a7931b3415351ed832a) (ReplayFast.packedGroup 6 0xefc377871102460b2416793571db5026e70d8125026a0af4724837d1b423bbc09e803b1d7600ac02780f702c2057c7768edb05da0b3c09187110e82026c0ed925d0aa23b4c25089151dd1026e027809b013e1bbca0d83bf1dce3bac20a852914f212ec53e427784ee170c140437d803603ac803823910250af600b81071cc206140c48e851b42054ca17413580e20ebc1e583d507ae0f447748eeb1dda3b9c0a490191c92041c09a94731cc104d6015804f0036041c73081891b4206640568de307fa4aea092ce1b0056013c00d8017057a39240838e6106fa04d474281530e3a48a409281891b423bbca1780eb033202b420c947d0796378c1fe8eeb1dce3ba495dc0d5231948a60a9802325623b9c2478eed1dde0f5c907c525098d049670d82bd1c921c7421f81351d0a054c1be804f01ee006c00b8011024a0a9c77380cd00f240341ea8ee91dd64bf406d83fd28d91c760a481471dda11aea3c8eda887f008c01f803d1dd2524476941358046520c15e8e49002e004421f846b1dd60f5409a807888d70af472481071cc2386c2358eed02ae51c2235c0df030a051407b846a887f386c15e8e49020e39840c2814506fa03dc038806d019a10fc77584c31dda11ae2478515205510fe066806d00e2041c7308185028a013c07b80e91bc600e4153848f1dda4aec777437d857a392401183af24523ba40928ee707760ee47768eeb02ae51141d2846b097d0af670d804f004604f48778ee90796049477382bd07723baca49871d0e960df46f18443074e15bc2c081f71da50df609e83bb1dda03dc01183b91dd60f2c9838e8529261c6c382871725e2015400d802119c2338c1be8da104ea4bac216843f24ea17347308265021e04340f3920f03d14bae1e5802307490df603e818b00aa43a438680a306fa4baa983c16101e6511215ed0ef1dd2386c09e803b0056013c15e9487260d526e36e94998e2a524a983c13d007600ac027801100464034a49871b260e1bbaa49c0f702654c1e0b08e850796037c0688eeb1bc64bd622183a4857b43bc7748e1b00423bb497a82bd03ce524c2ae83cb00363384671921304ca4c1c0565493827a00ec015804f290f03dc06692fe857b4bd42b085511c3643bc77481251dce123c09e803b0056013c00d801105920af40f2842b05e21c443c686ef071603341fe900d015e057c6d080d71d094bd60928ee71c3604f407b802103d60b2497a52b981b63baa914c3b1024a3b9a877c4a31de1049601192b0809f48a4724804f1db60864779812520330f2c77483d7292d0a262178ef0824b013c76d82191de6084475d820b1da648a4724805900ae014c10280f70042008c6708ce32032040495c8e610afe16941d485510aba158c7748ee706ca04cc38b871b0eb61c141c3941907fa378c14494531b4209f41ff81e71dd604940749444a033013c76d82191de6084475d8205004240640f5855d21de524c0278edb04323bcc9148e490046521a877c04f1db60864779820b1da648a472485811dd243bca4bc4a11dd943be0278edb04223aec10c8ef304163b4c0108205203215fc95b8e1b245239240298ce119c6130c25e81610a1a3a14a4b863d021e43baa4bd2291c92014c08690ef9cc20614877549582c250ba80cc04f1db6084475d82191de6082c76992291c92081415e9019102a160477485e309423bb4a49c4bd25ce3bbaa47c5630b494df69be81b4809f008c0278ebb040e084c7698ef3291e52462c082c2a893058ca24548f809e3aec1098ef328f23ba47769229291b1284724548b83125172a44c3d10729013e9148e490046013c33582fb1da608347799479290f3bb4a42c2c309423ba2a41d2b11dcd0b0e1e583a8809f338c67082c3009e081416c90391dda48a4a40ce4928ff127c778404fa452392402b820501ee00843148105021e386c73081330e2e1c340278eed28fe22ac164811f097a0614a268e849157079c45581eaa8ff058ca3dc3cf0985013e02b92291c9203dc09987170e1a006c02782c90856047c77381851d0a51f4777404f80ae48a472480f702661c54397871721d2014c102801b0042079c0f5824b0bd2159c777804f1d0a06140da85111de1013ea3e804f28f551f60c4947b9b4203aca35c41d01590b0ea3582c2a8f3058ca38546b99c2338c95c8e1b00460b2418d92b11dce51ac776947187ae130aa35d2291c92015c07b92f58856343697a870a8587338467192b91c360b0c9148e49040a03dc01081eb0ac2158c31e8ee7021e3984a35816302be3bb4742848f030a3432a35c205063948a61028ce119c648a476d82f905fa3b4c10682071de651ac75d5229a4523384671820b042208647698ebb1de60c04a38547581d602b2a39c1851d0951c6a139304a453081407f947105da008408482f10cb207a4125802328ea3bcc9588ee71db60b2470d81351dca48a41a98e84a453082c76989151dd20814a398017002201e4a1780e501e636846f18eeb086248a2a38d4751de651c41028ce119c60be43358ed328d6081c75d547781d6401aa38d4711de651d610682191da60be476d5471859203fc70d805900ae081407b801b19c2338ca3a93050cb251c42d2547581fe042431182fd05e151ce02c805701ee006ca38c07107960f541eb83d11dd23bac7768ee7091e048c388878d0eb2)) (q (ReplayFast.packedGroup 6 0x7ce06780a2824b04c40d04103837a07ca005c00b07163bb40ae84c302063bac00580ff1c920f1c1e994971dd104161e9807882070e14742800b01fe39240828103009e03dc00d8023087e0df46d0837f005e3b9c22d80e30249116e00583851d0a037c07f8e49027e040473080f71bc6157c774845b08d5157e1bf802f1dce008c1e2839106fe00bc77380f7009e002c07f8e49070a3a140118103020a10fc1be91491b410dfe011800b0206041421f83851d0a037c07f8e49027e0dfa25dc3c900f111ae0419436887f0ebc1e083b31de610fc774437d8052037c09f837c887f338467183b909763b9a1c2c00b020a040c00b802319c2338c0ac83851dd610fca22942f1b4211ac1e083b907663bcc7738ee909774a7c978863c88d7040473080ff1c9203946f1807f0052033401d804f09763ba4a1b87031dde1bb40a1846b1dd912ee0808e6101fe3924014803b009e008c25d8eed02861b7437f827524e912ee777846b8a4a502a21fc071001605640dd838b289a3bb21c5c00b01fe52021c2c00b02b203cc86e8eee85131bdc05142658e6206d2005c13900150496a358eee821b105477740c3882e02b2005ce49001651fc776400b80163bcc1448eeb0782049474280df04ca3ba41e4810d1c3600ac0278023074a10b41c28e49020e055c73094450186378c01c91e324e90e1606f881286ff013c07b837d80764bfa144d451097909d621683a484cb04340058ef31c3600ac02782891dd60f4c1328e49020e055c7309445019a03a49648de30e0649d421b8ef084cb006c70d81251d0a0a24775837d07a6043400580f7002e00440108ce119c60dfc06680d701a201e46d081331bc6058c38b8edb0e1a047c16482cf1d7609d40f3826508820f4c18584790a5a18221bfce1b00163bcc1db803f021a12ea1bec18b1b423bbc15ec0ef27790a260928e850512055c15e8e488513386c015803f00163bcc1db804f021a049474280df0dd21d6c377871101ee006c0108289288a0f3c773836528de0e1c2a88555057a3aec72481eb020e0b247308185023d0af601f804f00163bcc1db810d1c3600ac06f949a8513013c0058ef3021a386c01581251d0a037c964873300e212fc14490ef1c910a9e0c281b4851314340928e85021a386c15e81b4824b3bc40928ee90512128c72441258512392401d800b1de6049477583c102c20434027801700220f24a1780791b42033407292f31bc61bfc03e94391de10a260b0801700220a2477483c900f206e425f428980163bcc0928eeb021a386c0838e610056013c14481991bc60354964870324e9043670d814502923a140868eec824b0f4c983410d9dde026e29284bc8017386c00b810d001605140a48e8506fa3bb2005c09b024a3aec70d800b1dda0f5c261815702c6392476d82cf01ee076e686811e8017043404d8e1b009e03dc01181db02421c2c38887450f1a0a9c1fe91491dce0eec3ac838b070a3ba42a8800b079624542d28ed30ade07d2153ce1b013610fc086802303b64edc02780f7019a03bca1a8eea83b7123c7738eef07a250f2086ce1b013610fc6d081db021a11ac77681490e3a03dc0908711009e008c2be837f054e50d4a0d83b51dd63b9c774855f074a118c1c9437fa88a3bb406b80db019e3a14775837f1bc51c7602780f7075e0f5495c82a68afb03dc0a481210e2210fc0278023019a50d4a0d8eeb1dce157c239839288d703dc01183d7253e3b9c2358e49027a04843858715027a524a235c3d7087e013c07b80170022055c03c80cd08d60a9c1d893831dd111ae0a3846a821b386c38e8da1002e004408680cd01ae036c0678e851dd6378c1ea930700f23bb41bfc153291a3ba401192f4821b386c04d8da103b604341fe843f01ee013c15383af02421c2c38a802328ce0ebc0118ce119c60ec477492f1260a524c724410f87fa0ebc2a8837f07263b9a086c43f01ee013c15383af02421c4437d80170022008c6708ce3014601fc03e8e611bc6041c087810d1c9218f42be8eed25e23ba41d98eeb260e03a4742807902c63b6c1a98ee48afb03dc02782a7075e008ca1a84a11dd63ba4221857d074d076e21f809b024a3aec70d802b009e03dc00b802303b63bb40a4848f1dce3bbc1e8839107fa105477580db077e1bbc37486ed0e2243a43d7811f01460b3c03e8edb1bc64bb4742851508bd076e04d81251d76386c1eb81db1c92055c26141db827a03dc0ed811f05920b3ca248eda83b75264385409b824a3aec70d809b023204740ed920f1b4206247308eef020e043c0868e49203248a4776852525a148a680c803b0056013c0118ce119c6123ca348ee7082a0e5477585510abe036c1df863d0dd21cfca0f8ed30afe5212907c01b002e03ac056837d1dda123c7739149883a3bba1bec3d72929076e0118e85030a062c7308da11dde041c7249019026a3bb4a3c84bd0a46452209ac48f28d21074773409b824a3aec70d801b026a0af4724809b1d0a06140c58e611b423bbc0ed8eed06fa483c1df83bb1dd63b9c20a9296a41f04f4409c03b097700ac027949a86fb033406f92ad08323baa0edc13d01ee076ca4981630e2e3b6c38682cf0245076e09e9445098e148ca2a409b9c3604d415e8e49024a3aec777809b288a076c9078eec83b703cc77580cd027a00ec015804f01ee) (q (ReplayFast.packedGroup 6 0xdcc243546597a214145c450d7808a435a1b6c36d090d0e3e1c784270986401c0758536a8ab16b4268545189a245e433a544d8196068a9b7c56d26de079aa24c2a1209150262f083e92266111c95f88b5084920961f485e122664afc21345bd87be16f43eb90bb0fa220928c7d0050902141c8c7883aa62736dc7379291811202c27e7c2bb262604047e7929105e14c4e15d931303d201cc1129408a87b178c30641df8572077ca1b5439840619ac96283050b120c3c33a502584864092a1bc24103fe072a85cd12d10523fa47ce86490ba242e4195861b0b6a4132a1ac2950c1d50ce2e886490ab150c61f684dea4ff1b7c7ce927f0d2550be26e84df090a0fe4013542d89060fdc26d54158bc20fb486293ef8c6e17329dec1a90a6d4e662ef86890c461aaa9abc1d3260e4ee494d533984720a842f1828b05ee09e2914c8290b6a48a299bc239265b178c2e6532b9f2e4b14988c3cb07491ab635785c10d5942ce2f6823d216543de23a90f6a60f0ab498a502b828a40aa8c6c3b123194c163289310a5471524951526b896649aa947c14d251d45d63309174a39b14048e6514b808e452a76dc3bf1db53b4e1e18ed2a39f192c8e7410d8cba04321bec0fd06f94606258942c854f04fc15349498a0e252230bc5bf282916c62d88616a0e311fc83848158c9e460210dc21b102915f6021857c887f13a421f425b828e096a235c0d508d54bf606a9438a5f30ef4a1952f58a925192052c0d501494bc62f19398a54b033c9524759876a1d62215c14308554bb610692f8a2f7197c8bd41c38a8e070a378c5470de11bce2a286f286cf15141b34ef3844e3bca0f5c22703d50e1619e8384a56f089c95b52eb879e50f296bc5bf27dd04ae0ad812a901717cc40552c18bba4caa92dc22324b5200e33188029003198c40052bf810e50c295dc15925650bae01c82ea916b0f1445a51d78cb2475a8ccc3c5233140be1e2902ea03700d480d52b981960a4a957c33f1f714a9e3ba929fa0da134294dc6472659104696b841104f54a5e0f88304a4270a8490952299fd20c9a8c1c5a12305022e0458f93174148660b584ce881b0d0490c408b939a10342d385af24522b7c04592970c360ab48a88a93171a4a6c5cf84e908354a6e1a785af0b4e4a5c30a9336a52f0d3c94b408ba4522b7c1a7808b15260ab494bd0dd0cba2e72140d4630b05022e59285d7173e174c5cc865524522b7c1a7840d0b9e106c1a08c4303ca475c7fd859d0b4218041408391173609e4045946b0046198c03690dd02520aac17a5229881a48a459285d7241e2e7a914cb9d0d1a103411e9229173e17445cc85490e3a2d5c945c64124bb493c82a5229881a483e19f9060881b10344e6506987da3e6627484de881b28d42ec8b9f081a1b1c5d08b9d0cba17545cc85490d0e176c59285a70b9e16bc486890b20d22e341f684e90b9a090c120824515be0d3c826883b0ede0cac0b38f9909c141a651a85d9173e10343638ba1173a19742ea8b990a921a1c2ed8b250b4e173c2d7890d1216454456f82430e3a17345ab90c10a12415441d906520d2478e2d684cea2a30d3c0b593390655103620686c3174110362e78a350bb62c942ea8b990bb22e7c32a918924522e6c4e69151171a3fec2a4868723c62b7c19e8a93241e2d5c33182430b9a10343038589173a191c189928b20a948a62ce932b082a159a907ca350bb62c942ea8b990bb22e7c32a9151171a27348f18adf0a921a1c121871ca3c716b42d7834f02d60cac3ba906d099e14245ab9149819644ca877c777065943863fa8576a1bb169c2d7929aa1a708a48694d9782b6365a80cc3bf01c21b7280bc0ef01653fe61e984c29de70f44a474d979b2e0b8a778c03b02861bb2775c1e723f607a2774c20d0aaa3b9e0de81d69dcb170422541eb8ac607aa76dc50f086a115a769c2191d77053c3764e498bc6182a6f3c0ed021d378e2e5844e9bb303cc0dd4d0d81de10649564ce386d60e42409c0f3226d1bde07786f68f1b08ac7fc4091812602442e640c381de030a3a0c369255d1c761f486fd8bc217320bfc81702fe009a2bec15321c1157e1ed8400878f0f1c1d3445b8e0602ea21fc3ed0bd6136c31486b0871717946ec4385a04a195c2e186b084eb20c409ad10d0ab5043e0449006821b19048d941099f3a415202ac13d257d013e2269463202e112a005c00b00ee01cc1c5855f08b6392407f8e1b0056041c730800b00ee013c011805502120434a3484af1dd60ff477781351b42036ca4586f90dfa1bb43c4803f08ae09d47744055876a0154774410982123ba424d8ef08213008c084800b00ee0ea40fe800b00ee008c1d4866b07090426011845b1c92002c03b83a90ade157c07f8e1b009e03dc1108227045a3b4c75d8edb037a0b3c953812280ab116c72481090216002c0398077004610fc77580551de60f0c1de8eed25823b9a02ac02308b639240858109087e3bac02a855f01fe386c0838e61001601bc02780f700360884113822d1da63aec76d82cf0afa3bb408681230e221bec3a0925d283e092c087948b0776368477386f7882e02ba2bec45b270639222afc45b1c9203fc70d800b00e601dc0a4838a88b7002c03b807328fe0e2e2618eec870b16141d441f380fa07ca086c00b00ee008c2479469021a3b9a1bfc0731bcd) (ReplayFast.packedGroup 6 0x24c0c180f70202041c70e8e4b023204cc38d879708aa0f8c26887cf0f7208e4208828f245a2fbc77b819717ea3a248bd50918cb2460a0b2c13702c920866468f930bc211c44b681ab29e20a54410860b069242441aa83511d3a3c4c0af81b90632428ca69509194020ae42c485e1090e2f4ca1694cf29124ac432c82ef096251e47954e858baa155a410c2950bc211c43228a0101522f4c11c860b0b1239841a8922d219a0a2c5fa81f10196197c5c586750be643844104e618bc20a543058589090f05ac23f94e710363fca054c471057217844b6942d07da424421080a906ee11f433084b10c164ac4a4486590b46121c18d90a2991b1b346464e1b86263a126d6c233296e027c3f78355031d32360d58f9329e21a145a98dad29e60c4c1568c8d0016180415092c5046a299c5fa82330a86122c3a994b71401002e1a38a01001604740968e1a991b3e4c0d594f11b5a53cc156831316a625b44b48c8d0a4e14ac14a8e61295e542c53382332a0e0cb45f781670b42168c84d550b9f2636b4a7981ab29e22d4c6468527052a39842fb94fb84720d1ca3454af8b1219143b98771221a1ee481a94af17dd39863058e490bba299ca838bee9b5b3e4c5a98c8d0a4606ac5008dad0542299c1a49491013e12c46d84dad9f26323427a8b530a4e36b4a858e489b5b06ac6d68c8d0a460d247304dad991a13d40d58f9314022d4c4b689690a4e14ac14a94fb2a16299c1a4809f2a1a2fbc2d085a321364a446d683551b3954362c48b530c8a53e2a85c5890d161914a4a94f917dd53ee14a86450c161774a7d54f9a9f240d284dc1a30342030484d5321a64248d2646c6cd191953f62c48ff2991b06ac7c995051f2653f40d594f1191a0a845008b5314ce0d24a48809f1b65542611994b6991b3bbc6468348a9fb1b34a7e55078bb619140e9838325361fa42ad54fd83563e4ca7e9505a9e6540e18983471402540608e94c6a9ff150c2f987d6a4fb49f4a3e54fd8d9a0a540d58f9329e22d4c5008c8d14ce0d2404f8d231a4236cc40e80bf0161323650094fd291e525400f8023285a060c5e9816b191953f65a9864529f72fbc1c185d3035a155ca7cd10d10423fcaa7bc16b29a21ddc19554f58be61ff20d6c5890b1606b2a79c6cd157153c63668b12a9df27d40b58bc6a9db1ee47f9c6451fe553ae119825522564a6aa43c11d290e51f2a74d2c51799539e832876f29cb1344a71c5bb065551f6322947ca9c30ddc8f7c47d23dd537e9628b4ca7634ec43ae4eed87e61732742c2ad248136860058e850252368470d4e6189623bb26d0c00b030a062c7308da10112060aa6ed2e506ee121aa6dc16726c55366195816709bd535e1018304a76342147f493b0a9ab0dc499554d38842107c2e592bf051d53460b5949e890f19142b482f30b12044c24354cf87da10a421080ef021e4d8a7f9c6611fe5125630d82d2890f121c24a54cda93e1c9c0c854cb9dde52446d954c9a59a0682a63cf13271638a2877d0ef293d531629685331d5d530e26885b71021505e0f2948f003e505aa60c189092d52fe3338810a97b07c41878304a07b4d8c862817b02ee40f2245c645091552ee1e78390a96711fc1f184d0a9430f7ca595495847217a4208c5ef047215248eb81e5082117a62a485e923ae5254a475473a5ca51cc2b451f18cc247c2a47d1d7188651ce1e88390a42b1184901c3e9084d429e3f78777293d173e32c920283571b34365896912da425c0d585cf05423ffe1a68fa68b9f2fdc55c8bd320922e2c1f18fd508fe19140b38a01023a13443e787b3080b12c424941ab8d961b344b68969212e2f4c23f824317ee1a3415d91bd0672299c0b3817902ea41642e782950bf618046f385cd07b213443e787b903560fbc2028da5861e07fc887819b0605101611a864528e508d632f81ada58a2fd20d5cbd31402059c23f84d10faa1cb43e887550f3e259c4b58b5309ea523c04f85db046a08c40c78191080a101c1298dd3035a06ac08a83c106f2084c7ff45cf92da090c15d833902f225a40ba9059212e2f4c0b391bd08fe1a34824828f05162e2c95f83e309a21f5439685cf0b9a48545008a6716a613d46d2809f031e0d546dd45cf97a611fc26887d10f3e299c2e785e10bba52845a98da517de0944853500f8bc2403aa50c5e10bba52845a954af8b121674a5754b98e3a1524a0454b7813e176c12b548f82ce027c2ed82570ea24214a4f948e9b4b299c6d28a00a96b0bb417882230cb207a2a59d03f293d52c67148db303163a726d2cb5309ea3692a57c6750cbe2fd2a56c5db0fad52ae1b583faa95308f415d833b066d46f619d91bca94f0f8c26954a59d0a14ac77754a38eba2fd42a1873aa9432fbca4cc64f07065264a4fc47f29394536886879f229952761ef84d0a9374084056427fa82e022413f5499a64e156aa4bc2bb1fa152561b585cca92303b4059548f82fa2f4aa46c36b072d521e40d875f05a552160f080269b4b02c404f8da4a9072d441898a7ea9032a941898bd0a8ff27fca3ec66128e712c433b546fa07e13429f7d2cd05e548b6101828a9d130d4c7444e8789623a1a747c66b24593a1e747835106a63a1a76ed3ef09b5024e0498089084d3a3e76e83551d1d51b623f84d0a8d309f4a299210a8cf010c946c0410349121e946867286e7))))) (q (q (q (ReplayFast.packedGroup 6 0x424432c8567006e0ddc24b8491022619c4178835b06360c8c03c94b3120d520e5c2948713f5485e3258695105e1ee42f084710542348ea7e860a8bef27d4a438b7e85af002c16986cb0c961a54417876105ae2f442fb8aa51c36278a2fbc6cb05ae2cec5e8800b0c960b4c34a8831221a0c7c34784f513c6485c5e38549290617dc52483491a45520e2f1823905420794a40c27b28a64332994d03507064ca290bd035241316242c594e88bef17dc2ee92c5178e45c45e64da584720a84a3442d78016192c16986cb0d2a20a484282d716a253444ff42d78016192c16986cb0d2a20a423f908510624434417831f0d1e369427a834905ae26e40b594872a2e134216bc47f0c9619fca68949f1e5a0c8c16b90e129de27ec8cec59d258943862a192169f9317743058fc90ad1424e2588ff3296a12426d2c00b0c960b4c3658695105242146d289b9290e43340658b209b4b1b2ca6890cd019652bc4e4466d8b162d3216bc7b30c9619fc2a0903507062044336849085a71b2c849919d0bc22bd400582d31492192c8b5882f0f721a34498893317a2090c7ea90f502ea17341f78da528f90b4e5e885e10c9646f4a408aa513c61a5408e882f0f661d843dc82d705a6073430f861b092e19d41bb85890aaa5482849c6cb2126002c32586951052421487094af15b54386844919ca127002c325868f21c21a544149085298e0d34904909329654826a63919d21c2002c32586cb0d2a20bc3dc868d0bc211c4a5c83e92906495c12382491faa111c899940902ea011c95f9209004d531e8ce90e10016192c3658695105e20a484287b9047a531ca5c906b2965531e11e868d0bc211c41f4871d24ae43d631682bf20ae05e487a817520b152e65479027171143868ce90e11fa9520e23894b8a82f4afc22450e18016192c34a8829210a20bc3dc88310fea0aec346847f0bc211c4365816709a252cc1ec85b31f4e090c2e6833b2972152c2a4862d17122e145bf865f21c14676365800b0c961a3ca0b919d16a22cec53f948308fe1a5441787b30ec21ee427a89b9023a0b5c16994c7092e073430d834d06ee19d42f185890aaa15ac5a3519da82e002c365864b0d1e175c349882f0ec21ee4a808bd129022a9427a89e3023a0b5c16994c7039a187c30d834d233a19d42f1837707061624a90c56b178d54760aa90aaaa03002c36594170d1e54745888a71062613d44d383472a015476005864b0bae1a4c4149085293e059ca0b868f2a2220a4842951ba0d6527aa0bc00b0d96505c5658b3b212a11fc32586951052421426894b32a2f0f6459094bf88d2421aa0bc00b0c961b2c34a88330e5620a4842882f0f7220c4886868f09ea175ca8b8bd115ea278ca0b8a49013e3f540b394bf031e0d4ca3e55178016175c32586cb0d2a1a3c27a951b134e53041c195172a3a2c1c2fb8a1706921524691c09f1a4636cca8fd021016153064149085293e11fc41787b310621e7ca60551d86ee0e0c8eb8b06aa37002c32586951052421484a949eaa331624a8b54c1a98248d2a8bc37707062c1c8fdc5dd23f552fe0b39291293e278c524809f1b75505e2f1823d29520cec13f941702ce0734a4f94beaa2b40dc89655138b8a18f2a88c4c12a1f08f41a64019a3ae523c01b80192a15543623f816b09a1542e00f802507ee205aa83c64b0cfe11f472555058b721874193433586720cd415d834c9dbf3a2476f55038bce1092a79c555070d53c60c48d9ea9b7047445c54d382fa415aa5fd205178d52d62c483770acd52c61e08456a113118484446d381aa115c36987aaa95f141489354a387b61f5aa43c16b296551be7f4908508fe05aca725451830a124aa1bc58925894df60b387eea30701140238586a2af172c13d50e1a2f6162c18792970aed1c8638b872102e1409e189947c9def0e0c24b4e899d123bda780d0f103690a2603f80d7030e0a22743c35106ae3a92731c0fb028a4df2730c02b005e125a005cf9300161b345fb4e4b8a8652fa70ec353031936860b594db17a1323626883d907c6421c5c4496ba04e04b236dc74b0db5259e0e68821858250da3fdc3f309bd12de12284558482009a208c3f3210d08d68ab855a80171b3400541ab8c8a0c4c15694868153206ca3e400b991a06ac7c994f10d0a191405494f306260ab4208845509ca28040058bd3023a180423f82d3046a4b14a5144559f2606ac054950488233e4c05494f3191a11c40d594f10a1a540c291852b09ca11545e940a9991a3e4c238896d12d206aca7886850a1a02a4291852b09ca28045e9847f02d61154208860105424b145338bf50466150c25b8bef281217545c583e30be651ba25bc2a50546424403c831b026e0694243c287060510465008bd302d611fc2f086450c1616242438e87061e0c6c20883491b411156500816b08fe17844b3896b07fa191414a860b0b1239841aa83510822299c1a48299052e3a6c74c84b70972436a208c239219a48b40658bf51716197c1f19450815332347c985e108e206aca7880a90c020a841a482a508221a2c1f684271bce42b440e4411854a0ae450085e112da25a45e9816b1e9a34846918e6b035a2074049818317de0084080909129621feca5a40a99f26208464681ab29e202a41a48eee815328042f0847107fa14340548bd308fe05ac6778f011cc6) (ReplayFast.packedGroup 6 0x49f20bdc17b1cba05ec25e8f930d9e12c47e984e084c7141c8e287f882f7098ca2a86870bd62ddc1a788c9118e05ec1318b77069e515425884bd29b32524a63d4c71f1953363dc9438a98f3d1c3508f88a90320ec3b794d896ef51545bb84e9096236825bbc4b104c612f45bb8f5ca8ab12c413184bd1f2619143678d711ade51541a78afd0d2a3d2441483491f3a4c0c82a8ad0a8df20f482a54559f261b3c2589269897a3d7a76ec83b209913862788f8a896f42b425b84e096ef452484e4263897a3e4c13191bd14a639744f684b108fa19143678be31ebe1a542ec8f8b106220bc27887550f661ee4a69817d092651f41178e7d03120d4412b4455a4d22f72131c4bd1f26098c2f58687127a25045bb8bbf02f70fb427484db09be50b476e848502f611525bbcf9315fe51bc25e82630cae17ac4f6847d02d6515440d9065296613445bb83d92901515633084b108fa0ae4322947d1fe650e418783510b122f749348c4329ba159c52981cd06ee08cc24887bb0f6a1d54842945504a951be7c984bd04c627b457f85eb28de2efc27494c589623d6aa37c657096211f415c864502d6539ca37881b0f6a51f47f9849309220c3c2c4811306ee0bc417985670682406c9348bdd297319ac2c242639f2612c423e86450d9e2f8c7a48d6f1ae21a541a48f8b105e13c43d987b909223fcc1bb91d717b215541318ecea82f118ca0b8faea96b26742458988a0231a2c8084e179c2e1a8470a448b869e19743408313055a16c424587718ee252d2310c5b10c42204485d94b5907a4cba2d8c5b90b6152be08e8e40a94b2abc70d89eca68f4d1c41d5485808a1a342f08fd5048607fc0ba90f52119520e7a48f37091e38b2a40c463210d51fe2a183e329e938862588e20a8e712c47a44aad955a13c44f58313277b0474791cf23271639029d8d50f0671098e131900ea61b11f4906c4b1092920962318824a3e3541440750e18b3a182a831d027140d29be8138a6e9fcb12c479544b78906121425b85cc9e7b11f425886611e7a51f27d7c5e108c6480a79ec30f261a129a782c46307d21092777c1311ddd12563228313023a124c3df87bd0ece208c24a481582d6205270dc16b08fe191415693b11c353bbe187901e9d43187c2494e7789f63f9416941db81f204f40ed4e5d867a4092209c41304f9368625e8f5a892b125433b4d9d813e4254a664d8982d653444b2c7d10faa1d5439690bb1b5920567f29206900b17b40d8920c871f20142af4325806e00d42b642d7a90a51ca169c4fb224d006623f88148017002c32586cb05a60b5c00c84710bc213941f68421084e0ddc04b847d13fe1a5441788330f661cac24884ad26ca2c446d093bd031d006616b82d30d96002c325868f16a2175c3498831105220cc3aa8fe90e56438458889ff003229941a48dad013e059c192852b0342068c96694531b123672192cdb309be0fe4058401985ae1b2c00582d316a2438458889ff0c96175c349882f0ec220c4886896312ca1a3c2f1823905420e3ca8583250a4e182c2c4903517da006455b8347055a047413c8d23839a0b52192c64b0d2620bc418896312ca19fc7d787fb07b22e249958bf3075a0c921c7c2a10472258c4b2868b02f643ec0bb828b03fe418c99b43258a860e7c2f995071cee0c943eb42d785a61a2c16b809388e2178427283ed2252109c691942d012642b42709021201e2074242824100ba009a049c4e50bc211c41f68421084e348ca1680931bce043c305806d071e5222691c4e50bc211c41f684210d1650b415090111c921524a4442d780160b5c18f82d30d161b2c325868f243620c44178829221a1ecc3b087b91fd2348c4dc8e1b14fe3cf41a48a2528fa3a84782852b0346514c72e840588fa1012750c1670fde3bbc291852b1d413cf62f18239054252545a38f3d28660734a404f3d8b12162ca6f4d2380160b5c90d882f0f661434691947f1e7a520c291852b0a4e0c4c18f868f0692192c8f884b11cd13cf616b831f00161a3c6918349243620bc3d992912906148c29384b1239e3cf41ff8db09d430d441a994a51d3618043388ea0a90751fc16b831f00161a3c69183491e0b3cb4777c35106a63bbc74e86010a623d343388f449a470a842f1800b243620bc3dc8f050a4e348a782c00b243620bca3f82a10f7212c47f985891c9214b4a6283571e0951fe0059217a436482641787b928f947c623e84b109263cf474d80df1cc706147314c8d88fa47c216bc2d30016192c34a882f0f660b5c23885e119190b5e005864b0d96438434a882f0f722b2ca3e831305ae29c2870c24329a60b4a848c4710bc213941f68426991b13941f694e1084117de41787b309210c8e11e94d285af1ee43d984b11fe654648e742d38d96002c32582d305ae11c41918bd113c61a54418882f0eaa1d843dc8e1b154a323452482330bb217dc7f94c8d8c961a5441787b9054253f472445f78b1248245e386591f910c8e16b847100160b4c365864b08fe1a544149085064632340b589fe8647002c32582d30d2a20a4842882f0f721d8416b86cb064617dc70d831328fd17de4c99089290e52e2191c00b0c960b4c34a882f106a1b9441490850f720b5c238831f0d9619fc3479217069242247f982b90f6611fc2f08589258a182c14a82a3054a520c2c590e10bee)) (q (ReplayFast.packedGroup 6 0x172c1fb83f9271e009a1f0c6550ad102fe1f080bf06860afc43580bc9be7405ca48860c817f0f8405480bf067a3e4c3678a11897a13dca60491da522375205fc2c907c202a41a480bf123a1a8425e84b11be62b04508899d013e373c05980b12522492403680cd003639f475981291cc638f26f9c4b1097a0d3c7af491d817e02a425e8e69252237cc560891d142139a625e80bd0ff639a451584b10a163e22734c0bd0ff612f405486451be62b044ce8ad1013e11f425890551cf2372c41e92490f6651447574df3897a0d3ca6240bf87c20d2405480bf25223e4c5298b4113da027c25e84b11bd3372c6c4c6a11b9d24764ce809f12392f8e2ef86c70d5102fe1f08349017a02a45f18a53168227b425e809f096202fc3508dcf248649240d140bf9b9602cc0589491017d35de2588f5e97c71b0c35090b695d7176c1a7823313d50b5e19282d687c33e9c1f04aad9f3a1d421f0c3e1015212f42588a111582267404f8db1016602c4948924900da006c7348e9b025206147134a79813e26be68e89ae943f00d401982f487c30f8425e8a07869e3f924f5c5f507b64a724c4c3831e650f861f08f9315fe294c0548b41017a1a2c2ef89890c5a12f425889ed013e26bea8f8db09313177c49e8941017a1a2c05484bd096234dc68e8aaf0cae26241ee84d709aa17341228241102d26265a0865705724bd431e8bd90a9a0e0c1cb8d1092ef3fa498343e19f261b3c25e947286c73e4c36740bd817a0f8411e92af06c51ad6277841a87c30f844f580a9135e25dc25e8167293e1f3c3dc84ef1312418c0b3949f0fa21e7c94885db013e1ad46e5848f246926261f089af12ee27ac0b3949f0f9e1ee4813898893d73f5405e49af81520f844bb847f14f248344d749e7a2da1aea4bbc0bd01520f842778a9d147e2cc44ec809f023a3f5435ad395252236421f0c363017a02a419e940686c70d8c35980bd0152191427686cf07c2279c23f83df27e625dc19d86b5155925de1f083630d661b3c05484ed017a281c528897713d5281e05e83e113ce0f7c23f83630d661b3c05484ed0c8a1ad62eb91c322a620c44149085293e059c6bb868120ae3d8c11786b50fad279e1f080a909da0d8c35986cf017a279c54e8313277a27624f3cf4f0676276451f8977813e3754490d2911fa90f861b180a90cba2cc44648b3e86c702f41f08f93177e11fc1b1833d13da4834557436386c63e4c5df80bd0c8a2f8c8a9882f10521ee4842949f1242409c557492182ce525a48ec4b11b950f861f08f9327e602a42778aaf062602a478943e1a9c24fca1eec5df0d610d8e0548f93168102f60548d89017a2bac56083df231e17c457c919d126e2bda05ecd890cba0d3c2458f35143e02f454e847f07ba52d205ec3631b123cd450f834f0cba02a41a083e1017a177c8aa43e1947e25dc23f83dd82d653dca7385b51db902f61a782330bb602f41ef94f7253a17c42fa89e7294a26fa05ec0a909de0d3c32e864508fa05ec15a82b3017a17c42fa8bb9294a2d8a05ec921123a176c119834f253a0f841ee83db0dae2d8c38180cb017a37ca1b1cd8906c63cd424594e1140e37a42f88aa9233a4ce26f4cd891e6a53bc50f8b6f87be463a1b1cd89069e0d8c79849378a0e46521b1cd891e6a287ca7783df069e176c119929d0bea17c4322865d08fe05ec15990a702da05bc1b142818b3a0a042b3436381520d8c10192c5233a180498e893707063c9a49bcb6f126b032c1484363926a24dc5b880cb1bd202f438186d706c60de47938391079e3f92a77c0a90916501c54e54dd856a0acc368873d03a94a7e2e983830bbe1a1c150880504720f64961827d039a025c9929204943f122c1a7865d015229e4598847f29ba0d044d78a1f02d608cc3f791510eea16cc94f54e98bbe1aaaa6ec0a9091629e4a03c6570bbe501aa52c203258a032c30082909e6b362405484ed069e1acc3678f629b1302a4a6e8f9316822efc57f8f35294a0d044f68d8914a53cd65df94e129493c4e5a0838b1e262f642b2838307323cd2a70c5df0152195ca0351558cae4552a6fd31d07320f3430354dd815219147c98b41177e2bfc5f1869510524214a6889eca98312c47c55455870653029f9c0a909da3e4c93ec6cf1e9d3e667208f8b091e3dba491c0eb25c121ae0be8fd08c43142489344e189d21ac224ac4630c1505ee3408620815312f4258849501523e4c0bd84e11c76248c7ea93951c7a21ac08e8a9d0a0e3e3271dc3ed02fa3e62491cf93015212f40bd849509c212c43468fd51f4e090c0ba8179272a1a84435927d153a248c48f811d20b21c7484e8e3aa4fb141c7c4486b8152090c0bd8495131221ac189948528fa4ae440c8109137d138625886cf09c24716a69817d2a2112567c9817b155e12c423e849513d902a60bd80a9238a0d3c53788191f3a41548a48ad0a3e30e6c7cb51c582f612f47c98aaf15fe231c2f58d37855a1a141898661096211f4322947d10361d7c407929b0a82150c6b68d1b039a2f645ee869d0b3a15a2054c17b015212c425e8d371e5625268088342815302a40bd894909162a748fa94b492931974537894927e62062054c17b1f2619145578aff08fa198418982ad01522dde342876f23e1232628391ba918f1b3c25e8645155e2bfc23e84b10cc20c4c34282ad1ada) (q (ReplayFast.packedGroup 6 0xf241d44ac587aa4912364c46515c517de18986470ce91196ab58af90bee119456286c915de1b349de46c98bee55ac57c8465158a2c0458686c92a864582580c5f72ad62be42328ac509d6141c3668f8e88cb11945844ad58bea463a232c47d2ad62be42fb84b10c8a119456a8aef09220e0c58085e50caa424c40d90651fc2141c9638b0c95ab55ac57c85f70d9a2b528b4c3f32a492b56ab58af90bee139ca1683fd23122c041cb916888cb55ac57c85f70f6a3e74ab68aef09ce5504a168b0d20aa2b541f98464aadb1ed48428fe10a0e55b2ab5c50d0bee2c24259956b161a140425e94c6aae71a847a3557189663e82ab7c45309fe3f327cfc45309fe10b41fe850d095e3e247c18fef1f3d55b67c98b0caad719a42fb555f835e3aca4d0c1af0a3517de58585f715f23e4c586850115c626848dc45f7aad617dcaaf556b8bee1b0c58655698a0a442a2fbc66515c617dc4648aee8bef17dc5628ae320e620a47ce905515aa52fe1f994be88cb032c843844f08ca0ea22fbc4e507da2b8c325847d161212c423885e108420ddc2fb86948e7b141c88542378cba1ada0dfc1bf080e027c04c81d5046e1cf2ab3c2411dd9559627e91baaac713c42105561a08a41ca691c11d1a45557e0058ae2aabb00740108182934306bc4d0555b80fa02daaacc26f1bcd506645a8f56a1e30f3c01b804101ce434a153c0d1054e43c4a0c55579e0e387c2478efc824f05640934f1b86aa3c6aaaad03507064c82aa9c00b0d9d0cde1f4846308410926058929104920cda997c5e11fa218e4860d0c1211d42667dd81d3265e20ba785c4632131374e6e994911e15554604680b0aa9f120428290b4aa9b4fa49bc554ba866440c89652a184720a84950828caa7b1784a9e54b5840e52d2a3fc68328fd423e346908ea40b193c90254f3877a53ca776c68b1dd9403e345900eaa9311a42254edb81aa3b6a9a8c4fd26a143862ee90e08a77199429d52398c9e48e22bdc6630af53c162f08f04a1eb171c87a50358c9e40d290fc5d5243d4e663639398a1670cfc85955478a624d7aaa0c6c92a814bfe01e92fe8597191c165511d8baa487c0e9911caa8b17542c5921f261f4c3c8bd5131a2623ad2aa0c4e72a821aa4aa1c6230d8155062e086c10c5e136aa4ac2a1292947e650e840d14ed3e7e1e984788b5311fc8fc86930b5216b440887cf1f3d54fe2388427083e0faca44934aa77b0fb42f593bcaa7b11c430645b98f9e1f5440890bb0b720cb2a9dc65722c154e622884630a2e13fc5c5553789f205ac9035535a0ca1f9aa99c03f007612a2a98c7b30f72424aa97c5e5064954b611990a6aa57027c6db55298706157aa93c06d08f15496065844e871f0f6c1c7455f88a6157a209c5df0d0e06c420d82a104720d042095523949210345525521a2061a4aa8cc5df0d9a1abaa8bc3f3100909de0f28277291e0bb40368023025154462598b8caa1f16246efc5e31bbd542e228860aaa0f13dc3fd55018a0246c27efc5031fbd53de2ce8b82a9eb46b428b527f903649fc40c54ef82d60ca2a51c5d729454d1e3dc8770900b1a1c402531382ce4c4a984c5f50a064c2226fc4df0a124d1aa34c23928d1539e32185d30ab153862c49110881b17b420646ad89ce1ab2a62c23905420a2a35fd0bb10861dd483684810a0e1afca61c5b309a5530627e90c8a96b06f495554ad8bbe1b3489054a582d65272a39c16b29853ec62818fb0a2bf0c7c1a144df8bea142435f44dd89ba137c314915e8a7717d428586be84db14e47fc853a84bb097413685cca8db12b429e54358a162b62a0bc52d1eb5502632c90938c8a424aa03c5dd05af196416b53f3a1ba4cf286fc3e921bd4ef627492f5a5ea1aa29dcd04522594ce63b68326a65f1d8416844058c8a101298ec81928f94bd631484daa55f188c34451f9905e20a4408908523f14a86a29827aa53f0f5423c529d8d0a08cc1ed94aca2e319148b851918a0e46443fc520d8ff23f8c80251d58122060a8e1c4632811468e88a913ea12711f4849516d811251d28aac1d3243e1fa416a50df88c6505c45a842089c317ac27050b7855a08cc0e9832d27720b52853c09f07061754886879f0eaa40d420494b70b121144a1a50638cd6231a80ec6610c8a11f4258873b21bd3f96249905b09953cd606590870b960a3a793c0b505253c4e7f487e29cd3032c0d24d77a03a20f221dc4510875159e2ee85669a6f178c13d4af7905e1ecc2494ad19f3a3fa49974ac183e22aa62c5880294df150ca7a457b8be215ea508d1d528d9281e1569506918f1984258847d0f8a1ee425291a31fe502fe15691e523e502f6417912c815302fc0548323017902a650380bf017a1a2c46380a915fa17b40d88f9315fe29bc40c8f9d20aa2b4411c8eec815302a44638ac1140e19148a9917f14dd231e7c984bd017e231c2f68a11091634da508c0bf036217b450380bd155e197423e84b10d1608e47768a850a16415441e87c5094a0e6c1cf8f971551231e7c984bd140e231c367834f1aed0b0616092a084ef310ca4781e50c02007c0568276940f02fc05e8323142202fc1a086451cd24a7c7c98a11017e0d040548f13097a2bdc5038bd89e270ae4a47916f0b9e008c76ec31b025139a650880bf097a0d047c980a91682281c5604a119f261b3c0548a108ad3) (ReplayFast.packedGroup 6 0x4b145f5952d14c92d3e1ec85c10ba20e0c58184010b12542a13fc5e329520cec13f40998cae02647c98bf694c71b2c3604961916a3c124aec3771e091ce61bb82e988fa0ba22cdc4692701156623f8ef686cf0fcc94a819b2a920cc6899929681330264313865717620cc458783670ab22f3c8088629218a2c3c359834f0d9e3f622accb87069e3b5a1c7c50920050d9e8a4809885d312bc24840998cae2d3c2cd826d0ba62ec41c18331161e0ba4340896112ba1504164863f0ab2298c5c385f507b61ff439c87d70fc61e6c3b9855b206a27f4109838f080e0c9c217809f0132187c1b394dc94c715641368657169e174c5d8838305d215043148a630a0e2f3a531d4bf14c5156632b8b4f0b3609b42e98bb107060cc458782e912c225742a0863f0c5215645e78a6317e252fc5c34bf18d0217d41ed87d70ee620fc90e832694c72d3c3408bdf252e2e1c2fa8453071d166e32b94b506630ba434086571762257c13685410c56188c12191bd06620ce453182df02ce21ac9cb83050baa2f3c5f894850be252845a7455987be11fc2e983830d0215045808fe100321f443e7910d0f3e1f5c3d99035080e10042f8849704260f0406d81490b350ba632b855914c608bc1198b0f13fa0ba404f8b4f12be18ac311833105be2076a42830485d3195c1748bcf0ab2298c1198b0f103a257c31586231c920b7c18294850a0e13d46e84e498cae156453182331f4e2c3a40ec6570ab2298c1198b0f0c4e189495f881d054a411a2acc65705d22f3c2ac833b161e27f43e9c16b069e1f4a2acc6570542189431393370bc62ec41748bcf08fe16ec2d7822f04da18fc13c827d039a025c9028b4f0e3a103c5c38e490a12162426593270ab148161c1932124710ba6117865705d2534c58742e98c4a189c32b823314c64cdc1fc82a12022178c1178659240a0ba4950827b015a07ec101807101de169472452058cae08bc1198a630c4e178c3129337176209b48088b4f07060a842dd85af258609f40e68097264a4812a7ed3971755535e7ce8665209952d61a78b0ea52f13dc3ce51d9895e3e328a8c1671fa1232633288c89daf1424801883b20ca521c4fe4ec5907641943104b0588fe4d12581d52120692b8623f84fb268927be100844b088e031c8ec426d84da19644f78f9317d927be136865913de2c0c3159397252e2f9441485f11f3a21ac8028bc293df0d3c582863f13de09b432c82c90c52189c312862317ca3ea410182df05b23b5ca5a8ec484db09b432c8ae11f262ea25d1c82f0f7220c43fa865f0c7e18ac3118577297a19d2570c26d0cb22b845c78b050c4e53f45d18a370bae08e48078b2695c309b432c94d715c219745d185af0b4e45444e74ba3960a09b432c94d715c20d3c32e863f0c562e8ca1554fd960a09b432c94d715c20d3c32e863f0c5617648b58ba38d2220bca668ba2a9af1964582826d0c564e5c7d38ba3067617c451b85d9021a21ac2838b8ea52f4a5c58253979f4e0b7c7d452978c7e1a52927d4cd105d491621284f6a36f0fb42714fa98c56188ca6b4f3d9d1e4e0c7cb426d84da2c1490d882f0f7218fc315866128711266015802f093127be92790768af745fc839426d8af627bc05491b704d93bbe16f830484db19642bd89ef0152002c5f58b050cae18fc3148695106220bc41488330eaa1ee47f4872b04da2c1c1a48eef29fa4d2a777cf4f13ea296c5a384f51b5a027c0b38db72aa2138a5f5d4c50bc60a840fd86090c1a0f542d2426d8cb22534311862b0cae090c8de8fa9066a0b7c183826d06092f9e2f0908e84db21ac0ca8137290a13d41364ba789ca3f1a2bdc9ef015215ec582865917ce2e9c32e9077209a2f042fa94bf16f115ee32e8b050cb215ec5f588c917812fae32c8943128a0d3c84b86c88af72c1431f925d0af52cce084882891f3175c285810c8af717c432e86590af623e41a78ad291f3196447b88f9160a18fc8de9097145a2d942ec8507236515ee4f780a9211227bc054865917ce15ec1a794bf15d915ee58286590cae18fc3158243237a3ea419c82df2522059c34a883110661fd4395857b07e6290459989db09ea3e6c04f83531b5515ee315862308d215ea5f3c65d11922c122bdc44707364a5c2bd49ef9f2627bc32f8be70cb2195c28686cf096a2c1431f921b105e20cc3dc86e3208219dc2c48beb0a3e114430385c10bc22d1c229908716fd2fae286835324d12f9e31f8b050a02493c8574bc5a09a2e9e822921a93df19645f48b050a0227bc57c4b058cb2195c5828b0d17dd2c1632c865717d619745d38b05015212d431f862b08fa14045a2883d215e2f9ca1c8e8f103204c43d8907c968b18fc31187c50f72129c7778676960b196432b8beb174e188c9228bef168a2c141a78bc5246220f43e287b91e792f1632b865913e62d14582924517de0d3c8fa850b178a52fc5be4b458cb2195c5f5924517de19744f98ba70c563f44812886b237a059c0bc82df178a29649cb87d520da1cb4420954116fa4124844937909ea2d1404f8dab031e0d4c6dd55418bea142435b5397a966527c5be90891689497e1f18ad4a48b195c32c8ba70d6646de00586c2a32f497c7f9516182122062586c6230d892c2622983db232d166e9cb859a96033f84993923895f3192c25a865d236d2bbe25e8f8895c7)))) (q (q (ReplayFast.packedGroup 6 0x174c1c184b1126e46945e5427f9f5a0264136865704fe231c4688ac9126e2bca468c8c704fe0d3c04c865d0d7620f43dc8fad0cae18fc3158ed728722d2c4f38bca918f02647d6865d0cae18fc3158ae7069e1aec41e87b9147509fe04c8fad0cba09b432b862911a20d3c35d883f10761fd43b78a5f252a059c13f832b045e2b0495c427f869e09fc52f83f304da1964463838308d2506422348c781320d3c32e86bb1f5a195c4638ed71695297e04c865d0d7620f43dc883f0fea3eb4136865715fa297c58f88c71696162c1cf8800918f20f404c8623118d297e04c865d0d7620fc41e87b915fa44347d6826d0cae188c8b88a5f118e2e0a52fc09904da197435d883f221a40d48b883831f5a15042fa929d0b12196432b86270c4a4b147ab8a5f291a4cda57ecfad0132197432b863f0c5628ee76b9439175909fe04c865d069e1aec41e87b9107e1fd47d6826d0a82195c314929715fa2cb45af85f5253a09fc51d4afd813202a404c863f0cba0d3c35d883d0f7209b4820858b0b123eb432b8afd258a2d2a57ec83d0f660e0c17448d19f5a195c4d286571f5a2b9c56480990c52234457e9297035e4c2456c48d18cae2b9c13680990cba234456c85f50d6e20fc886903522e216249628b0a91a3195c46888cf0c5618a4311929507e60d9c23481771dae0c344f78b0a9f5b09b47d6912c9fb3026432e863f0c563b5ca1c86c89f5b3eb452e826d01322e9c41788290f723e7485786c90cba38927d6cff11fb2026432e863f0c563eb48a887de9fe33fc47ec8ed7272e2e427f8cfd9013219741368ef723763fc49cb8b349fe3026432e9073168a20ba7ecc26d01322e9c32e863f0c563f6477b91bb0d922afc92790729fb32b748a28abc974f19745d34f3d896a02a277bd3b9215d3b5e8578e49907a2aa63dc87f3013209b43158623155252f48bd4e258c7e18aca1c4b45813212c423e8b44974f44b44148f9d1c492b060f8820315522eb213fc0990cba09b432b863f0c5650e4a628ac1175906fe32e8e2481330264136827f037e2e9c89688291f3a19942808e25869e1aea5d3c27f037e14045d38e25013209fc136912d10523e7485790850c564e5c7e8886b02ce481c5e44e25813209fc136912d10523e748578e24974f02640df827f174e2b940d791b89c4b53f45724bab9f3a17e25d3c657013206fc13f826d225a20a47ce850d0c7e18a49a889df0662257682a89c48663032c19845f9869e2e9a13fcf93013206fc13685d1176617e4418879f12ba2e24a948b5104fe29943138829210a0b4c8088bd085db18a475182ed2576138a4aec5f9106244347c9827f14ca06fc04c850d04da174432b863f0c4e18945d5871d0d9e118c2f18607225e1624130895d0aad2eae7c9827f14ca178c0df8bb30a1a09b432c865716a20e0c36794df09ee3dba2fccf9301322ecc13685d10d3509fe04c8f93176609b42e8869b1f2617e45a885e1176606fc28686571052421413f837717562f441698b8908c60fa4ab14bab97563e4c2fc8b510c5246da6e0c4af24952eae41490851f2617e45a8824b037e19645d58dc117a12eae5d58bb29b8309fc1bb8f930bf22d442f0824b037e143432b862307da05f44ff86cf069206bc75191df25c22fc60ca901e97570b4c8e18b8884ff3e4c31f8bb304fe06fa2fccf93176609b41c181bf013218fc839827f905e1ecc17441bf837e026413f85f9175623245724bab837e09fc1368099225a20a4842862b1fa2059c3fc41bf837e026413f85f90c7e2bc45dd8bab24ba2da25d5c9df08d22e4c13686590cae18ac313862504861c7459b84f5070651247e89087148a4a44a46809f1b8106fe04c827f0bf209b42e88541059218fc3148a5d15ca2bec4d18695106244345d58383247240d40df94bf15ad06fe109879f0cfe17d41ed81bf29452eae8628ac694bb18a40be84e30b96534a13fc5f91f262ecc5f0800b162229745e889ff04fe4d945a8427f84da02642e88f93176618fc34988310f3e44341fe83832472073413f8a65214e027c7f8427f847a09fa52ecf930bf229745884b4981b6441a52ec0991f262ecc13685d10cb218fc315862713fe1a4c414908528aa2d4452e8b8920ea470a52ed151296517e67c9826d0132174431f85f914ba2d245d98bd10d2620a484289ff290e53445c4908916a12e9e35e86bb0b6a49ea5a4c09904da0d3c85c831f27960264136912d10523e748428831221a17441a7863f0d222d241728bc910122e02172c26d0c7e18ac96285890aae3ea479e82df05ca2e9a5a4c09904da44b441a86e5069e42e40b3846916912e9e795848f1c492d3e2e5844505252d26a2680cb210e06a42e5835f052a0a3a52ec5f901323e4c5f08b9d11922eea2fcc0991f2609b42e8863f0c5217e45f08b9d069e1a4485c8bdb02ce4b142c48b03236e2cf22fcc09904da174431f862b0c522fc41a78691217244b40b38831105220d43cf87550dca17e42718b49052a0a841af835b03520c3c5a789f72a1229725a7cf97258a4dd43008603270614f25a4c5cb169e48b45d545f98c522e9c1a7863f0d222d2496285f9245a18a42e584e28bf30d3c31586270c460a5415085f906b6288c1879429228617d47768b1c97e33e4c5d9800b013209b42e886590c7e18a486289ff16a22c0c34985891062) (ReplayFast.packedGroup 6 0x45432b8099023202a41748bd3017a09b431f8f3d08fe456c5a98a0109e209843f08b8a84c3178432c86570c4e1894231871d1f5e437c130881c85d318a432b826d022a02f408c80990152157c79e863f1fe6206c41187b70dc60ba41bb953907da178421286270c4a403c81088c704c24de2463c657103b1b3c306455f96a64a5c2e9903507062e2c3f587a10abd046608a86570c5206b440e8bd3218a046240ec657022a06b440e811982322d4a40ec115035a195c00588c71716553c3e787b9017a3fcc04c436794ba40d20d6c26d0ba202f404c942b29da20ba08cc0bd04da026431f94f8817b06b413680990b16045405e9437169a20745d740bd84da06b42e880990b12045432b80bd02320d9c5cb89590d3620cc37186cf13cd0d9e2f0826d0132162c2c481150cb2188c4b08baf0b0622d41b384710c1628745b083e91229287613681ad225a27be41490852a9d0d9e13681150b1206b408c896113de17849a58f0b0c0e2e845b0845109f60d9c28e49618132162408c81ad04da44b441986e312c2279a4f7c6570d9d279e2f0934b0c0e02a479e84510a3d258608a86572aa524569b4891492b3002c9a541198b12046405e826d035a174404c81150cae18fc3678f0b12c202a44ac81af13c525865d081af13ad256605481af15c227224aacefd0aaa3af208cd4370231245631386250b9a10948108261200d04660d480bd035a09b404c858b022a195c31f8bcd175e11c423f951502322e14a599553225a14f441789fb095a1ecca28411984da02642c58115175e16240058f0a817b18a486280bd04da02642c58115286e2f740d789fa817b0fb431484e3013209b408a858b286e2ebc4aa895907fa06b42e885950b26059c05e8bdd1e7a1a6c41986e30e56146c28f89fb031a063c08c80db09fe436205ec09904da04542c594370bc22ebc1f681ad0c7e11c42728421096211f41bb84910f6602f2481c6612315239627f89c8835b09b408a8657035a026240ec26d05ca02623f0c1af1ced0d9e415912c862b4b14364427fa2e21f8424c411584fe142c08a86290132245413f85010152431423e84b104da195c31f8315103a0e0c23284910f7a208ca3e830f06ce2404481909728690d9e32b86290c460d9c80f481d8c5652fc4358aba862b09fc08a86290132245428080a9218a12c432e826d0c7e0d3c18a85d108ca1a4485c912d02ce20bc94a87b91c4a2c6a18ac34f013209fc08a8629122a140405490c50cae0c5458f836708d20454314929502ee0fcc32b88e511c618ac311830d12c227bc5a543158132245413f850108fa12c432e826d0c7e174c1c1915b0922164c2ca87bb0f6a1ef4886879f1f3a1ec44119239209a54cca3e802d0b660c542038b49080112662c5880085cb12c423241158932045215bc34f2679045608a827f0a0e142c13682b70ba2245431f834f0d2244b45b38831221a0b9224cc099056e245413f826d0c7e032c89984b10a0e14040548469210e11341cd849908ca2cd43cac203169d11961c190732336473a15bc2b708c9126632e89e688cb195c04c8115122a18ac1a7896117963ea47cb8e8f061e0e6c0989180822b195c3158623022a0adc57990251fa20b7c19d8a4713c2119459c929109ea027c6d58dbb06a62fc46cf4465856e045432b8af3204a18ac16f892b0c46207215bc50704fd07062818ace822b09fc283863f022a1a544178915013219743dc8aa91c4a119208ac63f04da026448a85d104fe197434085410592188c8de8695106220bc88687550f661f143dc8aa90962142c23e95331fe651f440885930b2a0c3c18a901f026212a452f840509321244994811506f615541d087950f260adc36e81c104aa28a451d8a1c94bf38944ee4a5da20641ca4f3c58b230e20024b0ce4920ed245648a896113ce24344858a5d069e425c56f4a5d93ce245404c865d12c2195c5cf808b04da18fc315862910d62b7c99e90b90bea059c94a8b5693cf140413f496184fe141c48a827f0a022e3248aca5d013209fc13686590c7e2584a5f846901961744843844d07362d3c48a92c513ce162c8e0880093cf141c5c8496192c2297413f862b10d6279c1a7850b1599279e13685d10132197431f89e694bb09fc32b8a5d0a162d7a52ec65704fe52fc2838b949477196431386252606470a4f3d12d267a1a4441785f514762d6a4b0c27f0a16141c5aa427f81322584136865d04fe17d49dc86b684ff2584136827f22591f7ea1c8b5a84ff09b404c8961174e20a4842882f0f72279c13f862b0c4e18947ec8a5d1fa2090c0b387df0e3a2d5212ac25901b209524f3c0990cba25841368b450179258604c89e7069e48c441e89610cba2d124f3c961013209b44f38a5f0d92162c8cb90ae94bf09fc32b862b0c463b5c4a994851dde409251dc7b91c49279e4b080990cba18fc31594391f2e20641cd87b12315258604c865d0cae258435d90af069e2eb49cb8ae692c30264136865712c216242c592c51759258641e87b9107e1fd404c865d0c7e19d4187809904da195c315862315820c12468d0852351231e23885e10cb2189c31283e922421c748e1844704c22582169c2d31fc6550213fc62b04fe21ac13f8fad0cae231c76b93971759231e13f8fad0cae3b5c46393971695231e32b80991dae3eb432e826d0c46)) (q (ReplayFast.packedGroup 6 0x17c25f4b9d8cbe400211bc5f5046d2dce84393db2a491616101858510092d26a168feb285d046608c8f6a8877178c15090cd0c1a02d421d4b3d806a513a57ec17d09b92bee8b280b895570ae404c834905e111861cb88b508c2485495f844c8ee30e0c3b84a5f8936128472d4a4f815a02cc2f1902093d310d4952493b86aa3cc225dc047097524e60f88f26918f20ec3b78801869e4c1a3f9c65324811dc608e8e328c27027c0588dd089ab0f8caa790ff08790bb624094a6818f2d245ce82ed17be031c57e8bbb09d23e4c5f088c715f6135430a86531556106c5279315217620944218a5e89ab231c57d8f9317c22bf45dd82ed17be031c1f684e909aa2aac20d8a4f046620945b994810a75031e0638aab173a194c26ac8c715f60ab47c98b4517c1100e83b905d100509de3b08770818f031c59e82ed17be13543d08341173a184c13b85af0b76101c1f0c09704c109de13b83e116e509de4638afb05da2f7c063840d0682026459e8f9317c227ac2e98bd7291e079413b82b900463b7417a43e185da2f7c06381b115fa2eec34583f3266d031e1f080c715550f864f488c715f6293c11982ed17be177c59e8f9317c24c1c3b990bb0eaa210c7da9077039a074c5ed8bd703c316741f040c793d22cf457e8bbb05da2f7c2ef8b9d149e176c4638afb04663e4c5f08685127624e4201837707062f5c97281e122c607342c4859d1f6a2f6c3a987510a8617c43f98fe90ffa200419583d907b60e6c0b38b73018e205a201c9e909aa2bf45dd8a4f013e176c3d0840708060f6c228841116e52fc6156865316892586333896085db3e4c1764bad8d16544c2714b4b907e41525a4c8c71bba2bea5a2c47d0cca05ea100c20124e509b624184850b8209b2586d3071f6e14ea585c47f234d031e1fa80c7089d2bf67c98be109aa41b44638afb13d21afe1a785070cca12040b584d30d7e538a3b6c16b23a110263b6832c880710242d68402943b152c2a485a48c270ddc1c191d717ad0bb65f088c715f60bb42d785a7069e1ae44148afc85db2f844638afb069e2f8458585f516e617c45ed88c715f6184c49c919d258a2f5c3248665143a05ec28382ab05d92c2e57e882929ae2f8241bc233069e20dc585861525312c2e8268611106d297e82a8b728ecb16bc19344d58eca2aac04c8b0b17be1a1c52f81b1108210343638be1118e2bec1a7907717b619ac15c863d0836201420984d509dd1d964638afb16162f7c52f884104720a843b286c717c20d3c83b922d17b51d963ba88c715f62c2c5ef8a5f100a0a8411c82ad13d206c42f187651bbe18341ea8b0d17760fcc8089125173a09ec3298d22961b231c57d82ad29de0d3c3618be0961720cc57ed21b17392b862ec82330eea20cc0b58693158318541964aa98ba646fa52fca4f14be293c3ba88c715f6210449c86c317c20d3c83b87ef262a2f6c155861b258a41342fa8b7313d205ac176c2ed1775297e420883314be2f843638bdf247a2e7252fc8c715f60d3c33289e720ee41345ed85f5258a2dcc2ff850708222eea2c3d06d10821f5485d85f88b0b161c2c2836f26210b1611381e8848f0b141238338948f4084055472787be1c9a1f5c3eb17cd28768d089e78cca1aea393c4cf0e4e3e6a463cfa7118e28741a682bf13ce2f844358bbb127243d47ea816704861a3433284810a0e291c83688412a8242bc5b98bdb14bb080c95c4a4789a652741ec8b3d0bd6173251dcf9d210a120428394c32009287615f89e717c221ac5dd8fa7118e293c19e8bdf0cca120428388d110521f924f3cfd502ce0afc4638a4f143a397443589e7177528767d388c70cd20d324f3cbdf09021f9441490852a9e52745b99149167925862f9904292b31204283866523692456329811d05a9231e463920f17bd231e8de8aab0c9a08f482b94d302ce2eec34a8829210a3e4c3fc8be090470ceca5482bb0b9e4fc48b7481d8112009a37ec5d124b1195e0e692388c27187c30985b50b4e4ce230cc61f0c32184c312c34f0abf43749f992290d250bb633591830406032c2088e8f052204dc3c642df813200d401982f285af43f487c426d87f20fb416b41fb835e3aba08cc6a11e6504562c5880a817b187c2694099961a195c2af82df0692045408c81fb165e02645cb83ed017a18fc5da826d13ae44b42e88831221a155c1bb9433039a1784176409981320b7e08a8119017a195c5da826d225a20c48869433039a07ec597891b123218ac31386250c463e9c7ea882104860b7c183810707de1bf204cc1150cae04645da89d70abe28f405e863f013209b4896882f0f7220a47f490850c562ba4119816b065a187c30d943909a22ebc2d98ba28abf046408a8657176a09b48968829210a07ec59786270c4a157c5cb93032a9e2d822afc115023207ec597862720210bb60d68ba10d9e06bc75182ed23be4b820fdc1150cae04645da863f03f6157c40d41fb813202f440e826d104620c488687f529ce07344108099017a18fc3308675061e045408c891b123218ac3118e25175e0c1c182880b027204dc0fd8b6120f243dc8434823822a195c08c8bb50c7e454a40ec1150cae04645da80bd013218fc5d09153105e1ee43f0c661204519662f191168abf1b7c8a942e987960e9a130c5e3242506b62f0847107da13942104119835a) (q (ReplayFast.packedGroup 6 0x1bc2d285bf01ea181c3668bd9035e39da2c8c0710a96152403785a5020a16fc2c880f519b70d14303459180e2152c2a4806f0b4a04140d885bf0c1633c423b80f30b2232c452981af12f931f62e285bf08424ecc0598c7c8b2315242a7806f01de07a487f43459aea1a846954105868a336c2c881051b0516461a285910a92152c11685a51de60f5c67c86011fe241045da4ff1a4ee34ba67cc22d1dba16fc3068cdba0861b3a1a2c591020a0d1467c830f1fe208b476e927718ee16fc66d860c9fe318b431b86390b7e189c7f880610452380430586090d9e554c2348bad20453fc693b8d2a9de715242a5822d220533e667c911b068a16441878ef304de55647ea83489de716fc66d860899f30d1401890f50b2208b41a2830f0b7e33e476e8cdb21a2183266dc5490a96554c66d4cf98b220d14082822d061e18e42a485bf0a96153c3138e071dba0bd40e6925b0c1a554c5d48baf1fe22eca1a2c5910b8e15242df854b0a9e33e41a2831922260b840f482db04fa44dc7799116a26f164467c834522260b6c88dc1051a55445e2a4854b0b4a3b7430083d71941444e2c88cf9068a0c6408285490a96445c88992771a56169476e83d10b8a16fc2128cbf181e344468c83ff144a094463b8ce0a227445c67c83450c72189c88d510387a2169266dcba9175e2ecc66d912c994317142df84251ac230846a590411941438e9d18f0aa0834eb462f43458b2204142e385bf2162381c88983451a553fc6987943299f333e487a8fbfa232228267cc591061e45bc87a854b12d2255c4b1864922d6336e8bf917a99430ffc5974c7d980632641288c9498f707a416d827c8b23171c31c85bf0b2233e466d8fd918f609ec1a6834905be43d263dcc7b0062438c31686390a9e15340448027020e0c1a63dccf919b631ec63e86390c4e18b431b8bac98fb00c42c88cf919b63f6431c862718fa0bcc8814c7d99f2336c2a4854b02263efc7f88a0113ea27ec896882f0f72328463e917b13fd328664d8c9906a232827f8c097006233e466d854902d63fc40c9872d106a43d4589912d160d3fc663e8cdd06aa328263ec353194131ee63d8c7d06ae31e27dfc5490226025c67c8cdb19e62f1c5e989e3225a20cc3958193035e2efc7bcc00b172d3b160058a3c99b7041466d85911d8a09bc88b4ec5a722164431c862727de0d3267ccf7927220a8467c8349032a3f5267ccf79020a336e6958c778c0234ba620c07100de28722c8c1050b224a4c9d785bf188116462a4854f0b22088c15081e88b2316447bc8fd88b2304142a485bf0a9e3eb42c882c51883182436793870b1e32c22c8cfad020a3de482081e305ce3eb431c85490b7e189c50e83d50c1a554c5da8fbf1751163e2df86090a66182a2c6ccb90aaa339a1b0c417072509d62a5854d075104162c48275020a16fc2c7427585460d842a4810517da25342a782a103d231dc87a8348820b1644151854b04ea2fcc2c483611882164487193910b1a16fc8b286071fe24f0407a8151020931de31c85490a96189c1778ec5062633e22c6cfad0a964544697427586c216449c8854b188244dc32485d121c618e42a4854f0c4e163463b850d19b646049498fad24b6088c17881e901fe0544125905921ee01ec6078d19225a48ac1ff8274a303336c65f85912302152c62090f499b7152c62090f506c216449c88cdb23030a841a44cdb839a152c31c85490c4e0bbc67c8ec51f7a4ffa63bc5910d9e16242df86070b16152c2a4854d1a5e3eb466685551a960f341c9900908c6355c1cf8b889883255c2c589628cdb19b45a8494f84a2304a2c8c5890b7e459430443618b1216fc2a583610c1245442c8494b94ca162c53045918b1216fc1b0858f8c1215248c04361a30e0d842c485bf0c0e34bc7d68ccd0aaa4f1c6a543618b1216fc8c3860704520a5489b85490a96252c4a78be917da163c2c8864127ba355c2b98cdb05f20a1c63b8ddf1882296c8b588350dca0c3c697927718be03e409e81330e361bbc0688360a30f15248b29181aaa62ea28b7c549129a43d28b2c54b22a3554c8a2cbaf0b162eca89bc5490a962fbc5fa858b17ed37d66fa8c94a2434f6464f51178b8e16fc9cf5103a1ea0d1a87fcccb04a2307a87ccbad09e943761678cc6a1b3353469f83ff18294356156873aa17333843508ceca0eb333468482cf18bd411e2a4854d2911410e0058bb485d3152c2a682e8a0834e1c65850239afa40065b08505172d3fc631c862705e615242a58d83199a342462f82cf1d893f66a078c9e9f5b15242a782691f53088c0f44f798b8e4e440cc828e9eeb18b431c83049ed714c489b4f57855a194411981d3227e44ac1684f33999215546a24f278b8a15242df854d079a33ee213839699cb041ca0645778cbe190c2c591870aed328667d8ce506ae3282785ce33018d3bbea6d88849dbb0f5450e4ed793fe2adc08e8bb29d8b2adc559858b156939de4ff89f50b1627ea72dcab9140204745da4e498b861822719c0a9174138961e990d49c0b02a40634e038bb250aa6feceb71f0a144c7c74ddda7620cca485c0a9121536ae27884f508e2495a401c7f51005367e79e86769a473a943508e9697c312049444bdf9d8a55025edcf831c0610c47bc4bd79bfa10dc7ba4bbb9f0e3dec2188e048f971f2c8ae44bf80c6) (ReplayFast.packedGroup 6 0x7541748cfd022633e466082cf0012051c0158d33272209d43778769062e0d4c651815319e606ea13acd3d21c635243018d4083ab00f401c8d3e80130ba467e8113042a08446738cf91981000e17493911a8635041748cfd028e044c01586390a96189c02190e304ea1da43888ef3000630cc01c86e90e7e0a3466082f3059e096c08f8c8301ee00240ea81d9103a304c1288ce7131a0c5c66d8d7c903b153c2a6803110390a366a18d411de600ac87182e919fa051c0018c3300721ba487482750e22010c08985c70a92153c2a6803519f23444164811f01ee001407d80271906022460980a10496406c1464d1185d2044c67c8ce7007233f40a3802b0a92153c0f6824b0535000e6a18d411de609d438890e300860ba467e8147005615242a790ff19ce000c660803519ca320c07d811f05920bdc9d781ed1a2233446a4824b04e63c4c60990e91fe1000e13a871121fe339c6a18d411de6438c02182e919fa051c01582cf04b6047c64180030012339437480310e7e304c12881d4a1ff0ba467e811319f2330412d819b19053bce06a80df1866066465142759a863bcc13a4d3f98660a1c66842759a86350487182e919fa051c01585bf0dde00fc01e80391a7e3344619827507960a1c30542758056350c6a090e305d233f40a386ef007e09d2871c3af076609d27f8c07f01b202826a1cd43194603cc85c87a49a870ba467e83531a650ba66a18ce705d23fc2868c5d326450ba617480f321a1352eaac8d109a87352c1744c699a8631a26a5c6051a95434697090b98a523512811c3d3098d3fc665183551a653ea66a28f758a56352a65bc0b908a606d2174ccb705d2360e2e38292996f0ba46688ef31f5232dc7ba8ca3028a33041038d829f533ea48584f7585d23362779cd4101c2035406d8ce71866304c6628d1085d332dc6a082e901c203546738287186532de1d78cb685d30ba417c8c69027a3bcc01586ef0e363452174c5490a9e3dd438d87051fe2339c1438c332ab602ec609842d0862496c69f8cc105d2084c6a44ff18a92083c66082f71f530b6c6884cb78a92152ca1d8cb69a87152c2a6849f0946350c5718d3e9eeb0be468a8c689e2700f410686e89de700f401d8cd105f231a26fac1f1061e3dd26c1c03d19824fe40de91769afb162c6a44d3d875e0edc13ac2751a7d33e631c86271f5a0bc49494cf399b635243388d430a62352a66dc6011a95331604380aa99430d5c651477f8efe41da615c0d101ba30aa63ec2df11710406019854f0a9a023c08080268b2316446524bdd97ba0f0c1e08d5897bb49c46b54aa78a9215349ce4591992e15cc658458d8d420d3229fc2dd271512e66c18d4b0aaa333222ac17502f241620e7d21f1e264c1a082c1050a7e073c55384550f4a252a22ac105039e2a9c2c684550a7e1e9425c85ff19e232c41aa8d3c8973152408281b112fa2a9c4f685bf0a9e182c16284b90b223bcc63e86a1224112e60828aa7068b0f5c8f08a1c839f11541a281050362253c2c684550a7e073c4f687a51b06180c9d2866c849f0f5c33641cf8b7e041431386a9036215242a5854d0a1a4c6c273839713ae220c4ff897d13c627ec4dc89f5110e193c1ef847f0bb60e0c81a915b2aaa330499187e3077e12e404e824f039e51fc883458d88aa04142df854b0a9a189c2c686cd0d522a9c5ee860308d211d429083a71afa4f346b54bdd820a163455385bf0c4e1b342a6854926360e5c29f81b101661aac303822b0cda0f5c650927717b34b349c84aa78d9a16fc313894b27a218322c8c94b0b2204122c6c53f0f4a16344a58105154e3c2a4a5c5bf0c121834679822d1db9163622a858d0c0a180c6c1458d88aa04142df858d19b619b61158a1c8b1b14fc22a87a50b7e0d1430383d721c50d1608286010689115629f8105036215242a5858d129e39dc5ec8bdd0cda1e9422a81af278e37d2336c1050362252c2a585491cee1534313931b228a52441cb866d0706027c6094bdd820a189c2c68bd90362252c2a585491cee15345f48bdd263611a423a94910cda0e9c5bf809f073e30525eec58d17b218142a585491cee14fc3d2938d08a92f662a585491cee04142c4853f0b7e181c36687a5154e11524a5c5490a96252c52d44558a92152c22a466d8a92152c3368b46929f15242a78fa88b1b152c08285890b7e1824366858d129e14fc2a48e770f4a2a9e0d78aa6929f031c2c58bdc8f4b4b849c9458d820a16242df860b0a7e06c43d2858d129e1064059494f8a7e1e942c68549020a16242df86090d9a2f6430581b10166043c23190ad16fe2f1c27d8d728f4b152408281b10c5a18e42a781e9203608941824591a7423f622c6c5bf0b120414304858d197e1a84664458d8362152452d858d181e1a8460d458d84a242e229fc105036214fc2a485bf0a9601c403780650b4a1644662860b01de11dc239846d0b1a2fa452d8bd9168e2dfc2ed85f307b643d4583868504661ffc3d288068b1b15242a680710726153c0d8806f03d2152c4a5866d0b1a253c602809f1ced253e2aa894e998b01c42a5854900de16942a78105036207a42e285bf01da03d43038cf9274e4da43368f330d4233142aa8d10998b331460283ff198133e6038854b0a9201bc2d285bf01ea181c078810519f22a9e5538c9e99f3152408280710a96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3054a208c1c88af030c0c581b483e720b4061814d061e000c55380370a9215349d3839700c601d420e93ed06c21ba402d90e90f12115c6a68c1719363284643818b03e630dc2508ce518d9326e0c3945c86c300ac016802906c22ff2416cc9505f220b264bc0cd188a4fb4043946a98c3000c9fd80aa8203000c0558c970202030c6308aa717ba15242a68397116a0ff420e8c151832305c01f851501be326c9668bfd0056436a64dcc15183212845ff4c978c5a18e464b82170432084c66e8cbb280a33e264bcd07042a08446788ccb17b233e2080cc8f000602ac5538bdd020235ac6af8d070186035c01480030a9215341cb88b507fa355401f8ce70f5e117a080c00301562a9c0808d01191e030c06b802918c22f7466d8cff25921ebc2a4854d072e0ff422f4101991e030c06b802918c2000c0558aa717ba15242a68c97193631549d38397116a01d41fe8d4f25664b2464486f9030e040264dc0c301ae00a400185491936061c45a8aa70a9215349d3839700ea0ff465090db007e20b49668c509943314c9598c86993719c40638003154e030c2a485bf0a96153464d4c97991e030c630800301562a9c5ee85490b7e152c2a6818b19b6325c33880c719370e5c27589f713e227f430386cb020a0d4c37e4c979a9e0864061818b01ae00a4001803f25921be401486e90e1a15242a7854d274e0e5c03b83fd01463f14002824b023e07a486e4c8f8186000c0558aa71ad1302e66d80028157000c9e380aa980708b48514101814607cc03f8c39020232224e8d3e118ce330c25082f918c50d8660293e1181502ae00185490a9a16fc05585c519f502ae061800306c202ac06f8d5a8157300c0558d74825f27441cf89ba8157152400180ab116a354401f8c59005635941b08d5b025e030c4f293b3191e4bdc9648ed3041a341417c8cd6825f000c0558549116a030c0978c8b030a3162097c81d18f102ae64b812f01560b7469046ef80861bba055cc9b1806000c1b086390a9216fc2a786270c16496c17780ab0036328264dc12f192f32bc0014c0981ba035c6044c95807e00f46694c79991e3542630c14d0296340a622c0df27ed30965cd858b1731163e0548a9281ef35aca088d548187000c07b8c03018632bc07281bb0b1e0a1c66c40c38006030c69980f7187614ac6524c03a08e000a07bc0c3000615242a68c2529124f1c69e854d194e03dc06d8c030a924f9c6554591869e1b2207bcd3f050e03dc64b803d1962329c1e08c95042600b462286eb0e96325c65882130a9222d42c8926e988b4e14654814327c903de6588ca7078231146a08c0301b634f407b81470292326c8788ca881ef34fc64a8287192e00f46588213005a00dc2a4854d0dd243a407b8c791a86522a07bc287192e01042a7854d011e33940138c6101ee4bfa6a1c3fd072d3506a29841d195534fe9e38d3d1f5a327a69ec5bf0c1534ce00193850a9222d46ab8d6f093635fa688c54f0a9a010404380270c6e18e40cc8197022133ce2df866d0c19320e2df86068187000c2a580c3085a40bc9d383cd1905329696d93a6872710b4281909c8187030c1c98003278e15242a68003291202d42e28cdb089235542a4854b19490e4e06180b5000617142a4854b07360e4c82393c70892357c652c9c3194a2702383c74b0e0d339e1da8eba87270e6c06180b50b8a11442248393000615242a694890a96270c2a489c1196232962c589c4872717141cd80b508a211240618003194a0e4c9c28d73093635921c9c0eb0c5a171431b85490a9a334420e8393016606c44e392db0a56138c36089bd020a2f844e24ca58186000c1cd85c5016a114422485490a9a0e5c9c289bb07fa329425889c4994b4a9460c4c8f9aca128463840c38186000c652938519b6323c9668c6a991f000c66d8c8f19e6339a67ec05f037533ce001938519e6062460c849b183933ce001938518b6126c62a4ce7982a06246284cdb8a9222d2647cc8500064e14644849b191d329605a80030b8a152c1b08ca5089640ba652c0c3194932be03a93a6994b000c1b08ca50a921534657938527ce322c66d83fd18d1336e6738d4d1a9e336c7d58eda99cf356c23587090f123b6c6b24cdb81aa49d2657c5490a9a4f9c6b94ca586c2152c216902f19050d862a4854d079a0d82061cca5195e207400185c5016a0224061844b0a96000c817938518d532be0018caf1e4e4e9a409c52f10253306280909c995f02d400185c5154e112c6574c83990635742188d52995f000c9c2854b205e31ce0ca8c6b98e632bc24d849f18d532be6a784a318dd329605a80030b8a152c6578cc1089640bc6529385093632a2668c5490a9a022420e91dd28d520760218107103933065538caa994714cc6bc4ca1a74e01d40944c83886a10dc6a64c698a9a000c2a48396989f4d540b94c33808247da609c27b06991c4620c84f68ddf03fc82c42e985923ef2146c419202d09d69f4900683ab05646ec410180820402004c15d2045000e6a38c6900064b34627400385d233f40ea8ce719423ea40018c1301d61e92001c2e90012000c0c48c830316328c316863923d90756004800303aa304c0c58ca31a8a03c47ba87a483ab0ba467e803101da09d46fa8cd1008a08740ea93911de6054c6a0807921724b6a13ac0090006352c9e441d581da) (ReplayFast.packedGroup 6 0x1c6a399c73304fe0c8403c850b11dd1cce13f832100f23e4c48c434b8c9e456a13fc32100f200c401b8f9304fe0d2c782877f0e66241449884ff035a24f2399c031006e3c14280850b11e206b447a434b91d21404283850b11b62364a5f88d6864b468c90f427f864201e40099443288a09fc399832507e646745b9432580260e9499583fd1f261e144828957073e18ec00991190bba501c19284c312c618ac258886b06963ce23c2c63b07fa004c01a80370a1623ec48085f122321774a038891064a15ac47f88a70b122e8c7dd47339f261ccc3bf89310a1623c23bfc5070a0a2412399cf930efe24c427c873312791dfe2808507123e1cce8ce80cb00260ea4891427f864201e40098f930e660ea43bf878504fe032c28085072246247a3c2c32100f21ccc00983a922d209fe7c9832100f21ccc3bf850b11ee0e0c47d803704fe126c26188ff0b4a162c7b4427f84fe23fa3bfc013075200c401b8957129a0e0c3bf893122d224141cf8dbf1f7e027c442477f8a0a13e4482893d0196448a399c013258a3e5c101932b169e032c843871b8c060a422bdc57b1fe51c161c18fb28c771954a97458d81320ae450f4359847217b49c743219f260104023858d0642241c377844e8643011c7cb8f930b1a256c2a180450082010c2f98291060606949b08295061e06a427f8505128224cc0be88d50d0a1bbc48d847d0c76431426d88ed09ce25b42eb864b0d2620c441788352946392c372832106b118ee02280430c7618bc18646ef808a01042e582928b1b011c7cb80450082010c2c68291034a4d8414a81a90a1623f428388f302fa230c1a7877e8b1b011c02280411bc60a4a22bc175058e3f42171d25101320b8a221ce0513990df64d1837d133a3e4c4d38501013225fc4cc865d062651f440c8f9d0f6242bc8c591f10d910df64d1837d0cba02644bf83130c5618a422189a5133212c4a3e88191f3a1ec482a8997220a266c283909f215e04c474786c88887268c04c897f0626485c4cc43c7948e54f21bec999134e002caa143618ba64d62132c4f7236e13c2069cced01a630ea130c0311a2107ce29281ba823f000c1bb904081ef0674055c0310a9e153461940498a6614a46bc400d81ae034407b93ed17f600345ff811f182a128c60e400d81ae03dc05593ed0c06307c0688bfb050e301c08f8c150ae601240208ce50019012600185490a9600d44a185551809003600680330dde03dc06b80d1018a2fea006c0d701ee300405580d117f60a1c60393ed0c06307c08f8c150ae6010400185490a96303c7d68c050aaa00344a193ea801b03dc06b80ab01a22fec1438c07180a06f400193ed0c06307c5fe80fb030a047c60a8365009200bc03d800d0db21e1439292f902e6141460e40f78156037c07b8c45198a346207bc54f0156152492d80d10006180c07b8c3f184e15549ee8c3504ca07cc61c836106fa0be461682610ce20e7c5bd437d987230d42508c2286c303dc6c14261987230fc2a4854b185a19c45f241f381a203dc9ee8c35000602ac3018c3f0a9e152492d8c270aaa00c4066854b07a60d841308c290ae625140f9436187a6099400180d101ee4f7461a83650156180c61f854f0a92496c613855500620334316854b0086055c03c821d185215cc5bc82bd0f1e53cc1fe912514c630f42858104857b06f4029942484cb03dc9ee85c5089d098602281f3a1a64e4208fc443020103de07b862d103a02ac31c8287061904062a5854d078d03de0438041006241640d480c382720682055c0dd01be30ac6048ce9010e0af467640a781f640aa001c003270a000c2a4854d291215242a780a7040a02ac6b5811f042e33ac92d82608157000c05585490a9a4f9c05381f3041a03dc080800301562a9c061836119aa1454132436181ee029c0f982130202081410b837d00a60be41b0437d8b8e15242df854f197231ec8584361850e09846238c0518c6309caad82a79f963452130c5490a9e07a47d6826084cb015c02982050a92153c6248c0718ce062c85881e90592092c13241f381ee029c080800301562a9c06193df18ba07cc85882db1a55099695a826483e7014c061800318ce332c10782f919e231d41438d15187e1c6c15387051922556c6688c1e81ef029c08080030a924f8445a8c6705f2047c07b821313a1047e6b58213198d029e080800301562a9c5ee80c30a9215340f98d59014e4f9c0ad8c19256632241be92cd18dd029e0f98c0b1a9e029c061800301562a9c6ac80df1ad615242a689e518aa00ac9648733072e107422b8c18814f000c2a488b502020c3c630836103e63064061800301562a9c6ac80df17ba20b463483fd274e029c644837d193631bc37c86ed259a2792053c00301562a9c5ee81f318c23064080830f06c220b463483fd018606a49d18d5901be01d495989e527aa1ba40c590e90e1a028c05380050496047c164858d27b107ce64780030a9215346a1800301562a9c0618c970156000c5538bdd0202302c0f9882d018605341878c37190e0d8460b86e900b643a43c48c9b18b631449f88c8498b72a9c62d815b08be328262dcc53085e316a60bc82d01860534187836100b61e2460b4c87a7f6000a61bc0ab00062a9c5ee8101181620b4061814d0a921534015805b0dda1e24399845727ce305e0018aa7182e)) (q (ReplayFast.packedGroup 6 0x1a1c019891311c2227424b823926da06c438d892906824c0c43a88cd08fe22cc47f816b069e0ab428488a08067003c0088013006604640348067063a07ec32e8313035a1c6c44780111126004c0fd8031006e125c44a8f05112214241698f250d9a38120d6c0130c7600440198119035a446444641ad83f6122c1ac890e823344644454033802618ec008800f0b1a0cf41a0888d1126223c3c288968027227c008c1fb0022257c48b824b0026233c2458795116d004e0fd801112be245c0338065006e01a40358243023222dc15d827f05be0c3c009803306423dc2009c1fb001e238c35980370d9e44a40d685e11b5624ac1ec801286431234190403392be245c033803300d6130c2588e3c86431974322848f0cee206446894d312550466008824b05923ffa008c00f06420044034806702320b2418e81d3006a1dfc1898ebe8eff00d41898ec30d423b02008c11903a600cc01a8913002221d408e8e16823307ec033806500d201ac08c891311c222cc2c6833d10ea23341a78497125205ac3f7877520da09fc90344978bd600c401b8496823304642c688a50efe3e9c451477f83f61974033806500d201ac1a7827f0d7620ec3b787ef02ce3f0c456816b1095046632181fb0cba019c032806900d61dfc452833d11760d3c13f82b90d760b7c41e830f0f7219d48bd81188eff019c032806900d62184433885310961dfc263890b03763cf40d793431d65214e19e80990c8607ec32e806700ca00c401b806900d609fc15c885305be0c3c33b8f052636206445f890b1f3a230a433c8a9067a2312430c24b22be0d643c2c2b905be0c3c0fd834f0f09214e79e84eb11b51e16034806700ca01ac13f864303f6197435d883d0f7219dc79e877f89d644a2190c63b001e07ec033806500d201ac487894711ba191432e877f115e163419e886d119609fc15c834f05be1aec187883d1076210c3dc876f0dca19dc3f7835d06b63cf40c284eb06411dfe31d894703f6243c03380690592122c189831d11963e9c31d8033006200d401b886d023a361c7088e2304a21a8470c8605083d125e1f684e9085104662c492c511bd00464898033006a0044709400f8efe003c489863b121e04647e9835911890b3632181fb0cba0b321acc64303f61974034806700ca01ac13f8733069e1aec41e87b9059b19d48bd85890f090466430863b121e174c034806700ca01ac13f81fb12120f7c08c88c51f4e3f5419f833d02ce224c4548a3b231e027c0e987510b6a096208cc90910c20f7c0b584cf0fa21f543aa872d217644646d68892801f01a4033806500d609fc31d81fb0d02046400783590cba1914166806900ce0194035827f023207ec00783590c76125c45689251ffa446444a449780d2019c032806b04fe18ec7f087cf0f66125c4578557823a101224bc06900ce0194035827f1fc21f3c3d987d1221a19141c185d322e2155c2ac8589023a4b1445842cd80ce0194034806b10da219c4258541070611fc7f08b010f9e1ecc40882cd092d0d6631d8947116624a4327838308fe3f843e787b3092e004608e8874801f16341a0833d0022003c0c1863b00ce0194034806b06b2214c4938897119611fc1ef816b04660d3c7c84853806600c401b83831ce61a840198031006e38dc6e281891ce90d6643388530b0e3f8208cc8e900d2019c032806b04fe18ec019803709ce131c4768119128e21d44598383023a38d208cc63b006600c401b8f3d11de046471e8e311b1e1a841c1809f06b2225a08cc63b006e047408c88ae91df18ec01b886d02330e0c08c48ed80ce01ac27384c7006600dc2c686a1232523a6034806700ca01ac13f806700d6130c46d8f88913f446444f48db806600dc71f887d891e3db23bfc87d22321dfc44f487d80ce01ac4af891707fa00c443e84c71e7a13dc6e5487d80d2019c032806b04fe245c0198031006e21f46c9848f1b8521f6034806700ca01ac13f887d0062374243ec0311b9a00c42918dd68eff027c43e4013890207ec283801300d63f540b384d320da210482a877f120123664a9889b1162235e0e9954a91ab3ec47e0823691a7090c52e4891a2322242461c503046d15b62ee856c9173150487948b5835e42fcaa748a7900a0d0a450cde10999221670794f11cbd184e0b590b6864300cc01880351b22094470a41fb80ce0194034806b06423e4c48c896304fe07ec45a82c9114e0c3c309921712d1184e007840d110a2284461953b1172184c47448c3910a258c48c806700ca01ac49e84c71e7a06ecaaf48b9881a228444288d300620044007953b09ce23a44988183013e05ac6cd48b583f601a4033806500d63e4c13f896311720c741898f24914f22e415c8c7c83f73e4c48c800b1f26258c48c8067006a01ac2638f3d0d9e3efc31d894d03f61a842c68ec703a622e20fdc9631e7a24f40338065110a06ec0fd482d873e40ea3cac3490b191e1696289108e670c3c18988a905720b7a190cf9306411c6e19f835886433e9c15f896312320c8419d833d05be22844b4830f241248f2190c9631232019c019806900d622e418e8eef0626130c710427f9f260c8403c827f12321ccc13f832100f21c6c2838908851f032c14782910b96080c5b9477f819611a489190870f2a0ea22bbc5f10aed1c6e0658013082245a41d492c50406) (q (ReplayFast.packedGroup 6 0x19a309c11d0c2522663b7906502d6486426685bb11c5218642086e31fbd11860d791cc835b24c45098f9314b6295c32e81ad14b2190430c834f02f628dc1558bc524fe17c449541ad94ae24c450989791f26296c44c834f123e292c51b84b123ea122c5208a0909ce236c04c942d003a24f42858a2d08c217ac5108397016206b4a0b8f6288c3139ca1686a908c2218451080b1282e06b249ec4e71ec1247e4bc81af1f26296c4988a13069e247a498c93114ae19043238a591cba2822498c93114ad098e332826292633e4c52d893114b222644ac88bb148124c67c98a5b1f4e0cf450483131faa059c0be8a4114762064a3e8a36925750e452a49298c962842493c4690a79249646887b4905714744158696923f473451b491b8d9a4d4a0e7c2ad039d0b1e1638175066524663228d9e922f11fc1ef838324722c0448987eb0a1e1e8420049138706456491c49118f6648ba487c5d7262e4572485cb731213172c45481ff2571241e2f8883891730ab445c49058b3a159a122c203048924061a7904d1f6e48da46ad2851562194c5d2471b8a06235233bc0df0cee19cc38d91c68fe71fcc08e8e1c91ff1a5c34a85a70c221b9a47ec4fd11ee1aec35e906d244923ee15c82ee8583033c780888c848b49cc1d180cb0526091412082c1004e04e474748f789fa21044f348f582d61fba194c61f06511b6e1ef934922a5167e34385df0b9911b623693ba83fb07f42cf94b8851f4b147cb820307460a3c0658b4f0c06112a081c03d0db6040a478c5f1200920e61a7904d10761dbc36f86950c2a20e246ec02d00562372477c589269523b60db81b900f123a6405905d20a9042608487b491c7187c196417982f2009a470c2d52256096246fc9ef0d2d23763d987611cc2187c16a44398cce0e7c2f9850507c612043d38438801f003c7124455801e115225dc00f0975236e0078b4891b3003c99748cf801e47fa160c00f058123360078fea896f003c25b48cb801e5212462c00f207922fe00790f49177003c84b48b7801e426a459c00f21ed15f6007857c82ff003c0bf48b1801e434a3c6c00f0f1922be00790fa915b003c82f48a9801e41e21f7c00f07dd205e0078816843f003c10f48a5801e4032013c00f004d01e600780789147258482e853a914317d433284ff0d6e3f04ab7489f801e0f4c85e489d828204ca2d4c67f0b51226e3418b0a8c27194430944d58a0a13522c2c66b0b090b5e28682d6912f193484c48958c962c12053c185014d18d631a82e2912719148f745598c9e1562448c5d32aa9223e2e9920487eb174ca4c409587ea0252081c20702050fae2a683ea911b033caad42ef81320bba17ac09905e90bc604c82f09117193c853487581323f3a436c5e12a7d219e2f090de90c31394a6748539e7a5442425c651216d15a62e085688503177414048359d0e3a22408c68b28291fb6017918c8f2b003c1eb822b21cd1e1697e85131e011dfe3ba85818b02452a3bac099284d1d961358de686b30ffc1ac47578dbe1dbc156876523e50e2e19f838a8c4b199431247338ca6493238dc14d029619da31dcfe1264e40d2179c09905e516f60018c1107fe34d22d6c00f206242322c6c00f1589158629186ce814f034405342d98c7a0b6495b8561040250ea2b5c02901b61baa268c3b9005e037c0a586e8892f035c06f8dc8891b0e7c94144898196443a1b7d36328a50d6606b8c9a85c7057417143259752074c32885d5055a08cc192921f22aa1f8c3f68fe90eae0cb412c818913ad0c965d48589258a45120e7c65104660c9488e8351039d0c8600790c085bf38b40c58db68047007c01181828193032475483511d2903261ab8f1a812b0914064809485a73c34a488dd4859b1dd485d906d106a13442d6869684ff0dbc16141fb801e010c88041ad9eb236ec1ff8f5482331204268406b8d5217b41a140698ca2482a033c6830b7901962349334806f062473240358cca140435b4033848648b2018c4fd0b0e5302009c5db2151004614a9048801f003c0198011006a20bc3dc87330599003e01981fb001e00440338065006200dc034806b04fe00d477b88291f3a08dc0098589258a23ec78282e511bd004e0fd800f002201a4033806500d609fc32e8035105e1ee4418910d0066190477b85410026092c34786811d0a19d4339830f09122044155943905be236201ac00f00261764a1580108067004c0fd800f0022190432e806700ca01a4035916b105e20a43dc8f9d04fe42bc9188237069e00cc2c48675062604642ee80348233232c4a188d311ed00d601a8037233a4b944584033806a00dc96289430bba15aa009d11903f6003c00886410cba019c0328035006e01a403580130066225c2b592e50b121674445889b062619d440c827f267500ce88c803303f6003c008865d00ce0194034806b04fe2e9c8dd888d1fa62252009d1190066003c00885dd0bc2004c44783670b12162c962889a806744644494013a232225a008c00f1226192c0fd806700ca01a40359119113a45ac4148f9d1fd209fc00882430bf22332008c1fb001e244c3259119113a45ac4148f9d210a176485789510a9600444708fe11252004c47f8eed0bba251ca1b8b02802717d4a1494d3119900463258031006e3c1480788ff160a24a2007c1fb006200d400780110026) (ReplayFast.packedGroup 6 0x247c34980bf23662e34417847b0662281a67fc6410cd646741019183298a091467d88291f3a41545ab4cfba25a1a4c2ec81ac8933162c678849899f338145cf4cf1893619ca675d30311c52a1633f864b08fa479490d4a078a162d5c5428a0716e133a62228f9499cf190499f923e99cb233c0ff848896ef194c5bb4cdda7ea327a66dc2a12879305e7168c171d45336689c8e8c8fe70ab43f992368d7b0d3c9c486bc8d2f19943738a3b0b4e20a434b44df869e137a66ac213220d25464a88e82915f18dc31688ae99a7238c7a84c37a5223d2c61b8db299a30694243c19b090d22be31c88af1759332e5859086986f267404f8c36998f3c241a88f208b8317043034cc591c63d2a212c00306ee1092661c639129e0bd2660c4b3154132c62598ae4952f12bc2598a96926333044988cb0998324c47594cbb8b46168403c4cb9879a338a357c5df0d5d32de2319457273532c675c850f1d5932be25984af16552a662578a98927724ec77a4ba19742141c5c64ca996de2cfa652c2ad0811328625989d29937214c5c94c97aaba07a20e3d37b038e4ae2648c0ef2559323e2578a9a9913026495e4c87895e2ed2642d02126f12a9e553872e914322844e246758cba12d4a7a46178cba4c2c33a40898c2e022496b4c7da0fa076c6e04b77855a2dda45cc68511710066257801895672acc5478a7f16122a6a63ac4b3095e2eca5fdc68b07e62fec99648378bb220da120c241201d11ce2398c750a22144c7be44739d5e3ad42878eaa88df11cc237807898f701d4a934c759f0614547c44c6f9e8a3a742888f4a98d31b3c7c7444b9d6e3e2c2888f8e811b4afc0589017011a112a5eec5032396230a185c30b0c1920d641a8bdd1d21319e2df8cf30c0d318e32e834f055a4d1c7d04c6182c642aa5eec83517ba3b7a62ecf6506a23c9262dc041008e113262ac47f1fc92f0615182a500f10a7614e83489057175c229882a966b146c0d789ca9203059c48040c181824842404cb3507062f0224ac5e109291a568338695105242147ce880898a3114c9294c4991a21f6247ec899069e20ec47e419da57e0672623c4f1084d28de1d98a36806f00dc70f4c45818e02a4592478581061e1260ccc191c3d30fe28981b48f0b037c3c248dd8ca6237261ec20724dd108e09e842297af03ac5eb41e18bbe07822cfc54b0b3d30e61038ee6982b14ac1bf46358c5e18d22d6c95f0b592bde0688cb6916b13e445a44b78d1612da133d2bf04ce11024e8c62713a1067e966819e93db1a5c3258af68193032460a8efa93b3171422544558d1a4802197c68d065e115431e49bf937e27644e484fd1379276627d850313c526fe4f689bf0a12276261bc9cd12f2294a5d2cba51dc23c641aa8e92986730cc283850b137930ce4f18505139130b6a3285070a162da25a0cb05088d26765a0850716610a7e0a28120853b0a7c14e8078928f26744a389ec933b251c4ce4c2b9c523a740c28e6a985339fc71f81851d69309e6e88e7f030e3ad2603c18b1b8d2f5e9db92fa886f10dc7b94bbb980e3a3252eca5d17ae2eea611c349068e09cc1794c1f81aa03846f240d981b2036c78142df85be3a8a035c06b068d10de21b8dfa983b3a0472081891ba930660c58da6982f061473745a98c9616a260ace8d06a63b8a608c1891b6d30166028e9c981709bca484bbf92aa3c42442cbbf1109302619a8348980f387c0c28e64815f02240574c059b66061c7354c01a0f60d22210c5bf0b8a10825ffc5bf0b8a10a254ed371058e2a725fec2b905e10c169bd919f06092fee11d88da97cb01c403684c297bb0d5478b4bbfa26a382c0c38d908cfb0f241d5467b8cf6184433e4ba785720bca5d2cba506a20d5c7534ba59df20d4c7454ba38a82150c5f44b4991521122582c5c122ad22ae015802f0052362a0e4c8ab03922c12585c44d07e20ea2582c54f0c792c0e39f81d89283011410e8078926324c44a04ac59cca369c1ac8efc8def0f3407786f69563011c1e28078927b094449e46f7a8861bda268c70d09a10cde2f08336955f17b4a3a827a928f140427c89e2928b251c4a244c58792055c2624aa78e2a3452212c5bf0b8a109254ed1e9004d298e7c28dd507fe3dba52ecbbb086a10bc6fc4a5b8422085475e4037806e369a52cc48122e6553a52bc8611185295645f908e9497194c9194a478132152c33592bc8b1b0fbc828415f82be03cc2c643218c720c82520d207206e48f2007c041001d071e0e381e6946f10c42359301074128b620e92ac8ac703bc1e6946087a3071402283d10ac6406c12e83ef287d02fe33f80be8c4b0ab43268624944302648e948ff91a220a447f4a1f870606b235fc5870d7d0d76865835d027e05342534a1383a644fc88a92389423139c26e4a0982d60cb43bb87f893df141c7f049e79d4a38bc0c28e7093a316fc35449cd8d6625e42838a3e933b141c4ec49798a0213e4524496989f22bd24b1cdd11cfe062471f495f80860114181495ba6c2069c0d080e500f1255e3ec851a92a70114110807892a3390c0c28eb8929b0104023844e928f14042838a9c928b2abc27c8aa49287193c3298ab292834b8c7c347e980d21fa47d9493d8aaa06b2192ca9b147a0c9457449318a2614447c0492b8b86435a48fc16b2419238e87e8cc105ae2efa033c2330bb6)))) (q (q (ReplayFast.packedGroup 6 0x198415c8331179a17cc2a1913d1676175c1ed922710621fd43eb929d022a13d41178a49123e35ec2f444d98cc22a941a382ad1a5a2a145cb421389b205ac30c834f059a203481b821289b3030c37386650c4a2a0c5b482b90662241c5b341df95ea2b6c34b8b10821b2b3c9458af0818704340618b13161e2b642858ae720aa20f43e2890307360e7c7cb86c88187024c08680c316a62e2c082868b176a002c5fb81df0962299c1a48233013e094c5f785dd233a547c5fa8db1073e19f46d742538706222c3dd889281870434049868b04a6142c06181df06920d3c79741df84720a849168a2a8187142c345834f1e5e34ec1a4834704720a840ef93372282236c486852b09b2030a129cb87069e2d7c258825306923cb479585231e61094e11c82a1298a094c91681f116fa15dc5c144d38bc60a846ef860d0b1211448684203873e240a086c203012604345748acb0c96175c349882f0f661ee4588866109623e841728a7110722c1a086c0930219094e2ee8252821b19944e685d709a617d408649cd958e4a2c55d4691aac24152269c5d715ae2b3425882e508fa41cc4f68ad3105e04742ee87b30f72502453443eb8cba134a129d495054253ea101c68b01260fac082867f139a192c50d85d70d2620c441787b30016080c51583490d221774a8f8a3507b6094c25884051e92044c7a7852505bd094e532825317e528d632585d70d2620cc39588291fd220bc3d988310eaa2e245188405182236b2348c79f221a28d41ed86910706004c4498a64946b2e245c2917116fd28ae2f182a117d651a4a4a834684074b149958203233a162400f94c506ce02c41a4952b0359286e5a88661096248fcaa9882f0f661ee42028ff328fa3e840898589061e29fc6ef8aaa939b2ecc5b08b2f0cc219042eb869310621fd44e68baf0a8617cc4b0929d03e2531451e49cd8406467419894c505720c92348c7f517462fa42f98961253a07c4a6281ac87d70fac049c68b01250fae33284d307d5157ea4a8a1a87d72734913882f0f721ecc2eb86650abe192c1f5857b05ca10142c4811d258a0d3c3488a8910722de23efc5dd21250fae345834f0c4a1a4454583eb1701157e5ae834f0c82157c34882ab0fbd27363328b15163a0d3c7fb8bc5055617c41988b1a933b08dc822923e90731774a044329855a0ca2373c66509a51a5eaa7906d106648fa2dac6411765121e0ff828b090e0a4a269c5f5107110262858f64821b142c08691b30c962b921f5ca4709064caa1c9c829210a20bc33f848128e50cae240816b0a0a33e41764329823a4072008cf930021094e11994fe8323453c0c84213865253920c8c16b23c61a4c414908502d6133c26685bb0c3e1022008c44300223c2a05fc8bf17ce1bbc46c408b87c640fcaa74011811602fc72e8191002202fc04582bb0d1a094c8de88bf04860fac5f38fd10e3a0f640b382130656134c5de432b8bb21a5c5b185f5021a031a129c1910022452447141918116161405f4011817e022c72e808b017e161415d91bd1fa2059c0c88213065616d42f885f504a628ec34b8751167e00445ba425396c6234c5dc421394a21a5c51f4191897a022c05f858509e646f415d8fd12522059c81488e3072627344ce904901961f9404f8295106220cc6e58d851baa1d5439580390c0a18041298f9b0322301c6e9802d04264a3a05fc08b0d1a02fc5158e3b117e090c1f58be70e3a0f6437788e311b2059c37384d38902134c836884120aa42bc9958b70945702fc2ef808b0d1a28d461b88bf2a3e177c6838b310bbe22fc84783d9231e17c42fa8a2b0bbe22fc84786ef08ae090c3468ce51a222c62515ca2b11a62932598c5df1a0e28fc5988d11813e375c6e886a11b69341e45f908f0dde115c121868d19ca238a61bc08b241e02fa123c8bf08ae091c84741e1839a078205fc08b017e0d3461b8d03917e115c5f3937119f71bbc1f74c37817e022c67d834d09e630dc2604cfb869a4cca185c83b20ca41ac26940bf817e022c2f1823d0d1a22fc22b82a1266e53148a083ef038a09ec367830a817f02fc04584f32892238c6344247848e2432255c13109550cae33286b7065620ec5de86df0fc932a645f8243201d2e8619e933295270fa452a4011802252da486c3f907ee243251acfd301152436377802691470cfc26046e79c0a2e322c2c2bb10d512de7a48e53093e3d42195c5070dce32a205fc32301172a4c785808b1c0a2e345d086be81173c2c05f85df011613a41f68e05121a0d3c4028825146a2d5c119905510761dbc1958167096d022e05f85df097a16140638e05121a022c5928a35069e027c11989eb19f62d5c8b48411048a02341cd94630bfe2e6c6dc926122c649aa2c2c0bf0d0e06c499b83f31c0a16145ab8b9b298a0d3c0f888a296ef11f45bb4d018b1223a267fc39b088d33ee6f98dbc8183177c15090cd28d2030406586a1287a4a7c6ef47f9890216e43fc4a0982d628242da920c99f30ab432385b98d0a16e2176c16b05d92b7e24094a4817f02fc549ce0515bd1266332912d0ba220c441791b30fea1ee424c40bf817e33e2503c1f112c102fe78580c71c0a198432080bf05720cc45cd808b0be20ada48fcbeb03590cc6320919d040650e4a62881b0dbe33ea05fc0c70c8219847028cff15262e6c04585430be2) (ReplayFast.packedGroup 6 0x2ce41ed8b6b0d1a0cac5e5839f12c210f40f880b5221d0c2e011822f05760044185800b10d62e5a185c023045e0044185837906e1072e15d8fd1204a115c12188bf17ce232c1f781cb05b6121a1bcd05510761b7c90d83790fca28ca1e3c7e5247e29121bcd3650fca48fc9138a2286e30aec04c8fd314522da47018641105e1ecc3dc83710be212645b287df16a90dc6332943916cd0c2e11782eda37a008a117c22f069a3e9c011422f8022008c1769043045e08f426490ed06160dc4546430b845e1324876837907c608f4240830b20a90de61178b87062608f482b816714762064a3e8b5e86e3120482a83e306150bb60088023045e0bb40058a9b23ce20a4842954f06610bb60088023045e1a541768be115150bb60088023045e19344ac422f845e3ffa158c83b0dbe479a117c23d045e534c5518bd316d6415441e87b9179e0c4ca3e8b94845f08bc157c8cb298908be11e905706463de41178323219a514c0cb84f5272a142c898422f86462a0c58b9227105e1ecc1178b68852712c462a422f8aae2d52101cb17013e28a20eecab70c9a2fda08ac6cd0021024e14786c88047024c01181150021069e1a19052822b11a42ef86cd2222032c1478115210d040e7fe8bc68127008c00892c70126008c008810315b62ba436681a715ea141489387cf0f661f1458884051126240c08e8377073e29c436480992a7624145659195160d069e57484e7285a4ef426e80bd23120e5c565817701322c1c096877114e1064e284862120da210411b41698caa488c2b641038022008c049810302d2497c2838681118222f456b86cd0c8a12c40d384eb2a764624534886d023a025c62a840509aa0f9c1f287b50f7e0abc15886d50f621cb438b8c8d032604fc09941a78bbe141c23f8abb126e4324569822f0f9d05a6081925f1599040e08186650d0e142c0d385df0d9a05a40d5c4eb20a646244e883c710d905a623e850b02d22bc455f86450962415441e87b30f7212443398377070616248b18aec834f2b740b4c6cd09ce3e3a081cacd159e1b34273942d09ba4ef405e9189072e05dc55d809915a604b43b88a688127008c00892c700461a1c00880930356069c366840d2a76077414981030656521c3ea90bb0e5a1f3c3e287d10eaa05ac28281691b5a29941018a6082d32d441018b4c820711f416486850d0e24bca918b3b17a2198411983db0bb619141958bcd0a8617cca7f8a6f0ffe1d3c39487730f761d443f882b3056a224c6d68fb512c20de40b4810285271a148008b97147a2cbc17683e3065608cc2ed87d129fe2eba0eecb6d14622c840b5896515bd069e04981ab0cca07740d3847d09be1b3420685f501320d3c29d883f107a20ec3d987b90ede5414149929d148a177c4499093143d0a4e1a7853b107a1ee43e287b30d9a54ec23e850b01321a1c59b85df0c8a12c44818491073e0cac8498808834f142c2fa82c90d9a54ec1a7853b107e20ec832876f05da54140d3929d1645077604c85df0d9a4c6c2068df3069e47d45148fd7162d06ae049809909ce02f62ef86cd0d51024e04980bd00ce0a4c0d5816b290e14143e787d50ec21f1439690bb0fe62adc481839b073e3e5c55a41ab954a06ac5e840bd812619941b880bd08fa102426f81dc88132a0c1a786cd081102f65408a910bea02f21b8c093055a113432984ab09b219941a783710a7513662458b6889ab12c480e8c5724a2358a255c66502d61fe2226c2ad089a1b34504850b0bea2e4c1a783130c8e2c3430b950f146511365048b5483bb1f4c541409389ce50b42ef86cd01261abc97a86a909ba46241a185cb0c460a846ef943d22820f5464888db074a09ec92381dd0b49019e54d8bb3172e019c5b0439386263c8a1b8cb77107502f60b583e30a1202f2195cf9726560dc452342cd985a1afc5b4429396da2e2470d8a8e845f1ecc3dc86552125069e548840d1465019e330832a8047019c00884690022019c1479089019610b462d908708223b9422689d91e6a17241f88b0b04fe13d40118b4f28c60a544858ae300e201dc1d781ff0272526c0d392bb115643341a494cb1dd637b47648e4f1e9a3cfc7a280db0072050c66a4213919a205a011c0cb28ce068c01181a4822b09fc891410d88d2316c2728811118a08ec41240c38cca141c24088fe8047008c083890a80cf00449a680110186043408a8b8b17a62c4c28282ed0faa42ec3e787c50fa21fd40b5848117ee198467c8ab9057206445338233065a187482181df17ea17cc40580670b124d2c5a941df9f2e12ac747419184720a84a62922d03e225845fa4115822a064492f8ad881170e7c2a18481216a135404587d1016a08bc3fa8a07052506460c88114817b161c05e86bc832343b435f4115a1da2bcc5b5834f0a7620fc3fa811506923cba08ac2390542531491681f112c22f2a086c0c3022a077c0868be10d2a2b5a08ac11504260b340c883e32a9e14143e8906d0f5220cc570912d247e29945f6843b233a17cc5f94191859a12040b58b890cc2190491f81910db620c4417882907262c843fa87b9210a0aac9a59439023216245c285b319e215d2166c48102d60b34198850511be16bc56081908663002c5b041158426030c5b68f7917a2198426c82b906622f3408a953d26960a842c48a4910161f04701411597a2)) (q (ReplayFast.packedGroup 6 0x32a42ef81af091215fc8c78a3b0bea1f648d88b5c8aff14342bf8b9319362f7218ec501063916e68088cea863b06bc286866509120c741a1843f0b7212043e988d115ca1f648d845b99726326c6318adc863b19940d7831d09021f4c46887d9236206c4343933726060f648c785f515ad0c760d784890362404456e834f1fba3d92030c06100be0c744af45b58bd62a4a2bfca9316a915de5388a9b191e251440a8aa48aeb55c48ed91b08a6b199c41644dd89fe122226ac1af0cca13545368a6b090212bc26cc8d112ad13560d787d3069e473454844ab92d21224574449988a2421a244c733095e2442243c8c70d750a9e0d785011d3e49248198db51c5606247368197032a37bc72882a728b111360c48e7c887b2dec5ae8ffd163910ee7a085151d3d1026330880b230a19e21f7c6a11cfd0ca634284bd172e0ca468d83ef1ac50b4e5e88b1105a62992101c481055a05ac101440796a22f444878bf687e33b5c71c43ef8d4235b20eecb1114ca08cc0ee43db9b9636246d843c7819643320eecb5117ee077458885d719490e4e5e88bb32a6e416c399437195e22dbc563433194ee027c502432b9626299c169c2ad046605ac196877727550ac641787b30e662e5a0e5c1cb1491080e2dc93aa823320a4842905702ce4eaa009c0c5022a004c0118011060e483c08c82b10405094e3328b5d15022d6418993052a8a16249628b5a849b497c1b84203a31208bc1018169061a0cac53b8aa1153e027c3708253049a0b4a195c11d07262f0c7fe8b36861b2a445aa8b93171e191c28585f50626185caa28589258a2e420b4ca05148a28a41988a328233004401180c5060e04540099189045e483c0b48203011704640458a3d14ca28940d68505232905a6101810282332dfc5478b2114623ff45b04013818a008c0088115045e0c1c90784eb0d4e1a946f9832b0232497c0b4830d0cca0de42589055107e20f43cf87b30f72424c7d08a77153e0f6c009437995422cdc08e8ffd013e2f0c2a4919d1faa423c5e48f95272a0e7c6c6430d9646142c04f8dd682d32814522930d1465046619581690232022e045847d2a9e14143e787b30f8a0c343308405120604741cf81df15690c3676b8d9d16a1022e5d9900101161984932954f061a1f3a08cc3e324c628f45328a0b0a0a04620b4d26314922f445528b3b172e040c258811d062649941ed809f0bb6124c3dd87bf0f3e1d9c203837702d10cae195833506e20de423f86650a0e0f1c5398b1d07cb04744928404878f19941ef809f0bb627bc3e887cf0f3e1ecc3b087b9080e004c1bb83c70962424c7d08a86878f2a2c5bd8653023a090c9b7816920ae0c3c24343798cca2c54240850707be132c8c787cf0be21f140ef8b5a86e328645178a2714060f7c32384b1023a141c62a433595062d549868b6886572db45478b2114620cac5b043318cba12c48b08fa081171a0c8008b2f175e176c045432b823a3672101c47110da080c0878be50a690c363e281de822b04540624307802207fc01142b18a0e3e3a149c30d060e159410f410394922a9459d8103172d09c662e8f0e845f139c57e408da57e44cc04640c58022008c06281ff917e1a342348c5b0486115c065848903fe3b9446741cb813e2cea0c8c0c50046090c46990d7057e37740ba88bf20923e9c485834d07e209c4003412d8cce19845f940c59f26008c3468011045e04b4062829312da06448de8a670562072c5a942b19716176c1f2419197160ac4282848104862d4c86487d10fea0644533834d066a027c9894293804604b40628371018a04b426490ed004608bc008848105260f8c2fa954f0fa21ea421d8ffe852722fc3468fff061653146ef82a1219a4cdc58f81f10b12514c58290c905ee1f4440194f683bf0afc0ef420388e2420482b92ef26f254f208cc11d052503160968023018a030c15d8fd102ce46f445f81190a0a553c836883306f229042da916a823328c408c906d106648f45b0411989020464a4e83d917ce2c82062c0231ffe0044011822f025a080c45f84c90d1a0cac1f185052a9e1f4483687a910660c2c21d94c51bbe0a8486693370b4e17cc062945307f647cc55a8b05004a16742bf937286572a3c5c48661247e20bc3dc950f0bed080e061812d845e008c346812d1fa624b4101824303962f4c5b58b3907b62dac2fa90ed06562f2c1988b4a84073f4c5e990ed16d62a8c5e985f51f4e0d345e783130c8e543c30b412d845e008c09682031fa60f1c49981ca878f0aec59d8fd1237a4a44524809f09ea375219dc5f306630e7c3d487f5087a24e44b04203804604b47e9820306623f4c47981ca8407008c117812d1fa613d41018331a37a2ccc1e3420385763d3c19d8203123a3f42096c12d00463f4c5528b972436047441787b3080a2f42096c22f004604b400842b186160d34681412d825a3f4c82a883b0dbe0ac490d8a9085630ac482a412d9ffe08f4a69812d06170a84a9e412d9506115c5aa84f5025a52ba117c023002208bc185833106e2410a1f2c3e506562fd21f2c5050d06022e2f9808a86e3497c15d868d1fa2059c90685f106562e0a198c30b004608bc0088371237a0cc4aa788df20da17644198379a47e29921b8c0c3061708bc01180110616410c7e98b6b125a415441f87a90fea072c5b585f521da) (q (ReplayFast.packedGroup 6 0x38f2169d49706910b3621592d30eb10ac620a84f68183372c0608e78855f4abc5f1425387660e848d7845c849b106489241e7a096458c0f380250721092680a83a682f305e454e424797824b9a101cd0d05bd07761bf92db01d6287452741cd8522531495f40b1a50202c421d4191808e0da4466418d886a49d20b4ce3f10fa3e2208cc437085e10d46fb4115a7c6327a081c58f018d02c6288850f1d31022e25e8eb28113022422884730d423a7c2878e9a81133aac3508e9880273e4c009406198f63762009c013032206bc03080891572040c045808900c2004c0c8846308222ae40d7850d128a02c2045c013032201840448ab9035e29fc0458013032201840448ab914fe489c419872b121e2a943458105035e14341f9950702ce3e6c99b8a0a82072a3c27f80b1a3922a6a045ca8f09fe20aa044c0130322018408a808909f22f4c15891e68113004c0c88061022a06bc08191e710661b8c8d88407002606440d781150206479c41986e30a3a114439580890a1a02c4009819100c204540d78103091202241a6823d172e04648f340898026064403081150a1a0d1c04582d722920222045c013068e064408a850d011613cc7a5408b802606440308115068e06bc0b491e710661b8c045851d07d21262045c50d011505a65e98b1309020cac0b584cd0faa1cb41f0818e822b3f4c009819102d213fc08a91e7105e1ecc39988330dc601840d7850d16c24524a83816707e61a2c082841108a2147c259933703b905a60098191022a479c41986e3035e46c441787b30e6601845d9411580c2004c0c8810309fe2e2c4b6868b020a06bc2868bb51cb6321c39987bf0e5a06340b392950c5218bc4b588bb068e383496e8e26820701840098191035e12245da40618026064403081030a1a25140d781150186472454841158cca004c0c88061020614344a28aa3090223443ec8a991341040e00981910a02004c8e2801303220d1c28686cf1ea1018600981910a020182058c4c11f72059c2e185cb031e025c623408b89e23312033c1d30baa0962030c01303221434367801300c20d347a8406180260644280806700c2004c0c8850d09e631a2030c2af00c1019e191806180260644286834700c2019c044c4f324f9019e00981910a1a0d1c367806119a634bc698930280c301840098347032214343678d2f2021018600983470322143427b806107e6541c4a6808917f501860d785010912018482a883b0dbe479c2f48b2c80c32b343128b5e8027018408a80110026414c011822f060e483c7fd80670116040a033c0610022045400990531ff6008c1178307241e019c2ef86ab0c560924058925f0a0e2a2c5398a81232a2a1a058c3311b6d019e0308011022a004c8298ffb004608bc183920f0bbe1aac315824900ce1994058925f0a0e120421e83e504a502c6332830d066a0de42fa850b0aae47f435b4067849a05a2030c6870a1a06bc030810500ce02c40e68aa5128a2adc8d887dd0fb61ecc3e29065250645743f3954f073629fc1ec8a8f08c61c74224823d257e3c1454d92630e7107367e98066823b017467e40c1831238e2058c0670bbe143412380c109de01842ef8067048e03040588921020a423c377824308ae1a1c67281af023a0b5c0e68dd108a622d40e540c180ce01842868d030b9203043508c7526b90306033850d00c217242868c7515dd019e03081af0a1a019c0608576823b2cec5a884f9023903060308067035e080a033c0610182019c55b84b30bbe143434384bd14fe041416683f3266e0d0c53c8a0a859b2a6c53f8a8f15660b348ce8ab4859b55bc3d18806839b06bc5c4811d8cc215d2060c06700c2177c0d7850d0d0e31d425e80c1068626bc74d90331c4e0474597809f147903060d7880507e6030457484dd15b5030640283f904720a8428680c1035e3abc5579033039a0fc494d866126623e82033c061035e143416680670aed080e286926318ea12ac1c983290cc2080a033c061059a06bc286806705a612cc33086470956080c194406780c20b3408281af0a1a1a1c98185b90912019c25542cd80c204144a4843e80c30c742ef848700c20a9c2868945035e1a1c166866509aa0dc42408c49236113566608aa117ba2a0a243c31d00c206bc28688bf17ce32a42da85c907b21bbc46c8167090e12cc8d88bdd0fb228ec541448795422b54545431d80c2143418e894509a90c7618e80610a0214340d7848707e62a5c25e88a71e8d121e1b884b323622f743ed87d914d21dbc5d5437194fa17a4545431d80c2143418e894500c2135418ec3ed100a0d0c21f40618a020182058c5df067e3692030c665035e0c7403082a70bbe1a1c45f908f07b215d416683710bd2420490780b11a2228ba1b8cb3715aa2c72166c8bf211e1bbc121845719c90a9e2ef824782fa091a030c501054e0c7403042458cba0c4c156834f15a24b3a030c1af0cca15d430e85e9059a032c0308245219a121c1b885f10d91121e33287d3069e121c52242cd859a2b5a30ecb370fa62b1a153c31d054d17a643090548aff32bc04f92d8854f17a41a1857f085a0a9a2f4c68703624cdc1f9857f835e12242bf84b318c62af452b8acc8aff06bc5958ae516ba0d3c2fa8c50863b143418e857f0b9332a42da88e28aff0c7445f8be70dde23640b383d90b6a) (ReplayFast.packedGroup 6 0x454316818101564f5c06382cd2785045605380ab0c5a171431386010c0619b436083cb088e22bc1fc40a780e202ac05381d50b7e182c05380ab02fd029e05381cd0d4206c40ce828d022a047a0e6c1150399067608a8d3c830302ac25e411580e202ac14e80a70b7e189c1f886ab0bfe02ac215411180e2171431b82c4814f01c4055811103aa029c1bc4111814e0454088811f80e2096c2e385bf04fa067208ac071015604440e680a70a92101c367811505ce0c2208ac0a70b7e171c13d8c008223029c055894b0bfe0f82053c0ab00e218dc700826480e3029c03880ab075901c605380ab022a01c40d8811f022202ac0bf80a6823f16fc0d8828d02fe182a038c1150b8e16fc038827d022201c408f85ff06f1047e2df80a70156047c30640718b7e060430580a701d6045405586370b8e18e403882f1275e511c1324115814e18b408a81cd0d8a508a08ac0a70156045408fc37f1db904562df82750c19029e055811f014e0bd41138115045206c44a78cc324da06c466185490a960f9463093d7065234aa114c0ab023e029c1138d2f0c0a0f82113c11f1f5a18e411482f3044e18b431b862706860cbc2e38639067108a608f8229044e02ac05382f50b7e0bbc350860707260c3421b831b08dd10de0558627115e13ba186c62d0c7218cc2a586272a3a15948a58c6a85df18b431b862705de0cbc1a442f580060ddc2e2854b049e180c33693d7084a0f2c06380a91736311422390d9073e2d5a113c11f1f5a18e417a82f30362029c055800306ee152411384370c0a0c3425c9075131510de0d880ab0c5a16fc13c860685eb02ac08f82f50c0a0e4c186844306c735fc65985111add0bd60d880a706f1089e30183e0814f047c2a4854f24b6089c63b863905ea152c1b18de7051a4afc66e80a727fa262c4c6898f0b1634aa053c2292072029a1b1c0ab023e089c63b85bf036206041b18606844f047c055862d0b7e09bc14682270c0e0b3635082798d8a1b3a113c24f0855047e2e385bf023e0fc4113827d022304440ce4227823e16fc0c0860a823f0fc44a585ff044e109408f82cc844f252c2ff80ab0a92152c13c82270b4a0f5c215d3d7002109e61f88c41015618b431b85c70c7216fc3138279288e02345d68cdd09e21a244df8d2687e3252c05586a106c50f962df86270c0a1aaa1c9c0f5072506060558180875b03c43d243a788c613ba1c9c3d311610bbe2e38c08853b0f5ca0540718a92152c9708071287509d62a4854b182a4b6c2d241ed9026182a088c6390a92153c08881ec839b16fc30440a7993e4f64053419d885633820bfd2db06fe287208fc1b1023e3f62055c0ab0a4e34bc0bf819d039905fe05585270b7e05fc29081cd0c064444080852904ea045400183770a9641040978d5684eb02ac29385bf0c4e05fc35581cd0c064d2c31686370c72343487c417f839a02ac29386030b7e4444290862d0d8205fc273829d278609d214ec0ab039a05fc0d8847501ea08a403c831b117e0d0a0bfc1cd1f5a02ac2938603269611d42e286370c7213d4271817f068e0a7418d82f2858b4acc2714275985a35fa0e6c0ab0a4e14a44a540ab8156148c2df81cd049e181a0e6c5bf25cd047e31c85490a9e0b1417a8e0682230fc417840a78006327c68e8c4d190230c424780a6815716fc31380ab09d6044429586ab0876047c0cec43d17b1047e2df86270d5606c4924862d0a1a000c1bb86370a9615340ce832f032e047c01189d913560eb409790d8833b18b436081050362492428685c70c72067408f8339135626641a785bc833b171c31c83390045044605586cd0a7903de1a789a281570de405580f70a5634ba055c0f70a56171c0ce80ab103a0444604419d81d614ac0ac8275022309bc21d40ab8156556421d40ab8c6e18e42a5854d022202ac4ec83ad18d503de1bc80f7259a03dc70081cd033a0bbc2a4854f24b6171c83742ef839a03dc700819d0b8e16fc13c825ba7c23f6207bc1cd0c7215242a780f7103a337412d82ef0c02496c17a951d27fa10dc4c542ef9fb20be42e3828a84b718e440e8cdd0a92153c21d925b05ea320c67983cb05de381c12d40f781ee0e4c1508de6872734f42a5854d058631aa0e6c1cd06f31094166c627115e13d20e6c1cd1c0253220e6c5c7039a55641378c08839b07341668639103a171c19c8c22859b4e440e6c3e506f20e4c28685bf0a9615340e6881d074e0ff43058e0705860b249e782cd08be1e2439b80c503690e9e40e854b0a9a514c95689d900e20e9c63541cd81ee0be40e640f78c7218dc08880f6887b08a493b440785ba101a21dc5bf0c1910de0018cbf0aaa34aa12dc003196635846668c5f1926342410884d104b50f8600183770b8a16fc92242ef87c20a1c64a42db85de3ef49c841c980060ddc31686370c661524313822505b60722215c0030a92303c65f893d1a55101e2e385bf2162304a1fcc8e31afd0fc600183770b7e153c1128eea87cb003465380e119310f8601f803918690e4e00183b9077635621bcc9e5250d0dc6247812283031c440d8828c82ff17142a7854d030205fa1abc50d01890b360018c6d1a9a35641668c52866b06c4059433186ae3412195cc8b1836062462c4329818e02a4612431d9e7a32c2186ccb318be06140c58c932ab23082183cdcf089a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c05dc00b0a4e02ec1ab8a0113aa034c4e382f513f9034e234800a8177002c238846908ea149c28680d3018a0c2408881b1072205f428589bb017626a20bec30d1f1a12c44ce89ba82230c340be81112276077428589a883bb0444186864122a602ec41483771f3a0772186c9b513a61a444e243098cfe275c4ff89b90cc212c423e82e520e635b44fa882f0bba1ecc3dc82cb212602644c942f58962142c7c640d3801611c423482f50a1a03144f189bd186619942fa80d321410bd6264800b08e213d2000c0012acd0906000824085df000464242e380023222133c00104cd0b6e000845485b30004a4d42cd80021632162c00107a10b0e00091d4853b00042d6428580022f9a12ec00104b909f600082d884f3000431a427580020b8a130c001149d096e00088ce81230004048425380024c0a127c001266d09260008d968453000438e4227800240820f9c001088107b60008284833b00049b340078002001a08fc0010b990426000863c801704242728357023e27844e5819d0d66002c29e419d89ca272c4f1921b10523e7484490551379047e7c983570212047c50089d5033a26941a79089138e14248938fe3071d06764ea8a0113fa07b40c989c6823f0d5c08484e5023e06748448665186646ea0f6c0010bc20fa4847419d8d2a42244dd41818cca1204283895911a219343248829130a273c3f2882312e5047e1ab811e82ff497c4dd4109833a06041ab84f5023e518c1bb806502fe27f44ea89c70212224a0bfc17f03ba20f441d87b30dbe41cc44989b483bb41540ee89c50f6620bc91f41dd91262572088c9bb0dce2662069c6df20ca04447d280d2839b170c30341c9a91e0e5a0d8c01f004a0fdc40b418183020676365853c830313d41ab811f0d0219940c089d5136e27f423e84b10822271c28590551ace3d9c41e82cb1e8e0e0c4c888bb13e6475c1a4418182fe104405d89b5251626a205dd07310523e7441787b90cca41544e280bb09620b947d08589138247ec4c1417f9356274c2eb86410d2620a47ce9055082226ea0bcc1db0951047e055853c81a7034c4d6411593ee23a44e24111936a433c4ef4105a47e486c9138b2a82034dc40bc40d397c226e205dc9c7138a26ec2bd89a88157002c4eb4039877200e2054c50121c9029e65b860e80e3102c65c40638c9e245a024c3cb0efd00362828a588007193c4894001801a000c2df800100e2551c0f6400180020d14001c0630002003400183770092108405381d500c635d4001837717fe10841fe8d65001a17142df854b0a9a31642478149066e09246a880710c0a041413080d2814f000c1bb8063017501260318001001a000c0248d75014e2f5c60d811107fe07546ad40a780c635d40018d65001a31642478101014e306c1ff8d5b01e64b849e289d30312322c9ee8c72814f018c6ba8d650006316424781010a961524194800d249203ac8b681b1215a4b849e28bb1121e2e4a024c06300020034620804928023162024c0630092306c00180a707fe02ac6ad40a780c63594001848f195e2c92024c63303ba003201cc3ff01b6517c875845e8003018c00183770b8a16fc2a5854d000235d40248039214a09240534049801a14c40384039800600340318039183602a4024811180c60034819800306ee1524690853f05ce4f147998b428153018c6b2800d00063164247810100930ffc6518d5a8003018c001837701520124210800081530034298852f07ae319a000c50d001a018c0018d65077600e460d80491ab60ffc06d845f0f5e1eb43c590e901520004a2f8c5900fe4aec64540a980c600e40018d650776003401780a925f640cc07f8c711de2348429f82e71a0a084466440a980c602a4195404980920032054c54b0a9a0b0c031800d032a31e201cc06328a630ec01c8d65001a2f5c62c81490006492412583bb005e3484605827319da034c664820f05350036054800d0979041603180030fda181410b8cec8153018c006854b0a9202a41948cab1aca14446b940a98152018c6ba40a980c6000c1bb80a901771084055c5ff1af102a605485ff00e102a60068063276a31142a580030a9a356c1ff8c1b01560b0c05440ab98820cd2054c00d018e02a40318b9f000615245cc8d651aa2126c1ff8c1b0c8631e440e90ad22162e32006c00d00c6189c05e400d815600342968070801b018c055854b0a9a32ac006810515c6018c6b98d750006356c1dc850d0b7e35441b2842f0c16117412987ab0ae61bfc66b8287017630ea082c0630a92152c12783d719da50ec19841018a92152c69c40ab80e21b2c0828063000600bc1bb85c50c6e32ac6b2800d0776053405585ff08d2181426d8d731aea04046768c2d21da35449b58355042e48fc01f8d210dd620a40e487831f3a3ccc83b85968157018c29b40a780c635cc5db8d6480e335e4031c07100be018c02e81f3015601c2031c07100c6029a055c047008631aa053c047008612fc635406380e2011c02180630a4231aa031c071008e010c031852318d5018e038805f00c6130c29e4071822a029c08f83e5014e047c0d8894f022a01c431c82db014e047c0d880710156056c088954d084a13ba08fc11f015618b413c411f9a5e045605380710156500c0538071087a04540c080ab023e18149e18363018d047e0538071087a) (ReplayFast.packedGroup 6 0x3c1c0078f02816b00dc74681450226029c6f28f0f03363994398870d25d202d478395570a223c3424d8eff28c60ff420e82891b4d02d60538de50336399401b8e8d0e1a4ba47878073003e055c0078f030a263812053c037016a029c0d2412386de4a92059c723015f1c6403b40a7814e00dc17c80c8814f02d41484077827e49e201bcf0f00ee3c1c01b8e4d003e128c77f83c925a101de01b83ac80e7007c0378073037601da043c1231e0501de03b830f019101de039806f00ee3b8c10f8225045a3b5475e8f11037a06e474683d5014e021c0578eff01660ff4786841d1dfa2efc1b283870f1e1d2c97640b39e0608b405382251d7a01bc03b8073043e3b54102806f255a3994059813f028a04c472640b381be00b401e86dd0dfe11ac13040af9dc606e474680871e06037c11683d5014e089475e802d00de01dc039821f1daa00f410280af0dd21cfc12694631e223af477e8ee9049602ca126cee3044a08b41ea8f0d1e22093420e8954849b3b8c11683d5014e089475e802d00de01dc039821f1daa00f40dc8e8d010e3c0c06f8205015e1ba439f941f0592004c9e981238a263c3a057c01f027e05341db408787aa01dc00f8087049a3c32043cee307aa048c0dc8e8d085a08941168efd014e3af4016806f00ee01cc10f8ed5007a3c44102801f225e4bc40578087248639946f292750e061e0437692f9027e053477f83b79c9a131478340a79e22007c1e083bd076e3c0c77e8eff0ac60da405343d59dc606e41f083d51e1d0f867468c1919b2404c77a43d59dc606e47468da701ae089475e802d00de01dc039821f1daa00f41168f11040a0f841ea8f0687c305341e1851127a50f5603b8073003e131a0dcc01f06fd00de00f81991bca054c0dd82eb1c3e065473280fb1e1e007c07580f31b4e00dc78181b913d21324786836f87fa13ba175c0ff25f506e60cc8de5183e020c21a80b9989e02e2098d2cd1c3d03661ea8952803f007c786408781ae03446d392431bc9007e00f8f070a4a148478181311c9a4b3470f80d91bca066c5dd850d1d1a037c0a281b50e6243a417587350f2e3c3c1b7808701c606e421686c318650dbe0988e4d003e3c1c29285211e064b3470f80d91bca066c5dd850d1d1a037c0a281b50e6243a40ab947b15890bae2908f030a4a3a340988e4d008606c41b784e529762b120dcd45328d60ff4a258efc81b33a3478780d9037239920e4c023018a4d4c00941b9826239340e480c881b305140c28784803f04c47268043095a002c2948f0f09363bfc96681311c9a06547328f03077e3c3c0a984ad0a1a387c015814901f603646d380eb03320bac6f28c1f086a49d4369870307fa1c3c37680b3040a007c55895570241036601581311c9a06547328f0f1e06054c06c8189037206641758de5086a49d4a2d87031dfa1bb41028ab0803f387c00f802b02923b8c77a827314b61bb2098c13107c23c341f28f030a424a3400543f1954e06d21f2c3e51e0e0f847878e8d09463bfc77d83531dc6058c9bf43e587c21144a3643e19e1a14941e8cf0f093e3c1a130d4531bc907ae06f80d11e06003c6f241c985f2066c148418da56200940f5412399ea03bc20b8260803f03ac70f83d11cca03ec7868f0f124614a42928f031e0e004c0a482c9003e048c24f870b1c9a1bfc0cc8de5183e063200fd55728d6107400f81c901650f467868f0f124614940ca8f07075b127c72643978bbe29521c8c9b507222caa1c9c16b27510e461a78460871f22cc5e0860c855311dc154418193ae06044e54379801614e21bbc3d30a5a131a1b1c31f00450d1619e8012810b198483e86830c8a11f483287b7010a132c18682ad0b6e203a042c47d20ca1edc26684cb080a021407e87211a29071e0e3937b044624d219bc2c900250cd600585368663348c754432f89fa23f2195c47f065313f426c41ab8bbe1a1c0d5430d89f231f2184c15917f902ee350856101761b3a17ac665200a141c2408d7685b7199433089fe859719049a041dd851e032c665400d93c627244fd839f0019001e2f18006837f177465d86068017002c963817d82fa002c27584e70d9a249c0ee89e3135a272c4de85f5037e266c4ef865d09160d3c4c3904d081a20fc4ba85b1253906fe34086cd124e26f44e5891b130e11f433289df096235b4165946e82ff162496289dc82fb002c96381dd001613ac273817d05b605fc366892705ea06fc4da8193135106fe33286cd0a0e11fc4938fe120da210426f81bf13890bd692f899682ff1b34493817e85b71b3449389b913ae27fc32289c9186619848ca84b113ea41c4006865506ee0e7c48289fa83cf291c14794d51f2d05f6005817d0d423e9a0bec1dd001613ac48d90b303ce141c332817d135626044da847f0626234498e417da102246c2ef84eb09ce0bd47f087d10f9e41b488687b91082115c7ea8fa714aa1a941b982db0cd60c2448483fb295600949b7902702f90c26857898c85eb177c92f845714aa24244dd41e7a16613ac48d89b913ae264c23e897d13fe12c47a486a503ce27d40e9800283cf264c4ff831313ae12c432985df1e3e1594933941d03f6079c2c4859d13f6102473489c883bb0774101c50d004507760098e5d0015044632a811082fb25ec38289f0822319ac14040d38406305a005c00b0a4e)) (q (ReplayFast.packedGroup 6 0x156c1bd81c38dae07dc378416f855a074c23f86510ea61d8445c82d10cde2d4208bc61304660ab40e985d508fe194437686dd0df21d141c9811707a209643a987510f2222e47f4832d02de07dc2ad81c306f61b420fbc57103ed0f46309806301450e4e11982ad03a61754328884b11c205bc051409d88fe0f0c1de823480c701fc1f38392803315441b3832504620f9400c850d00c63ff41e8888701390f4610b82191eae269a04ec7050fd61ef42ac81170ca20f842e983df07061e84200847f03a6000c1e1888f013a0fd403f80290fc62c047fe854125e6016c38f878907f21172031c01312f900660318a53099225e400c40638ba6074c03183d115fd0d9e1f2801313ae26e44be81d3212a0fd2118c3ad04620d8600989b8846311fc1f286510a821a0c1ef83830ba6224431d903506960d843f187eb077e143c84287bd293e1564525807f022e0d9c49f82310e4a127486a817086cf0f9481a87eb0f7a156408b88910fc64214a4f807f070611fc525863b06960f7c32883610a1e0efc2e985410d06221c118872506ce1b340b881cf09a625f21b3c3671cb50fe6842949f07be1a0c1fc423181b600a43cb86fb08ba0284219842f0ffa1bcc11886d887f310cc0b882330ff90f96009899287c311fc1c18559029212421e8c233055a0e0c3828a130fd21f8c1a88976872711fc11982ad254e0cb212bce5d04ae0f441f08013072e115c1ec8fd50726059c4dd934f099d0f861e8850704ad0f4633483ac876f3ad48418e9e875b004c4eb43318c8a191c3218a94863f418c36442b7a8fa45e44f7429b930e0c4c4ef400f86aa003a140c011095e328213bc40d066a106a122c4ef0836004a11ac64f046a1242113cac3091629ea042c7b1010905360098946820b0adc0828abd003b3e4c00e41058b0a04147c98b2e820b041400b8227029a2cb2113c5df123613bc5104105957a041400ec01d165d04160828669165904169a6868f002e004427684f9097a04120a6cbe1165504166578f88803b05340828589003a4b14594401d829a0414595858b003a2c9a0a6cb2b0cba0d3c41e9077209a2ca42fa828f162904163dc8b2b003a2c9c321865d0ce60c7c657802313550086321865d069e0ab4189824518c64d5c5688277029a1dec40c81d106b617dc06e8593053500761a7801d107604140108b2c820b0d3c30c9077165219ac140863f013229d459582ad0cba05ea00ec6df003a0414596401d856e0444594834f20ee20ec3b7801c8043044483b8b28803b26ac1a78687003a005c47a855e803b0cc412d942d003a00841134331869e1acc2738011035e32bc25e83311ebe508c79542b7802626aa00bc3e104ae005c7c98b97076e0adc5c94017802e4d345cb401784ae2e541f0801715b9095e5c98f9313960f441f083e50686101c00883e115ba2e5c1e88a3304660fe4a9d8b23069e176c4f5809f16aa52b414a8257155a0eb2203cb9707f20f8456e83fb869e3f6a1fccb9707ca1a7435083e115ba0d3c05e80110a0212f44298f5c87a30f941a083d087cb2e4c1f28f93172d0f961f08add069e0eb441d88410dbe1b8c91f8b9507ca0044429850116690eb632e83ad20990f961f08add069e1b3479843e187ca2e541f08b92802f1a3c312801715210f867c9868f172e0f8406289ca87cb39741e84277855a0d3c13b911e87c3143435986cf139613c40d78eb725ba02a215bcb950c82197456e83ad056d0f5630a86112631005e5ca83ad07aa143400b883714650f5618f802313950ede5ca85d90ba228cc1db8b8e875b17c42fa8b91051e2d5200bc017237a2b7200bc3ad10523e747f48016876f0edc1e8c01313950ede1d688291fd23e744118add002f005c2fc43ad972a48fc5c943358a4e14ac291833486f345748bc8fa2802b00541bc4335802a0cd21c7c015071d02ee00a80ba8727005448441bf802a06fa123c015048d05f600a817c8017005400541b1802a06c2080c0150201057e00a815e86df00545a44213802a084a1b2c01511d90d5e00a8cba86430054237430f802a2f02166c01505990a4e00a8c02852300541904289802a227a136c0150f29098600a826c84b7005446d424d802a096a113c015280d087e00a856883d7005445b41bd802a22c20dcc0150f19060e00a90a282c700544564131802a22a208ec015102d009e00a802680f3005403c40d381a63d3a022c5211e9d005e2808010802b011400a8357002d017e624851680bb192c33a40479f1a297c7bd40439fce1ada020c4a11bfd005e0208881002b017c02e94670376005c023801526c2060c2738043017a188c31580990525011e49586ef14a901060208045823a519a020c0470082448c42e8f93008a21c409888571fa630cc0b1886882633e4c44486630bea04c41a788470dfa4134437883b0eae213c6808c4282c721e41cf83e322ea2192022c047008a49ca098c5f5106d046627d90b4819304645ed40b58bde08ec08f40a789f20e4a04ac7750211021e009898e80e71b340d54037844e025200fc2e126f5003e05a8e4d07a200dc746801f010e00dc0538de500e6003c0b180c8803f007c00840b582623c3c01b8e8d003e02d40dc8f070a2200420dcc0371d1a01cc0ab81ea816b02d40538de50336399401b8e8d030a05147878073036a0324288851302aa) (q (ReplayFast.packedGroup 6 0x7d43a380951a361d343cc81031a524b346258bfd0e7e04240c68cbc8213151c2a082cf03b1040e2a185410ce208641e18598805b342c17c8cf705fe025468d804b0a8615040168d290ce208641e185990fee1e643c1875b0ed60c5c1a983510592327466f8fbd02a603c410e8c4b00f20b3c65e821b04d630340248d0f078a0f346898d17007e15aa024c5450a82123c1c4402d9a160be467b813b1a160be467b830105fe025468d8bf9005a042417187751f7a32f462582cf06a632746968a97020614ac68f402d86020bfc5fc8629021601240168d1307961602024c0491a2e015e06f80d5024e3272024c0cd026e0362016c0951a360ed401f804905f233dc0258bf90a8e150402b8d0f058a23ec65e8fbd005a312c37482cf1605015e04a8d1b076a00fc02585450a8200bca0d805b0ed21de41c484b1091e0c5c1748c4a8093088417c8cf706020bfc5fc805704220854314810b197a337c0e28049026a086c18281e902a215740dc828722860dbc14e811f04c2451a09ac25d043e0dca04ac157012a04d466782f919ee0864a388d28826b0254105820d19ee51e46944095a59a312c01581570096151c2a18095199e00f40fa8745026a327409f8c2f01a21b741d784c2827f04d464e85470a86025466781f50e8a1cbc9668c4b02ae012c0cd8c7f030a349409f8ff91a2d04fe06f8c3e826b151c2a18095199e07d43a3803d259a312c0158545032a31fc07d81350da9025617c8cf71a16025464e819518fe055c2a2854306a2337c078821d09760a240cc8d131a2e28dc617413b86a2337a04acd0b05f20d4c67b405797f2082c10c8211199e34a465e82ff06020252028c209041a337c1368d288097151c2a18057009632740a2814b027e312c67b8c6505f23ef466792a900a104d60418127833230ba028c5470a820142025c0570a8e150c2a0804b1a3605240a1814f1896319467b82f9199e07d43a3873f1f7a014616482e1028d012e09a8c65028233dc09e8c4b17f2012c026cccf05f609d2025c14119ee013402580570276151c2a285430a8207d43a387490e7e1c0c0288c2f01ca065c6928c7f01fa1b5403d807f0946303468994770976092c1128c391979014639f814119ee04f462580570a8e1504028808300fa31fc606812720160b240a3c1d91979014602880b6826b014402b85470a8606540cc8c7f185e020c09a8ccf03ea1c1c05b413597f20be41808cf7028e09d4625411b83ea333a08cd2c51319045e7e98c328203031c28189c481474b142c840a1a58a26ca001c9f50006278a042c4b30c82198491f882f0f661f143dc87e11f4216244c980851cee19ac2c1839b2506278c3458a4713ae11ec0bc8492810b12cc3308085247e20bc3dc8fa11326026432087e10b121ecc3478c43069202844dc85e72126275a050c90f1fa6278a042c68f0a1a1b3c25e8f4881030b1c08040698a5205f2033c81b010a2062031c2a10cb1006615082391a6e0bdca6240038026019c03189a713260eb423f85511286000c4ff801912fa01a4343808100223cf405090850232094c4e440a186261d743da8819253612442aa867a813b1cec40c8918810311c45ea4069934e264c50082ad05b616a200cc9ff110e220c1fe81d30baa0064a75406780c6269c4c982ad075a11fc2a8894300061a0c264806712fa470c4df89ff00d2280436681a680d3150434c88d7112e19bc39d40678006452426489bf01560c2a031c00309921a34009806300ce08f41148c3280cf018c00984c9000615448e18c3280c7004c0318a010ba20eb44c985511286000c040823d12fa019c03488d7066a23ba040ca010d1a11fc1149345139101a603184c909e2004c001855110ce26fc033c01300c628042e883ad0006154443388951391018e0098993075a15444ff831300c61b3479e920f12fa074caa289fb03fa07bc25e8ecd0d423b1a031c01313fe0eb400181ab1e7a483c4c989ff062615444be81d32a8a27ec0fe81ef1d8640e47674019839e08cc156847f0a821a0c14b829900321fa4034838106f61d8c3ae81170eaa3fa439d811b00ce0cb41c9806302da1be43a481c280330a6414b81cf0baa0d441889307022e1dcc1c0813480070eb400180190026269a00cc36107060f7c00c83e5047a02743e887cf20da1ecc41980a115520204500409d803208f4a8d836081030cfc2f6914c800708c41f280030aaa02743da8081165e26e4050c47f1495020604e87b50f3608c4001855507ca07442a9802d055a0064125865107be0eb423f923514960f84248840101b60f0c44386e921d2504c050808121dd02761d683e5013a421426482ad0ca21504341847f0e7653447f0866718660a3c4fd409d9fd2421459789b90eda16eca864003800616ec04e908501462cbca8689b88147027400185af07ca0ab432883ad0a821a0c23f838316021cec24e8234813b0f943f1809d24720eb2001c00308fe0eb2001c3e5055a19442a086830146000c39d40a387ca1f8c04e923913ae52943bb876c813b1d741568b2f122a26e2001c3e51fd21db44dc83e51fd21db44eb8b01093a000a00cc23107ca19442a885410d060d9c192847f003223ac4738a25159617540e982ad0466184c04e816f227e095412c8217022e018c051811b0df20b5442587490ec61d740b6910d0e76) (ReplayFast.packedGroup 6 0x3d0a00fc04b1e924e0c0258f49009e3d0c79d83b3007e0124751802d0392055c69884c328f60f5c79b8f53005e007c9e9814b028a3c5471682fd0491007e10c820d003d013e025804d9e92055c7fc404b809212b400ac015002100b606b802d1b6d007e00f8f1480930654737804b1e923d440cc8df105d638b47a7804d009e3d0c0798051009230440098419051a026491084f6809338b407d8f490292020c090870b0e3e0122028d48300e20f3420a847928c6113a027c50f002101367a785290a1a39bc7a48df11e860efc06a843524ea1c243c4845c8097012c2928f4e809704e40ca819900964bec716404ba59639bc07d8df101063d446db8c11019e004427f84f9017101260b984f9002100f61088f14805b34c406f80dd01a23d0c77a8df128a64afc2f7840f03d900a667d9502803f0be476c401b8a52002a002c0051a2600b407a8c64800b0014687801b0e82347a00dc0051a1e006c68d83cf003e00ac625815d0985007e68b801f193a037c00d8d1b000a343c0168c65009601346068d250a2600a4625818b036a1cc439a873f0f2e128c0248d12805300f4014404d80520014687804d01c628b468f404986d24664a31842d07fa4424a5880591a524ac4a3c8048809b00a468b802d18ca30bc01e8c4b01f2013403e8c0d1a3e0014687802d18ca1074a3180fe807b006ca108d1a8053345c0168c6518fe03f40148c2f01060132014cc7f007a01ec03f8c0d01c600140148d0e807b007c64e802d18ca03f401d85470a8a1b5438b8076805351ac68f401f800a343c00d8d1b079e345c0168c650076012c2a3854502c2013c63f80fd007a303401480db00fe1b5436886f500a630bc0728079040a007c3748c4b07660144a454053805a319407e804c803f15142a3802d18ca013c63f80fd007a3034014803b00fe1b543a38d1701b60014687801b1a360f3c025806f040a1ba400f83c11a5100f600d8d1b007a347a027c0051a1e006c68d83cf005a319469284a31a2646640cb804e80a30ff4a318d12809b03540028d0f005a319401d804d085a10c48cc8d12809b151c2a28afa800b001468d801b805a319424f8d24800b001468b83d3003632740b080d8809333dc0848cbc8037001468b804d000a345c1e9801b22fa33da00dc3531a1500162a28541000a0ee41c383ff181a347c00d8c9d007b1494965401b8a8a150400283b9070e0ffc606801b1896347c01783fd005a319407c803b0096151c2a29453185e00f405692ad00f631fc36a81850e621c0457b403d9fde148c696401b800a15142a0815d007a34a41de838707fa012468b83ff181a04a400d8be5015901362908d1e80930ddc696403d82ba51c2002c78f0f0e1d2c37f8005075e01641dd83b9077a346c68b8d290092312c00f80e901de30bc4468c0c803f151c2a1815d12a6046a002c01f193a1e1c38a878f0e8600b46328005019a014402a400580a6312c0178779000a346c0168c650076012c5fc805b007a337c10a8209009a33da01ec02d18ca00ec0258779005e016c10280051a36014c625815d0512345c01e8c2f01ce12ec07f405580ee31fa01ec0051a36014c625815d003e32743c586f90f0e1e4c017803d1a2603840768c0d06b2508463f403d8a8a150c01e40538f0e012638a802d1a2a319201ec4310741001600f8c9d0ef21c4c0168c650096001462580f906e2123c19b829e800b00b46328787005e1de400f8c9d007a31fc38a86ff0f1e1d0c01d804b009201b40ad8cf700a2016c1058215199e337c1438c2f113a001405b40518a8e150402980dd01ae337c606810f0eca092c0eb8cbc803f015400f8d1b091e015c6254049a566012463f401f8f1e1d2c04a878b0df21de43c3802f005a319401d804b0a8e15144098d170206033407880e501d6016c66f8c2f181a014410a820f014a01f46678cf7197a092c368801f01f2312a081c8131a2e05843c7874b012a00bc0168c6501c203fe68980f589463492070c7790f1e00b4632803b0096150c1e484bb040a016c0708cdf1282088c66782bd1979036629784c6812b150c1dd83b9077a0ec468d8d171a52344c0b080f301b22cf46678c3d197901563bc8713005a319402b8c4b00aa0cdc21140578f0e1c540168c650096524c97d40498f0e00f638a802d18ca012c93c402d8096025468d802d199e040c0aa80491a1e03fc625803d040a08341048d2919be060c0dc80f101ce03b468b8c9d185e303428a818b058100f607f8c4b005601246878103005a333c01e80951a36012c2a3854303ea1d2c0858225024e337c07a8d17077e015c37540f5879a03d40fd41278206042c11285470a8600b466781f50e8a03fc625802b0092343c685803d012a346c02590191a2e0f342be83551939042e2a38543005a333c0fa87470e7e0124687810302aa025468d8541197a30e4125810b077e0f0c68b8d29037208b466f86f704a23032085c5470a8600b466781f50a82040c07f874d0f321d2c625802b0092343c0aa803d00961bac06682930b2e34a207fc103005a333c2a385430a8203fc7de812b059232f410392aa809301249668c4a8093025468d83bb005a333c2a3854300921e3c3a581f8820700b466780951a36151c2a18cf7041607d43a3875b259a312c0818d0f07760122081ccf7005a333c10585470a86)))) (q (q (ReplayFast.packedGroup 6 0xaa43b982d9221a195c031409180261b34347865d0122015c4808a108123005c245806e8107020c04880b580261b3427386ad06fa01aa048c0131335020e03886cd009e09dca9d84e71336283c55f809f002e2bb41c186cd0bbe37cca6f8dc480e31b348c480710bca00ec30385a30c1a16841b2838f03d60c6c09b8cd080e301c43668655010501d64ef80170916266a038c0b500261b348c484e70076095c27580b9136a01c44d6865d17be0a944d4809100ea077205cc6cd2312139c12b80530ca63fec19f803b258213ac32a80b913be0a6c4ee85f1072e17042c485a10c2e338c2b681c7022d02e6366918900764b041ef80b913ee17c48c740b98d9a4624273805304ae02de18982b6816b02d400989fe816b1b3432a80830d9a3fec19f86cd231200ec96084e71ff60d0c12b85e5002627ec32f84b1001a44442d081dc812f190434285ab1fea50aa040c27904c900a6009838526a6004c15d80972666418484084c128ee4dc4163808110ea13bc1c6802881670fbc74140ad83ce1b2201bc3f3000245a401b83a3042502a698f90c30c11029628088e481372c1c5d48b4702d611fca5287d10faa336c3aa872d217636b40d640978a6603cc0ea92e105e10256278844b002101e618c831b00f1024636681be811f23244b9408986920052041c0bd0bbe00ec3558cdb068501a67cc841f00d101f623e8807073e12bc3d34077905e20f48d540718bbe1832037c01300a501b61138b4280d3298c082406583022752020c0411bb5016e61983450045016632e88f70f921b8c27e848104c6463c25983e7094e016c28d405380b2261c02989831f26264c04381931309016e07e80b302e1014e029898107d23e4c4c98059130e016c00884fd0902199446887d9130a12bc28b845119fe12bc33284fd1fda0bd43e185b32a69014e02c89871f26264c1ef918f0be2014a02dc05b010e01644c38f931326141c5f0899109d626044c283df13de191425887cf18aa1f140ed8c8c80b7016c343806880b7016c1298f93132601b44c88065002201644c384fd00b62604037838b12fe161c8ae406f80b6178c1278239219a0a8414581f3088a514c17b8b4080db01940088f93132601644c384fd00b6178c0368981209e42bc4c6824f04724334150828b03e61114a298b4121c20bda036c25300b5019602d85e300ca01a64c8808700b2261c7c98be11325019623494ad2a321b3403991891816019202dc05b0022021c7c9899308d201a44c8805917c2261a034c0bd0bbe1b3403986551be60196a6f8a631301016e7c9899300b2261c27e805b215e014a02dc83b20ca3e4c4c98059130e13f441289811fc2261202cc0590022021c02b86411f26264c32e8055085a212442684b30a0246b428b851b00b642bc35b85a70596162408c405b8c8220f441d87b90dbe3e9433b405980aa016c3ce8485285a1fec1f9868b0b36023c0138059130202d4412405980aa019404389850962016402b83fd0af61194a3185890ace262a02dc05500ae1a3c1f9868b066a093c1a6801480b301547c983f30c521e7401d908680af264402b84e700aa441431480bc80af021c7c9899300ae26140088501097a12d4ab980a880af3e4c4c980110a02021c2598aee80ab260c4c28f931326142c0438237096220f43e2853520c62632029c28f131901462fa839f05e9013e04c85df0d51013607b89fe8057065c015404b89060dd2024c5fb05dd01163218b9c807f193c1f04037812200da01dc52100d100be19888d48037148400d402d811224c2015c02b257e00bc137803b033200fc0168cad06aa33ba016c02b28a600eca1892bf005e004c0cc841b0bde4b34614802d0a1a3e4c47186cf04ce37f201fc02b00764afc0178013033209bc4f382dd106900ee01581a1007639547b0802d0a1a00fa01dc0cb034200aca299431257e00bc00991bd083609bc071803b03764b840ac8c230c621b144718cc6807f4b2c24f8f5a807b13f40e0402f805e06649668c2a805f00ac07181a1002600ec0dd92e1061100ae017803d1cbe00ac0098c0505ba399c1a98e70807b00f4015402f805600bc01ec15901ca00ec0dd402f824a00bc966802a80771434016402f9b2a061c723402d802600bc8f58022805722140cc80e5183a00ac7b580c1005a3822015cc1d110a066401580e503123dac060802d1b2900be0098023070a52a4169402b910a03946cc8e0b03323914017802b018100be0898097005b127c4b1402b9ed6307200fc3d70379005600f84b7003e394c00a8e2d027a12f4286803f1d4600b41f8802f1e76005401f8c1705be00ac1e4803b0eca03b40de803d1d9500ee01f893b1d4500ae01f8ea3005a007c72980151c5a04f4015803b009237c402280d31e86012c7a886ed086a116a022c4bd007e3a8c016850d003e394c00a8e2d027a00ac01d804527a5012625e8049008b012c0228f42809712f401f8ea3005a143400f8e53002a38b409e83b307723cec79b836907e200fc00a82df25d63d3a024c4bd007e3a8c016850d003e394c00a8e2d027a00ac01d93d305be4afc1768012805f007c72984a31ea1005600a802f007f026c7a7402f803e12da00acea31ea2005428685130a223d0c0048f48802b00547a8815d003e394c9bf84a31e75007e0248ea31ea2007c2898511009a) (ReplayFast.packedGroup 6 0x1560158035069e006400089bb16ba06bc280923110821b8ca80403b806a00ac01d80130002015400f89d2807700ec00f806e809f18bc2c1403b869e2fc40434035854e00d400c802b0002265c4d1850320aa12cc4cc883d0f8a14d418f4035807600640d7802b0002013c01a88410dc6015c280851b095e2b3202bc04f006a21043718019035e00ac2818fdf195e146a01ac6870056004c02b80350031015e2f880ac809f2e84009402b800600440158f93000200ec4dc89d71392029458489f5022227ec096807c80573e4c015403980064b72016c4af196100ae01c824b035e004c04c8001000612f463a802b09c23a6c9248f471b62027c27f8b20805731d400184bd007206bc000802b0076092c590809f1bd2492480b802c8057000c63a84bd035e00ec01586a1011606bc00184bd18ea00ec01586a1002600e4000868725b6018402783ab218e291a027c24b2492000c1bf92db14ba065c0cc895b02b20c1a015c001000650b475792db00c200ac1d280c8807713a4120825a8073004c0008003007213a420d84bd18ea28c427f8f888073004c000800300722c845128b51020a0d0479e84bd09fe3d1a01cc001002600e463a8003097a06bc01d804f14620ae474d92db00ae523c2e792bb0361015e5b08b7f07322622027cc75035e114c0008003097a13fc75880611efd00ee35083411f1a13fc5184039883628f47cf8a30806f27241cf89fa805f0e445a840018076013c353802f000206a401c806f07e61a1c01b404f807201bc04c94e9005e00040d48039007601bc1f986870d3e00de208803708ce2dcc2418056805f00e45d0806e80030004027803b1f2600bc05d8003097a0a0474d402f8002013c001802e809f00ec0018f93007201bc1f992dd08da0ae40dd92e102a60564178942300060a0472c81db1c7900fe00184bc8003545c1f9846d0bbe1a1c08f803f009e05dc01d84d702ce02340018011007201bc7c984e9097a016c0cb819506fe4bec9708de300020e6c0c882e3174e2ff4181865b1dd6508c0f882830b12018c2bf925480c7063c6de87290fea15e43648063069e31d2031cda906a2368a02dc03b0d0e00fc02784d7007201bc208846700af032c17181a5060204dc1878934809f0fcc0d88b72807f177c34380368077096c2ef800080730b241f9880500063f4c1a18f930026004400f8281097a27fc2808f46805f0a04045401f9f260b2400f8003029a000c1648013002200bc32e801f09663e8c63188191f3a1ec44619231215e00e44de8997138612040ef40398592004c0018011005e007c14789dd0b220de42da89b2805f007c1648013000600444f1831313ae0b6c48c84f900cd007e7e9801906260b24001802f097a12cc2808fa318c620647ce90af1e3a1b248ce801e805f000c164801313ae3cf44d382ad0d0a0c4c32382db1f4211f440d809d0ebe15042a1929b13ea07844fd401f8aca004c00c801f00060a044cc8c630cd2275a00fc0031e7a007c2748fa30cc211f440d87b7005e267c8b38994805f191c34282ad18c6203c2a08f9313e9007ea16825b072a3e8c40d87b70ebe007c4b3929a803f267c8b389950bd610fc1f68429068609cc41040198022000e36686c30005002e1a18014800701cc02d8003001601c401c80190026014c4cc89cf13a6217c43180208033002c01c8071005e000c01d801f00a600644d1834f055a2d144d140198016014c00c80b7000500ee01c8003001601c4036801300a6265442c89b510b6008201cc0710016000c19f8039003e014c4b889b1136a0c4caa2865d0142162498240398016004c00c84c904ae000c005807100a600e405b89f08073002c02980190992095c1ef833f000614342e9838300721f443e7910d0f3e1ecc46e8fb3206a100491a803f108a25ec1e0859501b6064c88340398032132412b89ef0007002c00c84c900e2004c001401f8026002e366804f007654ec13b8019099201c428680570bbe246c03182b90c0e18346f994df054a0a8c00f800b036e22942838f711bae3e1c0238039032a01fc741401f85460a94292801f07ae091c0ae815705e6325c0d040639236080a02dc6cd0029015e36680570132177c355801913ae11fca9d89b900e227d4264850d13fe4654258805b29c20d2a02bc6cd009e00eca9d8277003201c402b80631236026c5888a1715d2027c44885890b160c52031c0570d9a54ec9a98aca80af14341b1401980e21b343438057277a08bc27386ad009e0d0c2f682a905b2006202bc0570a1a018c01189e280c7015c48d801313c5015e03886cd00ae08bc48d801313b61b341178013130e42cc33289df053625d4aa2817f2609015e366868f00c617d4041801300ea139c3568057016a01ac12d86a30002271424589ba80eb020c0098075130d020e03185f10d9a1a1c02784e70406079c4ee406381061b34031804f09ce143401189de81071b34031804f09ce005c01d953b04ee0b24041834f00e21974322904d107e20f441d8843221a1ecc3dc876f0dca177c6f980910ce612b400581a906be0a5430640918c8a1b342868589039a1704307859f052a0d7c1ad84970ce202440d691f922e2290a048c2330fde0c9c7318ea080c7004c041834f00e202444ef85df00261b3434393bd0d5a021c4da834313a627c45088167246e)) (q (ReplayFast.packedGroup 6 0x6bc00f80290bbe0004343802b05ae032c0d281a3020e0b0a016d2bf033d00ae00f83b68053000c719800a803f002c001801f1c6600b400f801d000a000c014802b00024b74471808d07b645240e5402d805213e4015c00325ba531a014cc75003f002c00f8003000a00440098029063a0014001801300524b7400094d8803f007c005802b0072000c0008853298d00ae2808018803f0014001832f0021002e00180c7000a000400f800b0d8e2f44006802d00522c4401588990fb631d44d04029800a000c19e8028805b000c0638005035e0edc015c00b0d8e007c00180c7000213e45e8400b8016007c00693530cd22c44119800500022f440b58003018e06bc27c80a711321c9c3ea87c30fb62d4485d9149065a31d45d984bd1712186c73d8eb10a3240ec0cb81950862010200fc00d0002007c0158e5d15e100ae00f800d00021a1c01585f103ce2f22015c01f0002002c00180c7000a06bc1a782330d721f64280923b002d007e00180c709fa001419781af001a0edc00f935315ca4b748ec401f803e000c06384fd000a06bc1db8029065e2b9496e84af1e8d007e350800d067a000c0638005035e13f41db832f25ba00b47c4400d80260012005c00b0cd2001400e80010006003412b8a6500224b6433281af065500360058669000a00740018a6500220cbc50a400b803a000452240058bbe0014005801f0c1a1824007815f04e10016363801f001a002c002800113fe0d3c2ef89a3005600cc82485890229007e00180011f26251a006c5df1f26000c00f8053002212cc0058687001a16242ff802f03ce3cd4000803113c627ec4e48037090217cc4134031800a00041a78591133601444cb402f803e3974029400d803e014c72e800500060044259800b00024b143058451001a278c4fd8439139212543e589b8801b12cc33080a30be2010a005c0050002000c0058031128e177c300802b003e0034029402b93fe00bc07b400d813200c400586050c021a1c00e80490bbe00040018947002212cc00686a1067a4b14015897d13c6269c4fd8233006a26e42ed915d0fa21f3c3aa87b91f9201144fa40359f5e109c97789c907b20cec3e3848c80570014018800b0c02000c96286050d0e007402485df0002251c008834f0b22266c85780511076265c832920322ba2652006c003002212cc002803100160b6c3008687003a012400089471cba4b14006834f0b22266c85785f100a2120402f883d241a463c17a83290f8a0f7c1d9802b094d0036001809907ba0b6c000800d085a032c01f8deb024636c2018c6c700171b0c0008003128e002c0028011006200fc7c684b3009900c60008003128e177c9a98053003e00be4ef89ff09024b1452a8fd513ee0f640b387cd215d002e301822b003a00bc00580310006004434381e70b4a4efc96d89308063007400186870c0600bc00582a50bbe00041ab92c10b421b0c4a38079026e0c0c1438283023e09fc023935f034900be2ef8003002200049a9805314aa007c1ec89df09f2120401792c113ee132c836884111e21b0c4ff402f803a4d4c029801f12f6177c4f880a903a63b42002c03f000600040028f9313be004425989471eb900160018011000a12cc9348003000a0044259802f0d4200fc795402f800a000c00884b31b4100160028003002213e400e897b046619a416d89ff11ee1aec3de87c910761dbc19388010c2a0c344e940058006004400289a3096600bc4d386c724d100be47b805920da16cc3f340058bbe000c00884f91cba014c00f8005055e27fc47b906d22ba26d452a824305220f649ad8338800b0014001801109f241fa002c053003e000c00884f900024e6416d89ff04c61aec0b3883d000a0ccc155889b04ad00ae00180110366116405787ae801f3d940078eb8803b19a40018031035200ac008800105b600ec00e803500a6007c4ff848122ba0ca483684af04ae03dc47b401d805600740008003005e277a01dc02b0002000c00e802f136900c67c9802b0002000c0188167003a00bc015800113be27fc131834f241e268a01ac003003a000435a4031800600ac008801d0002228c01a834100a6007c4ef89b513461204018866913fd00d60018011003a000427784bd18dd00be00f86b500a500ae00e80010006091200ec01d0826004a00ec003003a007c029840d0d8e00044a384bd05020d047a3401d803a3e4c4ff401d8d0e007412989c4803b000492f89de800300d4015834f003200ec164801d000219740278501246220f43d987c520fa076c2024001803a00ac359803b006a0d3c00c800100aa106c274802f08c2228202ac01d000600ac359803b006a0d3c00c80010d0e013c16d8281138a0404439887712f611f42fa900304660f540bd883d0efa0ad415987c506ba41f47f6853502660e6c1ce89f70e2e291c10086d5090a120c03d8026809f00ac00e8035069e118400c401d805600ec01a834f003201542819003107621043b786e3009e274c0d78fdf003a13a420d80571471013e00c84b3009d015e9be9068809f00ec02b805b0836013c4b9405b80aa006401584e90e360412027c057006a00ac1a7801900aa140c801883b0ede20f43dc87c50bea1994000823315d60f5419387ef003a1f8430f816709d216242528fc70736013c09740578056006402a81af17b9) (q (ReplayFast.packedGroup 6 0x4002803b00120ae47c9803d19b603cc0ea92e1203e0bcc33581e517d500261bf92db0afa054c8168f93007a50f2002c001002646f48409477000e3f4c83d868d25b600f49688059032a05d40028a4726ee0b7403c802906da03cc0344005a0f600f402c81751fa60014016802f11c6005c7c74005800241ec01e8059032a4b6c96880250752009a000c0011fa63e4c01e84bd009d0006003803b1f26004c01e8011001a0b9c00080050012112c00d804f001600e41f68f05001e08fc11d825f1c92084c01f8033148e4b7a007c5e3033a09ea006c4bd000e00447c9803d1262112c01d8013001e2e9c0f1816512620034225400f80260c6c18c800d8642002a003c02b0069000601e8011009200046bd4005926200046fe40038032000c00282bb000e21ac01b40078006001c00f800505761a347e8816703ce46440184005808200147d34007a0f60062001c00700060064359803d001a0aec43580070022000c28086b30039001e00780150032000c0038020802b003c0018019002a277c70188291f3a41540ff89bc802b030c001cf93000601440084003803200548de80031f261f94414908513fe190400781ff13c62724619956907c6133c4dc8167017d00560208023002901060038018804f01040238e57093e3dda006c00d0089003e7e98042801b0054003cf93237a004c11e8fb9001a09a419190572092045c91682bf0d1a5314866824f038a065c6748163001e2e94003856505f609f2006c23d20ae05d441082a1047a0b3490894531a6d001e840823d20ae05d4013800d007a46f400985e3000e182c1b5852d272a05a402640499b0232d42888d70808b004c00c404380560062020c39b14be4b54023403f89ae047200dc01b009100e600d804480670fdc025402f99f60a12016c24308ae1a341269049026217f4843401d807a00a47c7400d866a00f2001c00d1f263b14001400d9f26007401589751fa60032015c50d008500864bd8be112e9000e7c9850d0006010c4be4003803a143402180031fa625d200ec50d0086023a00ccf93001b00740068019004246740184021801a007c00e834f20ee20f43e2856f00720084017850b073e240c0194021801a016c008801d003e0d3c84480cb005a43342349123007602348048f288033007c1a780390032008401890770b1620f43dc8054804300e401f801f00560064010805300ae010401b4057807e007c01580190042014c15c86430cba0d3c2839231299a20f202acff30065003600e805f001a19741a78619012e0ab4029806100aa015c11c82a1298a48b40f889c308061bf42c48c431381015e00e805f07d6003602e801100aa008c361800d00ae27d2011cf93004501861e3805480bf01541e38055003a3e4c4ff89c5069e189429d805310761b7c89689f11886167468089f680bb3e4c02dc50d003a00f41fd805080ab3e4c001801d00760154011834f066a3cb202ac03b00a900d67c98054803b01744d18f93134e016c4ca80350c820074008846908221cf44cd405d932e3e4c4d3805b132a00d42fa88f91345016e00e801100b642244cb405b806a268c00e80111f26017c4d3899b0cba016a00ec06100c6017400e40639332140403180350c9601dc3e28fed073646b47e684512aca266cab79335132d018e32e89a280bb01744d1405f80be01867c989a680bf04344cb909107da1a2c01a89a30c820df482a883d10761ee436f916b225a25bc4cf89991fe61624951405d8bc2197401a864106fa140402e85d100ee267ca98899880bb12cc28083fd0cba00d4320885510a2266402e8af90d3601dc41487b91f3a230c33b405b903e266202cd08b292e0052020c68b03cd00560028014801b27fc330801f13ae12c4006805318861624673400d93ae01041648015001a27fc00f823d1046014c18989d728fa206ca69905720ca1b7c4f181671251015e00f89ff0c820b6c2e8942b13ae02ac41782e509621ee44dc88ef0ce5008e055803c803b00747c980231595007600e8f931596015c32e8ac6803b0074325810480af00747c98acb00b21adc41d86df225a2b0c8b58a0d158e015c62185890b3a1b247c98acb215e20f43dc8ff30209008e280802280b33e4c56585f50be2024c55d405780262652011c0231329015601e801480a3007c04289fe800350840008080809f000404a404d80020192024c0010561011600087108087000406240418002554a01fc00110f500f600086ce807700041a44039800227f201bc00113c100d600089a4806700044ea4031800227e2017c001138d00b600089b68057000443f4029800213c200fc001140100760008ac8803300044f94017800213ca006c001068d002e00084f6800b00041a64003811200063348003003e002c00c8001097a02c2000c005002602642ef800b0d62000c00083a70016003400f8005002600040018011035e3a7c72e803d069e3a5a005c005003e00040018011035e002c47183b6801700140058013067a007c2ef80010d0e0b0c0838e6880170014006801f001600040018011035e007427e80171e7a00a425e8eae8053002c0018001000a0044006801d09fa005c79e81af003e1a84045401d8052007c002801d0d4202cc1db8951030e00b46eb4029800a007c00e8c27005a30a2006c0291cba0032014c029000a) (ReplayFast.packedGroup 0 0xc01580070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35756 : (runProg 6 (evenMask 217) (s35756,get4 s35756 0) p35756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h87 h91 h96 h106 h111 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u107 := (R u43 Z2189 43)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R Z4903 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1945 u46 46),Z5966,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2903 120),(R Z7030 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4044 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,(R Z5363 u106 106),Z1128,Z1128⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6254 u30 30),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1387 91),Z5572,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2407 43),Z6510,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3384,(R Z7674 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z645,(R Z4787 u78 78),Z645,Z645⟩,⟨Z1726,(R Z5744 u124 124),Z1726,Z1726⟩,⟨Z2649,(R (R Z6708 u64 64) u111 111),Z2649,Z2649⟩,⟨Z3620,(R Z7836 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5132,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R Z6026 u64 64),Z1971,Z1971⟩,⟨(R u57 Z2929 57),Z7123,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z249,Z4186,Z249,Z249⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z5394 u124 124),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u43 Z2198 43),(R Z6314 u95 95),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3200,(R Z7451 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z462,Z4623,Z462,Z462⟩,⟨Z1458,Z5662,Z1458,Z1458⟩,⟨Z2491,(R (R Z6554 u30 30) u46 46),Z2491,Z2491⟩,⟨Z3443,(R (R Z7727 u46 46) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R Z4821 u78 78),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1788,(R Z5773 u106 106),Z1788,Z1788⟩,⟨(R u120 Z2704 120),(R Z6819 u30 30),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5166,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2007,(R Z6098 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2947 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4379,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5525,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z6370,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R (R Z3259 u95 95) u119 119),(R Z7518 u46 46),(R (R Z3259 u95 95) u119 119),(R (R Z3259 u95 95) u119 119)⟩⟩,⟨⟨(R u4 Z554 4),Z4672,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1544,Z5692,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6606,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R (R Z7756 u30 30) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z828 1),(R Z4853 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1837 4),Z5823,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6859 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4010 u78 78) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,Z5186,Z1105,Z1105⟩,⟨Z2058,Z6174,Z2058,Z2058⟩,⟨(R u57 (R u43 Z3002 43) 57),(R Z7333 u30 30),(R u57 (R u43 Z3002 43) 57),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4502 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z5545 u106 106),Z1328,Z1328⟩,⟨Z2346,(R Z6454 u30 30),Z2346,Z2346⟩,⟨Z3333,(R Z7640 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z590 68),(R Z4723 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5716 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6670 u64 64),Z2601,Z2601⟩,⟨Z3566,(R (R (R Z7791 u46 46) u95 95) u111 111),Z3566,Z3566⟩⟩,⟨⟨Z899,(R Z4881 u78 78),Z899,Z899⟩,⟨(R u53 Z1881 53),(R Z5851 u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6970 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z5082,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1950 u46 46),Z5982,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7049 u46 46),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4048 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1167 87),Z5368,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2138,Z6274,Z2138,Z2138⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7430 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4558 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),(R Z5578 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,(R Z6530 u64 64),Z2415,Z2415⟩,⟨Z3390,(R (R Z7682 u46 46) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z4792 u78 78),Z657,Z657⟩,⟨Z1736,(R Z5751 u124 124),Z1736,Z1736⟩,⟨Z2666,(R Z6738 u30 30),Z2666,Z2666⟩,⟨Z3633,(R (R Z7843 u46 46) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z5140,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨(R u121 Z2933 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z270,(R Z4274 u106 106),Z270,Z270⟩,⟨(R u120 Z1224 120),Z5398,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2213 43),Z6330,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3205,(R (R Z7460 u64 64) u95 95),Z3205,Z3205⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4638 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5667 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2495,(R Z6561 u30 30),Z2495,Z2495⟩,⟨Z3455,(R (R Z7735 u30 30) u95 95),Z3455,Z3455⟩⟩,⟨⟨Z758,(R Z4838 u78 78),Z758,Z758⟩,⟨(R Z1815 u107 107),(R Z5778 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2722 53),Z6834,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3985 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z5171,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2026 u119 119),Z6118,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 Z2951 57),(R Z7228 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u87 Z323 87),Z4396,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1288,Z5530,Z1288,Z1288⟩,⟨Z2295,(R Z6386 u46 46),Z2295,Z2295⟩,⟨Z3293,(R (R Z7527 u30 30) u46 46),Z3293,Z3293⟩⟩,⟨⟨(R u4 Z561 4),(R Z4683 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5699 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6622,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,(R (R Z7762 u30 30) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4858 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5829 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z6873 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4020 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,Z5329,Z1113,Z1113⟩,⟨(R u120 Z2064 120),Z6202,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7357 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4510,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1332,(R Z5550 u106 106),Z1332,Z1332⟩,⟨Z2382,Z6470,Z2382,Z2382⟩,⟨Z3351,(R Z7645 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z607,Z4730,Z607,Z607⟩,⟨(R u65 Z1689 65),(R Z5729 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z6678 u111 111),Z2608,Z2608⟩,⟨Z3585,Z7810,Z3585,Z3585⟩⟩,⟨⟨Z913,(R (R Z4886 u78 78) u124 124),Z913,Z913⟩,⟨(R u117 Z1900 117),Z5856,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),(R (R Z6992 u30 30) u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5108,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5994 u95 95),Z1957,Z1957⟩,⟨(R u57 Z2914 57),Z7084,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4146,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z5374 u106 106),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R Z2157 u46 46),Z6286,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7440 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z436,(R Z4570 u106 106),Z436,Z436⟩,⟨(R u32 Z1406 32),(R Z5585 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2461,(R Z6538 u30 30),Z2461,Z2461⟩,⟨Z3417,(R Z7687 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4797 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1760 u106 106),(R Z5763 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2675,(R Z6744 u46 46),Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),Z5147,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1984,(R Z6062 u30 30),Z1984,Z1984⟩,⟨(R u121 Z2938 121),Z7147,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4294,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5405 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2245 43),Z6342,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3209,(R Z7480 u111 111),Z3209,Z3209⟩⟩,⟨⟨Z493,Z4646,Z493,Z493⟩,⟨(R Z1495 u95 95),Z5680,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2499,(R (R Z6568 u30 30) u64 64),Z2499,Z2499⟩,⟨Z3470,(R (R (R Z7740 u30 30) u64 64) u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u32 Z777 32),(R Z4843 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1822 4),(R (R Z5786 u106 106) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z6843 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3993 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5176,Z1088,Z1088⟩,⟨Z2030,Z6142,Z2030,Z2030⟩,⟨(R u57 Z2955 57),(R (R Z7254 u30 30) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4416,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),Z5535,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2320 u46 46),Z6418,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3317,(R (R Z7565 u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),(R Z4698 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),(R Z5706 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2560,(R Z6638 u46 46),Z2560,Z2560⟩,⟨Z3527,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z879,(R (R Z4863 u78 78) u106 106),Z879,Z879⟩,⟨(R u68 Z1860 68),(R Z5836 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4032 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,Z5339,Z1117,Z1117⟩,⟨(R u120 Z2070 120),(R Z6218 u46 46),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3072,(R (R Z7366 u46 46) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z377 68),Z4522,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5563 u124 124),Z1337,Z1337⟩,⟨(R (R Z2397 u78 78) u106 106),Z6486,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7649 u30 30) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z620 u15 15),(R Z4756 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1700 65),Z5733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,(R Z6688 u64 64),Z2622,Z2622⟩,⟨Z3593,(R (R Z7816 u64 64) u111 111),Z3593,Z3593⟩⟩,⟨⟨Z917,(R (R Z4891 u78 78) u124 124),Z917,Z917⟩,⟨(R u117 Z1909 117),(R Z5866 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5127,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,Z6010,Z1965,Z1965⟩,⟨(R u57 Z2921 57),Z7107,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z237,Z4168,Z237,Z237⟩,⟨(R u32 Z1196 32),(R Z5380 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2162 u46 46),Z6302,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7447 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z453,(R Z4586 u106 106),Z453,Z453⟩,⟨(R u91 Z1422 91),Z5656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2476 u46 46),(R Z6546 u30 30),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3425,(R (R Z7702 u95 95) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4816 u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1764 u106 106),(R Z5768 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2690,(R Z6775 u46 46),Z2690,Z2690⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5154 u106 106) u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1998,Z6082,Z1998,Z1998⟩,⟨(R u121 Z2943 121),(R Z7163 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4310,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5417,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2258,Z6354,Z2258,Z2258⟩,⟨(R Z3233 u64 64),(R (R Z7487 u64 64) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4662 u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1499 u95 95),Z5685,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2503 u111 111),(R (R Z6586 u46 46) u95 95),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3477,(R Z7749 u30 30),Z3477,Z3477⟩⟩,⟨⟨(R u79 Z793 79),(R Z4848 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1831 4),Z5818,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z6851 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4001 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1101 u30 30),Z5181,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),(R Z6154 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2981 121),(R Z7286 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4482,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z5540,Z1316,Z1316⟩,⟨Z2330,Z6442,Z2330,Z2330⟩,⟨Z3323,(R (R Z7596 u30 30) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z583 68),Z4707,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5711 u106 106),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2582,Z6654,Z2582,Z2582⟩,⟨Z3550,(R (R Z7783 u46 46) u95 95),Z3550,Z3550⟩⟩,⟨⟨Z888,(R Z4876 u78 78),Z888,Z888⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z6900 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4040 u78 78) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,Z5356,Z1124,Z1124⟩,⟨Z2078,Z6234,Z2078,Z2078⟩,⟨Z3076,(R Z7388 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z389 1),Z4532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),Z5567,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u43 Z2402 43),(R Z6494 u30 30),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3375,(R (R Z7657 u95 95) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z639 79),(R Z4762 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1717,Z5738,Z1717,Z1717⟩,⟨Z2637,(R (R Z6698 u46 46) u64 64),Z2637,Z2637⟩,⟨Z3613,(R (R Z7827 u46 46) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R Z4896 u78 78),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u117 Z1917 117),(R Z5914 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2898 120),(R Z7021 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 (R u87 Z961 87) 91),Z5077,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R Z1946 u46 46),Z5970,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2904 120),(R (R Z7031 u46 46) u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4045 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1156 87),Z5365,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u121 Z2126 121),Z6262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7396 u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5574 u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2409,Z6514,Z2409,Z2409⟩,⟨Z3385,(R Z7677 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u78 78),(R Z4788 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨(R Z2660 u119 119),(R Z6710 u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3625,(R (R Z7837 u46 46) u111 111),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5135 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,Z6034,Z1972,Z1972⟩,⟨(R u121 Z2930 121),(R Z7127 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z250,Z4258,Z250,Z250⟩,⟨(R u120 (R u87 Z1215 87) 120),Z5395,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R u43 Z2207 43),Z6318,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3202,(R (R Z7452 u30 30) u64 64),Z3202,Z3202⟩⟩,⟨⟨Z464,Z4624,Z464,Z464⟩,⟨Z1459,(R Z5664 u106 106),Z1459,Z1459⟩,⟨Z2492,(R (R Z6556 u30 30) u46 46),Z2492,Z2492⟩,⟨Z3445,(R (R Z7729 u46 46) u64 64),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R (R Z4823 u78 78) u124 124),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1803,(R Z5774 u106 106),Z1803,Z1803⟩,⟨(R u120 Z2705 120),Z6824,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5167,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2010,(R Z6100 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2948 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4380,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5526,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6374,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u119 119),(R Z7521 u64 64),(R (R (R Z3261 u95 95) u111 111) u119 119),(R (R (R Z3261 u95 95) u111 111) u119 119)⟩⟩,⟨⟨(R u4 Z555 4),Z4674,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5695 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6610,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R (R Z7758 u30 30) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z833,(R Z4854 u78 78),Z833,Z833⟩,⟨(R u4 Z1838 4),(R Z5825 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6860 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4011 u78 78) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1107,(R Z5190 u124 124),Z1107,Z1107⟩,⟨(R u120 Z2059 120),Z6178,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3010 57),(R Z7339 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4506,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5546 u106 106),Z1329,Z1329⟩,⟨(R Z2347 u111 111),(R Z6456 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3337,(R Z7642 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R Z4726 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨Z2602,(R Z6673 u46 46),Z2602,Z2602⟩,⟨Z3568,(R (R (R Z7793 u46 46) u64 64) u95 95),Z3568,Z3568⟩⟩,⟨⟨Z901,(R Z4882 u78 78),Z901,Z901⟩,⟨(R u53 Z1885 53),Z5852,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6972 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z5087,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z7064 u46 46),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4126,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z5370 u124 124),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z2140,(R Z6278 u46 46),Z2140,Z2140⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7431 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4562 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5579,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u43 Z2418 43),(R (R Z6533 u30 30) u95 95),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3412,(R Z7683 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z663,(R Z4793 u78 78),Z663,Z663⟩,⟨Z1738,Z5752,Z1738,Z1738⟩,⟨Z2668,Z6740,Z2668,Z2668⟩,⟨Z3635,(R (R Z7845 u46 46) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5141,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,Z6054,Z1976,Z1976⟩,⟨(R u121 Z2934 121),(R (R Z7134 u30 30) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4275 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R Z5400 u124 124),Z1235,Z1235⟩,⟨(R u43 Z2215 43),(R Z6334 u46 46),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3206,(R Z7475 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R Z490 u106 106),Z4642,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5669 u106 106) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2496,(R Z6562 u30 30),Z2496,Z2496⟩,⟨Z3456,(R (R Z7736 u30 30) u95 95),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4839 u78 78) u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1816 u107 107),(R (R Z5780 u106 106) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2723 53),(R Z6835 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3986 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,Z5172,Z1076,Z1076⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6129 u30 30),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u57 Z2952 57),(R Z7234 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4398,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1291,Z5531,Z1291,Z1291⟩,⟨(R Z2316 u46 46),Z6394,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u120 Z3298 120),(R (R Z7530 u30 30) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4689,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1551 u78 78),Z5700,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z859,(R (R Z4860 u78 78) u106 106),Z859,Z859⟩,⟨(R u68 Z1854 68),Z5830,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R Z6874 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4022 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5330 u106 106),Z1114,Z1114⟩,⟨Z2065,Z6206,Z2065,Z2065⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7358 u30 30) u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4511,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,Z5559,Z1334,Z1334⟩,⟨Z2388,Z6474,Z2388,Z2388⟩,⟨Z3352,(R Z7646 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z609,Z4731,Z609,Z609⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z6682,Z2609,Z2609⟩,⟨Z3587,(R Z7811 u64 64),Z3587,Z3587⟩⟩,⟨⟨Z914,(R Z4887 u78 78),Z914,Z914⟩,⟨(R u117 Z1903 117),(R Z5860 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R Z6996 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z5109,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,Z5998,Z1959,Z1959⟩,⟨(R u57 Z2917 57),(R Z7085 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4150 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z5375 u106 106),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R Z2159 u46 46),(R Z6290 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7441 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4578 u106 106) u124 124),Z440,Z440⟩,⟨(R u32 Z1407 32),Z5586,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2463,(R Z6541 u30 30),Z2463,Z2463⟩,⟨Z3420,(R (R Z7693 u30 30) u46 46),Z3420,Z3420⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4798 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1761,(R (R Z5765 u106 106) u124 124),Z1761,Z1761⟩,⟨Z2680,(R Z6745 u111 111),Z2680,Z2680⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5149 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1985,Z6070,Z1985,Z1985⟩,⟨(R u121 Z2939 121),(R Z7148 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4302 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1253 57),Z5407,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2248 43),(R Z6346 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,(R Z7482 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4648,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1496 u95 95),Z5681,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2500,(R Z6570 u95 95),Z2500,Z2500⟩,⟨Z3471,(R Z7743 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R u32 Z778 32),(R Z4844 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1825 4),(R (R Z5787 u106 106) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3994 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1097 u30 30),Z5177,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R u57 Z2956 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),Z5536,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2321,Z6422,Z2321,Z2321⟩,⟨Z3318,(R Z7568 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z577 68),Z4702,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1612 32),Z5707,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2573,(R Z6642 u111 111),Z2573,Z2573⟩,⟨Z3530,(R (R Z7768 u30 30) u64 64),Z3530,Z3530⟩⟩,⟨⟨Z882,(R (R (R Z4865 u78 78) u106 106) u124 124),Z882,Z882⟩,⟨(R u68 Z1862 68),Z5837,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z6879 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4037 u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,Z5352,Z1119,Z1119⟩,⟨(R u120 Z2072 120),(R Z6222 u111 111),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3073 u64 64),(R Z7373 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4524,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,Z5564,Z1338,Z1338⟩,⟨(R Z2398 u78 78),(R Z6490 u64 64),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3359,(R Z7650 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4758 u78 78) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1703 65),(R Z5735 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R (R Z6690 u46 46) u111 111),Z2623,Z2623⟩,⟨Z3594,(R Z7819 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z4892 u78 78),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u117 Z1911 117),(R Z5867 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R (R Z7005 u46 46) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5128 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z6014 u46 46),Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R Z7108 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z242,Z4170,Z242,Z242⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5381 u106 106),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u43 Z2194 43),Z6306,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7448 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z456,(R Z4588 u106 106),Z456,Z456⟩,⟨(R u91 Z1423 91),Z5658,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6549 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3427,(R (R Z7704 u64 64) u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z742 79),(R Z4818 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5769 u106 106),Z1765,Z1765⟩,⟨(R Z2691 u56 56),(R Z6778 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5155 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2001,(R Z6086 u46 46),Z2001,Z2001⟩,⟨(R u121 Z2944 121),(R Z7164 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4374,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),Z5521,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨(R Z3234 u64 64),(R Z7502 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z546,(R Z4664 u124 124),Z546,Z546⟩,⟨Z1531,Z5686,Z1531,Z1531⟩,⟨(R Z2504 u111 111),(R (R Z6590 u95 95) u111 111),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3481,(R (R Z7753 u30 30) u64 64),Z3481,Z3481⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4849 u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),(R Z5820 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4003 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1102 u30 30),Z5182,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2054 u56 56),(R Z6158 u111 111),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2999,(R (R Z7291 u64 64) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z347 4),Z4486,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,Z5541,Z1325,Z1325⟩,⟨(R Z2342 u111 111),(R Z6446 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3325,(R Z7633 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z586 68),Z4708,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5712 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2585,(R Z6658 u46 46),Z2585,Z2585⟩,⟨Z3555,(R (R Z7787 u46 46) u95 95),Z3555,Z3555⟩⟩,⟨⟨Z890,(R Z4877 u78 78),Z890,Z890⟩,⟨(R u53 Z1874 53),(R Z5844 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z6914 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3759⟩⟩,⟨⟨⟨Z175,(R Z4041 u78 78),Z175,Z175⟩,⟨Z1125,Z5357,Z1125,Z1125⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R Z3077 u64 64),(R Z7389 u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4534,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1376 91),(R Z5569 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2403,(R Z6498 u95 95),Z2403,Z2403⟩,⟨Z3376,(R (R Z7659 u64 64) u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4765 u78 78) u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1720,(R Z5740 u124 124),Z1720,Z1720⟩,⟨Z2639,(R (R Z6700 u46 46) u64 64),Z2639,Z2639⟩,⟨Z3614,(R (R Z7831 u64 64) u111 111),Z3614,Z3614⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R Z4897 u78 78),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1919,Z5954,Z1919,Z1919⟩,⟨(R u120 Z2900 120),(R Z7023 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5080,Z970,Z970⟩,⟨(R Z1948 u46 46),Z5974,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2905 120),(R (R Z7035 u64 64) u111 111),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4046 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1158 87),Z5366,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2128 121),Z6266,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7424 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4550,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5575,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u43 Z2412 43),(R Z6518 u46 46),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3386,(R Z7678 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z653,(R (R Z4789 u78 78) u106 106),Z653,Z653⟩,⟨Z1734,Z5746,Z1734,Z1734⟩,⟨(R Z2661 u119 119),(R Z6727 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3629,(R (R Z7839 u46 46) u64 64),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z5137,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,Z6042,Z1973,Z1973⟩,⟨(R u121 Z2931 121),(R (R Z7128 u30 30) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z251,Z4266,Z251,Z251⟩,⟨(R u120 (R u87 Z1218 87) 120),Z5396,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R u43 Z2210 43),Z6322,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3203,(R (R Z7457 u46 46) u95 95),Z3203,Z3203⟩⟩,⟨⟨Z469,Z4626,Z469,Z469⟩,⟨Z1464,(R Z5665 u106 106),Z1464,Z1464⟩,⟨Z2493,(R (R Z6557 u30 30) u111 111),Z2493,Z2493⟩,⟨Z3446,(R (R Z7731 u64 64) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R Z4824 u78 78),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R Z1813 u107 107),(R (R Z5776 u106 106) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2716 u124 124),(R Z6825 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3979 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5169 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨(R u57 Z2949 57),(R Z7184 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4382 u106 106),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1279 121),Z5527,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6378,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u119 119),(R (R Z7522 u30 30) u95 95),(R (R (R Z3263 u95 95) u111 111) u119 119),(R (R (R Z3263 u95 95) u111 111) u119 119)⟩⟩,⟨⟨(R u4 Z557 4),Z4676,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1548 u96 96),Z5696,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,(R (R Z7759 u30 30) u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4856 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5826,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6862 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4012 u78 78) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,(R Z5191 u124 124),Z1108,Z1108⟩,⟨Z2061,(R Z6193 u30 30),Z2061,Z2061⟩,⟨(R u57 (R u43 Z3011 43) 57),(R Z7342 u64 64),(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4508,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R (R Z5548 u106 106) u124 124),Z1330,Z1330⟩,⟨Z2376,(R Z6458 u95 95),Z2376,Z2376⟩,⟨Z3339,(R (R Z7643 u30 30) u95 95),Z3339,Z3339⟩⟩,⟨⟨Z595,(R Z4728 u124 124),Z595,Z595⟩,⟨(R u1 Z1663 1),Z5726,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,(R Z6674 u46 46),Z2606,Z2606⟩,⟨Z3569,(R (R (R Z7795 u64 64) u95 95) u111 111),Z3569,Z3569⟩⟩,⟨⟨Z908,(R Z4883 u78 78),Z908,Z908⟩,⟨(R u53 Z1888 53),(R Z5854 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),(R Z6981 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z5103,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1952,(R Z5989 u30 30),Z1952,Z1952⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z7072 u30 30),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4134,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R u87 Z1178 87) u119 119),Z5371,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2145,(R Z6280 u46 46),Z2145,Z2145⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4564 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5580,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2454,(R (R Z6534 u30 30) u95 95),Z2454,Z2454⟩,⟨Z3413,(R (R Z7684 u46 46) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4794 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R Z5761 u106 106),Z1744,Z1744⟩,⟨Z2669,Z6741,Z2669,Z2669⟩,⟨Z3637,(R (R Z7847 u64 64) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z5142,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨(R u121 Z2936 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4282,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z6336 u46 46),Z2242,Z2242⟩,⟨Z3207,(R Z7478 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4644,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1472 u30 30),(R Z5670 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2497,(R (R Z6565 u30 30) u64 64),Z2497,Z2497⟩,⟨Z3458,(R (R (R Z7737 u30 30) u46 46) u95 95),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z772 32),(R Z4841 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1817 u107 107),(R Z5781 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2724 53),(R (R Z6839 u30 30) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3987 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1077,Z5173,Z1077,Z1077⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6130 u30 30),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u57 Z2953 57),(R Z7237 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,(R Z4410 u124 124),Z334,Z334⟩,⟨Z1296,(R Z5532 u106 106),Z1296,Z1296⟩,⟨(R Z2318 u46 46),(R Z6398 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u120 Z3304 120),(R Z7557 u46 46),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4690,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5701,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6630,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3506,(R (R Z7764 u30 30) u46 46),Z3506,Z3506⟩⟩,⟨⟨Z864,(R (R Z4861 u78 78) u106 106),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5831,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6875 u111 111),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4026 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z5332,Z1115,Z1115⟩,⟨(R u120 Z2066 120),Z6210,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3060,(R (R Z7359 u30 30) u111 111),Z3060,Z3060⟩⟩,⟨⟨(R u68 Z372 68),Z4512,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,Z5560,Z1335,Z1335⟩,⟨(R Z2395 u106 106),(R Z6478 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3353,(R Z7647 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R u65 Z1694 65),Z5731,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6685 u64 64),Z2611,Z2611⟩,⟨Z3589,(R (R Z7812 u46 46) u111 111),Z3589,Z3589⟩⟩,⟨⟨Z915,(R Z4888 u78 78),Z915,Z915⟩,⟨(R u117 Z1905 117),(R Z5861 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z5112 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z6002,Z1961,Z1961⟩,⟨(R u57 Z2918 57),(R Z7091 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z225,Z4158,Z225,Z225⟩,⟨Z1182,(R Z5376 u106 106),Z1182,Z1182⟩,⟨Z2160,Z6294,Z2160,Z2160⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7443 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z447,(R (R Z4579 u106 106) u124 124),Z447,Z447⟩,⟨(R u32 Z1413 32),(R Z5653 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2472,(R Z6542 u30 30),Z2472,Z2472⟩,⟨Z3422,(R (R Z7696 u30 30) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z732 79),(R Z4814 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1762 u106 106),(R Z5766 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,(R Z6760 u46 46),Z2681,Z2681⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5150 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1986,Z6074,Z1986,Z1986⟩,⟨(R u121 Z2940 121),(R Z7149 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R Z4303 u124 124),Z281,Z281⟩,⟨(R u57 Z1254 57),Z5411,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,(R Z6348 u64 64),Z2254,Z2254⟩,⟨Z3231,(R (R Z7483 u46 46) u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u91 Z522 91),Z4653,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1497 u95 95),Z5682,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2501 u111 111),(R Z6578 u95 95),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3472,(R (R Z7744 u30 30) u46 46),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4846 u78 78) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1827 4),(R Z5788 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3995 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z5178,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2051 u56 56),Z6150,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2977 121),(R (R Z7261 u46 46) u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),Z5537,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2326,Z6426,Z2326,Z2326⟩,⟨Z3319,(R Z7577 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z580 68),Z4705,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1614 32),(R Z5709 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,Z6646,Z2576,Z2576⟩,⟨Z3531,(R (R Z7772 u46 46) u95 95),Z3531,Z3531⟩⟩,⟨⟨Z885,(R (R Z4866 u78 78) u106 106),Z885,Z885⟩,⟨(R u68 Z1863 68),Z5838,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4038 u78 78) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R Z5353 u106 106),Z1121,Z1121⟩,⟨(R u120 Z2073 120),Z6226,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3074 u64 64),(R Z7376 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4526,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z5565,Z1339,Z1339⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6492 u64 64),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3372,(R (R Z7651 u30 30) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z637 79),(R Z4760 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨Z2634,(R Z6694 u46 46),Z2634,Z2634⟩,⟨Z3595,(R Z7822 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z941 u27 27),(R Z4893 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1913 117),Z5868,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R Z7015 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5130,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,(R Z6018 u111 111),Z1968,Z1968⟩,⟨(R u57 Z2927 57),(R Z7114 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z244,(R Z4178 u124 124),Z244,Z244⟩,⟨(R u87 Z1209 87),Z5390,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u43 Z2195 43),(R Z6309 u30 30),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3197,(R (R Z7449 u30 30) u46 46),Z3197,Z3197⟩⟩,⟨⟨Z459,Z4621,Z459,Z459⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5660 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6550 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3428,(R Z7724 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4819 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u43 Z1776 43),(R (R Z5771 u106 106) u124 124),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u120 Z2693 120),(R Z6783 u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5156 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,(R Z6090 u111 111),Z2003,Z2003⟩,⟨(R u121 Z2945 121),(R Z7166 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z4377,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u121 Z1271 121),(R Z5522 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z6361 u30 30),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R Z3235 u64 64),(R Z7511 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4670,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1533,(R Z5690 u124 124),Z1533,Z1533⟩,⟨(R Z2505 u111 111),(R Z6594 u95 95),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3488,(R Z7754 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R Z4851 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z5821,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R (R Z6855 u64 64) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4008 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R Z5184 u124 124),Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z6162,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3000 57),(R Z7297 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4490,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1326,(R Z5543 u106 106),Z1326,Z1326⟩,⟨(R Z2344 u111 111),Z6450,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3327,Z7638,Z3327,Z3327⟩⟩,⟨⟨(R u68 Z587 68),(R Z4721 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5714 u106 106) u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2599,(R Z6662 u111 111),Z2599,Z2599⟩,⟨Z3563,(R (R Z7788 u95 95) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z891,(R Z4878 u78 78),Z891,Z891⟩,⟨(R u53 Z1877 53),Z5846,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6916 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4042 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,(R Z5360 u124 124),Z1126,Z1126⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6250,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3078 u64 64),(R Z7391 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4536,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1377 91),Z5570,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨Z3380,(R Z7666 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z641 79),(R Z4767 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨Z2647,(R Z6702 u111 111),Z2647,Z2647⟩,⟨Z3615,(R Z7833 u46 46),Z3615,Z3615⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4901 u78 78) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R u120 Z2901 120),(R Z7026 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5081,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),Z5978,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z7036 u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4047 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1161 87),Z5367,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6270,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7429,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4552,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5576,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u43 Z2413 43),Z6526,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3388,(R Z7681 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z654,(R Z4791 u78 78),Z654,Z654⟩,⟨Z1735,(R Z5750 u124 124),Z1735,Z1735⟩,⟨(R Z2665 u119 119),Z6737,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3632,(R (R Z7841 u64 64) u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5138 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,Z6046,Z1974,Z1974⟩,⟨(R u121 Z2932 121),(R Z7132 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z254,Z4270,Z254,Z254⟩,⟨(R u120 Z1221 120),Z5397,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u43 Z2212 43),Z6326,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3204,(R (R Z7458 u95 95) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R Z487 u78 78),Z4628,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5666 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2494,(R (R Z6558 u30 30) u111 111),Z2494,Z2494⟩,⟨Z3451,(R (R Z7733 u30 30) u95 95),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4825 u78 78),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1814,(R Z5777 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6828 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3980 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5170,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2024 u111 111) u119 119),Z6114,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u57 Z2950 57),(R Z7198 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4394,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1280 121),(R Z5529 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6382,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u120 Z3292 120),(R Z7526 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4682 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5697,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6618 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3500,(R (R Z7760 u30 30) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R Z4857 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5827,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z6870 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4018 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,Z5192,Z1110,Z1110⟩,⟨(R u120 Z2062 120),(R Z6194 u30 30),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 (R u43 Z3013 43) 57),(R Z7349 u46 46),(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4509,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R Z5549 u106 106),Z1331,Z1331⟩,⟨Z2377,Z6462,Z2377,Z2377⟩,⟨Z3341,(R Z7644 u30 30),Z3341,Z3341⟩⟩,⟨⟨Z599,Z4729,Z599,Z599⟩,⟨Z1680,Z5727,Z1680,Z1680⟩,⟨Z2607,(R Z6677 u111 111),Z2607,Z2607⟩,⟨Z3570,(R Z7809 u111 111),Z3570,Z3570⟩⟩,⟨⟨Z911,(R Z4884 u78 78),Z911,Z911⟩,⟨(R u53 Z1891 53),Z5855,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2785 117),(R Z6991 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z5107,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z5990 u30 30),Z1954,Z1954⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z7078 u46 46),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u65 Z212 65),Z4142,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z5372,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z2151,(R Z6282 u111 111),Z2151,Z2151⟩,⟨Z3158,Z7439,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z431 65),(R Z4566 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5584 u124 124),Z1394,Z1394⟩,⟨Z2459,(R Z6537 u30 30),Z2459,Z2459⟩,⟨Z3415,(R (R Z7686 u64 64) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4796 u78 78) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R Z5762 u106 106),Z1750,Z1750⟩,⟨Z2674,Z6743,Z2674,Z2674⟩,⟨Z3639,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5145 u124 124),Z1023,Z1023⟩,⟨Z1982,(R Z6061 u30 30),Z1982,Z1982⟩,⟨(R u121 Z2937 121),(R (R Z7141 u46 46) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z277,Z4290,Z277,Z277⟩,⟨(R u57 Z1244 57),Z5402,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2243 43),(R Z6338 u111 111),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3208,(R Z7479 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4645,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1479,(R Z5671 u106 106),Z1479,Z1479⟩,⟨Z2498,(R (R Z6566 u30 30) u64 64),Z2498,Z2498⟩,⟨Z3469,(R (R (R Z7738 u30 30) u95 95) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u32 Z774 32),(R Z4842 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1818,(R Z5782 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6841 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3988 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1082,(R Z5175 u124 124),Z1082,Z1082⟩,⟨(R (R Z2029 u111 111) u119 119),Z6138,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u57 Z2954 57),(R (R Z7253 u30 30) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z5534,Z1302,Z1302⟩,⟨(R Z2319 u46 46),(R Z6409 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7560 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4691,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1557 32),(R Z5705 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6634,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3517,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3517,Z3517⟩⟩,⟨⟨Z877,(R (R Z4862 u78 78) u106 106),Z877,Z877⟩,⟨(R u68 Z1859 68),(R Z5835 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6877 u64 64),Z2753,Z2753⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4028 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,Z5333,Z1116,Z1116⟩,⟨(R u120 Z2068 120),Z6214,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3061,(R (R Z7361 u30 30) u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z373 68),(R Z4514 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,Z5561,Z1336,Z1336⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6480 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3355,(R (R Z7648 u30 30) u46 46),Z3355,Z3355⟩⟩,⟨⟨Z619,(R Z4754 u78 78),Z619,Z619⟩,⟨(R u65 Z1698 65),Z5732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6686 u64 64),Z2613,Z2613⟩,⟨Z3591,(R (R Z7814 u46 46) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z916,(R Z4889 u78 78),Z916,Z916⟩,⟨(R u117 Z1907 117),Z5862,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R (R Z6998 u30 30) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5114,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u57 Z2920 57),(R Z7094 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z228,Z4166,Z228,Z228⟩,⟨(R u32 Z1193 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2161 u46 46),Z6298,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7444 u30 30) u95 95),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z450,(R Z4582 u106 106),Z450,Z450⟩,⟨(R Z1418 u27 27),Z5655,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6545 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3424,(R (R Z7701 u46 46) u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z733 79),(R Z4815 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1763 u106 106),(R Z5767 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2689 u56 56),(R Z6769 u30 30),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1044 u23 23),(R Z5151 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1995,Z6078,Z1995,Z1995⟩,⟨(R u121 Z2942 121),(R Z7151 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4306,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1256 u27 27),(R Z5416 u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2256,Z6350,Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R (R Z7485 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4655,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1498,(R Z5684 u124 124),Z1498,Z1498⟩,⟨(R Z2502 u111 111),(R Z6582 u95 95),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3475,(R (R Z7747 u30 30) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u79 Z791 79),(R Z4847 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1828 4),Z5817,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3996 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1100 u30 30),(R Z5180 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2052,(R Z6153 u46 46),Z2052,Z2052⟩,⟨(R u121 Z2979 121),(R Z7277 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4470,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1314 u30 30),(R Z5539 u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2328,(R Z6434 u46 46),Z2328,Z2328⟩,⟨Z3321,(R (R Z7588 u30 30) u95 95),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z581 68),Z4706,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1623 32),(R Z5710 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,(R Z6650 u64 64),Z2581,Z2581⟩,⟨Z3534,(R (R Z7773 u95 95) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z887,(R (R Z4867 u78 78) u106 106),Z887,Z887⟩,⟨(R u68 Z1864 68),(R Z5840 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4039 u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,Z5355,Z1123,Z1123⟩,⟨(R u120 Z2076 120),(R Z6230 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3075 u64 64),(R Z7379 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z387,Z4530,Z387,Z387⟩,⟨Z1340,Z5566,Z1340,Z1340⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6493 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3373,(R (R Z7656 u46 46) u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z638 79),(R Z4761 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨Z2635,(R (R Z6697 u46 46) u64 64),Z2635,Z2635⟩,⟨Z3596,(R Z7826 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R (R Z4895 u78 78) u124 124),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u117 Z1914 117),(R Z5872 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2896 120),(R Z7018 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5131,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,Z6022,Z1970,Z1970⟩,⟨(R u57 Z2928 57),(R Z7117 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z248,Z4182,Z248,Z248⟩,⟨(R u87 Z1211 87),Z5391,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u43 Z2196 43),(R Z6310 u30 30),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3198,(R (R Z7450 u30 30) u111 111),Z3198,Z3198⟩⟩,⟨⟨Z461,Z4622,Z461,Z461⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6553 u30 30) u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3441,(R Z7726 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4820 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u43 Z1782 43),(R Z5772 u106 106),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u120 Z2699 120),(R Z6789 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5165,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2004,Z6094,Z2004,Z2004⟩,⟨Z2946,(R (R Z7167 u46 46) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z310 87),Z4378,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5524,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z6362 u30 30),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3237,(R Z7512 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z551 4),Z4671,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1535,Z5691,Z1535,Z1535⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,⟨Z3489,(R (R Z7755 u30 30) u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),(R Z4852 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1836 4),Z5822,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6856,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4009 u78 78) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,Z5185,Z1104,Z1104⟩,⟨(R Z2056 u56 56),(R Z6166 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3001 57),(R Z7303 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4494,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1327,(R Z5544 u106 106),Z1327,Z1327⟩,⟨(R Z2345 u111 111),(R Z6453 u30 30),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3331,(R Z7639 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),(R Z4722 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5715 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2600,Z6666,Z2600,Z2600⟩,⟨Z3564,(R (R Z7790 u64 64) u95 95),Z3564,Z3564⟩⟩,⟨⟨Z895,(R (R Z4880 u78 78) u124 124),Z895,Z895⟩,⟨(R u53 Z1879 53),(R Z5850 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6958 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4043 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,Z5362,Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z6253 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7392 u46 46) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4542 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1381 91),Z5571,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u43 Z2406 43),Z6506,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3382,(R Z7672 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z4785 u78 78),Z644,Z644⟩,⟨Z1724,Z5742,Z1724,Z1724⟩,⟨Z2648,(R (R Z6706 u64 64) u111 111),Z2648,Z2648⟩,⟨Z3619,(R Z7834 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R (R Z4902 u78 78) u124 124),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R u120 Z2902 120),(R Z7028 u111 111),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35756 ok35756)
