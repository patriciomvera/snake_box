import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 5903633724897170210836) (lf 90117)) (node (lf 6641602578041397330052) (lf 112156897542151) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 9371765740242601426990) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 1022435872064864268) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1646745) (lf 3359067) (lf 999906879482658838) (lf 1646745)) (node (lf 97318390292645) (lf 136348368306276) (lf 97318390292645) (lf 97318390292645)) (node (lf 598087) (lf 9371954894725486215220) (lf 598087) (lf 598087)) (node (lf 811051) (lf 1022421579353014298) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 12483338298) (lf 7674638258362913259556) (lf 7674638256168252850316)) (node (lf 1466419) (lf 12214501430) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1008918473160114252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 882806688678707256) (lf 811059) (lf 811059))) (node (node (lf 1270064576834265098) (lf 918829990421299246) (lf 7231979464182001549372) (lf 1270064576834265098)) (node (lf 9076653869361651826838) (lf 15435874404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1144037459110920276) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783967) (lf 6493974566855176880140) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1597575) (lf 3211577) (lf 7010591491709087449108) (lf 1597575)) (node (lf 127005875364007) (lf 123154228576340) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548473) (lf 1116988373153251374) (lf 1548473) (lf 1548473)) (node (lf 8302034753247350751392) (lf 936826794463068174) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3260777) (lf 7674701303260138422298) (lf 13624270987)) (node (lf 1433647) (lf 1144050653250650117) (lf 1433647) (lf 1433647)) (node (lf 6107553867) (lf 1035927976699084854) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 1022424878290599968) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 15033171975) (lf 990910676283883556) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 126456320278586) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 8265123241897275113548) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1022431477239513148) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 98964972617780) (lf 999913479236878398) (lf 12684845197)) (node (lf 16711622839) (lf 810742496161595436) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570648) (lf 1117010363385938006) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3383707) (lf 7674692288364302270476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3350935) (lf 6125039690877872898070) (lf 1613957)) (node (lf 466985) (lf 117654455762951) (lf 466985) (lf 466985)) (node (lf 8338874188302428700867) (lf 9150620984139798331438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 1022425976996937748) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13758505101) (lf 3424633) (lf 990888685782564896) (lf 13758505101)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301387) (lf 1144014369366769718) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957301805228) (lf 1022424878559035428) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 118209782161559) (lf 17046683653) (lf 7674674293757002055728) (lf 118209782161559)) (node (lf 103915996881045) (lf 15033172046) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531272257522401300) (lf 9150666036628746534988) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 1022431477776384068) (lf 16712130791) (lf 16712130791))) (node (node (lf 990895282853200012) (lf 918834388602028086) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11584834533905444192282) (lf 1080958476085739564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 1035951066443448416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7305586271203111387150) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3178833) (lf 999890386807996438) (lf 598033)) (node (lf 11611234443) (lf 1080983766262743130) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 1008905279020580916) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121000009) (lf 1022421579084578838) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214731789) (lf 3506559) (lf 7674701306558673305632) (lf 2214731789)) (node (lf 62125695672337) (lf 100067638165556) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920481182758551622) (lf 8855401027962940342330) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1144046262788341934) (lf 1022435873809694758) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972959257) (lf 1008900883457245228) (lf 7231970454783723536440) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 14362116182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 139646433263694) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114361) (lf 138003475005528) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 102263507501114) (lf 11208532131) (lf 11208532131)) (node (lf 1548475) (lf 1035922479141126188) (lf 1548475) (lf 1548475)) (node (lf 1144037465621479638) (lf 138001326563388) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244315) (lf 7674638246268285353998) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 6493974571253223391252) (lf 155659)) (node (lf 810742502202318980) (lf 1144026464464650316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 105015911309487) (lf 8265060175009817395246) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 1022398488803180558) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1006739467) (lf 3318163) (lf 990906277297782806) (lf 1006739467)) (node (lf 130304007577765) (lf 139646433263623) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973352521) (lf 1144013269855141940) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 1022435873004388378) (lf 1941731) (lf 1941731))) (node (node (lf 3422724115) (lf 13691314252) (lf 7969822192339821985828) (lf 3422724115)) (node (lf 3959840787) (lf 12214632502) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353741) (lf 981896874993287244) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 1022431476971077688) (lf 2056437) (lf 2056437))) (node (node (lf 14698111115) (lf 1035923580733145134) (lf 999906882032795708) (lf 14698111115)) (node (lf 66524279136297) (lf 131956831289446) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769369) (lf 139646433263700) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114800369) (lf 999887087601975308) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1335443) (lf 3326265) (lf 7010609506107596963860) (lf 1335443)) (node (lf 8486322024707362447494) (lf 126452897726548) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12416589985) (lf 8265123225404600696878) (lf 12416589985) (lf 12416589985)) (node (lf 811075) (lf 124809469083662) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3457387) (lf 6493992592248802672672) (lf 1155085)) (node (lf 26941189316623) (lf 98967589650476) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 8486466144289054965814) (lf 13758980235) (lf 13758980235)) (node (lf 925805) (lf 1022435873407041568) (lf 925805) (lf 925805))) (node (node (lf 10182836929063844724740) (lf 1106020) (lf 990888686185218086) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 13690847308) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 1008918473428697164) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 124809335242812) (lf 2023543) (lf 2023543))) (node (node (lf 12684894357) (lf 98964972798004) (lf 990900782826569796) (lf 12684894357)) (node (lf 16711622837) (lf 9371756731943835041836) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 9372026971011221946454) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7969876222341210996748) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3227973) (lf 7010483406417541988374) (lf 319495)) (node (lf 11879653541) (lf 1080981567373705302) (lf 11879653541) (lf 11879653541)) (node (lf 55531042086981) (lf 8486322028001467220020) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145509) (lf 1022435872601735188) (lf 7584145509) (lf 7584145509))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 7674674284960909033504) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 9372062982216054931510) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 1022435873675477028) (lf 7584210991) (lf 7584210991))) (node (node (lf 7896026202252887867526) (lf 783720902088310828) (lf 7969840213335401267248) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 16643981390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 123151745450062) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 138003609059396) (lf 17114783959) (lf 17114783959))) (node (node (lf 158331889188880) (lf 981884783385329718) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224227824150620029082) (lf 94564711563308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 9371981940512506298464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 6789122473134578204686) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3342673) (lf 999895884366217238) (lf 1187975)) (node (lf 12550758563) (lf 123152013983751) (lf 12550758563) (lf 12550758563)) (node (lf 127007083520195) (lf 1116991671688085556) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282160192310947151912) (lf 1130517865746268182) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 5436088337) (lf 11543814188) (lf 7674728328156437577760) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 12080283700) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712209) (lf 8855419042361449857082) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1022420481317765168) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 999902483717783608) (lf 12416393367)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 1144050653250650190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056411) (lf 16846143708) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 102261292744709) (lf 12013854883) (lf 12013854883)) (node (lf 1548469) (lf 8855473077860397006892) (lf 1548469) (lf 1548469)) (node (lf 139653010940118) (lf 1022401787203895308) (lf 139653010940118) (lf 139653010940118)) (node (lf 3244321) (lf 999900281875922958) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 990879888884105236) (lf 548883)) (node (lf 88858040197222780681601030) (lf 6711525383) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819341473) (lf 95664223141934) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961569) (lf 1022408384407977998) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812062219) (lf 3490145) (lf 6936696432321592819738) (lf 1812062219)) (node (lf 103915460010125) (lf 1117019160351539302) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 9150666023434607001652) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1022407286104293408) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 1105998) (lf 7969840206738331500580) (lf 10403094675)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 1080976068271833164) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 138003608961080) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 1144009971790233646) (lf 999913479102660668) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 139654083887216) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 1117024657037197396) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2040049) (lf 990883186882166796) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1089541) (lf 3522875) (lf 999903580813508628) (lf 1089541)) (node (lf 3288670247) (lf 131950455947348) (lf 3288670247) (lf 3288670247)) (node (lf 855787295642878112) (lf 8486511175887282241582) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1859747) (lf 1022408384810631188) (lf 1859747) (lf 1859747))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 6936723457217891975200) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 11543363628) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 981884781036519478) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 124809469231136) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147925139) (lf 16107044869) (lf 7674692302657953431590) (lf 12147925139)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 1022424880303865918) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832607393) (lf 1035926879402246196) (lf 122060556238916) (lf 14832607393)) (node (lf 1531963) (lf 8264979109117012951084) (lf 1531963) (lf 1531963)) (node (lf 190221619118106) (lf 9371954915616207143002) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195149) (lf 990900779068473356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3162439) (lf 990879889018322966) (lf 1368199)) (node (lf 3154485291) (lf 1008926172224684122) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904068) (lf 837768493448773684) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8121098343) (lf 1022405086409916438) (lf 8121098343) (lf 8121098343))) (node (node (lf 79174434898054) (lf 3473789) (lf 7010609512704666730528) (lf 79174434898054)) (node (lf 8781505959783715651726) (lf 117659421818926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 9150503897146556252218) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1022418281623388198) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910037) (lf 837764092583575557) (lf 999903582692556848) (lf 1677910037)) (node (lf 1499191) (lf 15033172052) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1008923970718318670) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 124809469542470) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297089471455625232) (lf 1035927978913873974) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 1080990361923141732) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 6936714440123032567822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3424599) (lf 990893083158052886) (lf 1187973)) (node (lf 24741897609229) (lf 1144037459580928096) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035937878814244998) (lf 1080962874132299828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909421) (lf 138003608682518) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 11677319175) (lf 7969930276531855818784) (lf 11879456911)) (node (lf 11879702673) (lf 12080414772) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434569) (lf 1035930175722520634) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177905) (lf 1022431476434206768) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877013) (lf 1080958476085460999) (lf 990899682509619256) (lf 14563877013)) (node (lf 100617327796375) (lf 131956025983066) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1117010363385823316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3113020) (lf 7674485122781442850828) (lf 3113020) (lf 3113020))) (node (node (lf 55528894341157) (lf 1116994971095728186) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148527) (lf 9372062976718496792620) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556769360) (lf 1022413881831981068) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 990896381156114446) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 990882087907393556) (lf 1335429)) (node (lf 100617059377319) (lf 136348368306254) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 1144009971320078382) (lf 1564857) (lf 1564857)) (node (lf 15101272273) (lf 1022420479036063758) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476770955) (lf 3424615) (lf 999900282681229338) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1144040757645852679) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 8855274924974350483510) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 1022418281220735008) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 1106004) (lf 999903581887250468) (lf 12013723795)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069898653840) (lf 963882477154910284) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056419) (lf 1022424880169648188) (lf 2056419) (lf 2056419))) (node (node (lf 14832378011) (lf 819754097288069172) (lf 7674728344649111994430) (lf 14832378011)) (node (lf 101717107974297) (lf 8264925065921484406828) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762043081) (lf 8486511197877514797142) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162371) (lf 999895883695128588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3162431) (lf 990910675210141716) (lf 565253)) (node (lf 3825541157) (lf 139646903238740) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 1080959575597547566) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 846758100450377748) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3506547) (lf 6789194540624220913696) (lf 11610988683)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 12248998395249496195084) (lf 8855446061760190873654) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 1022418281489170468) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256632912558071889926) (lf 16643981317) (lf 999907980068044838) (lf 10256632912558071889926)) (node (lf 103916265447573) (lf 139651667968076) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1144026463994675276) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1022435875420307518) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607373) (lf 1144013270325116980) (lf 122060556255302) (lf 14832607373)) (node (lf 11584834534455804051498) (lf 8855355984270085161004) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350171) (lf 1144034160576069722) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 122060555780108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335879) (lf 3342663) (lf 999889287296352278) (lf 335879)) (node (lf 90067113590792198824411146) (lf 119853479051271) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112163408068740) (lf 918833286741590068) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121016361) (lf 1130500273559961622) (lf 8121016361) (lf 8121016361))) (node (node (lf 1140973581) (lf 3383707) (lf 990895282852429856) (lf 1140973581)) (node (lf 26941189365801) (lf 126455514972206) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132620) (lf 102261292957754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 1022424878693253158) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797333) (lf 918828891043889196) (lf 999913478297354288) (lf 2214797333)) (node (lf 34638441930775) (lf 16643981396) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1117015860944044110) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264353848) (lf 138003474939984) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 15100813457) (lf 1144014369836744758) (lf 15100813457) (lf 15100813457)) (node (lf 4094074925) (lf 8265123224305089069100) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 1144050653250650212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 7674593210272011567118) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3227993) (lf 999902481436082198) (lf 1253521)) (node (lf 33538124849165) (lf 131948912345093) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1022413882771505178) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 12214902838) (lf 7674593222366639472676) (lf 14026940557)) (node (lf 16174686381) (lf 139650057355316) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395921) (lf 9372062984415078187066) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 138003608895536) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1144008872412823596) (lf 999913478834225208) (lf 1269787)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1080983764853276756) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 990873291277369356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95119098552483) (lf 963882479503720524) (lf 95119098552483) (lf 95119098552483)) (node (lf 1432179320012849198) (lf 819750794927980590) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1585320401054597152) (lf 1022421578413490188) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309861) (lf 990906276760911886) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 6789077440436839301140) (lf 90119)) (node (lf 774711505958748292) (lf 1080976069681348684) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819292335) (lf 8264979110216524578862) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 124809334849548) (lf 15101321433) (lf 15101321433))) (node (node (lf 1646761) (lf 3391835) (lf 7674737329858134196246) (lf 1646761)) (node (lf 95119232770189) (lf 136347495727111) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416069) (lf 1035926877187637300) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1022424877887946778) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 12482723847) (lf 999895885305741348) (lf 1204243)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 112156897558604) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 1022424879901212728) (lf 679987) (lf 679987))) (node (node (lf 12550627475) (lf 95666437734446) (lf 7674701321951836094524) (lf 12550627475)) (node (lf 1515577) (lf 16107044964) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 126450683117652) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114718431) (lf 6936696424625011425292) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1204363) (lf 3227961) (lf 7674674278363839266836) (lf 1204363)) (node (lf 6715398561535624495238) (lf 123154362794068) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685025441) (lf 1144009971320127534) (lf 12685025441) (lf 12685025441)) (node (lf 1859683) (lf 1022431474152505358) (lf 1859683) (lf 1859683))) (node (node (lf 11476885643) (lf 3309929) (lf 999903581216161818) (lf 11476885643)) (node (lf 26941189349415) (lf 1144050653720461432) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107521091) (lf 1008906378532257846) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 1022425977802244128) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 15033491552) (lf 999917875538624548) (lf 1220629)) (node (lf 33538930286629) (lf 131953878499386) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 981896875664425036) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 972880880249536572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328845) (lf 98965106835508) (lf 990910678028714046) (lf 14832328845)) (node (lf 136901614297257) (lf 8264952087519248678956) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117012018962432152) (lf 8855473100950141190230) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3178761) (lf 7969840193544191967244) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3547567) (lf 6493974572352735019030) (lf 1105927)) (node (lf 11342766245) (lf 117656804687958) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 9371981913024715604014) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 936830092997951508) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13758734477) (lf 3449251) (lf 999895885037305888) (lf 13758734477)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 9150620988537844842550) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 1022425978070679588) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782145171) (lf 17046741118) (lf 999900284157624368) (lf 118209782145171)) (node (lf 134702322458773) (lf 819278) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 9372026965513663807564) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1022435875822960708) (lf 16712130775) (lf 16712130775))) (node (node (lf 990895282450497676) (lf 100064484245558) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 103916399648923) (lf 1116987273641574444) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 1080987063388242016) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 999881590177972238) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335897) (lf 3211601) (lf 6789194535126662774806) (lf 335897)) (node (lf 11745452195) (lf 1117012563281772634) (lf 11745452195) (lf 11745452195)) (node (lf 98530627489893313900199942) (lf 98962758025268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120999977) (lf 1022424877619511318) (lf 8120999977) (lf 8120999977))) (node (node (lf 3288473613) (lf 3539327) (lf 990896382364074016) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 102266661453876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364581849158054887438) (lf 9150548933142830039098) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 124809335062566) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 1008900883591462956) (lf 7674692312553558081592) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 126458199326806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 1144040757645852750) (lf 122609976533143) (lf 122609976533143)) (node (lf 16711884985) (lf 124809469689944) (lf 16711884985) (lf 16711884985))) (node (node (lf 11476967587) (lf 102260219002885) (lf 11476967587) (lf 11476967587)) (node (lf 12685107381) (lf 1080958476085919788) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373654) (lf 1022395190134030348) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277083) (lf 990888684574605326) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 6789122476433113088020) (lf 286731)) (node (lf 1368103) (lf 1144026464598868044) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 918829988206706734) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321377) (lf 1022399588314824718) (lf 15101321377) (lf 15101321377))) (node (node (lf 1812045835) (lf 3375457) (lf 999913476552523798) (lf 1812045835)) (node (lf 103915728511117) (lf 139647037456484) (lf 103915728511117) (lf 103915728511117)) (node (lf 663625) (lf 8855473082258443518004) (lf 663625) (lf 663625)) (node (lf 2056429) (lf 124809334964250) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 638981) (lf 990893084097576996) (lf 1812127763)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 1008918473160163404) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 1022435875017654328) (lf 2007267) (lf 2007267))) (node (node (lf 14698373275) (lf 1080959577006932014) (lf 999907981544439868) (lf 14698373275)) (node (lf 66524279136281) (lf 136354877866086) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 1080990361923141716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089209) (lf 7231862344203410636812) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7969840197942238478356) (lf 1597587)) (node (lf 8486322024707295297670) (lf 131948912214021) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1515697) (lf 981880382990008366) (lf 1515697) (lf 1515697)) (node (lf 811043) (lf 1022401787740766228) (lf 811043) (lf 811043))) (node (node (lf 42334217674763) (lf 3285391) (lf 7674584212968361459744) (lf 42334217674763)) (node (lf 61026184060967) (lf 100067101294636) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698504387) (lf 8855401025763917086774) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 120957017284640) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981044251920580612) (lf 15435874309) (lf 7674674288259443916838) (lf 10182981044251920580612)) (node (lf 11363464596172608782372) (lf 13690896460) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14698602707) (lf 8486511192379956658252) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 122058407960636) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832378005) (lf 98962757812231) (lf 7969930296323065118788) (lf 14832378005)) (node (lf 16711622825) (lf 6863008545114027376684) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 9372062999808240975958) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 999906878811570188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3260741) (lf 7305631311597431685142) (lf 581639)) (node (lf 12416524453) (lf 1117010364392734806) (lf 12416524453) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 9371765743541136310324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121016421) (lf 124809334915092) (lf 8121016421) (lf 8121016421))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 7969822190140798730272) (lf 9961593089371192508422)) (node (lf 7010555477762724118670) (lf 112161863598126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 8265060181606887161914) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 124809335046180) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870386017198214) (lf 810742494416699397) (lf 999902483180912688) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 17046683726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 6711574606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 1022431477910601798) (lf 17114783927) (lf 17114783927))) (node (node (lf 1297089471455625232) (lf 100064484425782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150619963546) (lf 1080958476085788716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 9150666047623862812768) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 6936696425724523053070) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3375445) (lf 7305739397988488773654) (lf 1253511)) (node (lf 12550758539) (lf 123154362826848) (lf 12550758539) (lf 12550758539)) (node (lf 127008023060679) (lf 963869282075836468) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196221107966115880) (lf 1022435872735952918) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 5436219409) (lf 11543830572) (lf 990899680899006496) (lf 5436219409)) (node (lf 11879702701) (lf 117659824472116) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 8486511182484352008250) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194321) (lf 1022421580829409328) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563877015) (lf 1035922479140667399) (lf 7674701319752812838968) (lf 14563877015)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 981902372551442516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 5903597691702104670220) (lf 2056379) (lf 2056379))) (node (node (lf 12013887651) (lf 102263507681338) (lf 12013887651) (lf 12013887651)) (node (lf 1548461) (lf 9150620983040286703660) (lf 1548461) (lf 1548461)) (node (lf 139652943790294) (lf 1022405085738827788) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277089) (lf 7010609502809062080526) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 999887088138846228) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 126452763508814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564861) (lf 1035923578652573742) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 1022413881966198798) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033385995) (lf 3514795) (lf 7674566195271317061658) (lf 5033385995)) (node (lf 130303739076749) (lf 1117019160485757030) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270279) (lf 9372026952319524274228) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1022408385615937568) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 688133) (lf 990895283120865316) (lf 12013707411)) (node (lf 12550856883) (lf 112162668904506) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898653896) (lf 1117004865827668044) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023651) (lf 855787289937690684) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 1144009971319816199) (lf 990910677894496316) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 139654620758136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 1144046255204073556) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040033) (lf 999890386136907788) (lf 2040033) (lf 2040033)))) (node (node (node (lf 106501) (lf 3195197) (lf 990899680093700116) (lf 106501)) (node (lf 3825541159) (lf 136348368306260) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 8855446057362144362542) (lf 4765294659) (lf 4765294659)) (node (lf 6778560549) (lf 1022413882368851988) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 7010510433512864399392) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 11543412780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 8855419040162426601526) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 138003608764448) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957909) (lf 16107217008) (lf 7674701309857208188966) (lf 12147957909)) (node (lf 101716973740181) (lf 13691027532) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 1035940071327170636) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 936853182742134846) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684796045) (lf 1080962875541815348) (lf 7969930297422576746566) (lf 12684796045)) (node (lf 34638710399027) (lf 9371783753541599313964) (lf 34638710399027) (lf 34638710399027)) (node (lf 1558295504352788506) (lf 1035947767908565082) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 7969930265536739541004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3211591) (lf 999887088273063958) (lf 1630343)) (node (lf 3959791659) (lf 1008926172358901850) (lf 3959791659) (lf 3959791659)) (node (lf 112713432342723) (lf 9371783757939645825076) (lf 112713432342723) (lf 112713432342723)) (node (lf 7584145481) (lf 1022407285433204758) (lf 7584145481) (lf 7584145481))) (node (node (lf 95667176464518) (lf 3506557) (lf 7231970441589584003104) (lf 95667176464518)) (node (lf 8781505959783715618958) (lf 119858445107246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 102261292908602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 846767996055027750) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 999906881227489328) (lf 2214797335)) (node (lf 31339772796967) (lf 819284) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 117654455763022) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 138003609075782) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471455625232) (lf 1080963975053443126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 963864884968865836) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1117019159478976612) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7305649321597894688782) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3490135) (lf 999900282412793878) (lf 1253509)) (node (lf 33538393350181) (lf 1144037459715145824) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466154191170060422) (lf 1116991671688134708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1022405086678351898) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 11678048302) (lf 990906277968871456) (lf 14026940559)) (node (lf 16174686383) (lf 126455917625396) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192783) (lf 1080966172667314234) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 1022435874480783408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 1116987274514333740) (lf 7674737348549831868472) (lf 12416458905)) (node (lf 135802505322663) (lf 136354072559706) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1144031961552699476) (lf 1777753) (lf 1777753)) (node (lf 25502253116) (lf 5903624713299868942348) (lf 25502253116) (lf 25502253116))) (node (node (lf 88253503491431971867082756) (lf 1144016568860000314) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 6862999539014284247086) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556769312) (lf 1022418279878557708) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195173) (lf 999903580410855438) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 6789194534027151147028) (lf 1138823)) (node (lf 100617059360931) (lf 139646903238734) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564849) (lf 1008901980485746734) (lf 1564849) (lf 1564849)) (node (lf 123709622460577) (lf 1022421578547707918) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624254603) (lf 3457383) (lf 7010609509406131847194) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1144040758250029158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 8265060179407863906358) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 846764697520144416) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 14362402902) (lf 7674728330355460833316) (lf 14161207443)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898621072) (lf 8486466156383682871372) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056371) (lf 891816086956720188) (lf 2056371) (lf 2056371))) (node (node (lf 10403094669) (lf 837768490630152197) (lf 999906882167013438) (lf 10403094669)) (node (lf 136901614297269) (lf 783720899873718316) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 9371954913417183887446) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195139) (lf 7231952416195958210572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3244351) (lf 999917874464882708) (lf 1155205)) (node (lf 335909) (lf 139647037456468) (lf 335909) (lf 335909)) (node (lf 14161584323) (lf 1116988373153382446) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1022420479438716948) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3252619) (lf 6936768493214165762080) (lf 13758472331)) (node (lf 97318524510351) (lf 11543543852) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386380) (lf 9371954895824997842998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177933) (lf 846766896543399972) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 16644087928) (lf 999913477626265638) (lf 10256777027746147745798)) (node (lf 134702859493557) (lf 688206) (lf 134702859493557) (lf 134702859493557)) (node (lf 1531272257522516036) (lf 8855473095452583051340) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 124809335259198) (lf 7986798647) (lf 7986798647))) (node (node (lf 846764701211852940) (lf 1144013270459334708) (lf 999917878491414608) (lf 846764701211852940)) (node (lf 11584834534455804051482) (lf 1008900880974069804) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439131) (lf 9371981937213971415130) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 999880490666328078) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204805) (lf 3457357) (lf 7305658333195195957270) (lf 204805)) (node (lf 11745468587) (lf 119855827943514) (lf 11745468587) (lf 11745468587)) (node (lf 112163609419908) (lf 8486421107193269551156) (lf 112163609419908) (lf 112163609419908)) (node (lf 8121098341) (lf 1022418280549646358) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731791) (lf 3408255) (lf 999902482107170848) (lf 2214731791)) (node (lf 62125695688749) (lf 131953073193006) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 1116994970223018042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1022425978204897318) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 94566926106668) (lf 999917876343930928) (lf 3825410069)) (node (lf 65425170178103) (lf 17046683732) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804250415255) (lf 1144037459110920270) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 124809469624400) (lf 16712130777) (lf 16712130777))) (node (node (lf 1843361) (lf 1144014369970962486) (lf 1843361) (lf 1843361)) (node (lf 1423171021246464044) (lf 981879283478380588) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140202833862875) (lf 9372026979807314968678) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7969741115451901263886) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384593) (lf 3277145) (lf 7674701301061115166742) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 131950321729636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 1008905279289163828) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1022418280818081818) (lf 909387) (lf 909387))) (node (node (lf 11879587985) (lf 12214255623) (lf 999890387747520548) (lf 11879587985)) (node (lf 16174686377) (lf 102266795671606) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192777) (lf 112155823816780) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 846777891659677752) (lf 974931) (lf 974931))) (node (node (lf 1270046982567772170) (lf 810743599364210734) (lf 990910677626060856) (lf 1270046982567772170)) (node (lf 9076653869361651925158) (lf 131956428636256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 1117012562409111636) (lf 53332287348761) (lf 53332287348761)) (node (lf 210015244697662) (lf 999880490532110348) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 99517145063587) (lf 981896877879017548) (lf 99517145063587) (lf 99517145063587)) (node (lf 1432213954964668462) (lf 8264961095818015064110) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123710025212121) (lf 1022424876948422668) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 999913476015652878) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 7969669061156398088212) (lf 155655)) (node (lf 810740302977712260) (lf 1080976068271767559) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 17114325175) (lf 8855274920576303972398) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179297) (lf 124809469067276) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 990900779739562006) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 139646433263621) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286981) (lf 1080962874132430900) (lf 5973286981) (lf 5973286981)) (node (lf 13355938164704931299370) (lf 1022425977399590938) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1543675923) (lf 12483354682) (lf 6936804524210208047140) (lf 1543675923)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1144026463994495052) (lf 123709085556937) (lf 123709085556937)) (node (lf 1666396739890462770) (lf 1022425979412856888) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698111123) (lf 95666437783598) (lf 7969849227131725791292) (lf 14698111123)) (node (lf 31339772813353) (lf 16643981412) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865689) (lf 131948912345172) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114587327) (lf 7674566187574735667212) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1335435) (lf 3277113) (lf 7969822183543728963604) (lf 1335435)) (node (lf 8486285992611741450374) (lf 8926298196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548465) (lf 8855401021365870575662) (lf 1548465) (lf 1548465)) (node (lf 827491) (lf 1022435872199081998) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3342697) (lf 990906277566218266) (lf 13624369291)) (node (lf 26941189349391) (lf 1144050653250650119) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980291) (lf 1080963973643927606) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1022431475360464928) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122323) (lf 819205) (lf 122060555976740) (lf 46732801122323)) (node (lf 33538930286613) (lf 136351925076026) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933443) (lf 8855419052257054507084) (lf 5704933443) (lf 5704933443)) (node (lf 16712114357) (lf 1022435875286089788) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832607387) (lf 98964972666932) (lf 999917877283455038) (lf 14832607387)) (node (lf 12416622761) (lf 810742497637990444) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 9150621006130030886998) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3211529) (lf 999902480764993548) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3178821) (lf 6789122477532624715798) (lf 122887)) (node (lf 11879653543) (lf 1035945571099918422) (lf 11879653543) (lf 11879653543)) (node (lf 46734412161093) (lf 9372026949020989390894) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 1022431474555158548) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7010591498306157215776) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 98967723868206) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849485) (lf 9371981917422762115126) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 936838889090973732) (lf 8523751535) (lf 8523751535))) (node (node (lf 819738705199775878) (lf 17046683655) (lf 7010609521500759752752) (lf 819738705199775878)) (node (lf 6936804533563976614036) (lf 15435874382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 9372062994310682837068) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 124809335308356) (lf 16712130743) (lf 16712130743))) (node (node (lf 990895282853150860) (lf 100064484294710) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105015911211163) (lf 963864884029325356) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1144037459110953056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 6125039686479826386958) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598041) (lf 3244369) (lf 7674638250666331865110) (lf 598041)) (node (lf 12550791339) (lf 1144034161046044762) (lf 12550791339) (lf 12550791339)) (node (lf 98531217785703672605851654) (lf 1035926877187457076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098313) (lf 1022425977131155478) (lf 8121098313) (lf 8121098313))) (node (node (lf 5435957261) (lf 100064484048903) (lf 999903581618815008) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 112162266251316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12322920481182758551566) (lf 8265123232001670463546) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584210993) (lf 1022418282294476848) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893333) (lf 94566926286892) (lf 7969840217733447778360) (lf 10268893333)) (node (lf 101717107957911) (lf 131955757547606) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 1117024657037197390) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521802424) (lf 138003609223256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013838499) (lf 102263507550266) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 1116987273641754668) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 1022398488668962828) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178785) (lf 999895883829346318) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 7674566191972782178324) (lf 548875)) (node (lf 30239724216359) (lf 123154228576334) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833775) (lf 9371864819434403758126) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890961617) (lf 1022405085873045518) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2885787659) (lf 3408225) (lf 999917874599100438) (lf 2885787659)) (node (lf 130304812916909) (lf 1080990363332509798) (lf 130304812916909) (lf 130304812916909)) (node (lf 729161) (lf 9150620987438333214772) (lf 729161) (lf 729161)) (node (lf 1941707) (lf 124809469181978) (lf 1941707) (lf 1941707))) (node (node (lf 3422773267) (lf 1089614) (lf 7010609514903689986084) (lf 3422773267)) (node (lf 12550840499) (lf 131953610063926) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 112156897607756) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 124809335210040) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 1116988374025961518) (lf 7969930291925018607676) (lf 120409073868947)) (node (lf 66524279119897) (lf 139653412798566) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048106303450790821912) (lf 1117019159478976596) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089201) (lf 7674584201973245181964) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1597603) (lf 3391803) (lf 990895282047123476) (lf 1597603)) (node (lf 1384489) (lf 131950321729620) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 8855419035764380090414) (lf 1515681) (lf 1515681)) (node (lf 1892579) (lf 1022405086275698708) (lf 1892579) (lf 1892579))) (node (node (lf 42334217707533) (lf 3408241) (lf 999889287967440928) (lf 42334217707533)) (node (lf 34637904994319) (lf 102266124582956) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 9150548930943806783542) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 124809335013408) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 15435874311) (lf 990893084231794726) (lf 83418980840614172431630340)) (node (lf 11363464596172608782356) (lf 117661435084876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14430134467) (lf 8855446073854818779212) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 124809469460540) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894349) (lf 98965107015732) (lf 990906280384790596) (lf 12684894349)) (node (lf 16711622809) (lf 8264961094718503436332) (lf 16711622809) (lf 16711622809)) (node (lf 190221619183690) (lf 1008926170010091610) (lf 190221619183690) (lf 190221619183690)) (node (lf 3326217) (lf 7674737324360576057356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3293509) (lf 7674566193072293806102) (lf 1171591)) (node (lf 12416589993) (lf 1144031962022789206) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 837768491972378676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040457) (lf 124809469132820) (lf 6913040457) (lf 6913040457))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 990893083829141536) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 11677581358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 918836585276473402) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 124809469263908) (lf 7449927727) (lf 7449927727))) (node (node (lf 963870385950048390) (lf 810742499852582956) (lf 7674701315354766327856) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 14362001492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 131948912214094) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 1022435875957178438) (lf 16577781975) (lf 16577781975))) (node (node (lf 158336117121048) (lf 100064618643510) (lf 158336117121048) (lf 158336117121048)) (node (lf 9224218816401005428890) (lf 1116987273641623596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 9372026976508780085344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 7674566188674247294990) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3424597) (lf 7674674279463350894614) (lf 1384583)) (node (lf 6862972516324592599178) (lf 1035951066443415559) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 1008905279020630068) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196226605658472488) (lf 124809334931478) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 9731956877) (lf 11677319173) (lf 999906880153747488) (lf 9731956877)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 8855446063959214129210) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194289) (lf 1022424879364341808) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780629) (lf 1035922481355735084) (lf 990896383974686776) (lf 10805780629)) (node (lf 135802102669463) (lf 14630551642) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 117654455763028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3113068) (lf 6493893502061884063756) (lf 3113068) (lf 3113068))) (node (node (lf 8338730055520019054755) (lf 102261292744711) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685058221) (lf 9371981911925203976236) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1022407284762116108) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 7674692289463813898254) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 7010501419716539875348) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 126452897726542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819308721) (lf 1080959575597367342) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 1022418280012775438) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9597722763) (lf 3424613) (lf 999889287564787738) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1144040757645852677) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 9372062981116543303732) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 1022413883174158368) (lf 1958091) (lf 1958091))) (node (node (lf 14161191059) (lf 1089620) (lf 999902482375606308) (lf 14161191059)) (node (lf 12282388643) (lf 12482887738) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 8043744298613848326220) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 1022421581634715708) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 1144009971924451374) (lf 999917877149237308) (lf 10805797005)) (node (lf 12416639157) (lf 6715398563727063498796) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930391) (lf 1144050653250650196) (lf 136904298930391) (lf 136904298930391)) (node (lf 1974497) (lf 7674638245168773726220) (lf 1974497) (lf 1974497)))) (node (node (node (lf 172037) (lf 3244349) (lf 990906277163565076) (lf 172037)) (node (lf 335911) (lf 136347495596039) (lf 335911) (lf 335911)) (node (lf 5033746499) (lf 9371954891426951331886) (lf 5033746499) (lf 5033746499)) (node (lf 13134568224772871192612) (lf 1130500273425743892) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 9887797121270128132100) (lf 3391859) (lf 7305658338692754096160) (lf 9887797121270128132100)) (node (lf 91277957880799342247591950) (lf 117659287601196) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 1008906378800791606) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 1022408385884373028) (lf 893005) (lf 893005))) (node (node (lf 810731505810817156) (lf 16107044871) (lf 990896382766727206) (lf 810731505810817156)) (node (lf 99517816152213) (lf 131955086458956) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 1080976068271964236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 1022431477373730878) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832279693) (lf 1116991672560844852) (lf 999913479773749318) (lf 14832279693)) (node (lf 34638710399003) (lf 8265060173910305767468) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350227) (lf 1080983764853358682) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260685) (lf 990906276626694156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139271) (lf 3260743) (lf 6789140491931134230550) (lf 139271)) (node (lf 3154468899) (lf 119853479051269) (lf 3154468899) (lf 3154468899)) (node (lf 918844288368394372) (lf 918833285265195060) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584145449) (lf 1022408384944848918) (lf 7584145449) (lf 7584145449))) (node (node (lf 95667109314694) (lf 3539325) (lf 7305757417884556427296) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1080966172667134010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 1022420480646676518) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410071) (lf 837764092583575559) (lf 7969930285327948841008) (lf 3825410071)) (node (lf 31339772796951) (lf 15435874388) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653084887) (lf 119853479051342) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147481) (lf 1022435876628267088) (lf 8121147481) (lf 8121147481))) (node (node (lf 15100813465) (lf 1080963975187660854) (lf 15100813465) (lf 15100813465)) (node (lf 4094124085) (lf 8855401020266358947884) (lf 4094124085) (lf 4094124085)) (node (lf 15101305037) (lf 1144040757645852772) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 999889286759481358) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3178841) (lf 7010609507207108591638) (lf 1384581)) (node (lf 26941055082509) (lf 126452763508836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789254) (lf 9150548929844295155764) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893003) (lf 1022407285701640218) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 12080685108) (lf 999913477223612448) (lf 10805715085)) (node (lf 11879686313) (lf 131953475846196) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418185) (lf 1144016568390025274) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174948529) (lf 124809335144496) (lf 16174948529) (lf 16174948529))) (node (node (lf 14563942553) (lf 1116987273641295879) (lf 999907981276004408) (lf 14563942553)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 1144016568994218042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 810743597149618222) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 846753702403866636) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227941) (lf 7305793436785970806798) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 990888684977258516) (lf 1204359)) (node (lf 127005338427555) (lf 139647037456462) (lf 127005338427555) (lf 127005338427555)) (node (lf 1564833) (lf 95664223191086) (lf 1564833) (lf 1564833)) (node (lf 15101272225) (lf 1022424877082640398) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403045515) (lf 3178857) (lf 7674692296060883664922) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1144046255673950320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 8855355989767643299894) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 1022420480244023328) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 14630838362) (lf 999906880422182948) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 123157785346106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609772716176) (lf 8855401037858544992332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 1022425979681292348) (lf 1859795) (lf 1859795))) (node (node (lf 12684845205) (lf 837768495663366196) (lf 999907981678657598) (lf 12684845205)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 1117015867454570696) (lf 1035945568885309526) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3416479) (lf 999900281741705228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3277119) (lf 122060555845652) (lf 1220741)) (node (lf 3825606697) (lf 981902375571374166) (lf 3825606697) (lf 3825606697)) (node (lf 13624729795) (lf 1144009971320258606) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1022421578950361108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3375481) (lf 7010555469509138186272) (lf 112711552835723)) (node (lf 105015240155303) (lf 126455380754476) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 1035927976699265078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177901) (lf 1022420480512458788) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546404981246148614) (lf 16643981319) (lf 999917875672842278) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 14362001486) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522515988) (lf 9150621000632472748108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 124809469476926) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889287708812) (lf 837769595174993974) (lf 122060556337232) (lf 990879889287708812)) (node (lf 11584834534455803985946) (lf 94564711514156) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 121510733373595) (lf 9372026973210245202010) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 6124994650483552600078) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3359055) (lf 7674593214670058078230) (lf 204817)) (node (lf 11611234467) (lf 1035947769988956250) (lf 11611234467) (lf 11611234467)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 7584129097) (lf 846759199962005526) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288473615) (lf 3441023) (lf 7231979448788838760480) (lf 3288473615)) (node (lf 62125695688721) (lf 136351119769646) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898083468) (lf 1144016568389894202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 936839988602601510) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 94566926155820) (lf 122060556075056) (lf 5972893717)) (node (lf 31339772698647) (lf 119861129461846) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 126450683117646) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 138003609157712) (lf 16712130745) (lf 16712130745))) (node (node (lf 2617548835) (lf 918836587491065914) (lf 2617548835) (lf 2617548835)) (node (lf 12685107381) (lf 8486511174787770613804) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 9372063008604333998182) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162395) (lf 990883187016384526) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646737) (lf 3293529) (lf 990896381692985366) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 131948912345095) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416071) (lf 8486511179185817124916) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 846761398985261082) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 12214919222) (lf 6789194542823244169252) (lf 14027071633)) (node (lf 16174686353) (lf 112162400469046) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 963882476215320652) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 1022420481854636088) (lf 974899) (lf 974899))) (node (node (lf 1270064574753816586) (lf 819750798618968110) (lf 999917876880801848) (lf 1270064574753816586)) (node (lf 9076653869361651925142) (lf 136354475212896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1144034160575987796) (lf 53332287332425) (lf 53332287332425)) (node (lf 210015244632126) (lf 7674521151578461880332) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 99517413499043) (lf 1008918475777507404) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325111) (lf 8486322024702932336686) (lf 12819325111) (lf 12819325111)) (node (lf 15101321437) (lf 1022425976460066828) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 999917874062229518) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286727) (lf 3244331) (lf 999883789603913748) (lf 286727)) (node (lf 810742502000967812) (lf 1117004866700378188) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325167) (lf 9371783754641110941742) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 138003608600588) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 3490139) (lf 999907978994302998) (lf 1138699)) (node (lf 97318390243469) (lf 139646903238756) (lf 97318390243469) (lf 97318390243469)) (node (lf 598085) (lf 1116991671688265780) (lf 598085) (lf 598085)) (node (lf 1958125) (lf 1022431474957811738) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 13691297868) (lf 7010591500505180471332) (lf 1812111379)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 963882476215369804) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 936849884207251512) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 981880385204600878) (lf 999903583497863228) (lf 12550627467)) (node (lf 66524279136309) (lf 17046683748) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 136347495727188) (lf 66526963769417) (lf 66526963769417)) (node (lf 9408965512754617893054) (lf 990879888347234316) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3309881) (lf 990893083023835156) (lf 1597579)) (node (lf 8486322021408760414342) (lf 126452763508820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548449) (lf 9150548926545760272430) (lf 1548449) (lf 1548449)) (node (lf 843875) (lf 124809334865934) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 122060555894810) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 95669054717996) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698520779) (lf 8265105215404137693238) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 1130517866417356832) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801155093) (lf 1089636) (lf 6789194543922755797030) (lf 46732801155093)) (node (lf 31339638464533) (lf 139650460008506) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 9371927886321861476428) (lf 5704933395) (lf 5704933395)) (node (lf 16645005492) (lf 120958896332860) (lf 16645005492) (lf 16645005492))) (node (node (lf 10805747853) (lf 981883683739484212) (lf 122060556189758) (lf 10805747853)) (node (lf 12416622745) (lf 8486313016404165951532) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454455960) (lf 9371981935014948159574) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227913) (lf 7674701295563557027852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3195205) (lf 6936696430122569564182) (lf 188423)) (node (lf 12416524455) (lf 1080981567239487574) (lf 12416524455) (lf 12416524455)) (node (lf 55531042054213) (lf 9372062977818008420398) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1130517865612050452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3219847) (lf 7305739403486046912544) (lf 1171471)) (node (lf 105015105872015) (lf 100067235512366) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 9372026953419035902006) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 1022431475628900388) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 7674692308155511570480) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 16107044942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 117653516222542) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 124809469526084) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 981884783251111990) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029098) (lf 1008900880974118956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 8855473106447699329120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 6493974567954688507918) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 990888685111476246) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1144034161180262490) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1080962874132250676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098281) (lf 1022431474689376278) (lf 8121098281) (lf 8121098281))) (node (node (lf 3288604689) (lf 126452763508743) (lf 7305793446681575456800) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 12080234548) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182758518798) (lf 981886980059775034) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7583965233) (lf 846773493613166640) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805780631) (lf 94564711235591) (lf 990895284463042616) (lf 10805780631)) (node (lf 105015777091751) (lf 136353804124246) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 1144046255204073550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 15235530972) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 981886982274367546) (lf 11476983971) (lf 11476983971)) (node (lf 12685058221) (lf 1144008871808630828) (lf 12685058221) (lf 12685058221)) (node (lf 139653010940122) (lf 1022399588180606988) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211553) (lf 7305739393590442262542) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 7969714097152671875092) (lf 286739)) (node (lf 56628540203047) (lf 8926298190) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 1008901980485697582) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305049) (lf 1022407284896333838) (lf 15101305049) (lf 15101305049))) (node (node (lf 5033271307) (lf 3440993) (lf 122060555862038) (lf 5033271307)) (node (lf 130304007577741) (lf 1080990363466727526) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 9371981916323250487348) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 138003608715290) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 638983) (lf 7674692301558441803812) (lf 10134659219)) (node (lf 12148170915) (lf 136351656640566) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 1035940071327039564) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 124809469427768) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868939) (lf 1144009971319816197) (lf 990906279847919676) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 136355548954736) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 1144040757645852756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089185) (lf 999889286625263628) (lf 2089185) (lf 2089185)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 999902481301864468) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 131948912214023) (lf 2751782949) (lf 2751782949)) (node (lf 1450145) (lf 1008901980754280494) (lf 1450145) (lf 1450145)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 6789149504627947126816) (lf 9887652990688889487364)) (node (lf 34637770743823) (lf 112161729380396) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 8265123229802647207990) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 138003474546720) (lf 893029) (lf 893029))) (node (node (lf 10182981059645284720644) (lf 15436144742) (lf 999900283486535718) (lf 10182981059645284720644)) (node (lf 11363464594523139899412) (lf 119860458373196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 138003608993852) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832377997) (lf 1035926877187244039) (lf 999917877686108228) (lf 14832377997)) (node (lf 9150418326558640242840) (lf 9371765739143089799212) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 190221619183642) (lf 8855446081551400173658) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178765) (lf 7969885229540465754124) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3342661) (lf 7969714098252183502870) (lf 1237127)) (node (lf 1400875) (lf 1144031962157006934) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 8264979113515059462196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040425) (lf 138003608666132) (lf 6913040425) (lf 6913040425))) (node (node (lf 783705509597364358) (lf 3441021) (lf 999900283083882528) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 11677630510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 8855355991966666555450) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1022413883576811558) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 819749699107340332) (lf 990896383437815856) (lf 1253401)) (node (lf 9002857885867424645268) (lf 14630469716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 139646433132622) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 124809335324742) (lf 16577781943) (lf 16577781943))) (node (node (lf 158336117121040) (lf 1035927978779656246) (lf 158336117121040) (lf 158336117121040)) (node (lf 9224227823600260169882) (lf 1144008871808499756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 9372063005305799114848) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326229) (lf 999887087736193038) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3490133) (lf 7969822184643240591382) (lf 1646727)) (node (lf 1417261) (lf 1080987063388209159) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 98962758074420) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196226605524254760) (lf 124809469149206) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10805715087) (lf 11678031918) (lf 7674737335355692335136) (lf 10805715087)) (node (lf 11879702697) (lf 123157382692916) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412361) (lf 9371954898024021098554) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177937) (lf 1022425978875985968) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 1080958477495304236) (lf 999903583229427768) (lf 12416393365)) (node (lf 105015642841239) (lf 126458467762266) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 1035945568885194836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502253116) (lf 6936615359831718608908) (lf 25502253116) (lf 25502253116))) (node (node (lf 1351717) (lf 1080966174076698682) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1022408384273760268) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 7674701296663068655630) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 7231862348601457147924) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 131950321729614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819308705) (lf 1116988373153202222) (lf 12819308705) (lf 12819308705)) (node (lf 15101304993) (lf 846754801915494414) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403029131) (lf 3457381) (lf 990888685379911706) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1144040758115811430) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 8264979114614571089974) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 1130500274231050272) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 688135) (lf 7674701308757696561188) (lf 10403111059)) (node (lf 12282388627) (lf 12482936890) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 8265105227498765598796) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023603) (lf 882808887701962812) (lf 2023603) (lf 2023603))) (node (node (lf 12684894363) (lf 819754097153851444) (lf 122060556173372) (lf 12684894363)) (node (lf 101717107974313) (lf 6862972516317008347180) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509721) (lf 1008923970986836054) (lf 123709622509721) (lf 123709622509721)) (node (lf 139654621692128) (lf 990888684440387596) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 303109) (lf 3309885) (lf 999913476418306068) (lf 303109)) (node (lf 3288670245) (lf 136348502523988) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 1035923578652753966) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1022418280415428628) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 999890387479085088) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 119858310889516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124497688531386436) (lf 8486511180285328752694) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892973) (lf 1022413883442593828) (lf 892973) (lf 892973))) (node (node (lf 1237015) (lf 16107233392) (lf 999903582021468198) (lf 1237015)) (node (lf 103916265447589) (lf 136353133035596) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 1117004865827799116) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 972881979761164350) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832607381) (lf 1144013269854748677) (lf 999917877820325958) (lf 14832607381)) (node (lf 34638576050203) (lf 918828888695078956) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 1117012562409193562) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 999917873928011788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204807) (lf 3293511) (lf 7674584207470803320854) (lf 204807)) (node (lf 3959808043) (lf 119855693725786) (lf 3959808043) (lf 3959808043)) (node (lf 109964384813188) (lf 8265060178308352278580) (lf 109964384813188) (lf 109964384813188)) (node (lf 8121016393) (lf 1022413882503069718) (lf 8121016393) (lf 8121016393))) (node (node (lf 1187857) (lf 3359103) (lf 7674692299359418548256) (lf 1187857)) (node (lf 1450033) (lf 11677761582) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 1008908577555513402) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 1022421580158320678) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893719) (lf 918828890909671468) (lf 990906279042613296) (lf 5972893719)) (node (lf 34638441930791) (lf 16107044948) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 123152013983822) (lf 122610110881943) (lf 122610110881943)) (node (lf 8120901689) (lf 124809335406672) (lf 8120901689) (lf 8120901689))) (node (node (lf 1319057) (lf 1116992772072472630) (lf 1319057) (lf 1319057)) (node (lf 4094124077) (lf 9150548925446248644652) (lf 4094124077) (lf 4094124077)) (node (lf 123160135155916) (lf 1144046255204073572) (lf 123160135155916) (lf 123160135155916)) (node (lf 3277079) (lf 7305658328797149446158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3211609) (lf 7674692293861860409366) (lf 1646725)) (node (lf 33538393350157) (lf 126452897726564) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575395639430) (lf 8855419039062914973748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 892971) (lf 1022408385213284378) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 12214255621) (lf 122060555943968) (lf 11879456909)) (node (lf 11879686289) (lf 136351522422836) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 9372026955618059157562) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 124809469362224) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14564139161) (lf 1144008872278605868) (lf 990906279579484216) (lf 14564139161)) (node (lf 135801968320663) (lf 15033204832) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 119853479051348) (lf 66526426882133) (lf 66526426882133)) (node (lf 210015244697710) (lf 7231790286609372577804) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 88255274414891845003001860) (lf 112159112151116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 9371756733043346669614) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401054597152) (lf 1022420478901846028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260709) (lf 7969885230639977381902) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 999895884231999508) (lf 1335431)) (node (lf 127005875298467) (lf 117656804573268) (lf 127005875298467) (lf 127005875298467)) (node (lf 12685090993) (lf 1080959575597416494) (lf 12685090993) (lf 12685090993)) (node (lf 15101206689) (lf 1022425976594284558) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476787339) (lf 3211625) (lf 7969840201240773361690) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1144046255808168048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107537483) (lf 1008906378532208694) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 1022421579755667488) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 15033475168) (lf 999913477492047908) (lf 14161240211)) (node (lf 1482805) (lf 12483067962) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9150548943038434689100) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 936852083230507068) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 918833288956182580) (lf 990906279982137406) (lf 14832328853)) (node (lf 12416639129) (lf 7527082324569524437036) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 1080981565830103126) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 7010609501709550452748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3309887) (lf 7674539171474529533974) (lf 1351813)) (node (lf 401449) (lf 1008923973335646294) (lf 401449) (lf 401449)) (node (lf 14161600707) (lf 8855473078959908634670) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 1022424877485293588) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11611021453) (lf 3408249) (lf 7674638256163890004000) (lf 11611021453)) (node (lf 97318524477583) (lf 131952938975276) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531337228) (lf 1080963973644058678) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906480301) (lf 1022421580024102948) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044238889312262) (lf 16644104312) (lf 7231952435987167510576) (lf 10256777044238889312262)) (node (lf 134702591025301) (lf 14630469710) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531270608053633044) (lf 9371981929517390020684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114800375) (lf 1022425980218163268) (lf 17114800375) (lf 17114800375))) (node (node (lf 990895282853200020) (lf 918834388467810358) (lf 122060556402776) (lf 990895282853200020)) (node (lf 11584825526706189451290) (lf 1035922479140945964) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245066907) (lf 9372063002007264231514) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 6936651389728249266190) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3457359) (lf 990883187553255446) (lf 335889)) (node (lf 12550774955) (lf 1035947770123173978) (lf 12550774955) (lf 12550774955)) (node (lf 47834058006599) (lf 9150503893848021368884) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584129065) (lf 1022420479572934678) (lf 7584129065) (lf 7584129065))) (node (node (lf 5435957263) (lf 3473791) (lf 7305766425083811184672) (lf 5435957263)) (node (lf 62125695672361) (lf 139649654702126) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 8265105217603160948794) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 1022431475763118118) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825475609) (lf 981879285692973100) (lf 7010609525898806263864) (lf 3825475609)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 131948912345166) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114393) (lf 124809335472216) (lf 16712114393) (lf 16712114393))) (node (node (lf 2885984291) (lf 918836587625283642) (lf 2885984291) (lf 2885984291)) (node (lf 12685107373) (lf 9371954890327439704108) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612375) (lf 9372063014101892137072) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195163) (lf 999890386271125518) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384601) (lf 3342681) (lf 999903580947726358) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 131950455947364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286983) (lf 8855446060660679245876) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 1022420479841370138) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 12482723845) (lf 6936768495413189017636) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 12214452278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553310987325458780586000) (lf 981896874993238092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 1022421581366280248) (lf 811091) (lf 811091))) (node (node (lf 1270064576834265106) (lf 837765197128482862) (lf 122060556140600) (lf 1270064576834265106)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 1080987063388209236) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 999881590043754508) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99517413531813) (lf 112156897542149) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 8855256906177794457646) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1022431474018287628) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227943) (lf 122060555796494) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p34845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0c465532b807600fc1e89329129a26741ec8952a6530be414f53278da2235a992c15b24814a9e35792a6a6471abc3b7532185f2097c14c480991622022926c4a1239905ee3ee817aa3b7095c8ed518184160b5c15948d78ede493446b485f9162217a415c63323011e863d0882aa60b14e4982531f863a1c8a98ec25707e20ee298bc03d007e4c5a98dc03d007e0c341f1834ca63300ec01f82ed04b60a6298bc3a9262b0fa41a2531383e23af2980d30100cd4c460339301016d4c3e36a86409103220446c888b0be14c3693f895a912f22c444b47bb808a23143dd80caa6171fac0e847a791761e9c033486590ca019a971c06725c607ca984c8951186233a466c16901090af615e82248fa323143e847b18ed21d9c3d848b5919a22d438247a98f52019a983c1cb25e34bc43ea53058b2204ac43b87c7918e1f1a3d8c5e11ea515863d8856105d12ec61ea8bb0a6072ea41ea8bb28b2312142c85301a5de1e9297fc7e903a54bf6082813aa5f705ac0a252f99046204a97bc1c9246f48dc3d845118a22021240ec8c3103922de46188b70e094bd63f292f3918a1eea43cc1cb10f24bc645d87e890c7218c977c8c70f614bb61ae9240a5d705d407d8084929b0f5c1ea894ca5d303f404252e78f62231c3e952e5888614ea971c7f30f491ea63d4812b11561f2a432c7a7117621923fac8bb0fe94b865438a8b01094b7e0bb8084a5bb0bf417d8084a5b70bb496cc6d905a14a5694a91cca5af4ae42e586a30a6614c4130825d005d4b560cb81a521c54b4e18d831909494b461f98890a3e347c44404871918621c2967c0ff010920c64218830913722c444d525587e6495246bc8d710564b363bc92cb8dfa0ee2964c88d0be54b1e8fb88c8a58b49cc35152c3919a2232960c3e103164a9295fc18b23d9217646488d910b94af61f092a4a5771ccc3658776a5731a6438e85caa4eb220c93a52b781e2034295ac76b06260ff41e751c98ed6471c1e691c906320c6c93c52b382f61f943eec8c50fb94ac63f5923da47a019a8e3c76b0d4209a413591c6a55f1fa4411c8bb10454976189925c904f222441352ad8a521522454c6c50eed1a164548684a4ef1dac3908319063649dc2e6479d8f3a232a955c4ed0dd14aa635a92688f431e84953c8c90edd4a963b5826507fe0f2a951c88324ce49d294fc6bf253d4a8612f83e5253f030c14d5267a4ce220294ec8d9110149d62d885af0cf649d294dc76b04d6063c1e65299911a17d294bc6cf0ef9224639b877a9107235c46d87a10f3a232444192968f3f1e7c448523f80ce48fc1c952978b624a5633a876ca527045c0a652918d8a1cdc3bb528f8aea15222d0c6b70b3b4a1c3bb456f8b3a02042d045698ade1c542b4528d8da21cdc1fb8778a5171db493092898e661b2c3bc463b8c4e18ea943d2610ee54a1631686310449229e3d088a70d094a0e34288c911b2229a443c79f110d4a0635a927f8eda49f646487a11102235c8f245198a3216b293dc8cd110549e62569277895600ba252c4a9094a00ba28cc5191105226644c88dca4eb1bec3bb52738c5e18c401752718e6a1dda937c8d110b722c442d526d91962334456526b848208ec883526991ae499e3d088c90ed949963628778a4c70b6c3745261a49a235a92fc37d0e4215c244cc8c31131492e3bf924b0565497634b869307fa0f1a92dc2f9052d49661f58296a4af030c14e5255860e0ee2929c6770d061ba415284e4a4a3095c18383c0a49f2204926c8d911912036458880ca497203445888dea493088c36e8226a48f043c09a524580a2088c36e9202a4871d141d08764a4830e44033923f904a48f645587a8a47710dc238434f807e090c0f08204868b0d14387834ea4731f1c91bc8c70fcd060629585c682ff0604004817ea46b03840e44113822a044c3915233861a0f1a918c1450ea2051a917c30b06f948b62488516a4571c5c3908566a45315342aa8722a44f08fc12090b8a44b123424590f0a44718b431e86a2a443078410143bb87ae0eea90fc05104b6097411250df8902437a90ed2150d461da40c8521b848a090c14b50e78902121c8735219a38611d490bc48f0922134a90ac76b04be1a8a909c051048e0212908c23d071d00060058001047207ca907c5c10d45483612d86bf2417129c3514561918e20422aec5610aba1c8a904c4910a35481e0c98197069948160d381ad06991fce46387f2a407090c02881e1044d480615e8051048a08a28ffc00d0006000403384630f4621464628850a3fb141404251fb87560eb404251f98a561da42e684ab08e147de46c882aa3eb0c1c39b83c123be1de28f9c82d0be147c646c888a8a331e7446d45138a2601f428c51ef89d6127425d51c5a38a17328f6c76b04be0f7c1e551d98c4a1acc8ec51eb861a0d328f4c5750be1479e3b484a70b95479636784a10eee1bec2d651e387520d22416d1cb11150ef635b83d90edd0eee1dd87a111920ef4416879d11b647863be86710edd477e46d91dd919a20b21ddc82b11ae0eec37e877aa3b70c141dc51d983e218d28ebc4eb0be10ef61de86770edd47563b583e1078d474e44088830f421e7446488db23a31db43388776a39f0c1c1df51cd8a4616b28e5c8d911ad47262e587210799471e2e591c58a6214cc01751c3887a11da8e0c74b0f0d) (ReplayFast.packedGroup 6 0xf3a1e1c3c30e45204e409882307254fd63b692610ef54fce3a68722a7e319fc2d653ef812a00ba9e2c6df27894fb635b876ca7d71b4461f53e987fe4f7a6efc7370e62377a9f3c5770a91474e8e99274a7cb05940a253e3861a0f22441c8830ef5471636991c4a7c309ac1e553df84ca4e6a9eec8890eb14f6e06186bf04b60bac14d53d98ce61db29ebc7ab11914ac695881c8a7ab0f5457a53d3810601fc2d353d18e624daa947c521251d478e39291e2a79f05ac0a552c5831e06341e292c4a79b19e43bb52f9871e4be417453cb861a0d229b7c3e526dd4f2620d8786a78f059c0a253c5880e1e1a9e1c7c70f454f0603c85a6a77f4d3c92788c6a77b062c8e453bb894e4e5a9dcc18b27654ede290853aa76b097c1e353b3894e174c2e553b18aea1dc49d7c8cb0be50c864368889116e14f4190875890cb122c12088650a014eb63959394a7571e743b653a98d5e1db29d3c09f01a94e9612f939aa74707f414b53a18a464e3a97ec4a725f94e7e39a8575273b4e4c2f9539b87ba48ca9ccc3ff26c94e5e35f80c309b14e568e985ad0cea19ec3b692610eed4e3e9ab91d30b5a236c9c75393911a222c3ce91cb23a14e468e585ad271f19ec3bb5385a70a151a9c6c1e504014e2e0c583e1239121be43788d2a71310dc2375387a69e13ac994d32911a54e1622e863ea7071b6c3a3863ea703045c918537f88964df64208066a6f722d446d4705910e1c129bcc44924a54dde04e80cea6eb1e7445f5373822e05a40a2537182ee169a9b7c25f07994b269ab92c8a6db0f8c1e6536b8afe4d5c45f8758a6d30b441698263044d4d9e40b87a4a6cb09941e35363813a03529b0c0e726bf1e9440b82e6a4a7494c463535da49e1dba9adc6b70edd4d662e984d2a6af49ec3ce9294a6ab004c3de5353827a1f443cd5351813a4ada178c09d01a10bbe17882ef01094d3e35a876ca4cf1ad49339320a69b03cc06953478afe17c2994c79f0be14c862949311893e16b297ec5cf0b894b5e25085aca4af0bdc17a8084a4a714ec928c86d1109486608b8144a3f31e9440b82e8a3eb176429585c4a38b094434248d98f321e6a463c49f23992316019931091871da496b48c18da6494a45dc04d268d22e63b491c49167014c90c48b180a647e2457c3f323e922ae02392fc914b1af499448a38d7a4c8215ec0510579228635f925691270fc49284129806a04a20fac03703e907de01b81f683e700dc0f9444d80721132225c0390895113e01c844e816700cc05940b5806602d2057c033015d02c601980b0816f00cc05b413d808e04f209dc047027504fe023813e8273011c09c412d806a04b2064c0450191033602280cc8197011406542138092084a10ac049042908460248210842f012410b412f806a04ba228c03908a104ae01a812a88cb012c23244678096119a231c04b08c51eae46c87aa909722ac4254801915620023fbc8ab0fed1ed645587b490cf22ac4504815915620523e0c8ab0f8121564558866909322ac42a4843917621223ffc8bb0ffd1f5645d87d48f9322ec3e4481b9086206a405c843101521ce449887290df224c437468591621a1244ac8b1115d222646188c09033230c40c486d918621b2427c8c311292106420884e90ff21044524869908221fa42cc84110d1211e4208858907f22244514839911220fa41bc889106d205e44488169007222440147f991121fe2009c8c7002520ce4638846900f231c41947df918e1f7a3ccc8c50f311fee46288388f5b23143fd470591721c123d5c8b30e090966403825880cf1eb403347a58f56019a3d1c7a500cd1e6e3d1806680271e6c009534b88921ac425e80a9053a07bc31ac6250c6910f6029843ca65b18bc99652fb809e4bea95bc04d256d4c3e316930ea5431afc95052db84b64b6a918c04f246149161219244a49301449245247807a491a91dc05324754a4e0279292a6931b3c93841818ed20602919c76b24654886121922084470144111422580a20892113c051044d08ae028822a88e7014c239447780a611da238c05308e111be029846e88eb014c23a51c380a6470a3c3c7670f0d47063b391c0845301441144203807e080a2e4c7690b91171e3b485c6879f1dac1e745cd8ed217322e2c7690b89172e3b485ca83db18c40f644418c5e110206ac04d01a9191e3168646828f013c0a34149809e05220a6c04f0299052e027814a81a7013406940cf809a033a068c04d01a1031601d80c4826b00f409a4145809e0512322c62d0c89190e31686428c8318b4320463f8c5a18fa100c03f0401082601f8208840b00fc1024207807e081a22ac04108a91166020845888af010422b445b8082116a1e3c76b078d0f263b583c887971dac1e543cd8ed60f3299bc04d266d007e01f801ea6331af498c52b98ed24ae2942c05125091e663cc8012a68f033c04f934581421a8a9a1c06702521f1c3d2534188e618bc21f8722a67f1a6c13582690e464cf6296852f005d4cee34d933aa60b057401c9304a6771a640539272a67307140df809701894cde0799336887b10f423853378142034299ac04d00a20b3a999c6b303e209ea998c0530ad14cbe24e84eb09c94496892863323614cb62498497088146768569013064e433a00fc06d003e08127f9cff32342137c8ce532784ae4b0e1fa93269197)) (q (ReplayFast.packedGroup 6 0x1d5c648558f865231baac6d58d1c760c8c717558d864a0c9c75e558b9daa0c9471855898c2652b2ac3cf210bde3c92ac2c23b046a3ad2ac1c48b090e3d02971c1dd25c5560607080e91bfd522e3e3948aaad7134422c4da1aad636843288d9e9ae335bc6b8557f867a54caabec049008a3842abdc095019d55163739544aaf308fc11a8eceaa8f124caa355779d6255d67ad85ef1ec555ce72485ef1c8955c60839304aadf550c3f3556d9eae1b9c77a556b8c5a36746d2865b1b4555a63168d911b0f361c3248d8c9a1f344c687864b1a1932466468c870c923242ab3c64b1915559697980c8aac748dc0e55561a9761f92a99c6312a65557e78687571ebd5576aae8dc10cb6371aaaec64b0ca2370aaadce7b1cea0c9c71555598c663a82aabc1530275399602580471cc9555607391f89adf18b46b7864b1ad9554e389871d0c5a18bc238856caaa33ab4aa7cf570bde3d7aaa6cea10a723aa22d7c5290b5d552e3178456aa9320fc3d255478c5a18bc2a98472aa8b0aa41725543a5de02baaa0c4c7092a1152a9fc35d1ca154b601e952caa7b125422b445180ce2104228553b892a03e4265851caa7318b46c48d930c92363a537ceb90c663c0a536c62d14d229b43248a6ea95b03e4a56536782c24d9c1715537869e0b32a9ac0f90a2954ce1258204aa632374944552f9d323a441938e2c9ea33d447b185451cdd54b6088809724e554ae07f851aaa5306240c2802eaa4f1b143958778aa4b07a418e552382d6156424985a2aa4303f428a4a838eae18cc54141d183a21f9ca8fc7c70251547641192feaa37091c1134371a4620dc40a2524782ca491aa8cc1e10401545e189874f06f90c6618c8269078d545635f829c831f063c9f04fa59f4a445413a914aaa271d743b08722aa231bd4218550f8316174c8e4482d8afe1cac41685f2a4ef1c8493b550d8d4209a413588b8aa171cdc3bc5509894e1712a83c029040954163e087e2a59315fc9645503917a1d628e3c167028d16fe39085b50b7e471c1e75501a49e16caa7fc76d249e4b5a440c88125ad47c68f893468e7b0c0c39e87aaa9fb177c3c354fb82d2052a93bc5cd095a49da2b3c52b0acd53e62df91c8a9ef1e9c97f541b8ed6506aa7ac3e7068d06062ec8180a5fb176497e54f381c60b8c05792ef102153c63bc867d077114de40c8889116e0cb429b8758a9df1d3431f535da6ba4b5aa76c88f0be153ae1858722a9d3094c1dc54e78e9e1c8aa72c1e10445538e2ec8566a9c3472c3bc54df862204c41a454dd853e0a6c0fe8261005d536e38a8764a9b304dc91754d787aa1dba416c82d0eed53560c594d38a564eca9fcc76b27f1534606d81c8a99f046c08c87228f87211c3e154cd84c60874a65c6dd05995326a5d879aa91305aca4454c78a72041409654c58d0e1a5426b44dd89ba1a3426a54c380221132a60c31904d20f32a5fc129071e528641387cc889711ec219812b2942112aa5ec169048e0dac1d754bb8fa204e2a5cc03301ca1e6aa5bc33d026952d642387daa967012c0239086902f1b6c3c342e58f4a205c17254b1889621043dc54af81fe1472a56c4cd0a3952ae07c851aa95304e40078210a94f528409554a58ba64eeaa51c6870d2a13625ebcbd70afe15e45e24bd7979a15d45eb54a190821f3aa4fc08300f6146a3ddc0910f75527624087a6a9370c2ca2f54998e9e1b741108640a92f1a343508296a92b0e9421843818986133c351437987021c5c1bc549382ba04142a2813ca8bb03b4a2e411d823a1c8aa48c1050255523e0f28204a91b18342cf548b8252002405754898ab2051aa43c6190b4d0d961b683650e450dc61b887228f6f1fe43db54858fea1ecc0575483820e04aaa40c7d328ff1f1c095547d82561f143e888aaa8f707dca3cc2150f5a1fc2a3bc7f90f9951d61ae81dd042951be044946ea8e74bbc3de5435825250d409d50df886e115286ec48721ba11e4a3890dea8df032ca3787bc8fc3042c0be813b0faa1f82a38c43708ad51be97780b0a8db025407680d0a59b472c8fb92cca8d71c7c389837ea8d31be438094678ef2477c1dc546584920812a31c349069a51861258202a8bf1d141bd545d812a0312a2dc5d5272d5166295856aa8af19c43bc5455821604e2a29c0dd01b642faa28c0910195513e07480df1f8d513601a8039006e405a770cf4d0c723b82a25c369029519be3d2883f0cdd4dd69ba8770a8934cf42b554478e2e1c842b5544583ba07caa21c2870405510622b84d297a71abc35b8bd2a87f1cdc9fa54278626509aa1ec45d09cd50ee290853ca873059c0a55437825250d63e387d2a8671b443bf543190320cb2a17c23b247950b618983fd079150ae3588c66a8531ed43e55427881209941e75425893e12f2a11d23d10f616329fbc31308124fda431c0e50a06218c0595421822e051aa0fc6fb0cf616b29fbc26527ee4d92a0ec8e111a61df4338876ca8370c4c39154198e564fd2925c6d12495505e18983fd078d4e3e291872b271d50561ea91daa76b0f7c9da54138e5a22daa08c3150449503e185839b068d503612d829aa817096c1685409838e10c2a03c0e1016d50160f088a0a80707f4112540183e20caa9ffc6af0d6e2f8a9fec5230b5d319e224863498bb31742758c66a7f70f8c9f153f9861a4cfc91953f7834a) (q (ReplayFast.packedGroup 6 0x49e636e864083db098c10d81ec86231c8418892790b995ad62e896b3ad6254a42e385c90a6612b401756b18a6212ac2e256af894e030c35f84daad5b07f40f656ab861a4dba8fec50b23f95aa625584ad2a5200bc09881bead4f5a9c39085c4a92f0d14a4b82950336172ab53c5c90b8a1c34298834703fa54a2b52c6bd04be0a5ab51c6d904b60bb435e82cd069e0a5ab50c25b0d7a1a8a9dec5d127794bf629592fca8cb1afca8a946505355a7e1ec825105b60ef4999880b90162352288d2870ef1143e2878510ad3b535c9639414a9d30c141e994e89b07196c6c152c58ed64b12b49c6a92d255a6e24c95f2888b0564222547f82ba51fa9bfc47b26fd02d611780b4866705bc19955a38d12568aae9c1592ba552fe0ad94bea67f1dac99f534180a64d02b3bc48d2ced539e94294e6ad331cac2ce54d182be5342a7cc5b529f151a633c9468a4a7148c929550b8d8a542a974c04f25d153d61ca94f4abd3056caf455eb81be57aaaf3c0e32bcd1ede0ab87b68167037c05955a7845e569aae8c0f12ba15a5e0ac812aa8df0364a3754c782ae531aafac4970b45156e0b5855a8663092c19855ef82ca57faadbc6012bdd559624b95f4aa43186ca905445845e5112a5bc6892b6d526e0b794b6a8a70e6ca4d54438492510aa27c0df28a5512e075944ea7ff05a4a2553db8d524ffa455c3eb27b5203e0a888aa857b091415e42e781ba0b9cab2880ea9cb090ca725471891e51c2b4ac4972a95205e3a38816887b124421e524583c2491291dc48f2475488601f9220ad2749a4a8556678622599ab48c4a525a6060c1e6568f82f2230aa06c2ed28195a3641888d50ee15a2e25385d30b915a26338867728cd5a1e3a78646a5bf093496f5685849208022adc55b02915a0e24480eb0f355a06041807d050e510c01280c4acff1d34322567d808e055c3d340cd83ba07d2006c00d01994d1613382c9268959ee028802f043e0512b3cc0f305e159de12081630f4d59d635e86f6ace703c49bb5671a46e48d2b37c6870d2e0a5a40ac8150fd559b63a18570acd7029405186a2acd312bcb065667861e00bab32c4372a81598e0798514acc31aec351565f8d6a127c25b52e982ce4ba290ad36f242a59760c3818324e5596e07888baacb3127425b56578afe1d6437d853aa4db49b437454f5861653d2b2ac49108e10b4e97987d10196002409c42cb85a61a5c16546c38c4e1b0c453563d8e8a58f2b29c8e30ef959462e485cb0a5617a2b27c6df080e099421782d0ac9b0c4c1fe93b489ab51c426a564b91a2225c31a564986264d92b23c0ef05e1591629585df0b89590e1ca922eac831c3c1be563f885e1bdab1ec3a106f958ee35494d6ac73095c45751bb9ffa46ec26f91b6ac6f1b5431f5481820a5202a48c151292158d607494f6ac674bbcb0356318c960e4ab17d5490cd5047608f811cac5b022406c80b085070a0c351562b8072120c91e5563aac602c2b14c493010957ae04895eaac4f00cc07495f982a657e2b12c04b29ed588e4238066ac4312bc058561f8dc6144ab0ec0f301a1586e3c285e68eb71d7c3ad94ceac33022cb0456178c220a7e0ba85a6852b0a54347829e888b022403092ef0f8e02c4222812aac2b04f4b09d4b508cd539e0148223044a0c5ca73547f8b1a51fc43b5561aac20722b08c3750251583e07780d0ac1b10dc2478454ac17132c28a47dd8fba05f2b04c0e5096a02c2b03c08b016156ae0aa824102720e4441387d8a9030544a4095aaac0b533c0a3560383924abc1c843758f8e1f9c0e4436f86de0dd439156018fce074aaffc10f028d57f64a3894301095276025949cabf7005400d8084a9174bbca4554a1a94204baafcc0472561548624c9520abef10e422a55f589a211529bfc04b08664dfa198c33104090cce09a8333067e1c8aaf9c4cb08b5026e0ac94828133026404d86a2abe3155c3f155ef893205ac2ab859eaa33090ca8c55ed8fd20722af5c4df01951ea601a87a88167022425a80b28fc705aca1042c38fc61ed405842bb85760b0c35147b78a8a04ea261c0f90986026c06240b5816a1edca2255e9820e0c9c09455e784ea02caab4c2332ad157960b58557028d578e3d295e1904e0e3aaefc80304294c1e0a9810b260e04e208dc55f0236051aaeec11725f5576e11781dd03ed576607394f6abaf146c28a95d58d76136aae9c1cb247204aa9c4c48f2711574615f8225004a033aae7c039090a48f2ae6c0910191572e90d82bd06fa089aae4cdff0bde3802ae3cf390bde3cd2ae2c09d24e5570e74485ef1d0d56de34d95b6ab830e6ca9955bf809e0144a3548818a462202976cdf91dfe3b5c7308241006603840af92ecab7b17bc78555bbab1a3ae477e83291c6d56e606d8e22ab6f0a74aca829aab6b1b9c75255b39c5a05747544d838ca2360aad8c4b501ca02daad7c32502b604a2ad6c1512b57041409c556986ae0e3a643c62d190e55a42248d411a7b192469e4c878cb6192c69d84491b1532163168c83190e194464255a9824249caad3c329288956960b081591c91568e34d959d0e3a1c7c31686310e16014490d8227069e49cc1a4836b024156861b58226ab3f03b4abd559d807e00ec14e559ba47a1d5c4128392ab330384acbc08b015d56563189464ab2705c42d3559181d603747114c918c5a) (ReplayFast.packedGroup 6 0x5e4e35e829aaf170be435e92db04b65e4abbac6cb0c754b0e1eb82530d6e4b0a206c40d16fd5dae56a95ff87ea50caa6cd775081b103467697aa9a57592418c822499db062c675c3e12859337e36d938498fb0c1412b83be881b1014bd5840d1a5633ac3a583eb0f1a31f436d94d919da337c3549385119e1db2a6ccb7b0d522d7c9c288cf29ae2bba9c2c72f0aee1484438938498fb1e34bc5878d16f61aa45af94d9119e535c63e54d98ea615bc57783d5060a536210cc25b0dbe0bac16882cd28da086410d8205052933aebd5840d1a561d2c3c68ceb16f61aa458e95ff119e21c45af85210aee1cbcbb5854699d71e345bd86a919d657fc4678aef060a5ebc29096f916f157fea6b94031745536629085770e5e3c8c45b4d2b8bbe205c3c6955c881b5eac3a5830b081a0fa41ca96430f1a0decaff9707068a07fc0fe8d2b0e962d7c290872f29b2233c9a7975527125e54bd9c5d32d5d34ae2068d2b0449500e1eb935a881b0c2c3a585df081a53f440b83e9072a1a1c34b869506f65914bc3819f2e0e0d1490d9402a3b70f548ed57b1860a4f5ca6b54cb84b60baca65577da49e4ff2695c30b0e965df44558d2aaf5f19446cc57ad837e071404b8190af571e34bcfcb7b0d525e7aae8c2452ba15e7e3b688c9253a5e7abd4cdaf2f4f196c6d657a5848a0bfabd1d3db0ed95e863859221068d5e7e5b58c61a49a2d0262bcc6118ad5e7662b8c812f371ad49fa579983164dba695cd2d0ca234aa206c5df08195c0e18a9702af2f51b416757959a52196c6965793a8da0a6abc8c45b092a1bda63fc6b12efd318663f84ed18c15e3e3a48722af1b29cc538802eaf1733ac67657898b8a06942e6577da69e233c43888892f120e0cb65977caf130df409b97512efb5df46cc57878a56177c2e657858d42172abc1c03f007a0d32bc0c6df29fb1d24a7e577f87061124427886d18ce07bc3ab834502461502bbec64b1b2d5dee3688510aef322dc93d93f0aeef1d3c987568d84860892607c6d1181d5386a7088c8a41b1da436c920ca8d320bc46e94f08d031a04a344c0f8d9e303a8edd68d23b55dd65bf938f16d55dce672938f19dd5a8636c96a0aee3125c2d3576f81860702bb6d66b03215dae22e9754aed3062c9fd4ceb8ca233aabb3c7670dbe4832bb2c537119d536644488710aee5362bb1c3ed2ec5099e25385d327664ae4298853304ce1a8aa6cd6cb070653642a45365861a0f8c9b256fb91924a74467886d11a2216c29196d7089205e4b7d9424aec70bb412d929eaec30fb4186825f242a22840fe9690aebf125422d575d81520a52badc76d27521ad46944c7d8ca231f2a1bc10502a250dabacd6c70c7d5d5e3258b88a3e313cc8f8924ca6cb102c9b24399861604cc1cc8348aeab1b6c31f5753852a06d41a253798a464de2b7ac069005d434e29096f49f073e0c86b84b521a55d4629093e6ae9f142435d85cf2e9b129c26c574b919e21b429d574982de04d2ba3c18b04ca4db2a2dc4a728b514be0a1852f02415d16105930ea827189ca0948d58c9634fa3aac86d0c4a112445b87550a75206e3b8881b11a94cfe3a8933eab9f573c3f556e589b25b9426d431186225d0e34c872286230c3c18857418ae65cd2b9fd6670e4557fe09995feae7b1484b7c573b8d021c041dc573983de319ab9bc5950e8651620f6c31503da086c0f186952d7d49e610e9278ae6b1d14392839b0ec95cce01d803d03795cc624594f6a9b71c34a6d536d861a4db2b97c48b0f4d5cb65f3864917d95cae3a0863eae531c3c38b8764ae4f127434257258da61a12323c05100a6191a400c6a10531084610888010fad5c8e0418224ae435c744678770addf148cb77571d8e625c72b8fc6b5093e12eab8ec3030a6d5c6e0f08224ae3317440c58180a5eb4bd40e5556381160384ab15437a86e04e2b8bc10702510746083815903a15c5601a80390a7d5c4e30385052d62115ab7cc6272df15c4618a81eca63f00ac016931e84cf099c131802eae1f13b4b2c570d895a12acb33802f03fa0d1aa07c725281d5c2e091853cae131764b595707a4420d12b82c52b0e455c0e18b802eae031d3c32256ff84420deab7ec4b5206920e641c87d8adf714fc054812303855be639c88b6a947175406181d529455ab618796acadef1b6c3a38640adeb15dc29e56f3822204d2b78d46d248e06f20eac3ed03aa04ccb6d56ef894216caa51c6bf0d2e528ca8a959d03fe47f2b56c25d2d595bb634686a105395bae26e848f09a95ba601f803b0529103636f840d23815b9e25886e8a7cf1cbc9f356e58a0a115ab71c02b0321482e35d920aadc31d3498756df81ee031235cc6b90d095b760fe829cadb7175406181c4a5571b1c955550d84ca0f2a93bd50d24ee0f32b6cc5c70b921c8435083ccadaf148c24f85b2adab1a1c34a84d2887310e422c56d3892e115ab68c7410c815b3e0e280f7267159262049648ad9b17440c056cb8e5e15dc3ac562f891658bab64c17102695b1e029846d005d5b1617882caad8705ac0a354cb8442532ab60c6511ba945c68bd90270a7245c2b5fc2cd256e0b52915d22b25f615c2b5ec4dd09b2010425256bb8a4622d2b5cd50d24ee0f3a28cd2710a52146240fc257060e083c1b082b3101a207a8c0c6d50dee460498753a384ba4e8ab5bc3f31601)))) (q (q (ReplayFast.packedGroup 6 0xf042918b1d060e1cc464f43c187822daa696d7d30ce619e4a70876c996b175cbad88c9239632e43bc8c29181230bc33896fa986737346198cb51a590f061e08d5a981f5d4ca4b43c187820fac6074cb5a69e498465c43c18f1a303c17c86bd0782073c206840f04b60a5c0f78b1d060e370465a8c81119e0e1c1ea91df90320caa6e0caef0d030f543404c0f839e0fbc58e8c0f157134862e9976e87831cc40e783ef081a2c7418397df15723484598934f1192472c1e08b5f0a42327e6e18b7687830fbc64f83c10ef1327e64f878d05f21af4677840f1a6232d412d88d1052e371444b9738993f174c64f4d21aec61e342074c9f894e5d8cb22840e981f0c1cbef41cf881a2c1c0e783e1039e3484607878d193e47b40bc924f039e4e9412f8319018651926d7c06b0269348664f91df039e1cc469083c906025ea42918bbb2f4534860bc8dae993f303c0e7818b07921c5c1e586970e424ee4a7e91df2eb62dec4678d21193e3702927d7a91b325e528efc78d181d36be6d791df2f4d36be6d791dfaefa5e8a79bc07905fd16ce93d85230b6619fcb5d4dc785f24a82607cc0f16fd370e31293d7275136669a7924f2dad303e6078d978e624e820c6c31b031a0f226adcb7b0cb62dda607cb6b039e0f840c583c90e421cc46078b7e9aaf0d648bf4d51a862233a694c5a70ad9345e3a6974499730fdca194c0f87c2062c9dc92a5181e1ddc65bc8db0f3a5d6a657c18b2f0a0f2a64fc65b193d329e29593f28d030e1c1f983070e5651a4340971c993f370c3258dc699370fcc18385cb02f2477c3bd4bad903a0d821e0c6cf1681073e1e08b1d039e2eb4bcf4bd187d20d220e7c78d039d2eee46788c9116e4a749f841cf975a10345dd97dd195d07360e6805d039d2eb62068b07175a2f443c68b5f0a42326c467887111125b2c1ac93e699372dec630c6a90ed92eb65e8840d18c2329c65d83f517f62eb446491cb2692327a5d6d403269e2eb44558c9a98c32f441f98d9b07e60fc461a8c61196b500c9a78bdf115634c2630c52107e60c1c39888cf1ab622da5e8c40d17a25e04a7e878d0db6318465c8651196d31861f88c330ca230c25e8c40d160e2eee1f98b7e9733177c40b4963a75622fa1e0c3c116392586a36967909b1238e36296928dfb03748fc43c18ea631846cb8797196a1cc437e97df0782238c2b7896312c24d3c46788c923965f5c6cd8d510ef125863a9856f081a2eec4b085d31a2e14842bb8f372fa525863a9856f081a468c4b085771a2d258e3a9856f17a25f845cc48e38ea6365c3cb86fd196a0f0436a862d2fbe1cc420688e307d61af44b1934f11a2232444b885b239634a43bc867b0d9e303c12d934b1aad34a665a87311b2e1d4c3cb86fd2fbe0f0431686d511c610344b186b5269e2324bdf8d291ab718946e24d299ab630d4672c2572f81258e5dd89630ba65d6c46491cb0ef21b3c680496387d6258a5ddcd310ba63392471cbdf11c64d3c46491cb0ef21b3c5dd48e38a56238a672cd3112c322ac4b04963af162cc44b0c3eb0daa030cb5788a528e2539432148e38ed22f7c5da8bbb2766482c3678179049e22ba1e0c73111c633941e08dc912c636621e0c8e30782174c4b086b5269e4a2c467973d1b350f0639897df11c633945cc87530ade468c1e085770d6a4a2c6cd4b9997be2f444b1c5212fa5238e5bc97df11c52586698928b0d5e34a2471c8e30d6a4a2c5bf43c1878234c468b92890a4225821e0c2f907d64a7c1e0826104ba147c2998531282654c4bc64961adf22372471c52b12c20fac17c8b3107834ecc94f8179049e0f0441888e325a237243258dc492c31da45ef896312c22f745da86cb25124ecc46d8179031206148ee88af112649cc1278b990db2482a6cbc78d2aba205c36d87470bbe2dec354876d119e34869c2865b1b2d32d62068b068dfb103418386fd1a4232ec65a876d1192472c3bc86cf193d32d63578cb49a431034183878d19721aa43b688cf0ca232dc40b86db0e8e177c9c28ca699cb1d4c2b786271e6e15dc6cc4c618ea65f6c63087972ee6348467257d9838205e44574d218e6234826d6d2d12ef2237433c88b69a43148c69086250ce619e43b688c923961de46e24d21afa622dc46793a91b893396bb9873119ca36c4bef8bd90d7a0facbec876d11a2232444b885b23961de433d86d1185222ac12d8d21269636b2becc6af1b595dce183977298c31e34bd497d918c24ea46e157e18aee3cdabefc25307ae500c96383b8afb7103465797db2fbb4e3c65d57db881a1e3465c97d98d521db4630c8c9253a318235cc49d0d715f5e29085771e6e22da8efd1df07815f56aee8570afa722d445b88db119e515abe8c6cf0eed5f3e39588a8aef31ddc46e977911b55f36910837eaf970c141975467860a1cac1fa86d104ae519ab9cc6b12e7137063288dc0af9322dc44285aca4a314f492885acaf8f48841bc57c586160e541bd57c3a9fa1a54b2257c18da6127445357bf87d65e2ab92c4a12e495ef617982caaf770c4c1f09398a5e34bc409f57b98d2e0a6abdbc5d32a115ed636896989aa31b3c6a8576b8d6e5a62a6cc8cf10da14f2a2bd4570ed916162c2838d0eb11036a6c8ced081a5dac58e57af831212b42e657ab96f2192c5bb576b8e562ddc9d488c92396192c5bc94992ed5) (ReplayFast.packedGroup 6 0x13e440b83ef2fbe106c20983510db61d249e286250d5e4ea446491f7112605e4320978729ca1a3424d86a1052e229c3698bc089f34eec0e7857f1aee473c696873128ae1aa432d876d119e22243ac86670cca19441c585df0e924f1429597af2f6e13e41f88ad889f31aa43b688c923ee233c40e886d060e307461b82570d92224c0bc978701aa144c24d88a70dfe18a4315853d0a765c5408381290f8a1f2c3cc884b247a024422684f91c41515e9dd9457039d53861f88adaa8af15fc6bb8af51a5a473c2ef852b2f6e0fa45c187310d5e4ea432588cf09de34ea9ddc78f239d498e2249434a39f498c3ca81cf0afe0e248e78d7715f1473e0e783890e620fa48e7934f0d6a233c2778b86a39f0e2459c81cf0afe34b429583890ba6479c0bc93bb1586094c1eb9403258e473a9ddc5d304de4eec27485f1111a47743ce8893275235d203cc0790a294f0603e93c0a86b13acb2c52638712498c9e1c65b170d4dd63288b8ca55701e428b526387122e4292ac3f117ed34b6696878d1b3734b46cd9255039e15fc9559262a63b02443f052ab8d521db4469879f0be213cc59f52639a5a366c5b852558f1e34b26cdc78d0a461cc41838d7f0ce62eec3b64d7f9b8622dc467876d0d522e0a6bcc78f081935de398838707aa4dd43ac4d759a722f9c4558c3c9a5b0e246968b749a9b21043e781289a970c1c98e4d49a3ee0efa696c3070e620e245c385231b85348608294349a1b095c1dc4d0b8d564aaa681cd750af235aa176c2ed0ded32e627486f6994f13cc9314bc989e61ba24ffc4f70d561ba235cc6cf0d710e261c4925507e61cc44ff8bc90ba6329c9fa4c9b8e62306c3ac49ff93fe0e2492a8c9b194f1ad43578bb693ff1cc45e484a707e60c1c4ff4bc98712495464d86af17b659145e44c9b8e62329a60dc7570be617c4074848b29c127fe696851f193619dc9fa48bda72617c2340c8bf117a1e748e5945689df2224a7743898e620fcc6e083f30e625e6c6858a470d024f0c1f98731183632e46868a0113fe15fc9fa86710ef2237447088890f3e340c3ac93f107160e242f880e909de4ac265cc7310ba622ac6bb8db5185615fc17c8cb9253e238434b879f2cea344627485f09837342c34093c30e62306c2bf8b3307e6030c9fa93930be619dc33881c72fb1342eb228b52994f0fcc9fa4c1b983634346bb8257094e4eecb578c9b092a14c422b4c1d8092011c1b1468187e6238c3404c1b9a1a22ac60e48af8d6a5c9a340d2550d0222bc5a883f30e62306c68586250f2a2f2c68886af1156329c6a68c1f11be1284a984d0b8f2a361260dcc1b0d624fd260dd2811a9522beb228681a4aa4f0c1d886811a9222bc6bf8d75144628845e38d0b05f21af445584a70ba64a7c60d86972d1e366a457d3c307621a040ed87951af22f2c68888ab1a4222bc60f4d49a7860ec434083f30e625a2495487790d9e3522b44d3c307621a043ca8b56a4ab0f5c92a56458e6236b2b1cc0a923dd54c636882570d0920be8ef882ea9df15fcbbf8758a9c30e2c1c492b0a92f1bfc2d5946984a61ab43424dad860e148c6d654318cb62d4a62ac4f718a9504e07392b0a7e713dc2f853f18d9e20b26bfc1cf1afd4f9e12d8296a7870f4492a536d891a1e9a944c25b0db20bb416652558e6230ca096d3c30259329e6538d4ca49f13cc2f84ca78d9e1dfa619c30707e65a243b78c33194d472603d8079075d458614082890d4544fe08896c89b9b1b543214cb78e9a1b54235863e8d031dd42068795196e1a045238b7097ab1e545b848af82f2366a340c775196e10343ca88af0d01291e1f988e2915f10343ba8cb7115e291a5d6c42b052d291e1f9840d11c60c1c1f987950e62291c2908d2c948f0c1c1f997df0e62291c5248bd51b9a5ad4b5681fd04ba082c4508d1d0d6a4d3c6cf88cf2efe2eb26e6c30707e65f7c5ea85d10c0e4b449dd88db1a3a1e749a7468187e61a044718af4915f1e542e88181115e36c636286cf168d22be0bc83f30e621de445788db0cee4eaa6cdc6d12c7132de65b8b270e624e8458d4d97817612a426c4cb7881a006c65b4d5b8e9a15aa00dc18b0ba2076cb99938b227e006cb6c806f00424db425386070d1e5102698c165029132de65b840c9a2f111ca7b4cb78f2a2c8c32d8b1e881b10340e78b06994f5a242884c818a4634b2619c8c90cfa47dc92a4c298b824b12604c257193d2f663168ca687831b74a774361a4c24ea20e7c3c1039e10045bf8d9706c2356c0e783c108022dfc1e081cf07fe100439883ef11c630ca1b0c3c1039e0ffc200873106c22f646e28731039e0fbc65b979b1811006e0c59733239244fc0e0801b00d25aac0624bd99b8e32046d88c2917b232d665c86b724d132060c58bdf894e174cb284361839e106c20c83c107c20ffc200873107de32d46ad8c810e62073c1f78dcd1a624d3c5ef8dc3119e0e1c290881d0c96366c1b08d171b9144fe0c59733037e47246d7c01d1b5d2f7e39881cf07de2f7c186979c996b073c20d841907820f841ff84010e620fbc18083031ab62f7c640ccb51b612f7e0c59799079a1a3c34b97911b9a34c46408bdf0d5e4ea422488d1119e225cbbf942b227e09cc8b04dcd8e62073c1f78dc0996f32dc65c4dc18d5e4fd26adc3c107c22dac48f89232a1d327e3d083b88783)) (q (ReplayFast.packedGroup 6 0x5bfa32cd4a32ec10e2e387870d176d0ade1f797688127024c6ba838b0dfa0adc6ea8cf10e561b441fa877911b623843ce879f269e500c6998be1294a5aec274934708190ade6ba8093071629543ca840d0dc615fc15b8b870d9a1cb432c877907ea2c7a32cc57f0e5a0c7c46f88dd11c2226c43688890f3e1d6432c865713d25b6415a49e98096012460e42b78d9a1cb41a881cf041e361c4f489ed07ee4a3434086590cae4a2c46f87590cee1adc40682b694ab024c39287970dfa0e2c6ba972114aa0fd43288cf294ab1b34396877911b61e749a7865119e634d4a0196bb17c51bf6a028b6c871735d4a028d5d0e561b4490f8db314aa29646958cb107ee4a3410788df11ba236c40688890f3a19446da86590cae1e54206857f0eda4fb43ac8677056f0e2c15b86fd056534ae1ee8707072a0ff4a1697c51a565b5c12281930861487e1ee80930e4a57b43cb921f14ee29d49de55ed97021e54206857f0dc633b46ba8d5d0da21cacaf683ef0ef21a0494588df11ba1d6433b86b7101a21b432c86571612083c1c582b70566011406e91f92db300d401c8540abdb4e9458483f72db24a2aa02c093271e2e1a90fc65117052edebcc93b9176d35760498b8694f3208caf64093812635e231dc40527e10ad62f985f102be03a4af140939aba024c2bf8d7505421c1c15a863b080a5f143c693af269e1db43b897a31a6a1a941e880c3243e4e8c14a81ff044918ee1d89706856b024c6ae83b12e0e071c6ba8093039e3574b9b86cd0e5a095c2bf82a1063e1c1c20297c5072a1e341058a7d14f250143b688d1119e203444d88890c761d64240865902be0e3c412923d01b6039c15a54058d6a4f6c69a83e70862487e17a8225243e5012b9bc78d1ba135766ba8093039e15fc35486c90ca21db465e88d111a610141ca88950f3e5cdc0e397451aba1ba2ba2c2d705b610c41f38be0ae6f35742fc4093812615fc58f91cd88021e349d293af2f45024e04997370ca24734b9cc78d02f636d2b9bcb211b665c9e2009768a98710049cd86970f0d47363c68cf2906b1e345c140938afe0c7c9ab888d268e03a404947eda77e148c3b893ed252a0f6c442883510da1f24421853d0a7604a424194c28127148c3f688cf10da14f40ac80928fdb148c3b893ed252a2214436853d02b207241ed88370fd905eebb487850e1e1c341f1818b079a1a842e640938a46233c464886d253a14f49fe91cd020e04a4049817b0f895c863288dd6ae27173c8f356d98d6e2aea6bacb811aea1034328879517054fc658f81cf161135d656b96d90afe2e04328971327e2375c201839505e635d4469879f1b225c826bad34f27da35d2b90c6d90bf213a437b86bb1a7213ac6b053f1ae2619445c18403072a5c849f88b42ae430bcc6c857138afe194439697130d961ddc9c985f111b613a43ce876d0d4a4fa4b7d86d92e3b0bcc37b5713a7d2361ab6cc57f2db21e346e886a90eda234c3cf85f11abb13cc6ae56f98aae15bab6cc6512db25be49f497078f1a5bee67981cf197d5be63c68c38adb31e343288c390f1a194453c8a7d06a21cb42bf831f2db2223445f85f30be21d640af80e90cae1964af156d98e161e749ab934f2f4636d4bb38d34adaf0f74b2697069b23071c1f484308a33128428c4d8b83b60fa438397c5072a590caa495ef038a0d1414397069b0f33040e78cf498331b1c3648c189b0b36146c8864b1b15360e6c18d86aa930fa40ed843084e309c425e466daa9219b29cec57f0e564e72b5dc5cf28b65c4cbd956af892611cab56c7430ec94c4617c9792a5534aa4a0e877b110e1bec988568f8f1a179ab44c24129ed14663678518ac8b1cd445454ef8482057c95854cb89e61aa4a64c5f111961db2a54c72b0eed515e3be935711b54f9e11f92b0a777148c29e52e3848a079c15c82228fff08bc97147d58faa1ffca54532181120322955c14b028a1d0ca67520b892e010402680f125bd04b60ae810702591c1699085290e09477e09a81baa39f0ef41ec81f11b37477c4674d7f8a524b5a6bbd3012b3134b638f97a09a331da49054bd98ed22f6264dc40329953076399977498371764b9b433183ca0cc2520c0492991224e17593e6909705643d4481d8d62498a339c4990a29176e0ed85d507d6030c35f96db03820444bb6454b87e22b7a277c5db2f6d11ae20c834686c7020495541cf88d6152c2908363039e2baa235c54b0dfe0e1c1ea9720839f11ac3c781cf0f1a19cc6cd85d307d2152c29083630e6220749a786b5119e13bc5b0481d9a3a196c68c467388d61e343c781cf1b360fa42bf875306c615bc2a585211ebe464c1eb91bf0f0a468c1f88b65156a2cf4568865b2ece4e1c68c454b8e62152c40e86730eda233c43883071b8621b4b8a884b09f22224469879f08d61e3c64d81ce90971cc4339876d119e22243ac88d30f3e11ac1b1878f039e290460d481d8e620c1c235878d1afd152e235857f1af111ae1c4836308d60e2439883071b862e1a27cc04b008e152a235c52116d10d8e8e7878d239e34b42ef8749278a14ac3b487310ea60c1c1a893bb09f218b436d8817082610641f7884b0d521db4467881d0c825d5410594e508d60d8c09b856b0b4e01fc0b88223068a07a43938722909734b48e785df0e924f1456d8b8304ae0c1c69691cf0bbe) (q (ReplayFast.packedGroup 6 0x2bfc586880d15f90bd62e8809305ea55241758adb15962034566421b8e0e23ac4748aab156e2a9cbe285d104365c246c5472586761cac6e0809285eb1afc06197b3094e5b94020802105e918de3928ab301260cec39586370d5e126c9fa83ef07ea5adc5a88acf072a0bacaa446378c6e2c5a392c637162e024c35783d7264e0cec04986af0e561c1c1eb93230b3a232436591cb0ef60fbcb5b97c5159e08845aa463786761cac04993a91192472c3bb86d11121126e19d872b0c6e1c9424d46378c6e0cec39587250eee4a3436787ec91234fa456747ed959a4fa458a46378c6e1c9646d879d0fd91b36a9493b28c6f0cec395838909371ddc338876d06761cac3bb86d1063e233c46988890f3e18dc36684a311da2b3c478849a8d9b234c3cf88cf11121cac58088f711f6126a31bc8d30f3e233c44492bb0e562d54495892d093715fc31b875886772954366809309364c8c46491cb2576295c1508725164a0cec9ef8b0f07de224252ac0930d9a126c99188c923ee472c95d92d114a9295e24d83e901261b34357872516b22b745cd932714ad295652a867c976f0fbc9fd449b8936024c35786cd0eda23248e58bb70e4a295c25b8351257629543be92970da2305a25bcadd251a2c3a24dcbb714ae0f5c5e183d10e4a2b0425b80930d5e1db4468885b112e1c9438587090d7a5d8cb50825b09364d2c59b4bc3976e0f4436680930d5e12dc392870b0e12336c1eb8bcd0d7a0be43f688d11192216c8e5868318421b64bb196a104b6344c24d829b015232e425d46838da21a0a5dbc72516b20f445cdc0930d5e1b343b688c923964a7439293e915ba4a345878ced285a2dcc0bc93fc94b749843be488f8aea50ea366c88f0d99296638693b294230f5c619468387ea1df2138c68304e119f63be877b0cfa4b2a447c78d096d14fe29184490a7d20ae415910c89df19245c544b781264ea425b8a110d8a1c9446491cb25761df43bb87370e6a13bc6d28cad0e4a128c44783f5184d13be25b8a110d8a23248e587770e6e1df427783ef25761c94387870714aa295c1ee929b19da06341e383191986275c34b975894af1c945924a558e4a0fd45c58b0f09462b72277c4ef0e4a2dca406c6a7101928463928b8e86771c945928b8b06762b724f4c7371b59226e39a93a0911f0e54392870719c60ff4b2197c52bde5b5a277c4b701261abc93f84ee906b1b143be44b7896e13be3928b48896f12dc3668725171e20d45b987250e1a13bc5be80930d5e2d649d488d1112a19245c5938328e21b6c27986c70dd2223c56e82db2f662b02447c40729fa201c5b348358e4a176c5ac48298a4653fa403c4f30eda232c8f444b78e4a2d6436680930e4a201c25b86af0f1e34bc6ac880d88924d3c937970e896f201c04986af0e4a1db4468889710b6225459b80930e4a112427b942b24c612fc25b81ef015219ec37482d704ea2f0c1f38294900f024c35787ed11a2216c39286cd0f1e372c3928d410126498c6b247eda752024a366c72517251a96bbe876c8d031894b9288d127511966083863b82b258422edc0930717148c35794fe8127024c3928b8486871cdc619420b8db23462049cb53071610342bf80930d521db4469879f249e2d0a049c20b06861cac1c5840d274215fc2ed934f27da024c6158c0b17365294159c4e91179024e1a1838b081a176c3b686a50126082c15986d50e5615fc9c985f109d25c7231bc2410afe17c424582b48bb70d0c395838b081a15fc46788890eb2090443696d911a61e7c46491cb012618dc9ce87770be2057c36780e9091619a443f8a1100cd0ace61c949927d25bea105c34307161034368872b0bb61de446d879d0eda1aa435286770ee24fb4470879f11be20342bf86810eb209043ba80930e4a0c7c383863b039e1e5c8c0930f09d2082c2fc82b302be039c97c463b84820c7c3838b8323024c3c274820b0bf20acc07382e91022201c1ed45db86861b441c5840d0afe1cac0498637063e0fdc9ce87772726237446d85f111121e743ac876d0482122c0af86a90cd20e3c43f882887170d0c395838b1192472c2ed86d1251a1de41fa938f16da2c7c6768b088bb718ec56b438ba69e024c38385db07160fb432c438b87162c7ca018aba8cb32ccca2d97b30a0a51c422b8021294618fa2edc38b06861cac32c83ed0bb519669d08ce728062f6a2edc38b06864d3c39593a114b6348ca51870b0e12176a1c5c343269e1cac38783e307165e649d08a5714b6348c35f865887170d0c9a7872b27424fb41c58bda8c774fa431d433b8812592419d86cc8dfb0fbc9cd463b81264fc4251c39508061b321a1c343081a1e3c5c343438686128c0498b8716da15fc36d87070bbe2d845a19385270e223c4678b330be24fb427494a515750d0e5c38343012618ec40b44a38afe0c7c96486fd11924a7425146fd970e1db4354883486872e1c1a188c90eda1aa4b9c83431192222c43583b10afe0c7c291853d0be617c40ac87ec86874a741a144a38a464d5c94a93fd118e16b444688cf094617c4436853b0a7a120c08381591a9a11321a1c57f01262e1c36d870f0e0e0f7420083c90f1a4e940bc97a327fa233c4699739270a1e7c2f884f31aaa53f46a942f583b60fa4386870b0e12528c0ea96db0bb60d0ca2d8c0f05ea47f2366c70f0e0e) (ReplayFast.packedGroup 6 0x24c19d875501560c7c43781378a421cbc2bb93a91b86233c469886d10e222243cf86612db213e42a496cb0cc60d5415a40ab8676024c3aa817b0cb6073c09b80ab0e0e126c2ef94c30f1a2c8a24dc49b0676024c32d88b30155126e19d80930eaa1bf420693a9119e232494e831f10a905ee049833b0bb602ac3c6865b161904de055878d0bb61d5419d81370e1205ec65541378156100409b82a10bb61d54055833b01261c1c1ee94c327360c643c1878f081a18dc325865b1b46473432081c725c65254111417b839e338209bc0ab0f1e1c242ed875501560cec09b817b039e1e34655417b826e1c24055878d093504de38485db01561c1c29f85df278a02ac2ef80930eaa0cec20693a911a2216c32586af0e1a05ec5fe8bf924c65edc09b417b81561d5419d81cf02f61e34602453f8e12176c29f80930eaa0cec20693a911924a74467831f12c22156926885492c302ac3aa833b12c21e346594961839e1e3467448af9636073c582453f81564d9404987552752232494e853f185a493460a47ff80921ffa2edc33b0eaa176c437c6fd0819176e049833b015621bc32585db0f1a196c5b28b991711176e049833b0eaa4ea4469879f0156176c43788af0afe17c427988b38f1a2dc2457cb3f115e2e6459e48af8c962d12437c4050155176e3aa85db10de1d5419d8093063e21562bf852310da14ec223853d26f24ea4964935711920564446929d268e4ff4074810702521f2c42a865b0a0121be04988cf27511d56384853f16ad1c2619d865b01251bf63c780aa8d9b0aa4897468181f2482229fc78d01550cfe1f7964284e31af4a06425983c609b2086c10d09a5086e35d8509094e173c269410d8372135a055c33b0126196c10d80ab067e350c6c993bf1b7a1abc9a788d110b6359c9318271081902ae10d8093067602ac19f810d04b24efc5ad410d8cc6192c330831f1a7e2a6454a8d8f0892148c357934f1b322344467885b10da1d54b2f94250a7e14ec08680e502ba4d0a055c33f01261abc19d864b043602ac69f8d8f0d0237243b688d110b6498c6b1468181260cec325821b067e02ac69f8d8f04e236ea055c7950e0e0cfc12c930f01261abc10d86811afa36049a788d110b6353c275943523de18cc05586bd0dde1bc45e79221220209dc1f4910e8157024c357833f04b2086c6c0833b269e234442d87070daa18fc6a791ef015250d431988c9261e198c32d862507d202ac17c86cd053502ae1f48d8110b6353c8f7849d0daa2f3c91091c50156308c17997470dee3374248851507ae03cc7e882e721fd1b36127825b2f82308a340c33f04b20cec04986af081a1db44678889089221b4b2b83e918fd150635084d2897b49346b3433f867e086c5ba80930d5e086c5ad876d11924a749268b4a867f0cec049864b0cb6086c19f8ddb0f2a1c34bdb80930d5e0cec325821b067e363c6e4876d11a61e7c467888910da18dc25e865b1bb61aec54a8a99094e198c330831f0be213a40748a590b72134c22196570a7615040af8527268512f6049833b0c96086c19f8d8f0d5e1c34340971309791a0619d80930436192c19f8d8f0d5e1a0425ec4bd1b911a0619d80930cb6086c325833f1bb61aec253870d25fa14242e78961116613646b193b928b606840ca8b2117da0f5c7e590d709be43522eeccc7039e33da19fc21b0676024c32d8707067e18fc36a8b90867f0cec049865b04360cfc5c844bd8c6e4ebc3b6433fa8e2129c35d93590e0e4c3c25387090d76488c0f3805304361c342748509067e11b425e8a390d9912f604986af0676103431b94c8867f1c342e98509094e17a42e242b78ba247d2138c0930676196c437864b04360adc2ec84af04e2024c22485d123610ade3ca8da884e3086c38694710872116422d932d0e0e0cfc6d496371b4d09661388137965604dc04986af10522ca209bc09304b20cec383878f081a18dc9d488cf11a621c43cf84bd15fa1014b218817026e5d442f882b7165d12f60e78b12856f177c67e84f30f1a347212cc25904e3086c59c4259812609c412c84012752232494e82b727f9096620082710db6096419d80930e0e205c9d488cf270a5da468a85dd0c6e175c8d18553270509c613897271a1109c604984012752232494e827084b3024c1f782592752232494e97691a1209c613882b782f24fea138c5b1094233ea12cc3ef0676024c38382b704b21b6c40b93a9119e23244699385253a1e7c5db817927fa34542ee840d0c6e33fc2f884f30f1a349212cc21b1a4e1bf410d80930d5e093c1328c0d0d0234120efc85b112e1abc3128449093a22bca1584bd03be09c4331808d03e61fd412c486f8aee11249a7886f276d295e1fb88e294ab472c94648f799ae0e2465148eda5022cea448c27f01c609ea3ecc7d90bea039c070827c8fb303ac072827c8eff57843ec4725a53a4e4231bc57f0819128e1b092ba893730949f48ce08437024c1b0833b0e56086c3bb86cf0da21fb219fc70d0e0e538a10dc33b093618dc206809304361abcb4c86cf0d8a1b2c19f83890e4a1e5456684a317111c963ca8b0c867f024c19d821b0e560fd4368877f11b61e7499142f582be074c957838e84370f4419d83890762126c31b840d0e56024c9d083d70e4a0fbc1fa821b0cb62f540ed879501260bd419f83952db6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac1548e1b041e471434483d717da567c14d52098c9e18b46608cc50c9619246648791198d47d61f891c4a39b1a44215869b0c9e376c20c82cd0c5a46e46218c3d0f22192c8c051c59642083c60351b98c5a310c6228649187946066ee8cc9041e311a897d0ff1e95435e86b8ea2a22712342458f54a20318bcaa050ff8c723b7a86bc6391d254356357964b27513f46243848d1e8538f676095db1db1376e31686312a35373e316862f08e1372e13b82791d6d37263198ec90a7238ba6c7cdfb1c0214e46f24d898c5a363c6c449db93b62a6c10789949b8b55347164d5d9aba3bca6bbc69b0e3e35da629d25518a5370e3188d2e9b833b1c6f684b51d8136fe74a82731d3936e66dc93029b771a6c344925a9b730f641eb8c529b6b1a4434486f693771a4434c871f0d12314c4dd9215175136ce6fb8f19096a3c826d6c62f2a9611642ea8d249b5726444ca965c9b534c644bb4da79bd63a5413a8e909b4718c431780712de925e64bc89772cb9362e1018337053535a61548e929ac309149424d45ab760f640d38ebd1dd209d46fb4d39847208f475b4c9587d22be25f8cebf1dfe0c9c71e464f9a721e443274be789961152239c62d0c5e156423948d59d6a18cc76c46638b72179a327cb8717ce34e432787130e3e0bec17992851ac1193e5f38d390d221a2437b84e90f2a193c2b993a911a61e7c331864b0be22df2331c62d1719193e69c86890d221bdc1a8862f0cc6125422a84c70996557c3168ddd15422a94327864d1e1a380c7af8ef502c6038c92046639a721a2434887950dee56fc316862f11aa12bc28384710cc62a8c6b493a911924a746c7924d1b7e174c6aa466389d218b43258a951b92198c9d488d30f3e17c42fa87570b1215fc7728f031e0a039c9bf48d59a721a2434886f709d218b446a869b0d1218b46c793a911a2225c42d8449285612e47818eed1e8607bc05482750eae0a645f848d591aa35125f3c42b17ce362c344869b0c5a18c41ce83950842081464a82971b460f649894da397e2192c5f64be79a721e44215862d1baa3764396868907061a6c3118631073a0e542108205192a505c14b8cf517ce0f5418283bd119e14dc6c44d8f9b1e192c6ca4d8b8f2234e26bbd65d07990af6389871f0c5a18c41be82bd28d5359eaac8e909aa7561c74e4d39972234e41d08d4e9a732e4469c8bd11aee56fc389869b0e3e1a24318862f1a9e359c3c98d811aa656541028207069e020c03f83eb05360dfc05c802f0286167a6c0c62d1b01354e5c88d3906a256ec212842707d654bc6a98b871a9e1d4c31686490cba197c0f88a9515323ae475b815f01ce49026bbc62d150e192454b4d75864e52fa5e8c71f0e162f426b0c41b06f534e66ba8d89007a048cadf8b910d521c74318862f0e1635dc92187930ae637143b688cf10da14f42918db92a524ecc69c93871ac135de6a78b9090df1a64344886e9aeb35d45c887130d361c7c344862d0c62491c1be946b08060af41a78413052e19246a98c8f2d3e310a6bacb911a9e1c2c1f494df2b7e35dc01e927302462e443c98d751b16359c3168da31e8a1924a9c84491a7d3556318862f1aa9368e389871d0e3e1c2c0cf85d72bca17326c5cb910d321a2431680bb09b6174c9d488cf10da359c32495390ae64eec6dd4d77ad2a35da6c3c3271d9136066448649191d35f61f382029aef1c2c9214d75872a1c4c34d871f0d1218b4318837d28d6100c2098d2d243608926b3cb910e16490c6a74d659e963cfc25a8dfc9ac70c141ea832a9abb38cc29c8eec9ab306bc2694d4f8c5a353a6aad5292571354e316972c9a9f353c32d86491bb9353e31696c11bb13536389871f05820afc1bd4d41821e4cea142c631050a34be12482029a5756d474a4d279d9618cc7a24d258d321a243178d23892a347626c84589a2b3a846fd8e8301c205646bb4d0985363416a6f80b924e533fe76186331e7d33f608b95c499f70c94193911299e74f04678c4990a3533866708b7c992b3254644864b191d33a6049978327f1339e0708ce382b20722670c40d1b01337624c850f0b4d3076354927e91334aec44c8c1c99b710345be421f805a087c2384a21881a288265cc72b0c6e1c94a814cb18c6e1d62656c529275932ae8de8fff09be46e2651c52b2a1131fe035806f0b3d30ce3a4852b184130ae035806f0f12169a613c6cf29513096035806f0b45308e36d87470c8d308602780530ae1305e38b922a981f50cc60a4c0da6aa032a18ac751062a1c8a605c10f27c92ff6029962897f305146944be3961e0fdc56e4be187c2543a5edc23d2aa92f56bc3869529f92f3e9ae8bcd8dfe5c925e1c6b72545003603387a7108e1efc0068464976f033c9bb93e0973712442394a5981261da434c84ad2e7d17363b497430b990c4604987690a56177c3a483112f0d295610f968692c3148c45b48b385b6342a437c0bb09b519d631286af25064c8a25fc7a1077d12e625f86750971215652a88c8905f4d3c984942a84e30be41388403034e10c23aac3f32a151c36354876e8e131cdca7846fd8d525a722edc305282a0f544174549812653941118247068d11ae049846a8a7f07c475f44f9812e00ba24dc6af25150d563b49704867718dc6e785751b550ad6049803f007a0d2a0bdd2c7077d02ae20296428127) (ReplayFast.packedGroup 6 0x91c94282a10c6234fc3eb87c1047e3bb415f8e1d264237eca21823b1d8104f63e9813d1a7f34fc6ed413d806a3b640248d411cc6054411a8d810f4604f46d58f40827b3b646a08e6302a208d401a80491b021e8c0828db9027a37ec07180e11b1136e63e9849909223d0c3db8f3e9b5703ac0748d899dda105e2148ea0827b00ec76c8d411cc6054411a803500921f4c6c087a302461c4c38e871f0e3218b4385813d1e86554c9a08f3f29260d7c79884151dda039c06e8ea11c3a013404a81952b5104f676c8d411cc6054411a803500921f4c6c087a302ee04f42a18f470c02167a09ec10502a204f41af8f31082a105c7764d818c5a18bc23c84811ab311c479f4d4f81b24c8220bc0e7082e3a826a0ced908563bb41188049006a33e46a787a301ce35026a7c1591a8310b47504d3f86d60d44ad68e629a13012411a87a29a0b01240238ed906d6398a67cc4791fa21204239c4731e7d33d638f870b050a0d24aca4cc9820a4d0a623c1ad1e31310e34c86891ab2517261ec1590251264e6e1826f015d263e06d80e71c25193e1d08dda8c9b192c3248b8e8a9700d4958453f81ce07221a0c53f2412263c5c3834107de386c327862d15f22e34593854b0c9a264c56181f11d720e1c54dc649152b2e4c3c88b909327193c29f83ef068248244c78b270a96193434d868905d649624c7c53f07de1a6c38f91d492f31a4434d804d00a20b52326c6910d3618b4901959505990d0631686310c9e25e411592090a7e0fbc34d939b1992311c1ab8a951d9e33d4621898f187a264c1a089790c5a18c4327822b0d3614fc1f7939b2412311c1ab83591caa013c67a8a9b1da90d0611e8341084e38c4749815b0c9a19249b04cf5a41214fc1f88b26952b482429f862d1b860be454a83f1164233d43248cf6988f25e4316869b0a7e0fbc9cd92090c62193c1158e1b1da247d46234cc99c361c7c3858cc892f314fc1f78e1b0c9e1a4434d871f0c5a1c2c4bc82cd240633261f48346998309d4a7949798a7e0fbc70d82eb084a1a4434d871f0e1634b41a38dc3059914fe327862d0a7e331466089790f2219246634c95ab8e3a7a4bcc64f0a7e33043168cc50c96332229fc979084a14fa647c62d0c62091411349db93b63a62603c2b5137114fe4bc853f19292fc601e86310c5e0274088802e93771aa43578dd68a7f0c7c4bc853f1c3618c41f5820708263bac5f88ebf24d606cc0ce8df91d0209d404594f2936f0c1c1298c9e932b0fa410349798a7e25e44ca8f151c36193c38f870b136e397c4dd8c0b06912fde06d8bed954203224ddc9bb15f12a9638f86310e160ad41a38349288635024dbc9bb1c363bf4327871f0c5a18c4385804706ba055476a822704560b1c9009203045a3864774834701ba26dc6448d810c9a4d7a4ddce1b1dfa26ec327862d0c620e145528ed504560b1c90092031c323ba475e95bb17da39fca968df704ea0224a794bed81220b9c5d4c649170d2a9670d8efd063e193c318835d1cbe2a940a2807f02ca0814ac64aa5863e386c77e862d0c6218bc087958d040a020c31c84711e392a869798a898fca07224ddc04f00a22a224cac9950a7e193c348869b0d1218b455294b715420bac4dd829695431a6c38f8bf707aa2a846034aa58d361c7c6dc9399154336ac1e649958a7e386c38f870b068e265454dca9b1c361c7c15a8d77164d2a6e54d83d715852a6e70d869b0d122a5414d8a998e3e0ad43858d04952b0bac17c91b8932b193c31692030d221a6c318806d009a265410182eb059d29e677f8ed706ba39824edd53f1d2525e6316853f1886386c327871f0e1625e477e89db14f20d246968c0b151129e63168bed1baa18c41039313191d276e316864f0d221a6c34482eb052e0a6c4ddd2032f2d25e6316871f27322c8454b8a9b1c361a6c344870b07ae0f545f68c8f05d6342229fc9db0c5a18c432782a1045614fc1078ed70836104c4bc8cf919e925e676a8ecf0d361c7c1e689bb14f237bc13b897894f33b5470d8ed10e3e18c43858a7903360d241038ba904e63ad24ddc71f0d360f3470d8ed10d1209bcace829b14f21c7c34d83cd1c361c2c4dd819b279529e60cd958a8a7f276c3168a9b152e2c8453c853e9513397c1ae8ed48a7f18b46ea869b0e3e18c49cd93b5191e2fb4103853e950b1a6c38f841b084a0f1a53cc4131aed276e18382a11c36193c38986990d361c7c344862d0e162a143a987910eca29e44ed820f1baa2a5c357969d191e0fa41a3834929be07bc0b8969524e654e4bef882f17da34fc05c929f09ae126492b4a798c5a18c4327822b1c363b4476b8241083610742098ecf1d263b54073815f07aa29e41c94a858c5a18c432782a10456386c6a78d891da23b5c120841b083a104c7678e931daa039c0af8a95150a2a846ec8aa50c9a4602542c64b0cae2a145449180952b353c3168a95153237546ee866123030f5c8fc4d898542193c3169181039e362270dc64f1bb6106490491c5239a0fc470d8ed6a39b1a44215869b0c9e376c20c82cd0c5a311e8dc8c43187a1e443258c46a38b1c7c210869b08320f1c3168cf5164233e6325864919f21e4467b4e1ba4121c7c210869b08320f1c348842b0c9e376c166862d239a47d478a84190c5a1a44215869b0c9e376c166871f08420f1c8e6920923ea)) (q (ReplayFast.packedGroup 6 0x1f2cac1923c882f10447a0813d1e06056c01a804f082e107c3e587b51326387402287a30fe62e9476083272bd204a47418103001e07cc27c8dfb04f2375478c44f98c6218bc01d84f8974b10447a087b5082e04f4781815b1326387420f87cb02461c7c3858ba5063e0d2409481071baa3a0a5d2c13d024633d477680451e06056c01a8631069e081c76c826f2a89264e2088f410f6a107c3e58417009e04f4781815b006a18c44c98eed174a3b0401f8cfd1d06041c094831f064a0d3c1038f191db209bc1488d091bf64bbc3304ba5883e1f2c4c98eed08223d043da8417009e04f4781815b006a0c9caf481291d0600140078cfd0f4600ec3f98dfb04ea07ca4c9c04f027a3c0c0ad812319ea3b0419395e902523a0c0818cfd00e659cc6a681448f6b03ac0748eed085e3a8220fc4111e821fdc20f80eb01be36247768e1d1db214fe1228473857e4a1220fc4111e82105c09e8f0302b600d438986910d121c2c91e804b0092011479f8ed91c3a107c0418493250a3d0c3b282bf0eae3bb437b86e7171d107e01a84111e82105c09e8f0302b648f40258dcf1e7d105e23c848908fa11cc7a14411882e3a0c083813d1e06056c20f831f02521f3441381230e3e1c2c1a58349048218b4a5f835124063b64ab48f310a7e1044750453f882e3a0c083813d1e06107c18f81230e3e1c2c1a5815b02521f1c3f38cf50a7d107e20b8e83020e04f4781815b083e04a43e387e70f6a3a844c9853f8a7e3bb24c9c13d024633d420b8e83020e3c0c0ad841f02521f3441387cb0fee090431694bf07260d446478e3d0dea196cab347b5885e264c76084171d06041c09e8f0302b6107c09487cb0f6a3bb45d28dfb04ea19825d2ceed13263b0420b8e83020e04f4781815b083e04a43e68827048234145d28273188d2e963168ba519f22e9a682c9930d361a240d6829699f304f4781815b2c61264e20b8e83020e04f4781815b083e04a43e68827024633d41a78eed1db248441ab841d1e61198604580e3015d107e20b8e83027a3c0c120815b024600d431686310c5e0c9c1928ec11e3233d4102820705223bb4041826f1bf6038cacb86610f65105e20b8d411d41105e20b80db1a29105e09e8f0302b6072409e8f030fd2105c7608993063e107a4c9c13d1e06048c67a8eed047a056c01a862d0c6218bc10280830cc352746ac441f827a3c0c09184171d8233d4776823d0fd21f9c3e3815b006a04a400281050f4e33e473144178fd2208c3f387f30f8e056c01a8239064e04a41c98005001e1e9c33081f6827b105c776813d1d42056429f87e9082e3bb411f813d1d42039c0ac8d05006a36043d34197811202ba09ec4171dda107c4c9813d25de065c0ca8f191bf609dc07180af01123456b3c8e1c882f107c09e87c70c62105c6fd803b012e510c0d08ec11e320ca40ca8ea102b204a4081810524e6013c7314417827a4bbc20b8d151c3a0224057826f1b8634fc7604d15882e345409e8db91d8210a47508159291634fe13c8dd8882f038420b4d15863e54cc76083291bb1310e1609376883f107c750813d25de3a0c68a8dfb188610a47764c4381c6310cacb441f9d0634546fd813d25de0564acc8e1b1886107c78c4d159d06041c682813d0f8e34fc750815902520c7ca998ec11b0208ec68a4d05809234146ed8ed89a7f34fc7768dab188e386e083813d0f8e04a418f83292a663b026d5c173132603e401d813d0fe605740a88f431cc6126490992e91db2092c76081ad1e3209ccad34d3f932600ec083813d0f8e093469f812902ba05447a18e6309324ba269fc63128863b041948c469a2b3a0c083813d0f8e3a840ac8129063e54cc76083291e32345420fc41f1dd9345675081591d0600d407387a70f7e51b470e95cd05520ab476c8f3106ce376a4c9c13d0fe600d469f8ed9009236244c98eed046236ac75081591c360a841548e1d2b3e38c46d58d3f1db2264c77682310092560c01a8dfb18863452718c9931dda34fc76c8035009204f43f98d89046236ac75081591c360aa470e82a126c5386e7a086e72b064d7a6d5c9931dda04f43f98d3f1db236249778dab1bf606bc7a24dab9886565c7418d4183323d12621c63104de09d4a308ec0932704f43f98d3f1db236249778c431c3a36ac6fd808913263a84057826f1b8635047604993988638746d58dfb011204f43f98d3f1db2362402495831e824bbc01a815913263b04b16822f0f4e1fa43df80cb09d6072a6d5c41f0c62510c7608d3f1db204f43f987c71e320ca4ad3826f1b56025c74181070252056420b4dab8d321a24b6f84d3034606bc7418ea1187b041c61e4c43827a1fcc69f8ed91b121f1c0268db91d82310c75081591b5600ec04a927302060a2c78c8ddd865204a2145c6990d120a2c0dc84d328b936ae69f8ed9027a1fcc6c48db91d8237ec6d58dd9883e3c626eac1a51e8936e6026824d027a4bbc318803f2a66080ca21831f04de37eca45959702a23a0c67e8e62988704f43f98d3f1db23b046218dfb1a83350478c8dab84f2569a6a0c1b11e89310e0d68c431a823c626c4cf410c6203ac06f80e501d23bb470e8dfb1d4206b4a218c431e323b046a0c26f2b4d34feac18f41048e4a1469f80eb01be3bb415f8e1c9a7f34fc6ed836b1cc605446828351006a48f43eb95ac9a7f) (q (ReplayFast.packedGroup 6 0x355407786910e3e0d1c5df8495010a08b460a87870a021e5a60ad68f0a352efe389870b0eca2ef634886890dee031a520d6950e261a4434c871f0d1218c43858d412a96020c24a8d25272e06b4101834d085e10b437b876508e5268e328864b1b3d1fd619b813d22025a5438986910d1218c438581ab0362552c041842f085a2f4437b8765040a11ceadd80c78c5a268a006c337001a04f40638e272d2a44047128e090e261a4438f86890e16109c217842d1c320d2437b8e150eca0c9464840c79baa031a19bc00d027a38346ea83371d2208ec01b804d008218b43188ea509162ef4b4a8ea914823a5423980eb177e1fd4b3e8e51021e49cc04a8da7182a091cad04c159d26511418f9246977f105c73987b31d5a18bcab584591bd612bc04595e694832ef4b4a8ea91d4a013402087130c5a18c4317870b0a7e3a4c52080e51bd60254017810f1ca210ac74c8765057a1d5c1ae8cc32476435a520c3371d2214fc7498bbd2d2a3aa420b8ea5091608ec01b804d008218c43178bbf1bd602540178103021e39440ab8a4106be0d7474f84191d312efe74980491ce63a942458e91047600dc317808b177e1e8c9778c11ac4211625dfd6951d52058c2158e98977b3a942458e2d177e37ac0728bbd1822056c0ae8e9924163aa2608c3371d2214fc7498049047600dc020862f0f464bbc6088e731a7e581a608c53f1d2603c402686310c5e027467e802f1ca2040c520835f18863a7a5decea5177e37ac0728e2d09160cdc748823b006e013402086910d361a2469586f71b4e0a644b88bbd19fa39440a8862f1a7e23125dec9711bd638b473995970f661e9c0ae8bbc97cf3a7c748853f1d26040c716871d0e3e3944090835f034252ec74e87c51bb92efe317845909a23ab25ded6951d5111ce74c87130e1615cc3ab876508e50cde19b8e9904823754752848b0e2618c4317870b2d2a3aa43b281630eae11cca218dc31bd609bc22c947101ca12bc751804b118911ce34886891a561bdc5c743379baa3a94318862f049654ccabf8203063e0cdc71696951d5205745de956b006a09bc245869b0d1237ac14d80e5291634242398e92977b1a649cb8d408a030344069808705421e342f38e051d9a330477b400d827a0034280813d2a9612540419695027a031c38986910d121c2c21687652c7e18b4318842717a20814add89a3990a1934645865b19191eee1ae94be8a0318b491d8ea309be3754752400d827a18b4006850124763a8a280c13d0c5e140424a8be708aa12bc430946f1bf9140609e89a30d361c7c3168861182235042578195018606b47428f1d079a1eec2808b2107ae2efa3ddcbbd07ae334a280c48b01be19243dd8500982335044d1848b01be36224d1c62d02e748ec7a5400d827a31346e78dd5001a031e0d381ab1b0100366ea845d0d22031c34d862d1c8a107479a800d02e6268c07d8c11225e3b7c16a82b1182530460209213191e125c1a8836b1eaa399ca4987d325de37624d1cf35018e1a4434d86890c5a1bdc77882d1055a304460986491829003679a8e45006a120434880c7008a1a6c784824102b6268c77882d12b220ab4006935f0c9230424d1cf091c8a0104389871f0c5a1c2c67a8ec706960c9c6328c63134643fc325824518d21d9424b92ea9bb318bc22c8f57095e1344b168dfe9bab1254aa54dcf8c5e3a9424a8be708aa37ac257946e9b730dac6ed4c4d827a11f46268ead09d25a5475480df008a18bc22c84af09a237ac019808901621ecc3dc967710b23a64280842b1a553136626813c9b573d7c2a28e6c989b13a423e80df0c5e313422c8d899b0206640d881ab2d2a12bcaa580831b563624a378de49b571a6c38f870b296e4a7c21483489b1300d402286310406362473f8df71e4a3af404880b102ba08ec9804d898e161c7c1a6869b079a2e84194946f1bd9313634c869b0e3e18c43858195035e06b40d383cd1e52392c6a0939728c618c41038ecb06522e8662683d71741360634c86890c5e34726acc2732889350631784589a7f12bc22c48618c5a48ea3ddc7bb10c134161ac95aa97cf18bc24a8be699f3059ca104bf1809e045c27c42aba8e602ba09ec13d1c7e3d1c67c8d051e862fc40b2810f0ac63cfc025847f1e8a067c0db81ab036a3a0c78c8ea11bf6058401980e1055656640a287b30f4e0904781957f06d6561268ac7130e3a013c029856c9a0b33e47a3855717e1163e2c78b7c99f304f471f95ef17e3398c7a2813d1c7e067c0d58e8317e23a8265fc04d27dd311e0a9810b2ac12a263e88a8897e3054c09e8e3f036e06d478c8dfb01c20aac97b9598974b12642cf4b9b8dea52ba173c2ad05cd264e24c95928f6b05c433ac4990b49163e316955c8963043c939441f821e579220bc04d17e11046316862f17350aae137827904ee3b046e18eec8523162c31b858e827b0a4409e8f03024608f411c8eed19ea3b02148c4111e8204f4781815b082e398c08282ab1bf60a4409487cb083e1fdc0758d891dda3b6415e8c8e852304f47818631063e0c9c1928ec11e320a4410342ab882e398c082804708223d0409e8f0302b6048c01a86910d1218c4072841f02520c7c19383251d8233d41a782071dda3b64a3595830dee09bc1ae86e7118a32fc17284b105560a8c33a441f808e04f4781815b006a) (ReplayFast.packedGroup 6 0x5b6318957928865612006c00d047605b4116823f085602de34d86890c623adc6c59532801b05b409e83372202444c006862f02e63d5407480b710c255ac22c8e01033e12bc74496070f72216428186e708563bca430c17318223d3405b800d027a0cdc8808f5501d256947248035293a310a05bc13d28e205b41c18861177e05cc700800d027a0cdc8808f5501d2444c60a8c8d095e552c05b8e892c4e581c73587b30f4e569427fd247072a302a05bc13d066e4404889817310c238040b68383177e305464684af001a3d5407486310106067cad287a325de02dc13782031d9209e40d2958682e705b409e83372202003427f85ef02e6039c2158ef082e7003427f816d027a0cdc8809113182230540b0862f154a00d43d192ef08b204f419b9101182200342f795750bda058402087130e3a12bc2688dff02e658b42dc8e23009a33f42b685e2954b003427f85ef02da04f419b91012226304460a8161070618bcab5845918c62efc6ff84af102b58cc3d144ff827a13fc2578d4089ff04f419b9101001a18bc5528337027a4404889816d182213fc60a800d02c20e0c6348815177e31943d1806725de2164b038c851c82067c7424c85a2023214631819f0a061b9c2158e78990b3914715850309be1b9c70493511c65205640a813c98cb3054006816107062efc033885918c931a619b813d2202444c0b68c11182a00340b080350f4e310e3f48c4298cb04f48808dff0a061b9c2158df09887074c00644ff982a00340b08383027a4404020862f2a96116403784d12b022efc3d1806725de216427f8f4b1bfe581c74380b12c5a47fc711854519fa399a5dfc035006e00cc5df8de4982b334c6dc8e64954b55acac04861827a0cdc40ac62f2ad5163608387a882db04f419b858d02da1c4c3858765001a4404317845909a238046ff8df30eae17bc2ea8b7c8b1b1c4c34d871f0d1218b4318822d047e090411d82351dca3ae4768820504060a1467a80510a7e572c0cf8aa482db04f419b91010b1a05b400680e10066305488988612c4a3c122c6c16d001a038401987130e161d9460a813d066e18bc2c688151c921164a3884af1e9a52743d98c4298c739140cf8e86902b1d5c5be813d0c5e175422c458d82da003405487130e161d9460a813d066e440488988610b1a1d5c6d68b7c8b1b16347a6416d801a305409e83372202444c40a957302da3c2c2c694711e991636120800d01c200cc09e804b293a1ecc01987a30f8e18c4317954b08b2020c25780b1118a002413781290406361a0b6c00d027a0cdc88095750bda038401987130e161d9460a911300821c7431685ef1e121d5c12081730b7230447a5804b293a019c3d988690b1a15d46ec954b1c4601bc0418cfd02da15b48978da48b1b16342a185e29823218409e4173801a04f419b910101c218b4ae18173011600cc317949d0f66304240ac00d01c200cc60a813d066e4404317845928e212bc0cf95c3011602c43d98815293a3d342f78f4a902b205412095bc988702c4b16808b1c4a105c7444bbf9bda55fc6f94815848208ec784957f1d8d12c602784b085c7074c40a82e2866f04f46ea83369483039c0708df08a0305840a98e6a866f003409e954f22262efc6348c8517ca0cdc7128e0f1482319219bc00d027a010434486310c5e0cdc0b095a502a639ac087804f005e365c22c4337801a04f45df8c69190a2f9419b91132a9e310c280823b047e10ac75b4501827a2efc6348501008a0034aa794f68a0300dc2808c63033639d2632c161006e3192669c04b00923b6a648cdab1e9d32366a0813c990b04f434c86890c5e1164a3684d88feb336c5a84337827a2efc63483370fe931a634c86310c5e080c9cb84588feb00345f28c152226553c09e87f51c2a383c120803729ee290602588611c3d1fd63fa800d17ca3054889954f027a1a64344862f188629047868c691cea0c8c73f81b31a3931a6889800d182a2f943fa954f1e1a01140cd8c632d1130560b08ba182be3c2a520c0450fea00345f291132a9e04f402086990d361a243178c43174206740cd829d182a136422a806f091e59746318a4118cb08eca7b4a419d8e3b0c5208ebc98c700dc0198dec98870114006813d0c5a310c0e582a10fca1fac979923b189a48f401b8ec72bd63b0a626c22d250a56125d0c0451cf639d4120803729ed1fd60068be52a9e04f434c86890c623504ad284d9272e552ca38806f0106080c3fa82a11c4e310c6268e8b0e3e1c2c1a58689027a35046cb804124e6040c34c939709b200345f2965d03425804a8f8ba0989b56ec0d0955a98874bd4ae64be581d256e23fac699027a35049cb954b01061fd40064ba19c12390471d8e451483137c5d047f58c62080c94295850a0255f4ad291132a9e58d47ab4501806a00dc7174337827a552ca368d24858f2df42068c6c82db1c4c38f862d0c62089411382c706f9003609e8337001a1fd4216804d01de5a54520816d0352069c62186890e161c4c34886310eca3054103842f083a1404aa584950dee18b46a2955f171e2fac3248be49887010434c869b0d1218bc14d829d0492348c0424c158e3e18c43858c15068d140652081a703521a6c3448631085e0a6c2808c1584062efe041954a8a0310bc0ed87132d2a1c2c3b28a410352069c0b68041009a)))) (q (q (ReplayFast.packedGroup 6 0x3ab202ec00f03ba01740ca81a31d590176030800f0076077402e80d7001a110c38e871f0c62048405682671c5a383408280df01ba3a9474a849928862a947488d671d260a140dc8e9d065204a4a3b95da850b077475642678e3a1c7c0908061001e01743188175035e06b413380df01ba3d5c30d84990b3e150c77a94431c963ca45208eca84cf06bc0568e2680c3003c1338285053e06bc713871f001e099c142828b053e06b438e8699035e172c38586312886481406f8f571ebe18c40079443015210542088e4b001a110c29c80611e3a3b0c67f958e80c30414030429f83ba01740068ea91c5a383429c810501be04ac75287c5082a10443e887b71d450a2e3189443001a110c38581dd0e3e06540d08ea91c5a3a4474e834d0a720ca46b38c6e850b18c4007944303ba017406b871d0e3e02b4090819526ee0b045f342678e3a003c05481dd0e3e099c74a8ea91c5a037407581051c1a3a9443080ad082a3a8c090818500c315140304267801e1a6438e871f035e06542e58121015a099c1458e250a8a0a12145c54301be03747788ef308221514777426784ce0a1406e8ef4850b384c70f84232b21099e38e800f01521c4c22e856d1dea037470481051c4a03ac03040ad807618c43178cbe80c301740068539089635b46b586b10eda49bcb8f400f83ba017400684430d361a2413380e305160a7c20a8411001e3bbc74a8e571de6151477a81ab036238cc6ae829b020a112c0568bc4801f0a7c14584150822099c06c81dd01ae0034221862d0a06003c1a88c8f085239447068ea91d26435c751835f0a8a3a7c6ce82c11ace4ddc142957f0375003e281826701b20774007853f08523832007c503053e0a2c20a841103ba0174030805f001a18042148ea91d26435c75184330a8a119cb0a8857001e577a300c50303ba10a47284503853e0a2c20a841103ba0af46478503085e1c4c38587651d3218b475490d70eae330a281c2bd191e10bc4ed44158e261c7420a856c853f0a7c133428b84ce0a2c14fc0e503ba3a94071842f1de10a2e14580d70932140c28d8791053d17fe00684430c662354537835d1ca5140e24c828b04ce038c0ee80d71d2a1bd428d428b84ce077414585030c361834756450381ca077430e8ea48517099c07281dd0e261c74145856d0ad621843058ea48517099c0ee828b0a06180430485ff1ca2185473646099d5218547af4601801a110c34c86890c26136a2ffc5ed01c603640ee805d00c20034316861f1c1a3a54751853f0866151486b84671a363674428844910ea162a281c26701ca07747528f570bfe3d6a211c411082b1244aa9428b8c5a18bc23b426783ba37ac14582671bfa18b43178477001a110c1338dfd1c0a551c6c78de51bce150c082805d28f9099e20a8de70a06378c1338dff01d637c429f8def1bca04140ee8deb00be10a42118cf51be656ec3dd42679c0a07746f585031bc6013420a805d00c2035c34887190d121824b3c80d101a6005430084af0fee126428d878d04ce179a3fbcde71bca041400684431b1e112a300cde71bca041422e800d08861c4c38e95211b1e38042b685451ade51fa281c4151bce140c70181dd1bd603746f88de500ba06c46fb8d21063e0ca4aca8dec8a07037c6ff8e0503ba37ac30485430a8a38040ba8ba4882b07746f5828b8356380a0eec061001a038406d850303ba56046f1853f1bde21846fe84330c720a2c6f396791bd2042c20a860108ce52d4aab460190c237f42a185451c0a3804300849902e2167a20ac1dd01c20a2c6f380612b02036c6f185030a7e37bc4308dfd0c7210540068433009a035c38f862d0e1637943f885451c02126496f8cf51be60d2c15e8ded064e0d7462447f1ac26203a145c0e103ba140cac080db1bc614fc6f788611bfa18e420a804d19fa0a2a20ac00d0c5a00fc20a8a7485170774070850301b6378c29f8def2b0221846fe86390d361c7c3168de9051637dc1e68b21076a37e4160934c882b18cc6f6428b83ba038428180db1bc614fc6f7958110c237f431c800d050a37b4319862d1701077607488590a06003431894431d8e18cc07486310a06510c42c8ec717ca14fc76f804d007602549398103001a110c1458f2100ba105479a81dd0fe21fdc3e588211cce12c46ee8e44904301741af94ba83bb077402f95db07b207d220ac503082a2164074850317ca14fc76f800d08860a2c790863128863b1c02e805f0e3e18b43858f09068e0c8c64195db0fe620841c79569041e3cd41608bf490b318c4281944301b60034389870b10b2383c319886114ee38946088c431b721d9470a87571709310e7128e1f0e261c74705856d0a8a2d82608c0db10b229dc4308e1f001a140c31894431c1e18cc708863908563894389862d0e161d9470a87571ba529de06d885910c2387c00685030c62510c70786330076035c31684991822382c5528e110c7229dc96f82bd1c2a0d7465e4c1181b62164adb8e28977f0774030805f10061fe441f82152bb60e1c3354aa580a2323c96f82bc94830ca4690498f801a110c67f863911a92186316862f2ca9216604a92b70a05118e21984628423084409c4503948251b44c740b7845a08fc120823b016e3b9219bc0e703a505ce070809b2852581a09ec1072ba5003609e9695027a0cdc317956b0019) (ReplayFast.packedGroup 6 0xe2415086cf0716279c2bb89dd269e077c46845778076010425385d32ba910a61de83d9070e0c0cbb242c980aa005c300872b00e6010403a84290aee233c44482c9075e28944e589a9070e0f6419687588a6f4e844e3432d90320e1c1818537065a14e478042c9885218049f482c9144915de9f680548853180400b82891192472c6138a0e8513015435b876f07a2592402c857680ab180400b805512ba4c641448a2d07a20a3e36286a92d310156147805511d10a3e3008017051e0f4414489530712253402c894e851f005c300872b08520a3c159c6c50d521672147c03b007e0acc12d931905d60a3c50142b3802e180439593a1007601044ab895f12de129c35d879509ae288431b82b28853005c30086b52d321b1436784288c03005c300897326320a2402a8b8f07a227c438688c91502472c32487551522326c4eb46018d6e28cc00b860113ae1cdc9d08a630c120f641eb89b52e8e27c2304c0170e6e16743678a188c031adc00b86010ede23248e592bb29322a42300c3d107b201644da45b3807a00ec0208f792dfa40ca2bbc3bd0ede0f5c4ce450387d25e0a195c38706060caa225c04726a510a650b931912b5108e367859c858309dc881405587be0a2200bc0170f16015214fc6a9100d015651c805513720a7c54382c114ca108c2e8842903b65cca214c3d902f2062c4f9830504a63524953442383e21adc1ec8a3900e200ec02080770ede234444b8c671412174c25395d709b90b0614f86b707b21dbc464929d249a286a14fc1c312ed0a3e35f829883870fac1444055a62e005e00b82c1051e28e455189f3007a00ec14f805500b226e41ea842911a61e7c22584230385112e01e803b0375108e0e3861714e218dc2f9405587a20a7c0398077002e0b04147835114722a8c4f982a1007a108402a84230852234446988090f3e112c6d4879504a65f7c35b8a710b4e18dc2f987d907f61fec3f281c902b213260af902488970f4421084230852232494e84270f2e5ccc2ea85d11412231c5324429877a1c346d48a9c884726e41858c06853f0b045518017051e0a7c3ca8423153901561808054884752643288a96853f0b045518a390c6e01cc03b85a7002e27cc147803d0082108c2648421034a45c4225829f0851132601e803b007e01648888fa320560a244dc8977064e09d48b2842b2291112e01e9038885326e401f83272241108e1e88059051226e41e98976858324ec3c68017122a0b044f781cf13a629eca4c864b15190b0648a8d79002e0b021c0c51b09b90b0648a86510582196c164c9cb039e27aa160c57f29960ad6a4c8a12853f0c2c15a4017853e005a155c6af0d6e259214fd7bb00e601dc9f492bd07c2062c0bc878d0f1e169c15585d71156245403a8073075e4f6c35289a714c6257c14f863707b24592155c3e1257a01c401e803b038a0bc4b27429f938e269c1c38a62802f5eec5518a3900e600f401f807500ee27649f483af13720e1c00b8a4d0b4615dc884902506520f848b2401793b22a8c51c93e913720e1c03a8073075e00f401d804100ee0f8400b9171038a076c2d3401794724af40c58a6502f22a8c9f489d913720e1c00b83030e620a7c2d988bf0bfa32c200bc073002e051214fc07300ee0f849cc87170e4215ac30785a6851f276451c8aa3039e27ca146c08901b20aac990428b8ea2024c185835485130bacb7442298d524a2a0f9c30b072a0ad202cc09306165e0a02ac305180d001e024804520c23f0c02a805905123dfc14581f30d76488482c822920d209d44b88967000e18cc84584c9210108a607897a483e752cc0f9822921160124830828b244241641448f7f096a18cc50042298092418414580550452488482c82891efe52cc24886f321be41a484082750c66259a114c0451f8652cc114908b01e648b2114c28b05123dfc02490612966488482c800714fa2814319822921be4202145c2891efe0154a5986bf0d7a0a2c24882292116001c502428b80aa1af435f80451f8652cc86f90810516422c07985168517015435e86bf05123dfc00384b514090a2602c80452b3e3f0a114c491091e422c25a9080843f19444ba4059809241840228fc3057e41a402a868d296639c473780592d421aec910945d20b23dfc13a89670c6607ceb06908080b352cc0249061008a3f0c15f9069054201543478687000601647388e6f126a1b9c84580f30922145c1c086bf1efe4884660905880ab01147e1804920c2015407880f3211607cc16486f7000e24d20f9c0451f860154079908b01da3dfc078906900f6012483094b303e6088c11494e503ce18f482c82990dee09d4003897083e701147e1805500f601f40249061296639c40f98045274e3f0a0f9c21f044a488c050c0a101a901560228fc300924184a598e7100aa07ca003c0070dce41a20f9c0cf004e009404f80a124465c8c2384055808a3f0c02490611ce239bc9a280d0800f012483080451f8639bc73894b305161b8c0249061008a3f0c15f824501e20bfc003842b20e5001e1478f7f008a3f0c137800300aa0164a42804920c252cc0038e711cde0a2c137828d051241e482c832303e50a2e15f95d10c7a596a142d4772bd1099e373848b26bd01761c393d0801f0774007805d1ca206bc73640619dea0374713405d801e077402e81a7036a)) (q (ReplayFast.packedGroup 6 0x540f9804100761abc00b898d13ae095c1f88c9f07ae0a8c4b94019806200ec99188c923ee00fc03a8017003200540f982231a9616ca01fc01503e6010400b898d1a96275a018c01503e6016402089f1002e00c44f980750032088c01d864b2dee2c8201ec015007a00fc98a403b80b227ac00a8031002e01cc038803d0076006401f807500ee15dc0e192e103e60f9c352822313960d1445282d707e20e0c53d96f70d92185453a41c392ca0aac1eb8577002a07cc4e587a11a9501660e1801480834c5c00ac5371266243403880770a6e01643c7851b0f16005447a8017007600fc02086c7054a26345be8a070d5213cc3b688d1112a2a04374969f05ae1ac44b942a58cb6249a00ac90d002e23bc00a853712650a8e01d803f07d610ac14a40158d561db427686ab0da6127403880770a6e12bc28b8059002a005c06788f5003201d446888c910be225437482a509c6388422e97c127060a8c1128fd8854b13b43558017007a006401f8075055a0a9415497c11dba3ccc7218ec504460d9c1938f068d631afc379463d87e25a7230ac73b103d182619390a88b6700c400b89910c965bdc4c445378f1a01664a18031802e23bc30a853700620f8c02c4031806216cc47a969f124d16ce2d985370c1223a229bc61500621aa431e86b103e61f1429b89528f8b00c42d986c507d61afc354803b007e010414a96ed05ae135c274926d18c11eee1ea93268d63005c30a86b103e625ea379c80109ad1ac600b803112fe58ec46888950b6618f44a486bf0d521b1401d803f00821a9416b86e909d2135c1f596ec8d4b0facb74463d802e23bc30a8031258607cc4ce969f13d5185630a86a50d624b0c31e89bc8d631a9430a801712fe0b244be46a58c2a16cc00b80410d4a26144bf897d12920c1c39b83f319025ecc4c346a58c2a00c4354863d137a0fd4b4e8997262e272c32d89d68c7b295c0184615802e23bc2d9860903861a9430a80310b6618240e186a50d8a0f6431e89968d4b00c436280171292253c31ec3f72d251856018935b1192472c94689972d3e272a304c03b007e097c1ef95148b67241c0188915121a20344934577802e23ba29bc94d264d142639a859c865b1b54b95421b87ae235a018c915006224cc3c8821a85130f84a0b421b91f207cc00b828904361cac4c689b5065a281c9a788c923ee01544f8964d12e61804540432d94322a041c5857714c50a2646d91dd0f3a4d3c14481f3002e26044cf8055077a2774b268956851323843cf88db0f3a07cc01d803f00821aec3b883d12656505c45286a109ae13a428493ed19b64d1c4b9421b84361b443bb421b802e2634613898280ab0fd4a0a4031802e00c44c5928d11b61e749d48a7a8063005c39b80310f2226341c4897f002e26341a88073007600fc0208075114625240e183af12f60ef41ec8387119e0cb49ee40318f220154144928d11b61e749a788e10f3e00ec0208031133e26d425386bb0436135c66d86371a2100c69f6803085134a3446d879d269e1cdc1a88073008201d418f83bd0f220ebc1448a072f6625ca144c8dd111200f402083870eb215cc31b85d122e1015600b803b007e015414487910702261c4d38a63251a0e2446d89e70f3a228c1de895e87031cdc9d0428980aa1cdc00b898b14c226cc1fb83031901070e049931a80ab4c5c01886b705121cdc00b805507a20f744bf83f72ef501560498737002e00f401f978323d60c044bf89e707ee3202018c093007a00ec01f8031071201548f58953114a27ba02ac3e707ba254a018c03b007e2e3c4b983e71149005e02a93170702245400b8031038614dc9d0895e8a6f070c01880170e6e1ccc4a789690a6e005c64d82ab261914de00b87330e6e0e044e38a5d1936257a018c0310702015435b85b30a6e0ef4464929d122a49340188609141916ce1c08017134e49fc4d045378f262942251c8a9056b498463040318c2a005c2f680710076010403b86e30d523184464929d2396146c95d92910b6613740e18537006213cc15a84a28c3f1a3c26b45b380e201dc37185ed0a360e0448a8c6111a61e7c35480410bae187c2d984f7235a14e42f8461f870224544fd882913ed00c600b86a9122a318446888950d8a1ba411f88d30f3e23248e5803125764a442f885f5091a160407392b111ca526447345378702245495e93f702f24ff44e3438180e200ec02080770c2a1b8c30485370ba60e0229bc1c311d2005c02a9317258218546308609123e01c403b86e30a3a234440486a90d8a00fc020853711ea241c48083d309ee094c13f911b1d8a12cc342461580aa1e4449946098f260152300c44903bd14de02a931711ea07c449344a3802e256c4f08289138510a680990370bde40ea164c73714210a261f983d7136d077e1de930923b1015600b860100aa0b240ef8289138a0e244f293e9134a0ef41ec81f1070e0c0c6cd428983be005c14488c923964aeca4c8a2683bf0b2400b860103be0a2425188c92396309c15a41df80aa005c30081df085226f4a0188c92396309c4e1442983be0b2402a80170c021cac13293e9132e07c441789bf0c96273c32d862d0dba274c68c853683bf0b243128055002e1804395842911ea180400b838905924fa40ef865b13dd077e30080170712278400b86010e56015416486250852) (q (ReplayFast.packedGroup 6 0x53aa10dc25304350c1e8fb91cb060e0fcc384420183c60802532c241006a056ca4e4a6382ba05840b1900a8f7303e424a960a88cb11ec21984df0166119442387b894c305d42cf4a5d80fe3cda519c029004609b24fbc025146527ce4f989f694b707a41134a59a132401c193909494af1cdc3998735195127de4fb8bb294a303c40424a4d9ef63e741938f8e9483013c0288378947307ac1368a3380460c72516d1f3106907960f282069427243450942c19f4a0b0413982791f310b061608f8e944f09040af951d072528968c4902f0a724652510c279143718cc55d4a19820a341250bc07d01060bfa509d10f04ea3e82508c3290aed283e58e8b1309ee2c8a506cae107ee2b124fbcb9707ee2eaa4f9c9f313ed282601c803700663e2a503ca0719de32ec1f88c34940f281c60183f7192d281e1fa83f317f528161f98ade94070fd41f88b108ce7183433949fb810601fc2cf466f8c66121c33742c5858a4cdc35149f7975e0fc45ce49f387ea0fcc5ca49f187aa0d0a4f7d10d22be0c9c81449eb87ea476a4f3c30f040524262958908933f08f4a7b44ab8956267a4f2d02f064e44524f1d191206e0ca488f49e1870e1cc43ac44098d92229a16ac52316b5027636e826508120884a1396bf013a0b524eec3e923c5276e0b092b093b3054c0e449d78d961b149f549d38216054c1da92b30391273e13a9598939710ec22b49c798a60fcc1fb8bf2938b041c6ba46ab8d562254b73868490cb0394b0343b987aa0ee2400c0e90eb22004432467b8cf619e4be448e9ac1212d4a58417d821605f23eac18b13211efe02881e112ed1df61ee88e884cf50743bd877d110e507a108c30b068d032611f8266801708c43ea87bf019200240058210827f0d6409f49c384920d1a1ffc26507fe0b424dcc4912cc526ce24f9501269d266e121971a92a30264062494b806600e47cd87571f5123360198037007200d480c8f7509a2405a40dc3d107c20fa41f588cd1296206c4a848cd806600dc35b88cd1372266a466c3bd119e206446689b313c5206e40d89b2937f1aa494396449373094c4dc8772937b3ec431c8f908c6b00dc01c86af0c690d8e1b18620919b00dc01a88cc9373202c13f49b782265b224dac793127126ce01b803507aa5f2a466c86d10325c54381832e89630ab44664015802a12c24d4c0152cb9269e00a8d76934b00546aa49a1802a3372188c0150621267e00a8a58933b00545fe4997802a2f824c8c0152d71263600a97589317005493b4989802a30a24c3c0152e05261600a933e93070054b5a4981802a5c324bfc0152d8d25f600a96ce92f700548fe4977802a5aca4bac0152d51143e00a850e92e70054b53496f802a4ba24b4c0152d21259e00a967a92cb0054b33495f802a4b7a4aec0152715256e00a950e92af0054a944953802a53724a7c01529f1253600a94489293005499e42ef802a0bba4a1c015258924ee00a93389267005499d4929802a495a493c01525d5248e00a92d291870054461491f802a4b72252c0150949245600a92729173005445c402f802a00ba042c0150109243613b82731f1924263b3978e920f296c38649018dbe1b6c11248f9850e0e54a8c48f7802a126496748f58bda32e20fac23703e923be6e4800c91d30c3467448e787da2a62472c721182d1ffe01b87fe91af103447b461580961852152c4ed05490c56318831491ab024c903412982a204a2231c47b08c5233606d95cc81571d2c055452f8d8a306218bc3170a5d0e660498398918f024c9e548a3812653d243cc09329bd0d1e0498346869b024c1a6434981260d22393c0930e4d001e023800690eb177c619485985f20f7cb524219880e086241cc0932409208631b8d02903f00e49bf4815990e0032094c1050251201e25a82aa87731e748ee830529ae19dc1dc47a190aa4d3a2dfc015031616fcb5c46478e9a191a22ac923004201bc48889290f42242422a84eb123211248d647a19252244449186af0f4224dc324892f102a246c4038918902b014c028967e8f431e84253802100de1aeca20480d9f0e43cc25a90ea900305840af87588ff715148dd47f780a6013c295966c8f43179c3d047c5a10e137c84547a19222014c0268caa8e77318493096448697024c1a545658aae4f3a1b2c879052105160a2863716fa15d45b3414596a22d342bc8b58823705a408d8365028a052c2b294ce8de71bcc7d9847f1f591bce23e84891f5d1ac613b86608d4b00548fd409fa66e034c068851b0a2a027c36c966083eb09d4af3800b03e9185624080708b6700cc40a413d81b604f22bbc6330a7231ba29bc15b064e0e3a28bc03301ca1e92281c24b067a541ca4d43f9806603643cd43a38746517a09cc13910720fe2271c37928220df21b3c499173502d613c80b485570384b0342a7806a00cc7b942a5893a1b1c27042a3855a0aa489a41f39fc63f741538ff083870baca0582cb248a59ba03bc6ad04a20b6c13d407582ae05548bd407396fe2c1c1f98b1c80e300dca17405982ae04ea020c2950536078c102403f88324ed201ecfc9215e0aa485c403ba1923f2426f90c68063005402788cc80330d64ad64017804e12a46cb953d09b5005600a8093002e0c042814017802a07cc47c8031002e0f5c00c4017802e00c40e7803d0546257200bc031007a) (ReplayFast.packedGroup 6 0x32e46218cc90efe4372304c6e718a632e46218609174a42f26d5c6e70c1112a625480a69b53011c8424da795560b6c56349e78d121a6426949238d121a6426d4345868a0d2230fc3c91246187c1e5434593ce0d126d2c2b1225132fe38f871d197d367e4b283489a631e2c3c7856e9a43043c6984b4197ea34842768b409b3b0d740054cc998a632e40238cc89b374bb474f4aa5808e2a926c5c4972bed01fe041807e9b130c3c1a54d878096011c825407f80fe168a4e5c497139536060b58864920307844804d79848208fc11d90fc9aef489c6218cb9008e4c92654cca921e513c627884fb16810a8e15181f29aeb057c91f4d6f96161924584429d8d121a6c14e4d338d121a6c14d46878d0e5ee25fec65b0ca234ca5e2cbc517f9119600690d71c1a3a9475184651bd52f865f09382974f0f5c5d34be18aa6205a149cbe120c90a0e14982829adb0f545564d6b806a35560ac92b09893056462449c598a642ac84989c5219131260af8c489a9705640af90229a93338c91c809a9a8b0fac49484308c13402430490b88b1b05642c64d4182be580a69fc04b009201147eb4c6f87d631ba661c0251985346e01a803900663dda634c205291e31a25f3cbe71a352a960258aa4990b403487090c921564134849823d19092ff65fe900102aa402a692c1c9191a1f9c97789ce9a470d44a92835e9a432fd45984d1d8096011c8414c558dc6315c2798c5497d7196c5f54cc19982054c0af86e720c52f9e0738be69a372f9c07580e31f09346601a803700663dd2681c0272dc534066b38da7157533f600682951be23ba45108eb689df13bc5c286511701194e32e86650ca6374a614c24118510d7e1af916b20f60d74899435f86be41b41ab905c86bf0d641af912a99df0d641af912c99d30d641af90ae99bb0d6462344ef8cb613ba661c0290321150634785409983054c0af906c997f048448a4cbd8c5e4c7a65dc0e9008e054cb15930a99731b9c8214ca98dce4302619c0471865327e0749730986b011c61a4baf81ce2eba629cc532019325e1ab904097372e6c5d742e381ce0b8a5e2c159178932360a992f10391321e27d84f11a0132161ac89c4973703ac5cd4c83811248d45f687e705b6550a640d66b005d31be0f2820718d318c43914c67869e29d2632c2731575318e01c92b098a71b9c8044c498dce406a621c6e72171114601b8633090e114261ac04b0092416a619c049008a3ef2614c23b2215306602882450109305e02293009823150c9c4412f81b604ba603c23b046a43e2601c241106d132653184c8980308ccaf14bfd82b605640a890448cab199c32f86551ba529460268a5097f757ec06241d783ae146a5f9ca0518012f9e5f380e101d23e525f3cf8101ca42fa5d5cbab1f8e03647c04be597ca2fcc5f34bf589ee13cc5944bf381ca037c7b54be79f0a03647e64be581c203a406d8f7097c345041ac914c978b057c0a99002976701340768084975f513ca258fe09757038406d8f6c974b0d64a1b4b9d847a2e7254cc15915312e760ad94a107252e6e06e8fcc941f0ed45074b978fce338a4e7cf7d20ae273c81f4b9584ea2aea552c0451f81286e13a8a1a954703740718f6a954309dc0cb4a9d87521e5a54cc15d02a2413a065caa101952a460a981612009219608b8148906f1234acd451da5de000c057437581f21472097c15906ea04ba3f0c7e719cd1f262b1814c8a971f843e4854b0ed217b47ae8e4f01d217bc7b28f69092605c40cf8a99036a564c74785d70b3e381c3b184af0ab23c44155800702be20dc3d947e18f92152c2f687e11eba17bc7b28493152d1f8678887e10f92056401a854b0bda3d7407485ef1eca3da42498a91037206947038e8f10ca1ecc2cf816b000e20da432c80710ca59a47a44a9181d2056401a8f2f064a0724b0887e9000a20da3f0c7c902b2152c2a18f5d01d217bc7b28f690ab239c408287e11e5e0c94b0847e1820a05640dc81a51c0e3a3c045813b0fc21f4c97787c7100e2194929812a8f931f2475947b182d616922a5c7b115221f242f68eb31eba3d4c074804b08fa3da42a5842b1e22057c12092b1153300d40198e4f036a381a2a5cf5d1df2152c7888a978ec64dc22a5cf5308fa012c0748769047a057c2eb84af0a96393c0cf81b51d1e16cc703454b82be08f4074854a8f632a4434987c90ece1a2c2f68479092e2a6437b87970b321d8c3d8804b1d663d747a48f1101d22a5a54cca91092e11e43e4842b1d663d747a98f491e2203a40258a97807253ba548c7c91d663d742f78f648f933d7454884af1ed206640d581af03623a3c7278e071e5e041c072808b01621ecc3e495af085a3c42548c7690bda175c7b44a8d8b9a175a543c6890d32135a19ac093066a1c8a540c2872dbd29ee02480451f8929de0258049216929d611f8241046a449a538c3250652441a41bc2412e5d0afe15f87cd848a088a1edd717076a1f3441b83da8eff05441ac877f00312616189898491eb450c373917891d3148c47a42a986362392008cafd07ee2b2a005c2a900150026982853900120044474440984ae102233dc67b2ef11b4e35b825109421b4c538868511a24fb2538c6ff29fd217627986c70942138442e8c6094df125428e46b98d9e1ad41eb82530b421dcc37c86b911a11c26049862d0e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c37180190e3a06dc090813e83eb075c20986e308420f442ab83eb03ea388c348869b05a2527c94241f58d221c4c3c3871f0d360f3c316837b03e904fe24c869b0a3604fc6d1437188fa1fc2183c68b0d3a135a178c43308f6119a155c85108cd0a9e91083ed069d075e37181d70f2e104c5f083d10ae636943fa84f30be222343ce870c83af00640d8878b03ad0a4e085955683af00640dc81d707a215cc15382930d161a743b4854b0bae2d445b584d70d521dcc29184432e950a4e153801903ae06e45f381b70ebe1d8c2cd8753052615442ac92ab0eb60dc41a8881b14ea0aac1788a770916321a178cd4111e90aae53a82ab14ee374a155cc49039235043f4949d22e50a4e153801907c20fac20983e903ae06e45f381a5036e1d7c3b187430ea6150c5e282ab0a9e1c8c637852d18ce0a4c30481c91c121faa149cbc517ce0a4c4e28d2519190aae3a180190ae214ac2eb872106fa0f444e594c50c7e07d2153c01903ae06e45f381b70a86155c1538dff1baa384415542a78ec600640db85570aa615341f0841307d2075c0dc81a50ebe1d0c3a98543245231bc2f385d3054e2d0414942ab9cd21b9c72c429397ce348c1498103139d0a9e5e28be70c2a489c4e28dab054d075e00c81b10f1600640d281b707a20fa420983eb07c2075a0facd3d0ee623246b781f5060e2c843248b1e83eb2ea45c641d78dc61664a5684e90ebe1d8c2cd87430ae630c428d949f1c4612bc26084c70ba601a406b8c671a7a08240fa82ab0aa215640eb81430ee60bc431f967f0d260dc2178c52f1a7a234446988950f3e1ba42f88bdc83af14bc69e874325561a4c31f877311a2225437481d717b90aae2f38bc5185e2964526877f055648d20fac4af0ebe1d8c2cd8753059607d42a8855908820f0417881432e220dc4017869f09510bc6955869326d107d62f38d1b178a001c6a5877f2562072424387e70cba3eac88e92ef0fe607d20ebcd3d26521dca09fce23295612a42894019884e0064371879708264f040eb87f5027e06740d082f108422f9c5f08ca91b4a386c27987e5233e455c7fc8fb525e60ab46a7413f8826075c09f41e5930e0df209fc0190fea1b8c3cb83e90a862f842108ca91b4a376c71884f322ee467c8ab815f03921f9497987d1096204fc7fc96f12111075e00c86e319e500660eb956d03ae1e2c22a8413084e1d7c3b18743131a1da41aa8dc903ae32a4718852b0ea6386c3f287e90fa207940d085c70aae00620f2c3e912ba166c2cc8d450a561da40eb8743037a06140f2498d83ae286200ccddb1c62150c6708dfd0032203c2a9907114ca4212483c6c5120d005e05d80168993056426442a986260aa21f8c3f1140904fe0a9813e87f301141fc4537847214da4c0c22f28e925ce0ac8a90819b08bc06643678c320d9a188c875062124061218900825b00d4096496987da25ca2d9c0e10b65032607580c884e30fac13844f58e9a2632278c09313011356350896883cb13542a9855718de2f145f387530a8607945a08d1d1a46185427a44d58a561da42e289772d621a5418a81e91c3a23920f2cbe70a561da43a185990ea6150c2538ca309ba13542ab8e2b03ca2f141a88d190c2a310c62992271b0e4c942788dd294331e2c2f38c8483af166437181d70a2652ac68243c38e664e820ebc5990dc6144c71194ab03ae320c71985530aae1da43a1852b23ce067425785990a861d8c209875f07860fa46378c291a322f145528aa30ea6384c50c8de725620d4424384811c5646a2641c6e303ae1664a558e230f16179c3b18c829c67328c2894e3181ce03a48ab4e2b997a115a6d4c04b1b5138a620987869c4b53643b94d05ad2a248a670d089233e45dc0858d048a5b5b4ca38852d0ae1075e24c81d6990b46f4373915c939f2f1464281c90fca1f9c3e892ef2aae273a46bcb7d11ae3382711c0f319e13876320847098cf319c6bc43c38ed60f0a70dcce30392057c8134c8d991a350483146158c2a38561208d409bcf379c30ac1c9191a1fac835861520a9384e7cb90671fc64074b1692e7101d384640787d10fca338a0bec09102f9383e1ac835720bd006681e917f211e00648d34a19833a404482892d5143243326f3c23d1a81352e6f391429a6f46f47dc84b5236131266248d4a8eff430c867901321ca414c8ce823d0efd2ff65fe8d369c17057c0a990729c13001c660962b0dce454a6edcddb2149381e86186e721e9310e62190c89bff38d43738e469bfb1b9c80e4dfb81d2036c7fd4df981ce036c7f24de7a0d2454450c901e9bc7057c0a9907099072a8c7ff915d1f7245fc87b815f1905377606d80e11edd376e37390969bb340b48138323203135de0ac9026990f314c9928c4289eb489c6298dd3006a35dc27a8c869bab3a9c3738e969ba743bc8648c530902373e01a93249a7b1a9c3568aba985f2be45548ae325862b125eecc2f05b62f7269bcd3d1a6d37261f489b6858b0b1445d4da5969219445a24bab898e0712551caa3175530c6306851297bb2aec3248bdc985f30c43248c2e8a6b10ec29a42aba46e0aaa6b4cd691c192a8e0738aa2975f04043524b9b975e2e6a2d2c06f00d61692151c23d256107ce15181f31b4a453a6d6c1551b39025e04b80c4999316e42eb4cb993ce06d454342a797ce2f146299227054e) (ReplayFast.packedGroup 6 0x3a462340c18bde3d82051c7110e360df203cc6f52a55005e03c801701462f4c8cb8a650a0e57bc0e282c10182130c26584cf073a1e5c0b4843109b240f487b91bf1ed245fc8d882bb064a14e40978ffe82d305a41d088648a0f29948cb84af0a0e066c7dc884b234e22f437a842b0f2e1d4c87b908f22fe03841ac8e14917b465c257915d04ee43dc8df816117c1212e7dc8419083601d48ae827717c243da283ca65038a132c28391a7207a46c400391bf211e121429c884b290210ac6ab450794ca071426591970832106c5dc8b9c873b54442838169073a219226cca5d153a2192160d293022e0ff4bd640a3802e2f4c8cb8a65117a3ee405181872c3a43dc8df816101c229947ff82c1011209dc5f6915d05421bd426c40a397a6005c53288bd038a044403c80a2858343dc8df8fff01c2058404480a5aade0722051ca6503223da405280a31062144a00bc079179601e416080c3038a2f745e9841b0222030c257826f002e04d40a790f717c23ee200bc6bf274a005c0c84be1ace2501a5eec0c3038a0444950929f04c20642160c2c10a25212e8ae90f7237e40f48d8908f01ce14e411f810510952e768ae91bf22fe40f48d883250a722e725e9c0790bc10b0603c85e50f220b025e5c5e114c92ee68bf8757237d136e24a84da8bbb17745c74b9f93ba2e4254ec0ff05fe5ca412283a294b3129c2894a5794ae1dda03cc0791795277658683f3164512a62548b90859f0804167408f890246ca046c08f011a1a120a3c09329d501e65cf80790bd25a2a03cc1892c3a051c2158b9f00f217a4bdb94db0f2d051e0c28b9f00f2051c0e285e92f6e1e5ca6d816f153a04d20a3cb9f177201e4a9d80c10336133c2f497b70f2e1c844ee8147293e08220a3d7b70e421e5c4ee9197030a129ca268bd3010211e490b8147154a46fc52c8df902c24f9c8ae4bd3af6e1e5c35294da97734a7c12e85e912ed2e7e03c85128197036c0654a59a15a404c50890ec94472fcc56449c7941a271c62549bd806626f449548c382c6300a45ec0f9012d190e0aa904e89b3285ca57407992ba01e2160c145237d082e395857f117901e65e5807904160b020fdc1fb068d0b062539650841701e428384a70ed206242f496b1232e25dc26c8831041607ac12c84572baa066c08ac34d178901e603c8bca81331a8c04c825880f30b040e08769144601e435e82f90dd6230c08a93a312e904560df8135022a2962160c79105822f2a2e1c21d059d0cee1ec8d6c8583190c0c28769067617a48cb86f50dde1bac51181c529360b045eb97911f6e46bc5109122867713a43218189030a1da4a8885e900f25ac44bb86f50dd6288c0e2813512ca0d1c3df81e31062170c99b84ab059e1ca4207870906760e7c46d879d173e4d3c6874b9f91c21e7c46d879d0eda47a45e946438c862f2a52ac0bf0201190e32182f90d7a06240c287690bd201e48cb897708321bac9d1825d2f16487414b829b0b86092ca9a8727075e31a42488a550e522e7c19d839f8eee4aec36786d118250e761cf839d0109190e5e582f90dd610c41f786bd031206143b487270bd2465c4bb93a304ba487414b829b0b861efc0fc8c692a6a1ca42488643173e1dec19dc33b237d2e7e46d879d269e2ee45cf4bcb8bd229925e2cbc515c60f645564bc587aa0f5c5544bc1a346467c2f790e297732ee41ea8b210c9633425dccc5f0c96316a5cfcc5907aa3332548c30b0736503c3a297cc86770cec6b985790aea3652105c263041501d66f1807520a129de8c990d90bde463a532ca6521ed14362868507010901e6040807894471bac511466f847619ba535c25d005d29968de85ef237d29662f485c689b3129c35e876912ee030c12e84d894471bbc07c8950943315d48dd48318dd620c22eec5dd1b2528165c98b271622073c5ad49cf959e2b1c0e78ac888a30034228881f1d85272e7fd915922f244ec6ce908a938b1cac925498d864e09d45cf44d989b21bac3514987801a110c061892291eb148c33d409f81e6027a418c6ef0d45206e6618d03022e32023bfc6b70efd203624c86f68eff094c25f477381ce03847cc475f82e25dc2349c4992cc51a2e243800c8c2b288c535844913f918262dc87f68ae3174c4d2454f9062594a296c52324a112c6930826689532c8c1fa8ada879f1ccc9bd92ba859349f43b840198f1600641f483eb07c21e4416483cf16f60b2400c857309520f443b888d30f3e12c459a86b9168d0f3e1f583e90032324c6c98bef1a8618046eb42c980322dec1e88019079e2c8c2968c7117960ef496182c91192307c65291cb29324aec5c4452d80322afc1e8877111a61e7c46491cb253a233c4368343003215cc35b8253258617c4274852d07a205e40d081a5097e137438192e48a5b534c5a3924d257630b465984c1a9322e2225ecb3509d62d1a258cbc123ae2ee2254c3d10ee2234c3cf8ccf23ae33521e7cd9317de0f3c9ad817911924a74a6984bd1b790fc659c8601170d0f3e6498cf717de094c182817b26b507d64068bfc8033109400c41d78d524a8a090c6a924da1c3200cc019034a075c09084270e161a2400c96951a560774ac18421001a00e438986990e3a1c7c0fa85570aa6399466083e918ce4ac20fac5cd021a175a090c019034a048209fc3f107ee2b22090c1f503ae)) (q (ReplayFast.packedGroup 6 0x18543a984f902062e847af459180121d4c5da40098f2616440049577135333240d1882280130ea400684430d321a240d281a309ae0024a5b8615135212fa2c8c42b0b21158e2b1814a99270034acb95b11d0d27b6ae48dea8b23444c63a800d00721a4434d871f0e1636d464392430752193c21084190f1654ccabc83cd059a16446a98c9512d234acab995c3256235241da88ef13d916463c98a6d0b2132363189460990f077475280eb1d2932161d496f293f300344fc8a1f0892290a060c0c10019320e00680390f4653dc9778ea51ce658646f54283801a00e40e994f70fce0a0c9778df11de2201c73c4c5f9d3a05847924009a2261d4c0068f251e4237dc0048e3a97434c14725459198ea1d4c0068039247a53dc43d8ea918de1642280cc5f1a7208dc75c41578a02055a0b1c16317423aa2640c04b008a387a63ad5a52b6531ce3a9800d1ebe3d5c72580091c0531be00684431b8931ae7488e9d144237aa176c6910d120bb20b1c16302c23a6262fcd391dc9055e75481571ca1317602480471ca90a0e11b82311d690266141809898b75eac5be4c539692314c57f4c598ade001a62bd22f04220de43a7968c98ab18e45224c4f872a08423d8c6910d121ec25a0ce931ca2003c00680391cca1e9440190d7130129e653c8e9902aa394253cc15302be396a115cb0d0c5a18c41158c4f14f1157e3a881470abe48ba25ec4bd168129ee024804514f63f642f78fda98a72c541c48b4a989f2c34a708b22989309646c4826c8f63155c3d84c478ed2483a050c0a10d451cc662387310e6e2e4a623cb0f0e562c42622ca0d15f11ec640687b098870de4a8b8224986f2e3cbab8b82986343141ae90b2985b12446024c1f96260fd45654c13899a144a602c4cd2a69190e3c28430818311ec2428f4c802f030400b86432195252e4a5893896832d045bd46d78dae179a601c75106fd30065568ac315560e245604bffa42e11c25e9cb39166e2c4c1c48afc93771c4450283f707ea2bea2b5c99d0ad525a64dd8bd307ee26ec4b48c0497971cc45e54bf59ad23a525f9c241047644125f7ccef1c1e41c25f6cbed02be35da5f6d0cd02b64042458c52b0ad215ac3a688b097bb17bc8684bcb8e5a3312271c75109c52a06540919492e71b8c87391f91d2e3a54418419792e6065a4a6c56900a625325dac00d1c963a2cab88f5e9747414c86190cf216e171c7e74a99976a2e8a0cbca99032e055c8004a878916123424391aa9507012c0228a871fee3f4c5418ff494c7252c4da44c98992298c5e54bd3993225a466340c182c203025e5d0cb02b6057c8074bc78b3616640424bb9808e01147df4a13992e41124f9c507142627ca5cad16320ee451c5ca8fec976b403419490aa975f2ebc2184bb1a12217bc84f4a7194e2405419190209747403482690e9101e43c43e987c7298d2e764308822972b171c898400b9f96411c858800b21752a76328865b186d2a1e02580451fcd28ae5158c56945f46542a29078945717b462a8c5c80831afc02046b382ee167a13fc1f10d6609fa172ca2f14560b92540d1910bde436a2a7c3f50a9e3432090c2db024129763638ca6937726ec67b8c93188a18f466345c38dba5caa13ec6ad05b6094413e43cf8c4e0f3a131c2630b852796185834a92d30fd44b449d3984e273e930877092ef1caca19496987e62ffa46bc8670cd522f635f828309ad21964f29168909745bc83f835d226d171e06e8dac8587171c8a241e5948207920cbc9731532403a0bec09101be065c0be84eb058520ae58d83d515d9208e0068443150d1d96125837886fb0df43b248218dea29ba3b2cd070afe347a38dc71b0afe15d463a471b98d615e46394357864a0d5c60044bd97ea12f2388c9cf15b9096e12d95368b931c2c38987648b8f20ac8868b951f3d1586071823d0a65078e0f18d2e85cf0244173453384ee158435842cfaa320b3a283d11723063e9c510919889e31d140a342b986160d220f3c1e7057209b2267c2f32ce5116613b95b0873b1a3c34b86f6850f2a0414380252d090df62bc85751a25065e06c817d2a0a51420c2c1dd082e54b471381971c05001e00381850bca3d9a0c2c9a5000f06144ae800708b10b0612f9310830b17a48cb81850bd2001c25f831f06fa1d4c1d490f7237e45fc0b081cd0fd2208c1208392830b001c2f4818508b217242e389770a660b0427884cf07390616003818508b32d445bf8b5f11362daa0c2c711000e06142f487f50752141c3fa96b10312367c0cd845929b65eda22cd6b108b2465c2898d37176a0f5c6654711800e06142f484bf232d06162f480070fea1c441d4818509e225a2388c0070bd20b0616091968a0f001c26cc7910fe9133e1ca81fd0421132e1ca97c70421130e66094f6897f12fc1ec8bb0897f313c1eb8ba2873b0ea446b437d99b6335c1eb8bc685832c741ea8aee85770c1425f40c182ae03020b4c8211af504e619494368183058c822401782be054c8374007800e005caf781be80eb3abc0608f58800f005c0e08bd3232e001c20d842b234e01d485390f7211e45fc1da810b06b204e462382a101b6567c7ff4007802e0704a36801717a6465c00391a7214e43dc7ff908f012237e44e94007800e070453284190f7243dc8df8fff22ba01d48bf91b129a237e411f95ce825f) (q (ReplayFast.packedGroup 6 0x560c19c80c919ea0064add87930ea61c4c38e871f0c6218bc38585d712ae1734aa381b30f221c7c1a5800d007228ac0568f091d8e077411c8d748ae302ec0d18cbe873712f479040c980321c7c064839b067215c41a48347001a110c318898710de04c4101806d122915c61cd80c90c6215c44c382068ae300641cd841e878707743a9800d007215c45e385e51e1e1a2c6ba439b81920064004869b0e3e1a2431883c30c1a133414d833907360d1c1018791293d0e6e00c83390d361a2406483c3099a0a6c318820718ce31ac1cd92470d16126e32788611cc909de13b8be087371e4406483c3099a00645d083390012319c318869b0d120a6c10395bb0ba631ac1cd860d09d215cc218878b07de0d0424d85910be228b44468c7726ae31c22c8c00d007231b468b8c7a8787032400c800d08861c7c1e1859119720d222c8c3c30192208c2c880c31919164600c800d08861c7c65c834c8787032441186310786030c10343c38672006406485912b760f0a2c8c00d088632e21e1c33918ce1a2434886f7003203243a9862d0ba610c43c583ef0682126c2c88c7719160f0c6384591801a110cac18c87007234ac6ba8590893718b44d5849b135d107e34d8689052e00342218f291dea3b2c6938c648823003401c881281931e4c2088019019200243b18753001a00e42218c872b06107c304831f0cb234b4abc893b0382105c486493b801a00e4a2e890daafa204e7568d751e191966643826f1d5a3bd4786956d047e0ba40af88128c13107c004800d0886560c64380c90ec600e463392471d5a57e4736441f8012006406487630e3e18c41a4841f040e0814121826f1a660034221871f0692319cac18c87007206fc5f88a7918ba3bd4ab691f8883f006434480c90f261a6c318862f052e24ec3c581bf00d2255c2f38f6681931e4c06484118f22144a1c9ccfd14361b9c48640c9801200342219583190e00643b187930ea600e4389871d0d361c7c34486310e1610440cf81b50bae0a6c2e695470c12081c9108203063e04c4abc8cd300da01ec20f893314f2034c91e82a1104a0e4c78480c91dc9182638f870b0e3a1c4c2e69547001a110cac18c8700720d1c2808c6b248e29e473292b0882b003401c86588823006438f80090ec60d243c987130e3a18c4317870b0bae10441038205003e34cc05c89fb12ae32fc2ab85cc8823002400c87630f260034221871f0692319cac186890d221bdc643869b052e10542cc8609015a0e6c20846098bae00644ed860903751046643800d007218b4317945d08e2104220acc7f13b65174056839b082909ce13982771bd9276e318862f0bae255c0dd464f83ba29e414140198c9e18b4317800900325abc00680391d5a3d3c0ee804b08f61d8ca778f0c92d325a479d464f836e193a00cc5950031193e21281b9174218b431780090c9e183400c96af0d16126419c800d088618c45e883eb18ce081c680839b0b3e05ac73282828faf1c4c38e87190c621c2c6be8c688cb30e6c95840ad8e3e0d2c056464f884a003422186990d1204340dc8c870c5a18bc00483390c1e0064b57863117a20fac63382071a02193c0258d6519fe2802327c39b0c2b0034221958318c5164678486e71dc91056316862f2d5e003401c841199024ac21cdc15902be38da19cc763001300242e4428398c60032052c1dd014906ce640853f19a50296ae18bb5011609e4052416f83ba55cc32c95c2815b3a94a978a2a801300240b78c85050602b421081c080e303040ab800f1ebe3b2c7368f4f00e21f5c3db40ad801255fc006844303660ce421580ad016b3a446b38dbf157502b63168631050600240d980b50736546c09880ad2afa55fcac2800d0072110c0ee8fd113b63d7a05ac793001202d46d792470f16105400343398d3606ccabf868917590a0e00480b5036a55fc0db829d0856193c1d08c0b02ae105462e841101821642088cded1ab237ba05ac0092afe05bc3c9800d088618b4318862f0506067408896f3063e0e6ca8d833913ce55440cd8615005e021c7ab8ecb1c063ca477184b501690ce6004819f0507002453482832aa2070419c924702ae00347568f571d16380c25a9562850729a4004957f001a0a0c4f681b71aa60a746358a2117690a0e004957f14d21e4c0db8c6b03ba0a7434d871f079a444c1d4864f0f2210ac25f8a6d18be0a0a635c29d18d60032534ca6918e63ab2534d113001255fc3c9800d0072077463995511ebe3b2c0b0823b0c6629a4a7b4c73836a00225dacec90bde3b1a004cc731d5a31cc21081c518e631d40048bb503ba003401c87130e3a1c6431686310e162fc420a8411182a0304652824b18d25704a21831f2a3655e43d187c7193132960048bb518ea2fc420a8411018230540ee800d0072193cac292b0993300347af8e4b298e39b2639c42b18e62ed40d1800d08861a6c34481a5053632346804a1b801a37dc50d8ebc98e710ac63a8009176a07740d281a3001a00e434d86890536323467e823f075a193c1d09219082a31746394c9780de01a428a4c73882203049584bb5976a10840df4bb580121e4c21081bb0f22304a0b9c00d1c9a3d8c74681731c092e860ee8e9501c637aa2c8d585001a00e42218d0109f3077495841738a7205ca004c793001a110c889800913ce55442c88c73001a) (ReplayFast.packedGroup 6 0x1a6c38f8689000a068c66485b913520a6c5d084af10c259e46468c15069a33f450d84192d1e0b446268451018e23bc1ec8aba800b31d40018019037610640028861099a030460a8513022a3234a99826f01720c7cad1957902223a7471683db1ce50456371869b0d120a5ca2e92d9189a044474a8e731d3e0b9c706411198ea003401c84f8800b006400181bb08320024348869b0e3e1a2437b8797000a0d341ca8c8d253e02e42eb8cbf29fa53ea002c01900121a243488c872226000c4d381bb083231d400680390d3654cc14b81150ae202eca5e89152af20b34081959f000a55f425f81110f524ac46374115a8ba2f14002ce9d2b0e04f2001c019001a110c31881b9034a06c45d081d310c20fac1f482071a02000c2e9968f001218b408a40038842319c63a85d70b5209d40e4804b000600143f287dd1d0909d6060841483a7002434886890c5a1bdc08ac4ef186d0446ab98e2c8033184c30781db0baa444c2f68009001a18b41718115036e067c088842b00323a946f58c6b1ce612d46e1808b17fa09bc431401983ba058c88985ed00320af4647859b18ba320a0e6cc6b001a110c6d98c5f069628042c84111822a06dc4d3819f05c617542f68111039a37ac74e8e731a563a542b08e98839b058c34d86890536321c88981d30fce4bbc17781cd1a5a29d464180491bde3b3c3588e76839b058c34486910dee1a6c14d8c87222600243189247040e319c13a8c83018e0e4c1ea895482231a2434886f70d360a6c2f6800d088655fc67e8d010a7e08fc3c78419078636e492382cd063e313c4f981cd0fce4bbc3f9845902210f0e34486910dee321c004862d09de09d6889800902ae320c40a8a7c822b0b8c38f8275134e0454215834919ea52dc3ca8bc50a7d045634d871f0d1218c414d83c30d121a4437b869b05361c7c64681150a7d09d62128c7505c6444c2f6800d088618c464383e907d6081c21087950a0234042cc83a303a6000c6ae8d8f0fce4bbc05880af04ea37021d1c0090c5a360c21342e380121c7c31881b9036a0b8ca21834d0f2a0b96215847285c717540dc81b50346269c2f680090e3e18c43ca82e328ba0b941a4820708e50b9609e871f191a0452171cc87036a31d40d181b92226003401c869b0d1209bc05c82972b4605b41d1959f05420b94a7b82e300923b3a1edc3db1d3d0e8e6438c752226003401c83a32afa53da2e4cc8d069104f60068e9d1e4a38ec73f8e190a7204f22ccc00d00720774a7b453f9046002400684430c5a36cc1a58bfd1a69109e004862d1b090e8e5fa82e598ea444c6958c6f05ca3a5200fc009001a2cdc5ac84491709006634c869b002a302c05380f11a9a034a004c009003201bc03484270c3a08ac00484270c3a007c00c878b08a9007e213801900a60144004871f0c5a06ac3b181b10692007cadd89ad131e26c219ccf5113f100662138009003203f424c861b04571e4428d4019801210bc29f80190d12269c00486910d361c7c31883390dee10743c5841f0b32069c14d820324420e8c1668c0b2ada08aa2ccc6890d221bdc389871d0e3e1c64318870b0692081c634834f04b655b41d18968815b02b4796453f8032269c0048427085e00240d781ab0d361c7c344863105361d8c1e1c349040e2f141e14427867217221e1c71f069252dc411800d08863ba471d8ebd1bee36cc4c68efc867310b400440c9801a1c7c3189443034e20e47658a111c9502b60068e0514423b3200cc4270013002406480ad00d2006437a861919e1006606483390e3e00641e183471b8609bc3189443015a01442cd80530d16010c027804d08cb193c23243c381920ce405680510b36014c0278a792b2a0f0c20bc68b0b3629e474c8b411d210f0e345800d0072010c027800f25610d2e00686331d790616adf8051009e1c7c67a834b2b7626642ff89ac815b002419c80c90032003401c84430e3e18c40568171078614fc1a394430492370c47b826f2b06070420b8ead1e1a389c0c28be502be090460b453f80121e4c064859901920f0c05695950672003422195830072491c0078ead1cda30a4afc43c3801202b40b887930672032400c85730ea6003401c84430d361c7c316819f079a06d41e1834710f209246e1893311ee14fc0789583178e2674af781b3001e29e415e87910f16106c17583411b36275c5038a5711c21e7c2f985b3a562166e12082351da10f0e0568009248e03243c981b50786166607f86f519e116460068df71cfe121c2d943c381920ce415e8c8f18ba5654ac28a79001e006430a8c6a85df00347908df7100e39fa056c339019233d438f834b003202b4177869b00120d9c45089a7178a3ca2177c339019233d40048019015a0d9c26680ff093256ec38f834b0ea600344d381bb0f16106c1e1859b18320bbca2f9377138e4864abe84871b350f0e00c80c9067200243c980ad06ce133467a8c6b2b761e2c2e980ff0c5a18bcb5789fb0bca06cc766823b078502b619c80c919ea0064add871f001a110c389869b0d1218b43189583015a279c0df897d038a2fc413795cb1d962fb4771800f0ffd02b600684430d321a2405684d70672032467a80192b761c7c1a5879300121a6c3c58a850176174c4508571122a05ac08185910b320bbc61745918bc23ac472681dd0c7502b6004800d0886)))) (q (q (ReplayFast.packedGroup 6 0x1a4434d871f0d1218c405680190dee02c40da819f19720f3417c842b04060292058c6890d22000c00c86f7015a10ac0c24019815a000c04380a70012014c345806900a2010c026804f00da1a6c38f879700321e144bc83c7016a10ac17f859b016209bc0da8464816b013c0ab868b001e0144021800d007255e49588d2a815b10940e940a78012014c02787130e3a18b461085a51ea2292c521864b1489021e0018053009e0024389871d0baa17f46108c2506710066004862d14fe1934547400380061c4c056801900121a440538087036a0302053c6f5014d02b604381ab016a021c001801900121a6c3448631174206dc14d80c1132602b4abf8203040e48840b1822d063e218466980ba815b1a6c344829b0159030638f870b0e3a000c3898087033e173400c88230bad02ee00680391e1e20dc7b140b5836a021e05a842f010d02d605a869b0e3e1a2405d829b021a33f41a68a1b134e2f1205dc1af010d02d60d88087816a02ec0018087018233d414e80ac8177109404340b5810e06e405a86f50032000c0438631288606e40d180b5018256ec38f870b0e3a1c4c2e689a7069a00242eb82c7017655dc48a856f062e0bcc20d878d138e3cf2060c42b010d02d631894430e3e0d3400482e4814f4f243cb4087801a00e434d8689014e030414d8ba1021a02d467e8a1b04e62aec24380b7010e18cc3718ded1c5e0ba40ac88110a3a5552060c0a700060064389871d0d361c7c38580c1021a068c94f8a8c81831c2c060871f014e000c00c87130d221c7434481a30b9a0444add871f0692002406340c18e3e1c2c38e80030e26068c2e680190d221a2406081118dee13342eb40c180061c4c00c80090d2210643c38796814f000c00c80a70222108428081b9018200342218d01034a1a6438e97890d121a4437b80090bae12bc345849b02e64f4c0b589a0822318c40608207063e0a9cabc87d703722e840d2869900061c74bc480190012175c9e984af173a1a2c66981731ce638b47548c6f0259030621081b9034a1a64001871d2f121a2400c87130d361c64385826f07da0a64634834f18ce2e84004800d0886175c9e984af02c62e743458cd3118a363c06040a780121c4c3488e290f2d000e001842f00060444430868b03660064004811502de264c0da819f02c61bd409e8dc304de0bac2898d61014e12bc2cd800f118a0a0c6f5413d80060064088811502de06d40db8c6b03ba1c7c1a380091326058c430868b0366003401c9247057a04f20b7c115000604440048bd119ea109437a8472814f1a6434d80a68223000c2178111134e000c00c8115016206d40cf816f2b2a370c43c82f705d6034c499416f801a110c00c80030222269c08a80b11972067c0da80092b0600e463581dd014a551c2b781b30aae0af453c813d991e16ca052c29d18d61c7c1a380a517e60732052c163097e02944f640b1840a33d45e895bb0836002400684432b06068c05895470366031c1798d61189a5be40078415082d02c667a95bb001a110c09e80b11aa632541da816f1ace314209ec0090e3e33d41a495bb058d045621580028223109400140c19bd637a46f281dd0b1902c6ae18e72800b03fc24c895e8007000c0d58004810f00243168abb0c9a2fac5f4400580060064004800d08861a4434c8689033e00144c9856f2b2632e440685d72f0e1e5a002c003036a2e84002869b0d120a6c0cf89a70032002400680390c6218bc08a8861018204f40b181110dc6071c103820324420c7c0988083045a334c01789330f46021cb3192ef095e02c470088c31be5071e34d86890536003401c844319fa140450d8273157647e40258cfe827b00640018005036a269c0cf8115174255fc05a8cfd047e218460a80c1050613fc0ab41158012003422186910d1232e437b81110d121a4437b869b05360024abf80b519fa14fc11f82730f2e1e1409e811502c23a247aa8a0f1e7104f6004862d12e2087c4b54115a2262e8400680390f46320c9778d5313da372c64940a7802a4d3405340b58d361a2414b800d088602d2002c1b70007000c00486910d12001408a813d101a585a09ec69b0d1206bc14d80090e3e04341a6842d08e504560d88004821b1c7c31885c9040d00160018019021a1a2434886f7101a0014602813d037504360018005003200240888115001200640018005022205dc0e3810d040b26a40dd41c78932169a086c0030032043434d8689000a0a5c38f834d0006002400c96f9134e00642b88bc5073504566468d330172068cb7c8cbe821b1264a5640058c6200141f58994800b0064001842103721a2c004800d08861a4434d86890a020a6468080050dee1ec424d40058826002400684430d321a243cb800519e60432002c0090d2215bca7e85d68007006400189a7000a06bc34d86890536071c004871f0c5a18c42168349040e56ec1638cfd1436045427485f5111a222c3ce91cb2f461e341a092bb174e2c8208ac009177900160018019001200140888115027b16e4b4741158d121a4400480190006001408886f710c2030400684430e3e0d2463386310376133408a945d040e2a0cadd813d1d5238b42bb8e90827b077420a4115803200240018005022206ec34486910dee1c7c1a486311b7608140418c048223190c3cb400598ea000c00c80090d22) (ReplayFast.packedGroup 6 0x2d3c5978b732a4e02e40b68b1b07ea2b4c328949916dd02e63288b6f01720d44b268115156e22cc59f40b987c22c1408893e927324af4576831b030e0e1cb6580b916b9043605b85d116e902de2ea82ab021a0a9c15d92810f262d1c9a788c923964a0462980b7162a2d24a9383f50583526456640b7a69e23248e58d992502127c05b8b45269e232435a86510d860edc592410d855617543c982bb054e226c1f092811b324d3c0bc88c9257a50b48e58731021a0af6586928d15b50436a60942d24ca0fbc5f183cb0792194434b826b0636043456684f507ee328215dc8ed16550aae3c98b9127862e4a153cb35183a2ca2090c6c902410a76517918a8007000c623429b8006157a050c00301410a6600188bc8517000c1b7428380060cd2140c00309e109d60018830828f000c0a342738006544a04cc0030131098e001881a8453000cb02422780060b1210fc0031211086e0018950840f000c4db411b8006046a102c00322c1027e001809e83c7000c14541dd80060d520e9c00325550736001920c838f000cb3541b980065a820d9c0032cb50476001811c8363000c3ad41ad80060cca0d4c0032835069600188ba8227000c0894185800615720b9c0030d4505be001872282db22bc5b94169828625320b1d2611069055e2198466827b021c5c8412d80064e04b02412b87ba231a08acb6f160a02745694111960a0fdc569410d96060fdc56840c9993a0e2466740c795b20fd459040c196ce4d245a440bba6ea2e4a05cc74d24f225fc1e040b78452549c5c540b58d2a12b44b386408163262c2098990814f2be45c983871621029659283f3161d0256395873516cd021e59c84ed169501e61ca82b880c30f5415d40438da2153a00fc0ff104100663958bca802b1b74131400f87be0b02006c28103c5002635b821a80070024001806f00d600542d380a70007005400c8003001e05d400486910d12169c217880c80070024001858f001e05d400684430b4e12644f38f57010e205427b84eb1abd00660078003001a110c00c8923034e01e200cc0031ebe005400780190352064c0d38e8b003e1b8c21780031c063ca477a80b70129007e1d18637003d0066004862d000626940068f5f090a00e43118e4b003214e40ae80a50086380c25a8f570dea3bd405b80e300c2557c51a8d8d1af6508c3d4873902121c12030c42d001d010e0018f5f1c9605740068539003212140078039032a06b407a80431d16107c083810d025602e43e395a31dc63424030842d019e239c20e96a2812b038c299407980060034221892313ce12bc7af800f0d321a24316862f1c96006429c815d17fe3d3c37a80b500c20254b074043801e000c0d680c91e5100560ed800f80063ab400a80790012029c00785430b49003e029868b009e003c02880430006003401c8e6d1dc63d3c0a98235086618e4038c2ab0f3500560018ead03ba005403c8009001a110c316856f27824f4c2a18c5b00e202144ce84991e9e3d5c7b3804b08665be473681530176279c05840bb809600340018487007218b431884eb096a118c70188510f36090411f823b02da3c3477a8ecb11f2089a058c00d0006121c75681dd0d221a2431880870dee02ec1019681016209bc1768e032afe35842cd88c48177003424380030072110c6938ecb089a08ec9be40b180061f5cb4081c480e300340018487007218b4318814f02e205dc0b58e4b1e1a39b4082824108960d441ae82271dc500560068443000602c42578079001218b462d95510c623ab47af81dd02c221847a7804b016a14e4725898710de245400a81030262081c03840b5800600341d1881f0dea08fc77a40b18162000c03c80091ebe003405a863708924efc4d28db6816b00340018079001218b462d95511d5a3d7c4308f4f0866012c0b081dd090e00e41d186f51dea08fc03388471082113c05a85432846192c23340b5800601e40048f5f1ae2499c4d281688163000c03c80090c5a316caa88ead1ebe21847a7804b02c20774006848700721c4c38e8087014a2ff41be86f50a7218dc2b68ef51c9619bc11f92471d960c7cabf8410814f34540298051009e000c3168ee31e9e324462a4087801218b45fe8d350c9a34ea03cc0790c06021a03cc79500f10296004862d1a1d01e603c8607010f000c7b3407980060024316878f06823ab47af8161001a121400c85ed0886279c40a80871cda01e4023845d0b32195411a88991ba1021e0019247063e07742f684ff1e1a557c513407980060024389871d0ada32446d04019800600347af8e4b0a720e8a001c009000601bc00c96170006345400c800900a60144036869b0e3e1a243168631010e06ac0d781b103320f34217829b04060d3467e8a1b04e612fc4b68bd71dc100660018087001201ac03785a70006021c037801900f20294001804f02ae1a2c0078051008601b400680390d361a243189579014e06d414d8203256231aa053c003010e0064053878d015b01a4037851a814f021c0528003014e006402781571a2a00243cb80ad0b721782056c00300a255e4029868b009e003c0358069008601b4037800d0072110c34c869b037613349588bfb04de25ca052c00300da06e43eb842500a2561402781570d16003c021800d0072110c34d868905324ac468040198006021c036800d0886)) (q (ReplayFast.packedGroup 6 0x241400e83bb11d6115cbd9401d809a0fbc1fa801c80db0cb40364353865a01343ba806d29a6179a196c019058b18643038354809b013427840ad80a601446e6404d8f1e1e34026406d992e0062026c0ad0031007602688f28033006400e878b127d0076278806d003a1e5c49b86c5056a20d43bb83ef0e6e23f41d08416803b00643c8893e803301b400c87530f2e308c3fa8937123215fc32894cb14290066036832d0f1a00641a9804d0f1a1d4c00e82c506dd00760358053003a01bc1f083db19d60f3c1e443db8cc61152026c051009a5ef2162c78d0ea6014494484550fea0f6c24d84610589126e3a989bb0935006603680190659126e395877b11b61e7424d8389269e270224dd34f13bd118631b8a3a858b28749c38a0a8033106c3c6875308aa006416283db80d6014c027806f0bce17a42da87511a510b1620786d9073a4cd200cc05307fa0b14394963700310b161f7875300d6014c00e806f09e24fd435b86b5058a0f3e38b872117f217a2162c455058a25642e985e686a713fc2f3406d80da0f3c3288352879f1e5449b406d925e0cb403683538f2624fa036c05300a25c043ca8c2300a60144b3f864506a60f3c1c4860b0bfa01b448243cf8c1617f403683cf13e90d4e4ea865b139901b638a871700d601a4036806f07c217acbcc8352879f0e240e78a3a86a7062c9dc8bfb03810cb6196878f12220cb41a980731846014c026891d125e21d448d8461236a13cc49b8789185605148dd4353865a308c029804d00e60d4c8dd83cf09e646d444084f514510f3e6158a31071629fa1a9c32d06a601cc029804f0ae615a41e78a490f12127c50f43cf80a6013c2b98569065a308c52286510f16292a1a9c073009a014c02783db0a860d4c2798d310ff646d21a9c0730a52150c6118d7f110a21c41a98a8f08c21ce424d854686a7014c0268789185646ec2ba8579146d0cb64888353079e0cb428c8a730a8601ac029804d00de167c50c8a3a865b0d4c488832d14760e2c545432d879e0d4c48884f900a628fc60e8a49143e136419693a10e66291227cc353079e01ac0298051009e01bc1aa85a70e861d8cb3f8c210a3e1c849ca837f0e6e1ccc4e843cf86a62444029804d079e13e41aa860f195513e6029804d149e4a0459685d519550f3e1a98911079e28ec3ca88290d522a7a1e7c89b12310d4e48c891100d6014c026806f09f217b42808a6709b20d4c51e859f14310d4e0298051009e0d543a18763184259fc28f872114be300c1e784f5139244e41a991748a0317b4035806f0a020d5428ec7f70b4d1406037806b0bda167c029804d237615d448d44f9922213e466d8a7314a61fdc51f934911b61e749a789fd09ff174c22a44f992222474029804d0ba232aa27ac051009a18e47ef84df227513c6035806900da01bcafe44d980a6013c035806f0b4e15a402691bb095b127c51b8579143d127e31b85751495126e5248575146111ce3638bc888c7070489f81c488b30fa4627444b81f20312174c8c7189105be049896502dd0986049826105d2044c6cf42af8d8e127427684e4851b1ad4367934f11a2232442d885f239647bc99792970eee0a3415786f92f810106a5297b3092a030ca4f952b0081103612b8bce8443177c69840738fea1e2c22c822100e62c1c5bf88e3093508863fa84630f162dfc1108ab91156326c5988b79269e1e4439988c908962dea110c7f516a2116458e83d70d6e0884381830515de0b8c09197350ae63892110c459163a0f5c9ad88c923961fd43a2846308061e2c5bf840d15de5f1411092bb16f1103622c8b1d04a62d441eb86b726b6233c40c88d11012225c1a8840d12422ddc0f8940123b222441978241088e373a231c46308b22c7456a8b7f07ea11cc8ed8aee88e71fd45bf8ad508e6126e3c88b7a88e7116458e83f516ee1fd41d480930da22d449d488e3119e2324583886d23960b8c3bc81230df61cd429e8b5f08cb15ccb56445988c62dfc26c845916f5118e3c587f488b31dd422c8b0719d633b40bc81d716d511665bf84518e6e128a225d1cb115110ce095819327c5109e08b93c6835b043c0a4855b0359107e19e9518882f290447e441582e257bc605810f248e48c42a8814688230d741f2c15328a90f7e0b0936c84b70a54343825a835b15440d643db8f8a3f0a1e1c5ef22f90f061f283c12542106c18c43c187ca030c12f9464876f480c0f092492e550ed65a481cf16750e8e5c581cf16a90e6e24a97b30a250e4e1eb8aaa870f1264a43437d8556188213dc6b726b6202c13d437b812626141a0436f928e23cc47592c312090d56027933086971284296434187ba505a19cd5ef05c50aee3a181dc81b7036c07484e48233053408c82ba866b0fdc39b977a81434e9c0504333872a09c403c412f910e1e7c43985af0be617c409792ac862f0e5462b42ff8f82573217bc3bd07b23542177c6c7114d0bb6176864d187e196c62042ed98762a7461c42e984c229aa173c16d169d0b9601180d085c70fa403c42cd9446280c59342c78e1e0dea162c25f07ca4dbc0d197928577302ca7d834885571e5405b42a7a34a466c29c9030837306e499b92da82230234a7940b78f1e02da086cb57039e2c8a05cc1cf15c102de05b85d116e2043405b85d10baa1e4c63088d1119e232444a88892396) (q (ReplayFast.packedGroup 6 0x21fc41f80670f5a145c06f82131bea385c150957a80b712240b380310c52189c2478f1b089e227442884670a86052a018c36b1da608d40878e39006a03c478b812506d63b4c024805b1e460d4402b862b0c4e08543d68803019a092c07c8ee700623c7c24494b90f4a37d406f946d1c2d00c624a80ff006103e609280cd04960d44315862706d63b4c10a87ad0fca043c71c803501e23c5c024805b1e46015cb418f1f092a25bc0188e9b01f2339c6fa40cd80b63c8c24683510c56189c1b58ed3042a1ff43f986251d760334092810f100a21fc4018e39006a012402b87a50cd20b840aa410f824a0dac76983510c56189c312810f248e526c18f8ebb045e51ea078c12506d63b4c0788e39021e14dc117949b1d7503c602d8f23090a04941b48f1306d63b4c1a880570c56189c29c8391109a210440187cf042a085c11882a105623b9c70b80f126ee054a2abc485072107de3158625064e07da29bc3510c56189c1b58ed3042a1eb4024805b1e46015c01c84850f363c9c0d581b51d3603846fa444f8c4e18943ab8241091a19aa1b5c36b024b3bec02d8f2306a2015c31386250eae09042468124872318a43128539089d018e37180b680b7016c03183911da60dac77d82b904720d3c75d4391846a018e29b839106a218ac31380631da608543d687fd0092016c71c80350c521f8c73e81070026022c6fa87e31d3638e401a816b00ae5b0c01581bf2aca3c5c2ab8f1f01d2120c3cd45578932523229bc5571e550e461a8862b0c4e018c7698215100a211c0a883510c56189c0318ed3042a1ff4024805b1c7200d43148cf91cfa041c0ccc013011637d40adc1af1e4d018e1a8836b1df6056c74d806303320e3e3088f268333015c31386250ade29843a98479024b0e4446b882480c7056c74d836b1df6016c71c803506a2015c31586290c4e150c2ac8f1b009614dc78b847b08ce214c42b8833104e018c7938199035e0e3c73e8df5024a022c0094537892e14da122c245010914de01a816b02a206b442b80d7104e01a429b82431d7506b62ac8f1b0096015c0a884812c45056e02d836b1df638e40b5835102ba06b478b849702b6338c3f2885102a1056e0b5815b0b4506b60b5815d06d63bec02d8e39006a0d446a081ad0ea6012ca918f1a835b057402b84872561057607480e71e3e3b9c12284d882b71d4c6a0415588563b9a0a9d4831cf9054631486270a86156478d848108cd018e3148625090e113a02dcde10829015e315862700c6015c74d815902be054c71c8efb1cba05441a8836b248e3b4ca3c805a82a3015c74d81531cba056471c815f1df60584791814f1bc206b202bc057085a3bec0ad81551c72302c72e405b8c56189402d405780ae3c8c0ae855a80b70c7c19e805a80af015c72e81510ab738e42a8c1ab1e4d0e2e04582e5834e37d2032c1931cf9016e0fb8eba80af0d4402d805700c618ac314862705ca385c0328103022e043c73e8e390122056c0098efb0ffa0dac10a8ed280cb0d440328063029e378431586290c4e471ca4492310a86154478d814708ce215c40182150ab50b960328063029e3784314862701de0b948e394892462150c2a88f1b028e119c42b88030716156e769836b1df6491c0ad8e38871718ac3138213042a0a841a880cf00464bea096d3e90259046e295811b0acd098634f826086b7049c2c0853c865f2d2c1c58b5a85df128417741f18d4e1dbc467881911a2202418281f104a6473cbef865b11220cbc32e865f06b6373a1a9c52b2f5e006205ec0bd06a5153e383964084bb0974b6e411b823615b2089c113023a06ea1b6c2430ec908a618580932bde08a41b68348809b01348674547872e07fc108453f8ea2051a19cc1130269089e079822681570ce40554317872a5f141bc87512bdd04b61ee812c84f70f5c129827a825b024c3b5828919d60ff41bd839904d204b418b4433885a107421945338e965f12296c7732186038c7c441a58d2e1a3c07981a48a53576464f86e88a3b095c030451b82265d220b7c1612845006600c816e84c30064130437b80320dea058c0190161001600c80048a33006462c450f80322eba003c019000d143600c850c84c70064131450180325af227fc0190c3d13e600c8d4489eb00643ea44f1803216fa26cc01911ed135600c89a08957006425544ad8032265a252c0191315127e00c8988893700644c244618032260a22ac01912f5105e00c897487b7006428743cf803213521e1c01912bd0eee00c895c86df00644ad43558032255a1a9c01912a50cb600c894e858b00644a4422b8032250a056c0191251021600c892680df006448f406d80321292035c019117100be00c802e80d30064042405380321a92028c0190ef9013e0278ce91861013e5099048809b0f0c8bc401da34a17bc8d0401980321e5449b804d0d52014439a926911510066034801900de08ac027804d0eea00742f44051803a246a027c04d0eea00743fa84ad00d6006433a84e900a6014489e91b70f2e02b431c8a2904162a4a00ec019058a014c027801d0ad201ac037851d00e60064034806f0a360134036888d111649ec8e592bb065a1b54323432d94be479450a406d8032014c027801d0ad200862b98d10803b0064034806f065a146c196806d06a601343ba85e702f20134010806f0316) (ReplayFast.packedGroup 6 0x3c9a06bc0570fde072a059c0311e2e007c72e8057108e21a403382911e361754b06408580623c5c00f805f1cb9019e31486270a8a119a02fc5430a8a0212018c6290c4a00c402f8f23090a155c2268e390166017c79180311e4e155c71c801f1cba189c0cf8e7d0216035c78d82ab00cd035e3db94b501ad019e018805f1e46155c71c86290c4a121422684af1e4e06ac74d801f1cba067c73e810b0072011c02b862b137212446168e170a2a37d46ee809101fe004c3cc8ee70f7a1e8c3d7866105b2353a02fc0310c5218940338f1f00be3a6c07e8487089a12bc3398f2680bf019c78f805f01ef1834793405f80ce3c7c24c805f152e3bea02fcf270c52189401880f91bea017c25784870899017e07080671e3e007c72e805f1c72041401c80f708f63c6c4dc8e17088a1f8207cc0671e3e126460240f7803e3974023805705460d9c7734067806200e400f8e5d008e015c31486270c4a120c22684b51e4e37d40338efb035e3a6c07480f70ea60904b1740f7806218a43128483089a3c9c25a8df501ee068c73e40f7806218a43128483089a017c71c8f27096a37d40d78e9b01d2019c77d801f1cba03d42b785ed03a24c1c1c28cba81eb007c72e86290c4e150c3f88f1b0aa63caa033c6290c4a00c4241844d096a37d47938067035e3a6a033c0e902ee18a431280310906113425a8df500be38e47938039003e397402380570c4e019c3a9962f045a08d411f823b1da63b9c75d80f711f226741db406781d205dc00f8e5d008e015c0d18e7d172e1f1c61e831f19c61f943f487d10f4e0f941168351075d017e01880390c5218940b88487089a154474d805f1df602cc00f8e5d008e015c3138625000a3b9c11f80e700ce21fc078c66b0ea60e1a02fc5511d3618a43128031090e1134257803901e23b9c02f83671e3d03c611e801f1cba039cafc40eb833e39f2059cf1f00bf12d401bcdf5036a3c9a018c0311d3621143e8801f1cba00dc791805f1c7205c407580e701d205740598ee71e3e3b4c73e800508223bea075c0311d3620cc3f3801f13b2397202fc0311d3600dc79188330fce338c0188e9b10821f3c42687f9003e397402f80e701c203a47738df51e3e00140948efb063e3c9c0fb84cd050e3aea01bc0311d3621043e7801f1cba00dc71c81050a725a5a06bc54505e102ce070819b1be900de4228039003e3974023862b0c523c9c0cf8e7d02161e6404581b51be900c64228039006e02cc7918539006238e2059c48710861ecc42088450072007c72e804700ae18ac31480f11e3e03ac06b80fb01de03d40338ee71c2e37d411a823d046e02cc0448ed31df63aec1378799083e041471c40eb81e23c7c0ba8487108a214401c862701d63c6c1788f2b0a8618142f4878b0add03ae420884d003e397402380570c4e1894249899d045a019c0758ee718320f0c1248ed31df62efc75d40f182ea2134243883f0c4e189407e84990c3601a42d3822d019b1d4c335405b9da63bec4c08eba806f21043e7801f1cba00dca488e38806f211401c8031803e3974023862b0c52069c0c98df51cfa022c0858798803f00c401b803100b6109c73e8107003e3c5c02b86272872150c066885305e23c6c2ac8f230a72529c2ab40cd8062016c2138e7d020e007c78b80390c5618a441985571e46156478d804b0331016e74d803101e2016c0188c0b1c72007c78b8057090a14e41c88833108221dc3e7858b0136150c9498e7c80b700c46058e39003e3c5c313805b1e46121429c83911e56211442088510f9e026cb4b8e7d02064a4c3e4854302ae3c6a02dc03100b63c7c2f68de102d6126497d81b10b4d016e01880f8803f00c40668f1f00b6007c74d80f98bde03c60788f22803f00c4a1c854302ce007c77380cd1e3e18a43138625047e122c3738669113a214479584670ac63c6a02dc0cd1e3e007c77386270c4a016c433823f09161b9c334405b90f600c402d94390a86302c71c8035003e3b9c0668f1f01d6015c11f848b035a3c8c14886171e4d016e00f8ee700ae3a6c02d87eb066d016e018805b01e31594795405b909200c46058e391d3600d40668f1f003e3b9c02b86290c4e3c8c244805b1e3603c42338efb0a8653ea02dc05b0062302c793960d09a206ea02dc031019a3c7c21393732bba4a4c74d8efb1e46150c2f7848900b621f441f844e81e308f4073804b08fe03c491e899f0a861f2c2ba814d02065a5a078c6290c4e11fc03840cd892a3c9c263845a806f302c71c401f806e3c9c26382ab003d016e02b8291008b0aac793403780b600dc02285431d363c7c79185ef091203a47918e9b00ae3c9c1558364808b033470b80450062348471c803500b63a6c78f80371e4617bc074842b1df6015cb3b92fe819b00c46908e3900b63a6c78f80371e461224074842b1df6053401a803100520afc769804904663552042d3891e3500de02d8e9b08563bec78f849702d603a401880570c5618a4120848b006e3aec124806914a203dc70b8df5008a00cca5c8089035a1e640818148806f09040188037035a36046908e7d1c720a140fb405b88563bec018805b1e46125c0428245048209247698ebb279e00dc313862502a206b45df885680b703ec0b3842b1df63c7c02b862b0c4e122402d8c1900d23b4c116824900923aec2278037113a))))) (q (q (q (ReplayFast.packedGroup 6 0xf34919813302a21dac9f4834124321bac3778795083209d41a394e52dc210f42b4849f0bcd00e637a8153083a0c34099825f04d2024c0a9815509360f1413582c50d4205443b587950072143422581c10376175c6058131116200bc0c2975f088100e61868093093609940a9879504be09a40aa80f70a9209ac0a8807b045a0e94463834710f2302c0f7802f1866005c28a94d52c3615a45d184371bf2055c01c90d51249055e0e487e907be4ac424391ae82ab020c101846a82a704cc049849b27c6486413280f704d20c342a4826b04be05440a9850d07b6062c0c1802f0bce15a421b85d703e6080c8928ad682a74f8c186949503262354125834882670e9c09988c682a30c340a891e3061a05441a48177069a092c26a415182e21e441c3414d848e090c1a3414b849a270a0a4d6c52a1904fe291872510d618dc0e788e911ea14f41208305061252fa09dc6a909421b1c27984731afe139427085f10bea08fc06e848102dd04be46788dd23a104a6435886d2396233c8e8410f844649241ff40eb99f6442c1949166808f0f2c9fd820080331aec26b400d81d61e540b8806f05f60bf417982f90f2210bc212842b08361bb43c686f10ade32dc3fa8171133a003434e86a1082a138c00c85550a9a179c25585c117be086c2314019a34e26ec15483c6801b32dc24b817109b2134c00c854b082a05cc10d84e308c621e40068047068d00660b885550a9a179c99687692ca2062400c96f281d7043c3c680ea821f0bf417c8171036a1e54037849705f613644ce82f30f221094215841b0f1a1aec0cf856f09ae0c1c27f84a70bce10540878c5305ce1c443698c0081d705c403787910f2a15bc65b849705f6136417e899d05e60be421785d70ed21054215841b0dda1bc427180eb09ea314c4dd8ff281d715bc2eb852b033e1da40db81b50fea05c42aa85b702e603ac9fd828318a62f4c4dd84eb0a0d03ae0db81b5026a03ac519412587462c8200ec01d21c9046e01180290ea205a2087c75124bd01861298060812302440b08bf68217233c44488d30e5e15e44f0812e820f237446d88890f3a4d3c400410586c22db2081c3f1158503fe2988440810b030c04240fd8ed2046a07dc76906a503e62788cae81ef1a7c0d240f5880a14ca078c295058503be024835681d7175c0c6818b23bd03960dd8cc9038903861978b86813f0bcc04f40d987262bea06bc2cd15f60fd456340cd95c20f5457d40b386325924621409f996e266a04dcaf901170f5459340858d7e01b426d939680cf2be457183f5158901961a8813f0599017e57183f315f100ce5f7803280b72834625405994e227ba02bc707058d011e39087170ad62392022c405238100de39583f5139e50ca01ac1712be900ce89a8bef20fa0d748b64031abde302c29f9246803f44f47fe908d22b6171c8be4013a5de227a002c045003e397401b8e39020a0014791808500b21f4c314862b003e397401b8e39020a00cc023801300623c5c01a84950f7237d40448f271c2e131cb314005800a03dc01a4005806e00d402b80051c2e017c0188f1717561a4a02bc0051c2e00c478b8035092a378430d809e800b18a4315801f1cba00dc71c81050066011c02f8df50112004c3e987bd0f32016c78d803500ae019440795ad1a9e117c1a882a107f2083476994e51d7608fc11c8ee7000a3bea032c01f1cba00dc71c81050066011c02f8df50112036407c405b80623c5c02d803480bf00d4018969b1e2d00de0188f17006a125401b95f31be900de01b80311e2e00d42408f1b00b75994793403780be00cc00f8e5d008e015c03287ad00b63b9c07187a5107e017c01b8171006a189c31280f080b700dc0b880311e2e00d424a801f1cba189c00280ff09b23064124805a80cb017c01b8033006a00c478b801f1cba011c02b86270c4a22743cd80e11d36186c066875e80bf00dc0b88035045a1364773823d046e3bec2818eba806f00d40188f17003e397479180851e4e599478d847f00ce06ac4238e9b0fb60a4c075403580be00ce01a8033006e38e202fcf2b00be3c8c30180651e4e067c2dc8e390bc6017c7918f1f003e39742a1855301663c6a032ce7d01ca022c6fa80d70f8e1f7c0328e9b003e397478f80e900623c5c02f8f23092e19fc37f8f2709a206d4b068e391e36026c23e853b01ea21ac795929d23ee17ec2d686b302fe3bec66e973a81cb007c72e810b008e18ac314801301af1f9c0328e9b003e397478f80e913b101960188f1700be3c8c24b8f1f003e397402380570c5618a40ba80651cfa042c0ad8df50066039404580130f321ebc06b8e1701de01a411687a308fa581cb348f1a81af007c72e810b01ad01960188f1700be3c8c24b80650a860e3c5304065803e39740c98e39020a00d4023862b0c52203c3e98013032a37d40448064816718a4313837080cb591c70b405f81663a6c02f8e39003e397407d810b00c903ee0598e9b00be38e404280fb03260e2c73e40fb803e3974023862b0c5201643e9801300660b9206bc0df00623c5c00f8e5d008e015c3158629002603e43e984df0276304478d405f80623c5c00f8e5d00be035a07cc62b0c52303206bc01f1cba041401a80470c5618a440787d300263c9c0d78df50112022c70b96471cf902ce78f848901d217bc06b80850166) (ReplayFast.packedGroup 6 0xa043ca8a750a7e00f41558093051630cc17183e903b61e3c18f83510bd6181c301803500162e6c01285cb00d2066c9c48a630059009600b91c308722a1c012803a807b100c1f481db28da4d8c15581c0805b0fa43c785eb006a30cc201839505c6076c18f83510bda066c01e847908362a8c3ca860305da005c016406987d208441cc87690f1e01ec21884cb09f21e54175806880f717442e282e30b96066c3b48147063e0d44201837326c630d401e847908362a8c3038603137a005c53a803a80d31b841028a16807b0fa41cc80690836181c08040358616078c2e88083072e05340a982b92bde0dfc38a874f08ea076c20b800b0b96116c07f402da9ee578c01e4025835a26d2005c30b073203dca528025189e0e5403c81db25fa1da411483510b9e129c2f684cb24422a44201837f0e2a1d3c9d9819b26c613745f296eb177200d44de80170836002c53a9731172900961a8801b25fa173c3b484af06762f141cc82290616313c0ed8079072a03dc012808300f608b41b682430296100c1bf879301a61c543a7807f18662e6c9d98475002e066c4de803b09161bcc912848d04ee4552012c01b178a0e6418580f7072a01e40ed8c4f25fa1da4114833b06a2173c10184cb24422a44016802508060dfc38a874f276611dc06a819b186a5d3c26e8be5006a115c00b8479142e29d401d8939035b24c4328892a80774ac4af1879b1f9200ec169904481ef142c28280f70c0e1182092c125161506ae57c83d91585069637686f1038d044608891ee83433184468889510be1aa427994ff11822f3207fc0ff06a906765ba8b1b06862c120cacbb12139064e57a91f115cd06261978c8882b723843cf97410be103ee48084588183094440486ab04f902e68e593cd0f5502c657b80b915d101ae58a83b515fd00a60148023023a01aa030c06116ea02c459c801316b62814354876d11a61e7c1dd85d100e618dc9f940b1895a2812030c0130d521db446491cb2f9d004e354801317261db446491cb00c22c940588b73258233b425b40b180c22c94354876d11924a740098b9324ea128c0bc8ceb0e6101863548013172601840608b7280c3004c5c986a90eda23248e58755161e1cec5b381e315ee1eec56e949925762e2a009c0fb164a1b8c354806116fa24e449e876d11a22324469885b10be225494e879f03121d245a484f308e604ec11f8b730bbe14ac9e297af2f6e2b7406a815b166e144c5608ce5286a47bc71083eb0c4a189c00284870162004c335418980c22df449c893d16ce2d240b8c6a90eda234c3cf88d1112a13cc23994cb0bea08fc246857b282503ee354876d080201845be8939127a234446488d310be225494e879f169203ec0c58b730277493409d40fb87c201845be91ed254a056c56040618f1e1aa45c986c502e203ec5928189161e06541f7806115ee0fa41ca8c4f032655240f78ac105ae09ea030cb590f1e05c45c986c50d5203ec0c48b0f032a0fbc59283f515ba06645b38521012a0f54030963b060a00149eb41998bb214ac15b84612f5e07b20cac78f17261b14354817101f62c940048ac103122c3c0c98af707aa241a0c9cb5911465aec0f78b85105e2cda0c4c78f17261b14354817101f6291c592417196e61e3c3548b93018349fc5a44061964a58ec46491cb063e1e3c5c986e302e22dcc2e883eb00c205e40c080c082e31e3c5c983eb164a58ec46491f711a21aa43dd8add13e22c3c18283d50d8a2b040b894991716189c39997b081f7006cb8c83d1012a1672020c3eb008103260f1801481430e54185874f08065bfa00ac5d1002a1e540c94015ae32005497e8c1b0f1e1e545868b9f0bba2e3c6ef979b019100562ec92fd0bda065460d96cd0ba25c6415b84610332076c31085930b2e1e3c6c586950d421a34b5881890ed200540ce8421084a06842098d1b0d522f9c07d80a1299a5afc23887bf0ca635e40fa8da9098503ee1e882d10a5e26ec3988511140900566c586950d421a34b58818901f65bcc231946d034a2e6c0d5809700f64724218840f002a0b3c238944d1af2194c55284c31c0d06ae14b8a5503f201a20d2c0ad2dbd03eeb5880fb0e9a13ba07bc06901ee054a0ccc1950dc6176497e819903b2186c9168568833317640ca85d12d6218642ec852b1ab615a4b2a837c832b1b8c2e881938bb24bf40c084272bba0d8c90c41858ea207720bfc3ed0a8e075435f80c308aa09742804061971e2bdc56086a900c10466af78079023105de3a0864481bf37ec87a80df1f9d05660ac8a892b5905d636e85c32da211a410e802e82e3094ca4b83be82df1cac47a852311d20c043928383069221acb8541698dfe1c0433d4167821a2c320aec809112e189412983d323b24ccc13f86e5096651a20adc6ad15ba29745a4415783c608a20aacba30bde272a0a9c30f03f505467f48fbb064e3f52099c6b90519037631a892481630374550403988661e5437786f50dd64fa43c680390f220544186876b000e04cc46383472a220ff41138d2129ca30cc00b8a75016217ac2eb84c7099a14b45d1894b02ad02c609995110f1a05443ca8039000e1bbc3758153016216f411541538f2a1e3401c85e882671e340a887950072001c1d38419074a1434bb485d682632b0c55583f7154d03de1d383a500d100e63c6830d0072)) (q (ReplayFast.packedGroup 6 0x48c3a2879100121db446788c910da472cb9a85730a7a147c37d8523028e1da44548b70801300243c88b56801304b401083ef00122c5a010c6c50dc617b43ba839507d221e422c830b0f2e517c0f09221006a2cac03686bf01861abc22c81ef0eda435446984430f3e135c0109734806b0e5427b934f11a2234c44a879f2e6a27fc2b982d7281217e2004c6c50192002401a8b2b255204cc39d8b4f03c6351a01ac45903fa1abc1ca83e910f20e6401a80ad010a174c3b684b1169d00d61ca83e910f211640fe806d01864a7c05e86870d3e0a0421d8299106a13a40ad4009825a11641f49221006a078c5a7826711b61e749d48cd900122aea064cb530cb62d62005c459072a0fa443c85d502fe4884171830b0ed2032408c831706fe1c54005403586161d141d09453006a0dfa05ec6bf274602f4017401f803e228a07ec1290a7903ee232924e81e70ee446d83d50cfa4b1c8f0404581f60112047c25707ea1b44966407d889220bc25c81ef2eb901763c680518f1e01cc3c580b7011e1e0402e8b0d168e03ac5ab863701ee5da402885e280bb1e2c05b878f00e60174a7e807d257e12b425e810101fd01f605b80fd00fa073ca18408f8f0e205c04780f280bb1e2c05b878f00e6040c035808f0f0e01742f1410380e613cc3548c612996234446986370b0e162444a879f1226245c23985f50cce504a080c07309e61aa463094cb11a2234c31b85870b1222543cf8913122e2acc23985f505be0b84958405d816e2bfc0358b3b167e014402e819281ff2cf459d91e91196318207ecb0115fe0a7c58140f795ea02dc9c389e1166a22fc1e0879d077a2afa079c0eb01e30494076c651002503ae0b38b8e81ab1e2c3c783e124ba01141448ced0bc60346393849a818b042c1de408f88020f8439f871707921d1c3c6818b011e2dcc5b880bf8ca22dba047c78d02f21c5c05f808f0b5e221c46997a2817f10049da408f8e7e1e3404780b780262e3a047c7470e922d8c3c687491345022e2bc8b2c802b00542018198805700ac5ba85d10b2e00ac5ba80c903025bcc5ad92fd16722be45a586190b2a2e4c4a089450bda18749a7879511a22e4409e88951a1640d487986670cca049caec402b8c1e18640458b4b16b6148c2b9861d0f2a2e4463088cf119221b494e853d0a765bbc091844302f206fc26e85412daa1094209946d05a200aa045cb5b0a4615cc59c89b3269e05e446888cf10b621b429e81230c3a06f43ca80a9027a5c7a015c6e30ae6187405b818116b62b7c5ba86a90a461db446888cf101221b429e8123037a02a40df83eb07a209f456140238056008c0a181e481070c4c1e4407f87c61292003c3a90842001a03ecb1716462c5414f8b1880bf2d6c0818af880a72b4456f873b15b500a65558ae116022bf43008b08800f1da41d083ad0ec2001c3c9878b085610b420c87910eba1d8c2f482bb01fa00a402983390ed206fc0e2811d28da1a04a9282cb0106023c5e0807280a71d8c3b0875d0f221064216842b0f161e4c00383bb005317a407e82bb0a861da41d083ad03a60eac2d485b90ba6146cb0680e50a26065c543946d17360cc4a268073097a00a4029805f0632043c6198c0725622a6202fcbc50386023a029cfef21424c7483d4029832a3fb498e9076800f0eb43c9878b074210b420c87910ed21d743b0876303a6516400380290e4216ec1e4851b037601cc0298b9f00be2a04ac48491053a2c0c5b483431631017e066805f01160fcc39d8b1880a71e443b483a1075a1d840e987630eba5164014842d0f261e2c00385bb0832146c03981bb18260072014c42d0ec61e4c3c5875d0ed20e841d6876103a60eac21584190f2209cc014805300fa516400384f50ba65ebc03f839b00e62a0400e808f80ca033203fd38d018a01cc0758a6f178a023a029c07d0ed20e841d681d328b2001c1d5807f13ee174c02982cb03865494062811280ff01f40c6818f029205d452d405380fa5ebc06840298ed209cc21687630f261d741d083ad0ec2074ca2c83ab085610643c88053017e035403f802901e613d428d8e2b01d62d4425f8a2481d72f1454040298ed20b2c28781e9021e2964014831c80ff2ecc1658a5b03d2043c2e1807f08dd03560e180ed04b502fe3b482730662014c3b48273085a1d8c3c9878b0eba0e841d6876103a610ac20c879128b2001c3b484f50ba601fc28d845701aa02fc0dd8113052a16f4a928a390d8211bc0b981770dc102fe05f8bc481ab023c1ba80b1950201ca047c29501e22e7c0328da72295020e53b807280ff1da42988cbc80f7460c7cf909b1fd605f483a406989161234047403d847e19b201dd18317ba461200fc3ed00f207fc0fe803b0db21b54112878d0d2e17a41f68791067a00f437582f92bde1a1cacf807317362e8c70581550ade007a01ec1a7085e5e4a01dc3ed03fa04641ca833318ae10741f682f900765e4c1ce83ed05f200ecbc9869f072a07f408c833318ae01e43c687910d7a089c01e8373133609840a3843f0c7d00f62f487b5028a007a01dc78d05f20fb403c87912cea1ed40da8006806b4ffcaf782b8805b02c4571402581d63762005c281007a051c1b9809305161c2420181db072a0c7c1a885ed0f2a106c53a800b174637e417a82ed1fd21b348a1400b872a106c0a383730e12) (q (ReplayFast.packedGroup 6 0x106c17d879105f21e3421584250dea1bb43ca89bb004a330c3e685e71a5e04e2012c5d30fea06ec26283450049008e00b80030ba61e443ca87f50dda1bd4212842b0f1a0be4179841b085e01e401181bb01061314012c5e70d76152c04c8bc510ca30ba011c42500f2005c00185d30f221e543fa86ed0dea10ac3c682f905e60bec20d842f034659cc5f280230992011c0198319079e061c05980252d0a006401785e71a3214d421b801d15020134214872700d20c9407781a90e360ddc89e4047822e047c05183790a9e539a019c6bb0322071c013c5e70a95008e00b80030ba61e443ca87f50dda1bd421586bb083615bc3a88023004a06440e3854b2be2028a012c4250f22009a001c7910f2a1fd437a842508561e3400b86bb05e60bf420d842f0a32365c06780031946299400681bf004a1d440118191004f0344a0b402585f60be400b84250d761bd46cb842b05e60bf406787910f2a1fd4217800314ca00341a281c5037e106c8d3878d2bba26ec18c94430f9a0094019805a80071e343ca85e7002e1aec37a8d970f1a1e4421784250f2a1464376842b05f20bcc20d876929a60eec253974d000602640cd81e704da0ba401281eb005a015c0c240178836109401386f50f221e543fa81470eea0be417982fd085e2edc00b897d01f200342f38a64802f009c21282f305fa106c5db805906321dac37a87910f2a1fd40a382f905f610bc2eb808509ea0cb4bb4818f19da0f2402396df0f9a1c3c38b81bb17ca146c1038c0b002e29ec2b680212c1a2a1c4a5802906be013c27592b1002249aa02cc41b084a009c3c88795028e1dd421781490bd213d2018c52101f9009e37a87910f2a1fd40a38775084a0be417982fd083610bc01380972ce600c466480e50a3200345e08a7713762f140f185e680631bc4376842b05e6009cb3986f50f221e543fa81470eea109417c82fb085e00c44dd805912fa003453240598a961dd42eb819f0b7a0ae40b98067178a08044324031804e1bd43c887950fea152c0d286f10dda10ac21282f905e6106c21791a7003a175c0cf856f0b7616f40b982e904da079c12c8059005a015c18a4027828e1dd43ca8791084a106c21780270fea1bd42a582f905e60bf437686f10366086c0e081bb0bae0034540801d178a052c04489ba804f1bd43c887950fea109417c82fd085e009c2eb86d712fa050c0e0800d0de201d2013c6f50f221e543fa81470eea109417c82f305f60bf420d842f0b521da421586ed0de206cc10d80e503822f9400685b70b6a05cc0188a3302962ee403d89bb09960de409a820103ce02040138457150e04cc60f414b8eea2f14265871117a61e8406c41498bae14620a3c795028d01d603a821a828f1e443fa878d00422ce45c98b5b0c6e4e1a0a1c42505f210bca2e84cf038103160628b0e827344648c3884b20fe04e4818413394123e0c5f992b102be05848b24127857204ac2074107831231e2057d3d5164500063f992ef064609e400080ae81af1b8c3cb406595922c9c55686d105b6041c3c884a88097019406b40498092012c4a288991259047681890a321ca0a9c6a44113964e03d45614107955a5dac59240c596062c1455580c515c103d61eb877e817b1b7c3c6840b01aa0142035d53111be57fa022c4ed093a2344464885b10be22548e5965909760abc1528d0b252e4aec1568d4f0f860bc2010c021167601ac5a58045021e2cfa022c02119da01140358127169501ae02280210802035405e8b450ca21e2c5a44045808a1e445a3404596762d245a380450f1a2d2a022c1430c6e01cc010890f12161cac9d0939d04162cfc08387770da24b045664021804201ac022878b169501160108aff162a27c40998ae68043008407a878d0f162d1c0228b4881eb2c545a580f516921e445a3811318c103d6a4c8b450c962d0a022c651028d00860a18b3b162a2b340228b4b0da20fd496191db28ae2ac45738b3f023a078c5a18b49003e196c01040459676011459e814300e61e345a38c61119e21b444781230e962c541718ae7060a5cf43c58b4519be2d22022cb3b0f1a2d1c63088c923ee101458a8acd008a2b9c1ea8c7d02f22f543c5814300e61e345a38c61119e21b459f852306b6234c3cf890f12162d249a392c909f613f433392b0808b10143b3839501ea0a6c0224147a9322d120a1c7950f262d245a3865b168504f63c980c880bb101c36f805c8267049c5a3877502660ec43c88c5282672bfc3f6928d11b61e749d48b42824f114457f411987d2032c08c411d8f262d0c0048072822723248e592bb0d060b045a2410f821e33ac0bc977d021e59349d493ed1575043e0878c610eea4e8439b87310f222c32087c8c9253a49341c08afe82170e045554103a5022cac60e93ed16ae371c559410196762c0439b97d111b61e749d493a116a503fe468885b16022bfc57e881d1611032e0f1837b0f22032c5918b7116ae4e849ab873311b62e2434180a115b5032e3c9807303c61aa40048b5316da20a45a140c9816e1cac25180b70e56078c5b893a116ad030656d8b2328ce2bd205ec6db00b902b60b18c6081131da41cc8156810b062c2eb406d81d207243f392ef0112032c275962c806b1b2406040218d5e1db446491cb025a1dd45c7872b0c96309c5c480a10952303a004c6af05c6) (ReplayFast.packedGroup 6 0x1ee01b807513d601343b888c92396006c00880690042274c94b8add1936029203ac26f00e6004403a809d162501d6008804d0042274c592804100d1013600d8011006e01cc1e8833b07b20f5404e8b130082030cbd9806d069e51c403d40438a565f542b3401b8036004401b92bb11b61e743b893a907aa2c7a00dc011006e01cc59080f3018e0fbc1ea8305008624ac496802916de1dc446888d3112a1e7c00d8abd05d601343548021249e13cc239848d0bea08fc0739366803700dc0088b2107aa01d400d802080eb0f54496872b171601a40f88b808053004401b8021059230741ea8069164a4e3c58b4011806e01cc00880290042026416483d900ea042c55940998d9e2adc35b83d908465a6439b873316e6045403484f3024101d6675817923a6075c951872b00d21adc5604029805259340088b05004259349408c1d00ea2bf2014c011006e0c0c39b80210d9e1ddc46e88db0f3a4d3c1e08b2f27b225840814011806e33b496084ad013200a457e8011155e1adca1f4029a69e23248e58029251a2b3c553860115ad0266039826f013a4afc1f784ad19da2bf4a1f86af166500de04c8ac5013e00dc5768ced15c24a3446d879d01460f043d08ae481474fb45544037813e026401b83d10eea028c622964d285a2aa40bc8bc281472b14368945715d1027e04c877500ce2b14056806915ee25dc46d879d27522bc204cc03700e602645718bc507ae22ac572809d851a008204cc03707a259249528ae102f24b0439b91d315d900de039803715ee0264578809d15c60d0c570806929321924579409d80e600dc57b809900464b045764099958a01a457886a9264e2b8c991833511a22b8444a964d15520b6c2398ae6806f0a3c000809d158a026435a86b715ca2aa4950803715c5027604c86b50d6e2b944558aa881331cac044c4230041016e6138020809b1da402d80590112013204bc0fb00410106371804080071b8c09e40018002000a00fc01f00050146371805080a71b8c02940398072000a044c1b9000502161ce8002801f003c001408390b2000a040d777000501fe138800280f7373400140759b8e000a037c1cd000501b6452800280d31e44001405b8db2000a02cc6bd0005015e3c6800280ab1e54001404d8dee000a023c78d0006011c05e80d500aa1004026405588021e2c40b8a9d15b9013e9d59298808f03543c7807300061004023804d8f060142023c78b0026100427a88170042068405f403d8afe05ba01dc6f902d100ce3ca80b6805f062c03f402782be2f6a012d2310169008e1648020803b0fac10c400380062d5a00dc6cf0b4100663ce93d91169005e2ba943702124a3c31d887101d253b2006c12f017222dc46493d88007005c00c800d1722000c46491f700361cd4399872b16ca2e245c780cb15ea0154a4c8ada803723248e5800d172236c43bb4019801a2e4400183b1161a277439b80171192472c6d88778802f4ea45c14003801a2e445918003161a1cdc9d08b71002e236c3ce934f095a2cd200bc00d1722000c586873727422dc459192c10579000e591800d172224c449a80032c9a04b455f8af50d6e0ef41ec88d1119e2324469880910da472c3cf92bb1712027456d86d104a25ed43bb87d90df60d6c5c181df088e00f4999400d804200343c58b8e801b003458680030bda1d4c31b810d0802014434b939b01ed0036006801701562bd200bc003001a2d943c58b8f00420d4400a83d501aa2c8a00ac72f0aea14843b893b111a2233c42f886d10e20c8429e928f0cfe19e406d8158801b10140068b710042000c2f6878b2f862e3c31b8003270e174c59a400d800617b4010924d110e234c3c58b8f0c6e1dc49f6834b07a22afc09180792c9a02ba005c5210e79000e03980030f1e0f845c8801b021e2dc2001c79316462e3c075878f1722000c57a83d5060a1dc406088cf00162d9400a938f16e1002eb9e84c080072e3c06482e316ca048c65690d316e221b400588cf269e2cd2000c2f30f22106c21780170d761e3437a86ed0f2a1fd400185d30002067c011801927f626ec2f3854b003a06cc00640198046006400180170ba61e443ca87f50dea10ac3c682f9083610bc012856f0bca007402680c5028a0d64846402585e60bf406980230032000c000819f002e174c3c887950fea1bd4212878d05f20bcc20d842f001a00941e485e7288d00964dd8bc50075008e00c80030002067c00b85d30f2a1bb437a842508561e3435d82f905e6106c21784cb0106028c0d9800d178a179c05840198002106c60595ef248e059422c8317013e01ba000c0170006174c3c887950fea1bd4212842b0f1a0be417982fb05fa106c2178023004a0c645db88c704121f3400081bb0792134418d85e70032037c97d811d1502013421483251889006609c8131188a0f644324001804a1dac37680170d76106c2128319079e05cc135800305f20bec21588c70412233417980230f9a0bf45db85d30f221e543fa86f50f1a10bc0d1818317ca00640178453086e01bc69f814f0bce00040b58139004e28340834027a33a29340a8806d13c5000600e8a81009a10a4034824101de1e8c87d80011f25009600b80030ba61e443ca87f50dda1bd4212842b0f1a1aec17c82f305f610bc0128033004e098a019c2f30046005c00185d3085e)))) (q (q (ReplayFast.packedGroup 6 0x3e0048017000e2b0c00081ab15f20ef44688005119e2224008800d164e05745c3400da58212b456f8b3905b600d2003c017001201cc1f58007001a020c25692bf0d52318459c841b11a2008414a885b2c710036000800915f22c441f58007164e003459c88ab01862b7c02586fd00d9003600480730d6a4d3c31e88d115be216c175889300b213dc5c3807d16b5001e010800100122c4400b83eb003607bc039801f00521db4468885b001e001c0348b5b053e2da4bcc870f0019003e03980170b520024030800f015247bc01140298d6a008e1b78b38803f002456f800115f22c9c02586fd0bb601a4053401b83de09bc0048af900e60a8496088ab164e026c59c80050d6a4d3c46888cf10b6225440c832b1ac62e4c1c2806900421b1c088847280230024000806917261cc40538010802f0024000801700d22e4c39880a700122dd4039936b16b5005e0048b7501ae00240398c6111a61e7c4a088c9253a234444a894510be1d4c00b401199622d6a000c01b0022002400f8b270002002400d801f164e00440348b93004600bc467886d061a024c095812300522d6a017d3a9170d00a600490d316d22f645c680278c962e1a011c0090036004400f8b2700d21cc40118b7480030f7401c8001083202149cd402380124fa40348b9307ba0c345ad85230c6e008c56196ab274a003c01f819b024d008e1ee803927d200049f688cf10da2224042853d0eb24e6c0918383024d007e004801b00220ec40348a048037015c008c0210036004403981452995006e00d80470022007c01182e70e92024c188821f0bbe010c187846d06a9008e02380f0803f006c3a48073003e1b6c31f802108ba217200fc01b0022004c039802100ba19440d08ad88037004400480610e62318400d82d51775006e008806118c2232494e870325ae0082008c073001200443c58b6916b60a7c010401782760082008c093075201cc006c02108ca532a004c0730eea0044049801b0b52008c0068c610e76232446991cb0f3e1d54004806116060ea404b4009803600440f18073001a1cec5b080090cb6004a006c0230036004418f8073004e00bc00f800d002e2acc5a686b725860f5c2848acf0d9602845aa401780e6004400d8023004e00bc18f801f001a01a40a28095002e0f441eb8079156a048c0184017803e01cc008801b0046009c01787711192472c00b86710d6e49c455a401780e61dc4469879f0046004400d8027005e0c7c00f800d00d2051404a839500024fd42f983ef1b2100361d88b011606036455587350aea4e7c29086b71c4a005c006401f80e6004400d8023004e00bc00f8b0116062c2439a85210d5e00a49fa83b3001900be1d881e316124ea401788c923961dd401080ff252e01bc025402f8d5e0ec406c802100ea108a014cb090d5e0222013c02307120fcc0348b850d5e50fa011c01b00220c7c0398023004e2bec58b81e316321cd439d85750a4201a400f812f025214f45928aad10e2222435b928f19622e94a0c4027803600440498073061a04b4580802700d22c3c0148bd91616192c5844029825a024c186802700d22c3c18f8b03026e2c22013c5a90eea018439d82bb1605008e008802327d2009c567803d2519009e013801b00221dd42f4802e804f006c00893e9061a1cdc04982bb17b20084367839f11b61e749d4876d27da19dc0398737025e2224427877500920d4400d85a900c203745c28ad7170232c441683f7041e195c01389c480471cdc01086cf0eee236c3ce93a9163d006e008801b005200dc0118b1b160a4fa43b8885515a5008e0148022806f0ec4014801b0eea008c0ce4029803600a41d88037007605b458283f311c601a201dc3b10eea4efc9ab89e915fa236c06c88ab0096099a01bcb01169e0fcc01e82668053006c01d803715f61cdc01440378076004400d93e9006e2b1c39b93a1159d00de008803700761b4403481d702f24fec1f7826728ae00f646d879d27522d4a01dc011006e006c58d8b0527d22b4c94682b500d100de00d8011006e2c6c58293e915a60414946403780221dd4398803700765aac9d2817907de220a01dd3e90eea1cc49d08b01159e32d455940378eea1cc4014d3a1162d006e0088073025a006c58d802307a200a4592803d162d00a60348c1d0041006e014801b002200dc3b888c9011e2b4c567938f15b900de3ba806901961aa499380528053004401480690e8a046419f80ac80530f4400d802916e62b4c39581052bfd00a6008807300522b745ac86d107ea515a014c72b275a00f401d91d30b562b3c03586af16a5006e008839500e6006c034802907a20f5c03c807f156e2b0401e8ab2805300dc0148770806f006c0348011014201cc5b78b8b0e5604fc5aa40299192472c95d401b8022100c185801b023258f200dc77501ad00463ba8037002200a400d804510562c6c0ce89eb29322b4a022c01b002200dc039804d0ee223248e5804500ca01ec034809913d6016c56e409980b62c9203dc073006e004400d804d008a01943b888c9239600843678777293201d63ba80690e61019635487711192472c468889500424a5c239842325220194a4c88fb15f62aac0f88b0880cb1dd403289eb154e23c40f88ad6808b00dc0268771003601d44f889eb00f626fc02086a90042011457e94991595) (ReplayFast.packedGroup 5 0xe5403981e316d22d6c3b688d1119e2024436888f02460ae44f283d107ce07bc9108ac300ee0202005c0050012002c0708b74801700140048af90002002c0bc8ced164e026c18280110ee219dc0bd400b800a00245ad800d00d22e4c31b800b004201cc9c394d316710036004800516b600345c6800b0042150c57c8941128a000403986a918c213cc36388d110be2254239823f29322b7c16d82dd1586593459391db055a532c27384e50afa160421a807080170014004800b013600845b48af900020d440398b5b002a0a7c54a401399da2c9a008c00500122be418283b1001a2e3400081130a3a326c56f400d800a0034004802717250036034800500122ea2005cced0001001602b800d000a0004202800b0022004c0f180aa80272bcc5cc8aea80230004010800500ae01cc2a1829f01562ba2005c00b0041003e5758ad101422d8a005c00100ae1e2c0098c6111924a74468885f000a01cc35484f30d8e196c005800f094213942d894cb0122013a007caed16de0284569400b83422db2002c0570f16004c354804700420014005800f18c223443288b2116de2b641ea840c801f002c002800100ae008403984050f16004c3548047153a003c590851d02f22f545b1829f16a9003e02b800d8f1603b2005c00b063e0074000400580e6000402b802109e6002c18f84050f16004c64d881707d600342ef80410442587c00783d5000a46342bc8ad0801f00042028817001a177c010805700e6011c48188ff02e22c62002c4f30d520f54b1d8005231a2324672808a801b00040058c9b00ae0084363807309e61aa40238c6111a2217c44a84732706117442e84e715a62c6c15686fc80170084039800100ae1e2c00986a9008e0c7c5e2876f11a61e7c46491f711a222541a8800909e611cc33386650ca2002c1509499164224ac4968abd060a53a417083fb10761e9c1c6858905ee35ac2fb400b80ae1e2c00980730d52011c18f8bc50ede234444a865108e61b1c279885f00162a9c5568abd0dfa4e0c156943c8017000402b878b002601cc46888950ca21aa423986c709e623248fb885f008e0d4400482db05c22b2456c830501ea53a49c183fb08ba20f417f84e6800f2c641ea8aea800300040058007008e01cc016800f0d52004c006870d119e2224a1886510c6e04944f086db15f6017402883050e220fbc604400d87aa00342bf8b16801f015c003400d819a258c4f0400b8f16001e000800915f2001c00b8b110606002c1f0811302f22f7c02f400b8002002457c800715860ef44678889119223440d5801716220c0c0028011001a044c0bc800f1672534c5ad800b16d1)) (q (ReplayFast.packedGroup 4 0x342c2c28adf01c6023412a88d8801f00040028033000e000c57c800b001a1aa4bd88012801b0004394872f0e5a2da45c685d90056516408d8567028211b401282b68017001c5ad86a9000200140198b7518c22344464929d00421b1c25096ef0ca205e45c6800b0df20bbc12792b5164e1024a348adf19362b0a005c00700022d6c5ba86a9004200140198c6111924a74b7781790a46000c57c8941128a002c17797b1049e4ad4593400b98c2233c44485850d8e318446888950d5200042f686670cca00260ed852900c63aaa003c005000200cc39582b3000600240058aed00020014019806100421cac67682b524ca4d241f780670332001a005c001000a00cc00480610d8a1aa432d969907aa0f640058ced163d002e58d964d156d00263628001000a00cc39586a9000600249d08ae92d320f541ec8b172c9a2aca004c001000a003401940038002001401980090006002c030800da71e0402001c3e9025a1cac18f800100f2048c00580032862318446788c910da472c869926516320fd4328800e8017015400040098002001401993c300a900163c98001800a00245c38009000a00045c6864b1535000600280090002002c0968b2701422b7c12b8b870c4a1abc0068b7527522344b928020801b00240028b870d5e000400580a115be) (q (ReplayFast.packedGroup 2 0x25045ad8af900162c4439880610606148c6308019119e22b445f88b713c2161433c85830cce0022005c007001618945c3400b8042001c00280bb00020014019800716b6000c57c800b001a1b1c4a089450d52003c29085270a4a2da497e8b39010e4d3c24e88d1119e199c332868510b6225444494990976) (ReplayFast.packedGroup 0 0x30f1e0002001c00100aa000c0008005006617b43548007128a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34845 : (runProg 6 (evenMask 217) (s34845,get4 s34845 0) p34845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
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
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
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
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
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
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h46 h47 h52 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7038,(R u1 Z4 1)⟩,⟨Z911,(R Z4491 u114 114),Z911,Z911⟩,⟨(R u96 Z1583 96),Z5221,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2485,Z6010,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R Z7269 u47 47),(R u68 Z172 68)⟩,⟨Z1103,(R Z4682 u114 114),Z1103,Z1103⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5402,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2732 53),Z6258,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,(R (R Z4066 u15 15) u79 79),Z7506,Z384⟩,⟨Z1235,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1235,Z1235⟩,⟨Z2053,(R Z5656 u103 103),Z2053,Z2053⟩,⟨(R u57 Z2927 57),Z6501,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4206,Z7733,(R (R Z623 u14 14) u15 15)⟩,⟨Z1392,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1392,Z1392⟩,⟨Z2255,(R Z5773 u106 106),Z2255,Z2255⟩,⟨(R u128 Z3243 128),Z6781,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,Z7119,(R u65 Z27 65)⟩,⟨Z961,(R Z4562 u106 106),Z961,Z961⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5274 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2502,Z6077,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z214 65),Z3797,Z7364,(R u65 Z214 65)⟩,⟨Z1129,Z4725,Z1129,Z1129⟩,⟨(R u53 Z1885 53),(R Z5459 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),Z6318,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,(R (R Z4095 u15 15) u79 79),(R Z7557 u46 46),Z436⟩,⟨Z1291,(R (R Z4974 u15 15) u79 79),Z1291,Z1291⟩,⟨(R u57 Z2086 57),Z5680,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z6546,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4270 u103 103),(R Z7784 u47 47),(R u78 Z686 78)⟩,⟨(R u96 Z1427 96),(R Z5077 u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2291 u106 106),(R Z5804 u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3341,Z6842,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,Z7189,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4599 u114 114),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1706,Z5304,Z1706,Z1706⟩,⟨(R Z2661 u116 116),Z6142,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z269 78),Z3860,(R Z7430 u46 46),(R u78 Z269 78)⟩,⟨Z1163,(R (R Z4918 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1952,(R Z5498 u114 114),Z1952,Z1952⟩,⟨(R (R Z2805 u114 114) u126 126),Z6370,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨Z529,(R (R Z4117 u15 15) u79 79),Z7637,Z529⟩,⟨Z1331,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1331,Z1331⟩,⟨(R (R Z2162 u46 46) u58 58),Z5702,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3027 121),Z6606,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4324,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1473 u61 61),(R Z5144 u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,(R Z5838 u114 114),Z2336,Z2336⟩,⟨Z3386,Z6910,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,(R Z7224 u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z4634,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1782,(R Z5366 u103 103),Z1782,Z1782⟩,⟨(R u52 Z2680 52),Z6198,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,Z7455,(R u4 Z345 4)⟩,⟨Z1198,(R (R Z4937 u15 15) u79 79),Z1198,Z1198⟩,⟨(R Z1998 u47 47),Z5555,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2857 u103 103),Z6430,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z564 4),Z4162,Z7689,(R u4 Z564 4)⟩,⟨Z1363,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1363,Z1363⟩,⟨Z2232,(R (R Z5742 u103 103) u114 114),Z2232,Z2232⟩,⟨(R u128 Z3091 128),(R Z6676 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4378 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5178 u114 114),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2448 u103 103),Z5914,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7070,(R u1 Z12 1)⟩,⟨(R Z916 u114 114),Z4510,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1590,Z5251,Z1590,Z1590⟩,⟨Z2489,Z6030,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R Z7279 u46 46),(R u1 Z176 1)⟩,⟨Z1115,(R Z4691 u114 114),Z1115,Z1115⟩,⟨(R u4 Z1836 4),(R Z5407 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6274,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4076 u15 15) u79 79),Z7517,(R u1 Z395 1)⟩,⟨(R u57 Z1254 57),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2070,(R Z5664 u106 106),Z2070,Z2070⟩,⟨(R u121 Z2931 121),Z6510,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4234,(R Z7745 u47 47),(R u78 Z634 78)⟩,⟨Z1403,(R (R Z5047 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2261,(R (R Z5778 u106 106) u114 114),Z2261,Z2261⟩,⟨(R u128 Z3295 128),(R Z6790 u47 47),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,Z7128,(R u65 Z31 65)⟩,⟨Z968,(R Z4572 u106 106),Z968,Z968⟩,⟨(R u96 Z1649 96),Z5285,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6090 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3806,Z7399,Z228⟩,⟨Z1135,(R (R Z4905 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u117 Z1907 117),Z5476,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6330,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7574 u46 46),(R Z461 u14 14)⟩,⟨Z1305,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1305,Z1305⟩,⟨(R u57 Z2095 57),(R Z5687 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z6554 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z690 78),(R Z4290 u114 114),(R Z7799 u46 46),(R u78 Z690 78)⟩,⟨(R u96 Z1433 96),Z5087,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2295,Z5813,Z2295,Z2295⟩,⟨Z3355,Z6858,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,Z7193,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4608,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1729,Z5322,Z1729,Z1729⟩,⟨(R u52 Z2667 52),Z6150,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z302 u15 15),Z3873,Z7438,(R Z302 u15 15)⟩,⟨Z1174,(R (R Z4923 u15 15) u79 79),Z1174,Z1174⟩,⟨Z1962,Z5507,Z1962,Z1962⟩,⟨(R u53 Z2810 53),Z6382,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z543,Z4122,Z7647,Z543⟩,⟨Z1337,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1337,Z1337⟩,⟨(R Z2212 u47 47),(R (R Z5710 u103 103) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3037 121),(R Z6620 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4340,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1496,(R (R Z5151 u106 106) u114 114),Z1496,Z1496⟩,⟨Z2345,Z5846,Z2345,Z2345⟩,⟨Z3415,Z6935,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R Z7235 u47 47),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z4651 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1794,(R Z5370 u103 103),Z1794,Z1794⟩,⟨(R u52 Z2689 52),Z6212,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4050 u15 15) u79 79),Z7462,(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2030,Z5562,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z6454,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4170,(R Z7694 u47 47),(R u68 Z580 68)⟩,⟨Z1373,(R (R Z5028 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2237,(R Z5751 u103 103),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6692 u46 46) u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4397 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5183,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5966,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3471,(R Z6989 u47 47),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R Z7078 u46 46),(R u1 Z16 1)⟩,⟨Z938,(R (R Z4531 u103 103) u114 114),Z938,Z938⟩,⟨(R u96 Z1635 96),(R (R Z5262 u103 103) u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2493,Z6050,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z186 1),Z3762,Z7297,(R u1 Z186 1)⟩,⟨Z1119,Z4698,Z1119,Z1119⟩,⟨(R u68 Z1851 68),Z5412,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6294,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7526,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z4965 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,(R Z5668 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2935 121),(R Z6524 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4250,(R Z7756 u47 47),(R Z651 u79 79)⟩,⟨(R Z1419 u32 32),(R (R Z5053 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2268,(R Z5783 u106 106),Z2268,Z2268⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6814 u46 46),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7142 u47 47),Z35⟩,⟨(R u4 Z976 4),(R Z4576 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1653 96),Z5293,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6118,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3830,Z7413,(R Z250 u14 14)⟩,⟨Z1146,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1146,Z1146⟩,⟨Z1928,(R Z5482 u114 114),Z1928,Z1928⟩,⟨(R u53 Z2759 53),(R Z6338 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4105 u15 15) u79 79),Z7591,(R u78 Z472 78)⟩,⟨Z1316,(R (R Z4995 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),Z6570,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4296,(R (R Z7812 u46 46) u47 47),(R u78 Z694 78)⟩,⟨Z1447,Z5108,Z1447,Z1447⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5822,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3373,(R Z6865 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,(R Z7198 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z4622,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1738,(R Z5334 u114 114),Z1738,Z1738⟩,⟨(R u52 Z2671 52),Z6174,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3877,Z7444,(R (R Z329 u79 79) u103 103)⟩,⟨Z1179,(R (R Z4928 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1968,Z5529,Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6406,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4133,(R Z7657 u47 47),(R u4 Z548 4)⟩,⟨Z1341,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1341,Z1341⟩,⟨Z2219,(R Z5718 u103 103),Z2219,Z2219⟩,⟨(R u121 Z3041 121),(R Z6642 u47 47),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4352,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1500,Z5158,Z1500,Z1500⟩,⟨(R u78 Z2378 78),(R Z5853 u114 114),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3422,Z6949,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,(R Z7244 u46 46),(R u68 Z164 68)⟩,⟨Z1082,Z4670,Z1082,Z1082⟩,⟨(R Z1814 u103 103),(R Z5378 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2721 53),(R Z6224 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4055 u15 15) u79 79),Z7474,(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2036,(R Z5572 u114 114),Z2036,Z2036⟩,⟨(R u128 Z2900 128),Z6470,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4175,(R Z7708 u46 46),(R u68 Z587 68)⟩,⟨Z1381,(R (R Z5032 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2241,(R Z5758 u106 106),Z2241,Z2241⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z6725,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z882,Z4410,Z882,Z882⟩,⟨Z1564,Z5191,Z1564,Z1564⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5982,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3488,(R Z7005 u46 46),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7091 u46 46),(R u65 Z22 65)⟩,⟨Z948,(R Z4542 u103 103),Z948,Z948⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5267 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2497 128),Z6062,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R Z7350 u47 47),(R u65 Z207 65)⟩,⟨Z1125,Z4707,Z1125,Z1125⟩,⟨(R u68 Z1862 68),Z5427,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z6306,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7536 u47 47),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z4970 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u103 103),(R Z5674 u114 114),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2939 121),Z6538,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4256,Z7770,(R u78 Z682 78)⟩,⟨Z1423,Z5066,Z1423,Z1423⟩,⟨Z2276,Z5797,Z2276,Z2276⟩,⟨Z3317,(R Z6826 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3606,(R Z7163 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4586 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),(R Z5299 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2623 52),Z6129,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u78 Z262 78),Z3840,Z7423,(R u78 Z262 78)⟩,⟨Z1156,(R (R Z4914 u15 15) u79 79),Z1156,Z1156⟩,⟨(R Z1946 u46 46),Z5490,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),Z6358,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4109 u15 15) u79 79),(R Z7615 u47 47),(R Z514 u15 15)⟩,⟨Z1326,(R (R Z5001 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2151,(R Z5697 u114 114),Z2151,Z2151⟩,⟨(R u57 Z3013 57),Z6582,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4310,(R (R Z7827 u46 46) u47 47),(R u78 Z698 78)⟩,⟨(R Z1469 u61 61),Z5134,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2325,(R Z5827 u114 114),Z2325,Z2325⟩,⟨Z3380,(R (R Z6878 u46 46) u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3651,(R Z7212 u47 47),(R u4 Z146 4)⟩,⟨Z1044,(R Z4627 u114 114),Z1044,Z1044⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5357 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u52 Z2675 52),Z6188,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R Z7449 u46 46),(R u4 Z335 4)⟩,⟨Z1183,(R (R Z4932 u15 15) u79 79),Z1183,Z1183⟩,⟨Z1974,(R (R Z5545 u106 106) u114 114),Z1974,Z1974⟩,⟨(R u117 Z2836 117),Z6418,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4144,(R Z7675 u47 47),(R u4 Z557 4)⟩,⟨Z1347,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2224,(R Z5735 u103 103),Z2224,Z2224⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z6660 u46 46),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4366,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u62 Z1518 62),Z5165,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2428,(R Z5861 u114 114),Z2428,Z2428⟩,⟨Z3428,Z6965,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3727,(R Z7254 u47 47),(R u68 Z168 68)⟩,⟨Z1093,(R Z4677 u114 114),Z1093,Z1093⟩,⟨Z1818,Z5396,Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6246,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4062 u15 15) u79 79),Z7495,(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2045,Z5585,Z2045,Z2045⟩,⟨(R u57 Z2920 57),(R Z6484 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,Z4188,(R Z7720 u47 47),Z599⟩,⟨Z1388,(R (R Z5037 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2248,(R Z5764 u106 106),Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6744 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z891,Z4480,Z891,Z891⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5211 u103 103),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5994,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3495,(R Z7023 u46 46),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7042,(R u1 Z8 1)⟩,⟨(R Z913 u114 114),Z4498,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1584 96),Z5228,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u128 Z2486 128),(R Z6014 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3735,Z7272,(R u68 Z173 68)⟩,⟨Z1108,(R Z4683 u114 114),Z1108,Z1108⟩,⟨(R u4 Z1831 4),(R Z5403 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6262,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,(R (R Z4067 u15 15) u79 79),(R Z7509 u47 47),Z387⟩,⟨(R u57 Z1239 57),(R (R Z4957 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,(R (R Z5657 u103 103) u114 114),Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z6502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4210 u103 103),Z7735,(R u78 Z631 78)⟩,⟨Z1394,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1394,Z1394⟩,⟨Z2256,(R (R Z5774 u106 106) u114 114),Z2256,Z2256⟩,⟨(R u128 Z3245 128),Z6783,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,Z7122,(R u65 Z28 65)⟩,⟨Z964,(R Z4564 u106 106),Z964,Z964⟩,⟨(R u96 Z1646 96),(R Z5276 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2507,Z6078,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z218 65),Z3799,(R Z7367 u47 47),(R u65 Z218 65)⟩,⟨Z1130,Z4726,Z1130,Z1130⟩,⟨(R u53 Z1888 53),(R Z5466 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),Z6322,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,(R (R Z4096 u15 15) u79 79),(R Z7558 u47 47),Z440⟩,⟨Z1299,(R (R Z4975 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u57 Z2089 57),(R Z5681 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),Z6549,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4272 u103 103),(R Z7787 u46 46),(R u78 Z687 78)⟩,⟨Z1429,Z5081,Z1429,Z1429⟩,⟨(R Z2292 u106 106),Z5807,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3351,Z6843,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7190,Z88⟩,⟨(R u68 Z999 68),(R Z4600 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨(R Z2662 u116 116),Z6145,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u78 Z274 78),Z3861,(R Z7431 u47 47),(R u78 Z274 78)⟩,⟨Z1165,(R (R Z4920 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1954,Z5500,Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z6374,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z535,(R (R Z4118 u15 15) u79 79),(R Z7640 u47 47),Z535⟩,⟨Z1334,(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),Z1334,Z1334⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨(R u121 Z3028 121),Z6610,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4326 u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1479,(R Z5145 u103 103),Z1479,Z1479⟩,⟨Z2339,(R Z5839 u114 114),Z2339,Z2339⟩,⟨Z3390,(R Z6914 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3690,Z7227,(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z4638,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1787,(R (R Z5367 u103 103) u114 114),Z1787,Z1787⟩,⟨(R u52 Z2681 52),Z6202,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R Z7457 u46 46),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R (R Z4938 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2000,Z5556,Z2000,Z2000⟩,⟨Z2859,(R Z6434 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),Z4164,Z7691,(R u4 Z566 4)⟩,⟨Z1367,(R (R Z5024 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2233,(R Z5746 u103 103),Z2233,Z2233⟩,⟨(R u128 Z3097 128),(R Z6678 u47 47),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4381 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1532 78),(R Z5179 u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5954,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3446,(R Z6978 u46 46),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7071,(R u1 Z13 1)⟩,⟨Z917,Z4512,Z917,Z917⟩,⟨Z1594,(R Z5252 u114 114),Z1594,Z1594⟩,⟨(R u128 Z2490 128),Z6034,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3758,(R Z7280 u47 47),(R u1 Z180 1)⟩,⟨Z1116,(R Z4692 u114 114),Z1116,Z1116⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5408,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2739 117),(R Z6278 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4077 u15 15) u79 79) u103 103),(R Z7518 u46 46),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z4961 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2071,(R Z5665 u106 106),Z2071,Z2071⟩,⟨(R u121 Z2932 121),Z6514,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4238,(R Z7751 u47 47),(R u78 Z635 78)⟩,⟨Z1404,(R (R Z5048 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2264,(R Z5779 u106 106),Z2264,Z2264⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6798,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7132,(R u65 Z32 65)⟩,⟨Z969,(R Z4573 u106 106),Z969,Z969⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5286 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6106,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z238,Z3823,Z7405,Z238⟩,⟨Z1136,(R (R Z4906 u15 15) u79 79),Z1136,Z1136⟩,⟨(R u117 Z1914 117),Z5477,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z6333 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4101 u15 15) u79 79),Z7582,(R Z462 u14 14)⟩,⟨(R Z1310 u58 58),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u121 Z2121 121),Z5688,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),(R Z6557 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4291 u114 114),Z7803,(R u78 Z691 78)⟩,⟨(R u96 Z1438 96),Z5088,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2313,Z5815,Z2313,Z2313⟩,⟨Z3357,(R Z6860 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,Z7195,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4612,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1734,Z5326,Z1734,Z1734⟩,⟨(R u52 Z2668 52),(R Z6154 u46 46),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z303 u15 15),Z3874,Z7439,(R Z303 u15 15)⟩,⟨Z1176,(R (R Z4925 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1963,Z5525,Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z6386 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4125,(R Z7649 u47 47),(R Z544 u79 79)⟩,⟨Z1338,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1338,Z1338⟩,⟨Z2213,(R (R (R Z5711 u103 103) u106 106) u114 114),Z2213,Z2213⟩,⟨(R u121 Z3038 121),Z6630,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4346 u114 114),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1497,(R Z5153 u106 106),Z1497,Z1497⟩,⟨Z2346,Z5847,Z2346,Z2346⟩,⟨Z3417,Z6936,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,Z7241,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z4652 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1799,(R Z5373 u106 106),Z1799,Z1799⟩,⟨(R u52 Z2690 52),Z6214,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4052 u15 15) u79 79),(R Z7464 u46 46),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),(R (R Z4943 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2032,Z5567,Z2032,Z2032⟩,⟨(R u128 Z2893 128),Z6458,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4171,Z7699,(R u68 Z581 68)⟩,⟨Z1375,(R (R Z5029 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2238,(R Z5753 u106 106),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6716,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4398 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5184,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5970,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3472,Z6992,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7079 u47 47),(R u1 Z18 1)⟩,⟨Z940,(R Z4534 u103 103),Z940,Z940⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5263 u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2494 128),Z6054,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3763,Z7301,(R u1 Z193 1)⟩,⟨Z1121,Z4700,Z1121,Z1121⟩,⟨(R u68 Z1853 68),Z5414,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6298,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R Z7527 u46 46),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R Z4967 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u103 103),(R Z5669 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2936 121),Z6533,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4251,(R Z7759 u46 46),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),(R (R Z5055 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,(R Z5785 u106 106),Z2273,Z2273⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z6815 u47 47),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3599,(R Z7148 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4578 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2576 52),Z6122,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z251,Z3833,Z7414,Z251⟩,⟨Z1151,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1151,Z1151⟩,⟨Z1931,Z5484,Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R Z6340 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4106 u15 15) u79 79),Z7599,(R u78 Z478 78)⟩,⟨Z1317,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z5693 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z6577,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4298,Z7818,(R u78 Z695 78)⟩,⟨Z1448,Z5114,Z1448,Z1448⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5823 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,(R Z7199 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z4624,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1739,Z5339,Z1739,Z1739⟩,⟨(R u52 Z2672 52),Z6178,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3878,Z7445,(R (R Z332 u79 79) u103 103)⟩,⟨Z1180,(R (R Z4929 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1971,(R (R Z5536 u103 103) u114 114),Z1971,Z1971⟩,⟨(R u53 Z2822 53),Z6409,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4134,(R Z7664 u47 47),(R u4 Z551 4)⟩,⟨Z1343,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1343,Z1343⟩,⟨Z2220,(R (R Z5719 u103 103) u114 114),Z2220,Z2220⟩,⟨Z3052,(R Z6644 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4354,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1505,(R Z5159 u114 114),Z1505,Z1505⟩,⟨(R u78 Z2383 78),(R Z5854 u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3424,Z6952,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3722,(R Z7245 u47 47),(R u68 Z165 68)⟩,⟨Z1087,Z4672,Z1087,Z1087⟩,⟨Z1815,(R Z5379 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6234,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4056 u15 15) u79 79),(R Z7475 u46 46),(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),(R (R Z4947 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2038,(R Z5573 u114 114),Z2038,Z2038⟩,⟨Z2901,Z6474,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),Z4178,Z7712,(R u68 Z589 68)⟩,⟨Z1385,(R (R Z5033 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2242,(R Z5760 u106 106),Z2242,Z2242⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6733,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z885,Z4418,Z885,Z885⟩,⟨Z1566,Z5194,Z1566,Z1566⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5986,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3489,(R Z7006 u47 47),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7107,(R u65 Z24 65)⟩,⟨Z954,(R Z4550 u103 103),Z954,Z954⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5270 u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2498,Z6066,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z208 65),Z3789,Z7353,(R u65 Z208 65)⟩,⟨Z1126,Z4708,Z1126,Z1126⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6309,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4088 u15 15) u79 79),Z7540,(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z4971 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u103 103),Z5675,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2941 121),Z6541,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4257,(R Z7773 u47 47),(R u78 Z683 78)⟩,⟨Z1424,(R Z5067 u114 114),Z1424,Z1424⟩,⟨Z2278,Z5801,Z2278,Z2278⟩,⟨Z3319,Z6831,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3609,(R Z7164 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4588 u106 106),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u65 Z1694 65),(R Z5300 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6130,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3854,Z7424,(R u78 Z263 78)⟩,⟨Z1158,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z5493,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2782 117),Z6361,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4110 u15 15) u79 79),(R Z7620 u47 47),(R Z515 u15 15)⟩,⟨Z1327,(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),Z1327,Z1327⟩,⟨(R (R Z2157 u46 46) u58 58),Z5698,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3014 57),(R Z6586 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4312,(R Z7834 u47 47),(R u78 Z699 78)⟩,⟨(R Z1470 u61 61),(R Z5141 u103 103),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3382,(R Z6898 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3675,Z7220,(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),(R Z4628 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5358,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u52 Z2677 52),Z6190,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R Z7450 u47 47),(R u4 Z339 4)⟩,⟨Z1186,(R (R Z4933 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1975,(R Z5548 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2843 117),Z6422,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4146 u103 103),(R Z7679 u47 47),(R u4 Z560 4)⟩,⟨Z1348,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1348,Z1348⟩,⟨Z2225,(R Z5737 u103 103),Z2225,Z2225⟩,⟨(R u128 Z3084 128),(R Z6662 u47 47),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4368,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5166 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2430,Z5865,Z2430,Z2430⟩,⟨Z3430,Z6966,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,Z7259,(R u68 Z169 68)⟩,⟨Z1098,(R Z4678 u114 114),Z1098,Z1098⟩,⟨(R u4 Z1822 4),(R Z5397 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6250,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4063 u15 15) u79 79),(R Z7498 u47 47),(R u68 Z377 68)⟩,⟨(R u96 Z1226 96),(R (R Z4952 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2047,(R (R Z5653 u103 103) u106 106),Z2047,Z2047⟩,⟨(R u57 Z2921 57),Z6493,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4190,(R Z7723 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨Z1389,(R (R Z5038 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2249,(R Z5765 u106 106),Z2249,Z2249⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6745 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z892,Z4482,Z892,Z892⟩,⟨(R (R Z1578 u15 15) u32 32),Z5215,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2481,Z5998,Z2481,Z2481⟩,⟨Z3498,(R Z7024 u47 47),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7048,(R u1 Z9 1)⟩,⟨(R Z914 u114 114),Z4499,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1586 96),Z5231,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2487,(R Z6018 u47 47),Z2487,Z2487⟩⟩,⟨⟨(R u68 Z174 68),Z3737,(R Z7274 u46 46),(R u68 Z174 68)⟩,⟨Z1113,(R Z4689 u114 114),Z1113,Z1113⟩,⟨(R u4 Z1833 4),(R Z5404 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6266,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4068 u15 15) u79 79),Z7512,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z4958 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R Z5662 u103 103),Z2067,Z2067⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6506,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4214 u106 106),Z7736,(R u78 Z632 78)⟩,⟨Z1396,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1396,Z1396⟩,⟨Z2258,(R (R Z5775 u106 106) u114 114),Z2258,Z2258⟩,⟨(R u128 Z3247 128),Z6787,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7123,(R u65 Z29 65)⟩,⟨Z966,(R (R Z4566 u106 106) u114 114),Z966,Z966⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5281,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6082,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3800,(R Z7384 u46 46),(R u65 Z219 65)⟩,⟨Z1132,Z4727,Z1132,Z1132⟩,⟨(R u117 Z1903 117),(R Z5469 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6326,Z2753,Z2753⟩⟩,⟨⟨Z450,(R (R (R Z4097 u15 15) u79 79) u114 114),(R (R Z7561 u46 46) u47 47),Z450⟩,⟨Z1300,(R (R Z4976 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u57 Z2091 57),Z5683,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2976 121),Z6550,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4274 u106 106),(R Z7788 u47 47),(R u78 Z688 78)⟩,⟨(R u96 Z1431 96),(R Z5082 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2293,Z5808,Z2293,Z2293⟩,⟨Z3352,(R Z6845 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3632,Z7191,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4604,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1723,Z5309,Z1723,Z1723⟩,⟨(R Z2663 u116 116),Z6146,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z277,Z3866,Z7435,Z277⟩,⟨Z1169,(R (R Z4921 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1959,Z5502,Z1959,Z1959⟩,⟨(R u53 Z2808 53),Z6377,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4119 u15 15) u79 79),Z7643,(R Z540 u79 79)⟩,⟨Z1335,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1335,Z1335⟩,⟨Z2198,Z5706,Z2198,Z2198⟩,⟨(R u121 Z3029 121),(R Z6614 u46 46),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4330 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1487,(R Z5148 u106 106),Z1487,Z1487⟩,⟨Z2342,(R Z5842 u114 114),Z2342,Z2342⟩,⟨Z3412,Z6933,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3691,Z7232,(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z4646,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1788,(R Z5368 u103 103),Z1788,Z1788⟩,⟨(R u52 Z2683 52),Z6206,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3915,(R Z7458 u47 47),(R u4 Z347 4)⟩,⟨Z1205,(R (R Z4940 u15 15) u79 79),Z1205,Z1205⟩,⟨(R Z2001 u47 47),Z5559,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u52 Z2866 52),Z6450,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4166 u114 114),Z7692,(R u68 Z574 68)⟩,⟨Z1370,(R (R Z5025 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2234,(R Z5747 u103 103),Z2234,Z2234⟩,⟨(R Z3102 u116 116),(R Z6680 u47 47),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4382 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1534 78),(R Z5180 u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2450 u79 79),Z5958,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3469,(R Z6979 u47 47),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z7076,(R u1 Z14 1)⟩,⟨Z922,(R Z4526 u103 103),Z922,Z922⟩,⟨Z1597,Z5257,Z1597,Z1597⟩,⟨Z2491,Z6042,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z181 1),Z3759,(R Z7284 u47 47),(R u1 Z181 1)⟩,⟨Z1117,Z4694,Z1117,Z1117⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5409,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2740 117),(R Z6282 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4078 u15 15) u79 79) u103 103),Z7522,(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R (R Z4962 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,(R (R Z5666 u106 106) u114 114),Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z6518 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,Z4242,Z7754,Z644⟩,⟨Z1410,(R (R Z5050 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2266,(R Z5780 u106 106),Z2266,Z2266⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6800,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z7133 u46 46),(R u65 Z33 65)⟩,⟨Z970,(R Z4574 u106 106),Z970,Z970⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5288,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6110,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z244,Z3827,(R Z7408 u47 47),Z244⟩,⟨Z1137,(R (R Z4907 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u117 Z1917 117),Z5478,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),(R Z6334 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z464,(R (R Z4103 u15 15) u79 79),(R Z7584 u46 46),Z464⟩,⟨(R Z1311 u58 58),(R (R Z4993 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u121 Z2123 121),Z5689,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z6558 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4292 u114 114),(R Z7804 u46 46),(R u78 Z692 78)⟩,⟨(R u96 Z1439 96),Z5095,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5817 u114 114),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3639,Z7196,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4618,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,(R Z5329 u103 103),Z1735,Z1735⟩,⟨(R u52 Z2669 52),(R Z6158 u47 47),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z304,Z3875,(R Z7440 u46 46),Z304⟩,⟨Z1177,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1177,Z1177⟩,⟨Z1965,(R Z5526 u114 114),Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R Z6390 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4126,Z7654,(R Z545 u79 79)⟩,⟨Z1339,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1339,Z1339⟩,⟨Z2216,(R (R Z5713 u103 103) u106 106),Z2216,Z2216⟩,⟨(R u121 Z3039 121),Z6634,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4348 u114 114),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1498,(R Z5154 u106 106),Z1498,Z1498⟩,⟨Z2347,Z5849,Z2347,Z2347⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,Z7242,(R u68 Z162 68)⟩,⟨Z1070,Z4655,Z1070,Z1070⟩,⟨Z1805,(R Z5375 u106 106),Z1805,Z1805⟩,⟨(R u52 Z2691 52),(R Z6218 u46 46),(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4053 u15 15) u79 79),(R Z7465 u47 47),(R u68 Z361 68)⟩,⟨Z1212,(R (R Z4944 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2033,Z5568,Z2033,Z2033⟩,⟨(R u128 Z2894 128),Z6462,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4172,(R Z7701 u46 46),(R u68 Z583 68)⟩,⟨Z1377,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1377,Z1377⟩,⟨Z2239,(R (R Z5755 u106 106) u114 114),Z2239,Z2239⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z6719,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z859,(R Z4399 u114 114),Z859,Z859⟩,⟨(R u78 Z1543 78),Z5186,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3473,Z6995,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,Z7086,(R u65 Z20 65)⟩,⟨Z941,(R Z4536 u103 103),Z941,Z941⟩,⟨(R u96 Z1637 96),(R Z5264 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,Z6058,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z202 65),Z3778,(R Z7317 u47 47),(R u65 Z202 65)⟩,⟨Z1123,Z4705,Z1123,Z1123⟩,⟨(R u68 Z1857 68),Z5416,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6302,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7528 u47 47),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2078 u103 103),Z5672,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2937 121),Z6534,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4252,(R Z7760 u47 47),(R u78 Z680 78)⟩,⟨(R u96 Z1421 96),Z5058,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2274,(R Z5787 u106 106),Z2274,Z2274⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6823,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3601,(R Z7159 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4579 u106 106),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u1 Z1672 1),Z5297,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u58 58),Z6124,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R Z253 u14 14),Z3835,Z7416,(R Z253 u14 14)⟩,⟨Z1152,(R (R Z4912 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1937,(R Z5488 u114 114),Z1937,Z1937⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6350,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4107 u15 15) u79 79),(R Z7601 u46 46),(R Z490 u106 106)⟩,⟨Z1322,(R (R Z4998 u15 15) u79 79),Z1322,Z1322⟩,⟨(R Z2131 u106 106),(R Z5694 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),Z6578,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4302,(R Z7820 u47 47),(R u78 Z696 78)⟩,⟨Z1450,Z5131,Z1450,Z1450⟩,⟨Z2322,(R Z5824 u114 114),Z2322,Z2322⟩,⟨Z3376,(R Z6870 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3647,Z7204,(R u4 Z144 4)⟩,⟨(R u53 Z1036 53),(R Z4625 u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1760 u106 106),(R Z5352 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2673 52),Z6182,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3879,Z7446,(R (R Z333 u79 79) u103 103)⟩,⟨Z1181,(R (R Z4930 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1972,(R Z5538 u103 103),Z1972,Z1972⟩,⟨(R u117 Z2833 117),Z6410,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4135,Z7673,(R u4 Z554 4)⟩,⟨Z1344,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1344,Z1344⟩,⟨Z2221,(R (R Z5726 u103 103) u114 114),Z2221,Z2221⟩,⟨(R u52 Z3060 52),Z6654,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u78 Z797 78),Z4356,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u62 Z1507 62),Z5161,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u78 Z2389 78),(R Z5856 u114 114),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3425,(R Z6956 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,Z7248,(R u68 Z166 68)⟩,⟨Z1088,(R Z4674 u114 114),Z1088,Z1088⟩,⟨(R Z1816 u103 103),Z5387,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2724 53),Z6238,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4058 u15 15) u79 79),(R Z7476 u47 47),(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),(R (R Z4948 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2042,(R Z5576 u114 114),Z2042,Z2042⟩,⟨(R u128 Z2905 128),(R Z6478 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4179,(R Z7715 u47 47),(R u68 Z590 68)⟩,⟨Z1386,(R (R Z5035 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2243,(R Z5761 u106 106),Z2243,Z2243⟩,⟨Z3211,Z6734,Z3211,Z3211⟩⟩,⟨⟨Z887,Z4420,Z887,Z887⟩,⟨Z1568,(R Z5202 u114 114),Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5989,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3491,Z7009,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7114 u46 46),(R u65 Z25 65)⟩,⟨Z956,(R Z4552 u103 103),Z956,Z956⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5271 u106 106) u114 114),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2499 128),Z6070,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3793,Z7356,(R u65 Z212 65)⟩,⟨Z1127,Z4718,Z1127,Z1127⟩,⟨(R u53 Z1874 53),Z5450,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6310,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4092 u15 15) u79 79),(R Z7543 u47 47),(R u65 Z430 65)⟩,⟨Z1282,(R (R Z4972 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2082,Z5676,Z2082,Z2082⟩,⟨(R u121 Z2942 121),Z6542,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4258,(R Z7779 u47 47),(R u78 Z684 78)⟩,⟨(R u96 Z1425 96),Z5072,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2289 u106 106),(R Z5802 u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3331,(R Z6836 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3610,(R (R Z7167 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4592,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),(R Z5302 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6134,Z2658,Z2658⟩⟩,⟨⟨Z264,Z3858,Z7425,Z264⟩,⟨Z1160,(R (R Z4916 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1949 u46 46),(R Z5494 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2783 117),Z6362,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z517,(R (R Z4111 u15 15) u79 79),(R Z7624 u47 47),Z517⟩,⟨Z1328,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1328,Z1328⟩,⟨(R (R Z2159 u46 46) u58 58),Z5699,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3015 57),(R Z6590 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4314,(R (R Z7837 u46 46) u47 47),(R u78 Z700 78)⟩,⟨(R Z1471 u61 61),(R (R Z5142 u103 103) u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2330,Z5834,Z2330,Z2330⟩,⟨Z3384,Z6904,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3680,Z7221,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z4630,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1765,Z5359,Z1765,Z1765⟩,⟨(R u52 Z2678 52),Z6193,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,Z7453,(R u4 Z340 4)⟩,⟨Z1192,(R (R Z4934 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1976,(R Z5550 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2845 117),Z6425,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4150 u106 106),(R (R Z7682 u46 46) u47 47),(R u4 Z561 4)⟩,⟨Z1349,(R (R Z5021 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2226,(R (R Z5738 u103 103) u114 114),Z2226,Z2226⟩,⟨(R u128 Z3085 128),(R Z6664 u47 47),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1527 96),Z5173,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2433,Z5867,Z2433,Z2433⟩,⟨Z3441,(R Z6967 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3730,(R Z7261 u46 46),(R u68 Z170 68)⟩,⟨Z1100,(R Z4679 u114 114),Z1100,Z1100⟩,⟨(R u4 Z1825 4),Z5398,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6253,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4064 u15 15) u79 79),Z7501,(R u68 Z378 68)⟩,⟨(R u96 Z1228 96),(R (R Z4954 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2050,(R Z5654 u103 103),Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z6494,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4194,(R Z7724 u47 47),(R (R Z621 u14 14) u15 15)⟩,⟨Z1390,(R (R Z5039 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2253,(R Z5767 u106 106),Z2253,Z2253⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6758,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z895,Z4488,Z895,Z895⟩,⟨(R u96 Z1580 96),Z5217,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u128 Z2483 128),Z6002,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3500,(R Z7028 u47 47),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R Z7065 u47 47),(R u1 Z10 1)⟩,⟨(R Z915 u114 114),Z4502,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1588 96),Z5234,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2488 128),(R Z6020 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z175,Z3739,(R Z7275 u47 47),Z175⟩,⟨Z1114,(R Z4690 u114 114),Z1114,Z1114⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5405 u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2737 117),Z6270,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4074 u15 15) u79 79),Z7513,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z4959 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,(R Z5663 u106 106),Z2068,Z2068⟩,⟨(R u121 Z2930 121),Z6509,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4222,(R Z7738 u47 47),(R u78 Z633 78)⟩,⟨Z1398,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1398,Z1398⟩,⟨Z2259,(R (R Z5776 u106 106) u114 114),Z2259,Z2259⟩,⟨Z3263,(R Z6789 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,(R Z7124 u46 46),(R u65 Z30 65)⟩,⟨Z967,(R Z4570 u106 106),Z967,Z967⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5282,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6086 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3801,(R (R Z7392 u46 46) u47 47),Z225⟩,⟨Z1134,(R (R Z4904 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u117 Z1905 117),Z5474,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),Z6328,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z456,(R (R (R Z4098 u15 15) u79 79) u114 114),Z7567,Z456⟩,⟨Z1302,(R (R Z4978 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u57 Z2093 57),Z5686,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),(R Z6553 u46 46),(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4282,(R (R Z7791 u46 46) u47 47),(R u78 Z689 78)⟩,⟨(R u96 Z1432 96),Z5083,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2294 u106 106),Z5810,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3353,Z6850,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,Z7192,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4606,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1726,Z5311,Z1726,Z1726⟩,⟨Z2665,Z6148,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3868,Z7437,Z281⟩,⟨Z1172,(R (R Z4922 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1961,Z5505,Z1961,Z1961⟩,⟨(R u53 Z2809 53),Z6378,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4120 u15 15) u79 79),Z7646,(R Z541 u79 79)⟩,⟨Z1336,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1336,Z1336⟩,⟨(R Z2210 u47 47),(R (R Z5708 u103 103) u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6618 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z758,Z4338,Z758,Z758⟩,⟨Z1495,(R Z5150 u106 106),Z1495,Z1495⟩,⟨Z2344,Z5843,Z2344,Z2344⟩,⟨Z3413,Z6934,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R Z7234 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z4648,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1789,(R Z5369 u103 103),Z1789,Z1789⟩,⟨(R u52 Z2684 52),Z6210,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3955,Z7461,(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4941 u15 15) u79 79) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2002 u47 47),(R Z5560 u114 114),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u52 Z2878 52),Z6453,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4167 u114 114),(R Z7693 u46 46),(R u68 Z577 68)⟩,⟨Z1372,(R (R Z5026 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2236,(R Z5749 u103 103),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6690 u46 46) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4390,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1537 96),(R Z5182 u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5962,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3470,Z6985,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7077,(R u1 Z15 1)⟩,⟨Z935,(R (R Z4530 u103 103) u114 114),Z935,Z935⟩,⟨(R Z1605 u79 79),(R Z5261 u103 103),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u128 Z2492 128),Z6046,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3760,(R (R Z7287 u46 46) u47 47),(R u1 Z182 1)⟩,⟨Z1118,Z4696,Z1118,Z1118⟩,⟨(R u68 Z1848 68),Z5411,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z6284 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4079 u15 15) u79 79) u103 103),Z7525,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z4963 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,(R Z5667 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R Z6522 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,Z4249,(R Z7755 u46 46),Z645⟩,⟨(R Z1415 u32 32),(R (R Z5051 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,(R Z5782 u106 106),Z2267,Z2267⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6803 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7134 u47 47),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4575 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5292 u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3829,Z7412,(R Z249 u14 14)⟩,⟨Z1143,(R (R Z4909 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1924,Z5481,Z1924,Z1924⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6336 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4104 u15 15) u79 79),(R Z7585 u47 47),(R Z466 u14 14)⟩,⟨(R Z1313 u58 58),(R (R Z4994 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u121 Z2125 121),Z5690,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z6560 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4295,(R Z7809 u47 47),(R u78 Z693 78)⟩,⟨Z1444,Z5101,Z1444,Z1444⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5819,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,Z7197,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4620,Z1023,Z1023⟩,⟨Z1736,Z5333,Z1736,Z1736⟩,⟨(R u52 Z2670 52),(R Z6160 u47 47),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z328 u79 79),Z3876,(R Z7441 u47 47),(R Z328 u79 79)⟩,⟨Z1178,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1178,Z1178⟩,⟨Z1966,Z5528,Z1966,Z1966⟩,⟨(R u53 Z2820 53),Z6402,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z546,Z4130,(R Z7656 u46 46),Z546⟩,⟨Z1340,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1340,Z1340⟩,⟨Z2217,(R (R Z5716 u103 103) u106 106),Z2217,Z2217⟩,⟨(R u121 Z3040 121),(R Z6638 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4350,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1499,(R Z5156 u106 106),Z1499,Z1499⟩,⟨Z2376,Z5851,Z2376,Z2376⟩,⟨Z3420,(R Z6943 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3713,Z7243,(R u68 Z163 68)⟩,⟨Z1076,Z4659,Z1076,Z1076⟩,⟨(R Z1813 u103 103),(R (R Z5376 u106 106) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u52 Z2692 52),(R Z6222 u47 47),(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4054 u15 15) u79 79),Z7468,(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R Z4945 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2035,Z5571,Z2035,Z2035⟩,⟨(R u128 Z2899 128),Z6466,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4174,(R Z7702 u47 47),(R u68 Z586 68)⟩,⟨Z1379,(R (R Z5031 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2240,(R Z5756 u106 106),Z2240,Z2240⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z6721,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z864,Z4406,Z864,Z864⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨Z2472,Z5978,Z2472,Z2472⟩,⟨Z3475,Z7003,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7087,(R u65 Z21 65)⟩,⟨Z943,(R Z4538 u103 103),Z943,Z943⟩,⟨(R u96 Z1638 96),(R Z5265 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2496 128),Z6061,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3780,(R Z7339 u46 46),(R u65 Z206 65)⟩,⟨Z1124,Z4706,Z1124,Z1124⟩,⟨(R u68 Z1859 68),Z5424,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z6304,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4083 u15 15) u79 79) u106 106),Z7533,(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u103 103),Z5673,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2938 121),Z6537,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4254,(R (R Z7763 u46 46) u47 47),(R u78 Z681 78)⟩,⟨Z1422,Z5059,Z1422,Z1422⟩,⟨Z2275,(R Z5796 u114 114),Z2275,Z2275⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z6825 u46 46),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3603,(R Z7160 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4580 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),(R Z5298 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6126,Z2613,Z2613⟩⟩,⟨⟨(R Z254 u14 14),Z3837,(R Z7420 u47 47),(R Z254 u14 14)⟩,⟨Z1155,(R (R Z4913 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1945 u46 46),Z5489,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6354,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z493,(R (R Z4108 u15 15) u79 79),(R Z7602 u47 47),Z493⟩,⟨Z1325,(R (R Z4999 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2140,(R Z5695 u114 114),Z2140,Z2140⟩,⟨(R u57 Z3012 57),Z6581,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4309,(R Z7824 u47 47),(R u78 Z697 78)⟩,⟨Z1461,(R Z5132 u114 114),Z1461,Z1461⟩,⟨Z2323,(R Z5825 u114 114),Z2323,Z2323⟩,⟨Z3378,(R Z6875 u47 47),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3649,Z7209,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4626 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5356,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u52 Z2674 52),Z6186,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z334,Z3880,Z7447,Z334⟩,⟨Z1182,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1182,Z1182⟩,⟨Z1973,(R Z5544 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2834 117),Z6414,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4142,(R Z7674 u46 46),(R u4 Z555 4)⟩,⟨Z1346,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1346,Z1346⟩,⟨Z2222,(R (R Z5732 u103 103) u114 114),Z2222,Z2222⟩,⟨(R u52 Z3072 52),(R Z6658 u46 46),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4358,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u62 Z1509 62),Z5162,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5859 u114 114),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3427,Z6964,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,Z7251,(R u68 Z167 68)⟩,⟨Z1090,(R Z4676 u114 114),Z1090,Z1090⟩,⟨(R Z1817 u103 103),Z5393,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2725 53),Z6242,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4061 u15 15) u79 79),(R (R Z7483 u46 46) u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2044,Z5583,Z2044,Z2044⟩,⟨(R Z2908 u116 116),(R Z6482 u47 47),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z592 68),Z4186,(R Z7719 u46 46),(R u68 Z592 68)⟩,⟨Z1387,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1387,Z1387⟩,⟨Z2245,(R (R Z5762 u106 106) u114 114),Z2245,Z2245⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6740,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z888,(R Z4470 u103 103),Z888,Z888⟩,⟨Z1571,Z5207,Z1571,Z1571⟩,⟨(R (R Z2479 u47 47) u64 64),Z5990,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3493,Z7017,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R Z7115 u47 47),(R u65 Z26 65)⟩,⟨Z958,(R Z4556 u106 106),Z958,Z958⟩,⟨(R u96 Z1643 96),(R Z5273 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2500 128),Z6074,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3794,Z7357,(R u65 Z213 65)⟩,⟨Z1128,Z4720,Z1128,Z1128⟩,⟨(R u53 Z1879 53),(R Z5457 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6314,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4094 u15 15) u79 79),(R Z7554 u47 47),(R u65 Z431 65)⟩,⟨Z1288,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1288,Z1288⟩,⟨Z2083,Z5677,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6545,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4266,(R Z7783 u46 46),(R u78 Z685 78)⟩,⟨(R u96 Z1426 96),Z5076,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2290 u106 106),(R Z5803 u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3337,Z6839,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3611,Z7182,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4596,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u65 Z1700 65),Z5303,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z6138,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z268 78),Z3859,Z7428,(R u78 Z268 78)⟩,⟨Z1161,(R (R Z4917 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z1950 u46 46),(R Z5495 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2789 117),Z6366,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4112 u15 15) u79 79),Z7635,(R Z518 u15 15)⟩,⟨Z1330,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1330,Z1330⟩,⟨(R (R Z2161 u46 46) u58 58),Z5701,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3026 121),Z6602,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4322,(R (R Z7843 u46 46) u47 47),(R u78 Z701 78)⟩,⟨(R Z1472 u61 61),(R Z5143 u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2334,Z5836,Z2334,Z2334⟩,⟨Z3385,Z6907,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,(R Z7223 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z4632,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1770,Z5360,Z1770,Z1770⟩,⟨(R u52 Z2679 52),Z6194,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,Z7454,(R u4 Z341 4)⟩,⟨Z1195,(R (R Z4936 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1984,Z5552,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z6426,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4158,Z7688,(R u4 Z563 4)⟩,⟨Z1358,(R (R Z5022 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2228,(R (R Z5739 u103 103) u114 114),Z2228,Z2228⟩,⟨(R u128 Z3090 128),(R Z6674 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4376,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1528 96),Z5177,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2439,Z5870,Z2439,Z2439⟩,⟨Z3443,(R Z6968 u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3732,(R Z7262 u47 47),(R u68 Z171 68)⟩,⟨Z1101,(R Z4680 u114 114),Z1101,Z1101⟩,⟨(R u4 Z1827 4),Z5399,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6254,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4065 u15 15) u79 79),Z7502,(R u68 Z379 68)⟩,⟨Z1231,(R (R (R Z4955 u15 15) u79 79) u103 103),Z1231,Z1231⟩,⟨Z2052,(R Z5655 u103 103),Z2052,Z2052⟩,⟨(R u57 Z2926 57),Z6498,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4198,(R (R Z7727 u46 46) u47 47),(R (R Z622 u14 14) u15 15)⟩,⟨Z1391,(R (R Z5041 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2254,(R Z5770 u106 106),Z2254,Z2254⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6761 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z901,(R Z4489 u114 114),Z901,Z901⟩,⟨(R u96 Z1581 96),Z5218,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2484,Z6006,Z2484,Z2484⟩,⟨Z3501,(R (R Z7031 u46 46) u47 47),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34845 ok34845)
