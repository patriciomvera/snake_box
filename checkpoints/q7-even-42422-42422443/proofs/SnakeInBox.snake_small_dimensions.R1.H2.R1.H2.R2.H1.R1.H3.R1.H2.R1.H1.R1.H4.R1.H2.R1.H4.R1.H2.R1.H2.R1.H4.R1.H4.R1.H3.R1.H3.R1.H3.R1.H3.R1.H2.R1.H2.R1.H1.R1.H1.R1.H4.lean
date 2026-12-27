import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33104 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 16643981358) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1022435872601735188) (lf 1712209) (lf 1712209)) (node (lf 9150634525732254580904) (lf 7674566191972782178324) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1044959919931719728) (lf 122609976631495) (lf 122609976631495)) (node (lf 132506789224625) (lf 936831191234347030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782145171) (lf 139647037456462) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148527) (lf 1080981565829988436) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 7674521151578461880332) (lf 53332690034767) (lf 53332690034767)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 15100813457) (lf 100067101294636) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 136354475212896) (lf 7047028805) (lf 7047028805)) (node (lf 827491) (lf 6125039686479826386958) (lf 827491) (lf 827491)) (node (lf 3522847) (lf 7969885257028256448574) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 9371972909123995729972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178579089) (lf 1044959918186889238) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958115) (lf 7674638249566820237332) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 112159112134702) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 13690896460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865689) (lf 1022438074443595838) (lf 66526426865689) (lf 66526426865689)) (node (lf 679987) (lf 8560226081394077073430) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 14362001413) (lf 10805780629) (lf 10805780629)) (node (lf 1564833) (lf 1117019159478976596) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 747674507984289804) (lf 6376054863) (lf 6376054863)) (node (lf 1007675) (lf 990883183661121574) (lf 1007675) (lf 1007675))) (node (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 139654083887216) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644005) (lf 7010510423617259749390) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 8560280149878373056580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 34637770711055) (lf 1144014369366589494) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 747687706351681572) (lf 14698569923) (lf 14698569923)) (node (lf 7315497005) (lf 8191210134026410508308) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 9372062994310682837068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454455960) (lf 990910671921840216) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9224480056518695862450) (lf 855771894291857440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241394709) (lf 15301927012) (lf 6241394709) (lf 6241394709)) (node (lf 97926681079912863791333380) (lf 123159664394326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338137) (lf 7305793435686459179020) (lf 6510338137) (lf 6510338137)) (node (lf 8523817057) (lf 8117423173124600873008) (lf 8523817057) (lf 8523817057))) (node (node (lf 88858040197222780681601030) (lf 1008906378532012078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 1022439170599796748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 1044913185855340558) (lf 128108608413863) (lf 128108608413863)) (lf 3522871))) (node (node (node (lf 1253521) (lf 3359091) (lf 1253521) (lf 1253521)) (node (lf 132503030833297) (lf 918836583800078394) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1022421580158320678) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735119) (lf 7969714098252183502870) (lf 8523735119) (lf 8523735119))) (node (node (lf 1728659) (lf 963882479503720524) (lf 1728659) (lf 1728659)) (node (lf 33539064487979) (lf 1144034160575987790) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321755) (lf 8117206980551277395980) (lf 6510321755) (lf 6510321755)) (node (lf 8523800679) (lf 8560172043696106668064) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612431) (lf 16643981319) (lf 6375612431) (lf 6375612431)) (node (lf 98531217821735768226848774) (lf 123159932829786) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 7674512145478718750734) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326217) (lf 999906875724562492) (lf 3326217) (lf 3326217))) (node (node (lf 3288670245) (lf 688174) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 1022438071222370318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205487591464) (lf 8117540248023215046670) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 8855274923874838855732) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412361) (lf 1044959918052671508) (lf 53331750412361) (lf 53331750412361)) (node (lf 892971) (lf 8560009907512451268628) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 3211649) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6863008549520194945170) (lf 139650460008506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068439) (lf 138001863180348) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919390896) (lf 7674701301061115166742) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870385950048390) (lf 126452897726548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705583) (lf 14630469716) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 720652910220017676) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466164312) (lf 855774093315112996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9371981942711529554020) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 7231844330904412749838) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 8191291221909447508030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 9372026952319524274228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 1022413883174158368) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859787) (lf 855765297222090772) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 117656670355502) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544503578646) (lf 119860458373196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 1022438074846249028) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007267) (lf 8191345243114743496726) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 14630469637) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 16107044948) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 8117360102938608271372) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 7969849215037097885734) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565667) (lf 131952938975276) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 1022399588180606988) (lf 13758980291) (lf 13758980291)) (node (lf 8707908163813707907236) (lf 8560036925811680657422) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244337) (lf 8191327255104513048646) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3539303) (lf 335897) (lf 335897)) (node (lf 91277957943850287122137102) (lf 117659958689846) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972369429) (lf 1022421580024102948) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906676941) (lf 8117504222524730900500) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 1499305) (lf 688206) (lf 1499305) (lf 1499305)) (node (lf 12765696389844770185290) (lf 1044959922616074328) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 8121131061) (lf 972865486348320800) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093812749) (lf 1117019160485757030) (lf 4093812749) (lf 4093812749)) (node (lf 125907840344261) (lf 9150611998930776129622) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338081) (lf 8117504218126684389388) (lf 6510338081) (lf 6510338081)) (node (lf 211114689167456) (lf 8191291214212866113584) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 100616656707747) (lf 1080966172666970158) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082829) (lf 1022398488803180558) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 8117423154432903200782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723))) (node (node (node (lf 1646745) (lf 3506547) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 1080966172667134010) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1022435873809694758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114734831) (lf 738672806287671318) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 13691297868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104750433446281258) (lf 1080989262411497550) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555767885) (lf 6493920523659648335884) (lf 53332555767885) (lf 53332555767885)) (node (lf 7986798647) (lf 7969930276531855818784) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858199) (lf 17046741118) (lf 6375858199) (lf 6375858199)) (node (lf 963880284776317062) (lf 131956025983066) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123710025179297) (lf 5903633721598635327502) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 972891874627551292) (lf 3326229) (lf 3326229))) (node (node (lf 11879653543) (lf 1080981565829988398) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 1022399588717477908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 8560289127390813863950) (lf 132506789404873) (lf 132506789404873)) (lf 3440973)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1008905279020630068) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1022431474689376278) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811051) (lf 7305649324896429572116) (lf 811051) (lf 811051))) (node (node (lf 3154255887) (lf 1105925) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950764785684) (lf 1117004865827618892) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076770979996205891734) (lf 124809065988156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958547) (lf 7305793441184017317910) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1089620) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 15033172052) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 7969714092754625363980) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238745) (lf 8117423166527531106340) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8338730055520019054755) (lf 1116987273641623596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 9372063007504822370404) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 8117288046444081840142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 8560280146579838173246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 8264979114614571089974) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8855446076609772716176) (lf 1022425977802244128) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1663147) (lf 990873288056471572) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 131950455947310) (lf 3288604689) (lf 3288604689)) (node (lf 12282388647) (lf 9150611993433217990732) (lf 12282388647) (lf 12282388647)) (node (lf 136903762043033) (lf 1022435875957178438) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023651) (lf 7010510433512864399392) (lf 2023651) (lf 2023651))) (node (node (lf 12483444874) (lf 15033475168) (lf 12483444874) (lf 12483444874)) (node (lf 13624729795) (lf 17046683732) (lf 13624729795) (lf 13624729795)) (node (lf 123160269373654) (lf 936825693676208140) (lf 123160269373654) (lf 123160269373654)) (node (lf 140204310257855) (lf 855780690384879664) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 792710506875322380) (lf 14698504331) (lf 14698504331)) (node (lf 57731273252903) (lf 8117360104038119899150) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 8191327260602071187536) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 125356540198966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 1130522264732368932) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 8560262109091584475156) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (node (lf 1482905) (lf 1080981565829988430) (lf 1482905) (lf 1482905)) (node (lf 14832853203) (lf 5460875833932270125068) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 7674701306558673305632) (lf 16712114405) (lf 16712114405))) (node (node (lf 1279072873855746060) (lf 1144040758115811430) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1026932878448541828) (lf 126458199326806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510321745) (lf 8191345237617185357836) (lf 6510321745) (lf 6510321745)) (node (lf 3514795) (lf 891817184522125372) (lf 3514795) (lf 3514795))) (node (node (lf 1035920284480454790) (lf 13690830894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1022408384407977998) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243941) (lf 8560172033800502018062) (lf 62129454243941) (lf 62129454243941)) (lf 3350935))) (node (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 3691405347) (lf 12482936890) (lf 3691405347) (lf 3691405347)) (node (lf 122610110882003) (lf 138000520937520) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584194665) (lf 792716001816215574) (lf 7584194665) (lf 7584194665))) (node (node (lf 98966248267908) (lf 117656804573262) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824107) (lf 1144040757645852750) (lf 12550824107) (lf 12550824107)) (node (lf 123709890977997) (lf 8117234002149041668108) (lf 123709890977997) (lf 123709890977997)) (node (lf 16712130775) (lf 8117540257918819696672) (lf 16712130775) (lf 16712130775))) (node (node (lf 10551960982613844475918) (lf 963864884029014060) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1035945575395639430) (lf 8486529217773582450784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890896033) (lf 7010438366023221690382) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 990910671452045372) (lf 3277079) (lf 3277079))) (node (node (lf 1384613) (lf 1080987063388209198) (lf 1384613) (lf 1384613)) (node (lf 52232238784527) (lf 792714904921833492) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789388489) (lf 7231799298206673846292) (lf 132506789388489) (lf 132506789388489)) (lf 3408207)))) (node (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 59927477755949) (lf 119858847760436) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085556937) (lf 1022438071759241238) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941731) (lf 7010510426915794632724) (lf 1941731) (lf 1941731))) (node (node (lf 79174434898054) (lf 11543814188) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148056213) (lf 1026932871938080844) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348821) (lf 1022424880303865918) (lf 53332287348821) (lf 53332287348821)) (node (lf 974899) (lf 8191246163922941165590) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 1026938371845161046) (lf 10268893333) (lf 10268893333)) (node (lf 17114325175) (lf 1117018059967332436) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451407) (lf 6493992581253686394892) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933528) (lf 8191147093527231856678) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 55528894308389) (lf 117659287601196) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 136354877866086) (lf 15638077641) (lf 15638077641)) (node (lf 107598678058756990325784612) (lf 738668408241160206) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522861) (lf 8191291225207982391364) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 9371864823832450269238) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1022439171941974048) (lf 6107619411) (lf 6107619411)) (node (lf 7584194637) (lf 7305766418486741418004) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 139646903238702) (lf 10805715087) (lf 10805715087)) (node (lf 16577454263) (lf 126457528238156) (lf 16577454263) (lf 16577454263)) (node (lf 1008925627905540248) (lf 1022435876628267088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056403) (lf 7674638256163890004000) (lf 2056403) (lf 2056403))) (node (node (lf 119859250872458) (lf 1117018060974129252) (lf 119859250872458) (lf 119859250872458)) (node (lf 55531042021443) (lf 119861129461846) (lf 55531042021443) (lf 55531042021443)) (node (lf 139652943790294) (lf 1044912086343712780) (lf 139652943790294) (lf 139652943790294)) (node (lf 1148555360443547838) (lf 972874282441343024) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113757855876) (lf 918834384642424878) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726957799) (lf 936826793187835918) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408183) (lf 8191345279398627213400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 11879686313) (lf 131953610063926) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 1044959919126413348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584210991) (lf 720658407778156566) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237139) (lf 12482723845) (lf 1237139) (lf 1237139)) (node (lf 2039977) (lf 1008926169741606990) (lf 2039977) (lf 2039977)) (node (lf 9224371956933029675210) (lf 639588116927201292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523817079) (lf 7305793446681575456800) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780943) (lf 16107044871) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 136353804124246) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 6124985643284297842702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 999903577189630012) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 136347495546926) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 1022424877082640398) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454243913) (lf 7969930266636251168782) (lf 62129454243913) (lf 62129454243913)) (lf 3260741))) (node (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 123157785346106) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1022435874480783408) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129454063665) (lf 8191147084731138834454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838921751) (lf 638981) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 17046683726) (lf 4094124077) (lf 4094124077)) (node (lf 14832845004) (lf 6493929530858903093260) (lf 14832845004) (lf 14832845004)) (node (lf 16577781975) (lf 8560289137286418513952) (lf 16577781975) (lf 16577781975))) (node (node (lf 270353) (lf 8855247897879028072492) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 8855473106447699329120) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714764448) (lf 7969669057857863204878) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408159) (lf 1044957166320730172) (lf 3408159) (lf 3408159))) (node (node (lf 1908905) (lf 1144039658134208558) (lf 1908905) (lf 1908905)) (node (lf 100949364581849158054887438) (lf 1022424877485293588) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136905372803241) (lf 8191029990041315360788) (lf 136905372803241) (lf 136905372803241)) (lf 3539279))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 17046683694) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 972858891627593748) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052579047833768) (lf 7969714097152671875092) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5167751181) (lf 3473791) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 124807320944700) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 972859988790181910) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 819738705199775878) (lf 117656804573268) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341815) (lf 1117010363385823316) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701915) (lf 8117243009348296425484) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121147481) (lf 792723698397610020) (lf 8121147481) (lf 8121147481))) (node (node (lf 123156108083344) (lf 9371765739143089799212) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 139653010145376) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 8117459209618201296958) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 1022407286104293408) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056431) (lf 7969786154746709934100) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 8926117934) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1144026463994544204) (lf 1499191) (lf 1499191)) (node (lf 103971162662587912732344344) (lf 1022425980218163268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111830139851395718072385586) (lf 8117540252421261557782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253525) (lf 14362386518) (lf 1253525) (lf 1253525)) (node (lf 12819243169) (lf 15435874388) (lf 12819243169) (lf 12819243169)) (node (lf 8523604055) (lf 792710504258076684) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 999890383050080294) (lf 2089211) (lf 2089211))) (node (node (lf 95119098552483) (lf 9371972904725949218860) (lf 95119098552483) (lf 95119098552483)) (node (lf 6107537483) (lf 139654620758136) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 7969741115451901263886) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506479) (lf 8560289157077627813956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 1008906378532257846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 1022413883442593828) (lf 14698569875) (lf 14698569875)) (node (lf 16175177957) (lf 8117450179329202356244) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 1499317) (lf 139651667968076) (lf 1499317) (lf 1499317)) (node (lf 1794139) (lf 1022438076188426328) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 882793492458733600) (lf 2007157) (lf 2007157))) (node (node (lf 4093911053) (lf 1144039658604183652) (lf 4093911053) (lf 4093911053)) (node (lf 97926681115941660810297348) (lf 9371954913417183887446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 7969876222341210996748) (lf 53332690018337) (lf 53332690018337)) (node (lf 8523751521) (lf 8191210149419573297200) (lf 8523751521) (lf 8523751521))) (node (node (lf 88859811084653856798556166) (lf 12214255662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 1130525561656688652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 7305766415188206534670) (lf 135805189808295) (lf 135805189808295)) (lf 3359035))) (node (node (node (lf 1384593) (lf 3391859) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 112162668904506) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735087) (lf 8117288050842128351254) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704458261) (lf 1035940073541779532) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665770) (lf 1035951066443415630) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 8190993956846249820172) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858209) (lf 16644104312) (lf 6375858209) (lf 6375858209)) (node (lf 118210990497987) (lf 9371954915616207143002) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212113) (lf 7969660050658608447502) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178773) (lf 972886377069330492) (lf 3178773) (lf 3178773))) (node (node (lf 7046766629) (lf 139646433132590) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 1130524462279262222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404901) (lf 8191327224318187470862) (lf 132506789404901) (lf 132506789404901)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 102266661453876) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 1022408384944848918) (lf 62128917192783) (lf 62128917192783)) (node (lf 909411) (lf 6125057704176870785044) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 3244417) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1008918473160114252) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 124807857881148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367650955440) (lf 7969849206241004863510) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 131950455947348) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1026943867054456916) (lf 8523341883) (lf 8523341883)) (node (lf 6510338135) (lf 7010483400919983849484) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 936838887815741476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013838499) (lf 963864884029276204) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 131956697071716) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 7305631307199385174030) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 8117540274411494113342) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 136351522422836) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823225868432) (lf 124805307662368) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859755) (lf 882786895388966932) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 117656804573230) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 123158993305676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930391) (lf 1022439174357893188) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007251) (lf 8560280124589605617686) (lf 2007251) (lf 2007251))) (node (node (lf 1777817) (lf 14630821978) (lf 1777817) (lf 1777817)) (node (lf 13356277955) (lf 1144046255204073556) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 8191147079233580695564) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523800639) (lf 8117423167627042734118) (lf 8523800639) (lf 8523800639))) (node (node (lf 125906229436579) (lf 9372026947921477763116) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 1022405085738827788) (lf 14698520779) (lf 14698520779)) (node (lf 9003056068993060733092) (lf 792711603769704462) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 8560262136579375169606) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598057) (lf 3309929) (lf 598057) (lf 598057)) (node (lf 91277957943849737030778894) (lf 119858981978166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 1022424878559035428) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906676909) (lf 8191291198819703324692) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252850316) (lf 1080963975187660854) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499289) (lf 139646433132622) (lf 1499289) (lf 1499289)) (node (lf 12765696388745191374922) (lf 1022439175968505948) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 7852564565) (lf 990879885126238240) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241296397) (lf 15435874309) (lf 6241296397) (lf 6241296397)) (node (lf 918844288368394372) (lf 125358687682646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800657) (lf 8191291194421656813580) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 8560280138883256778800) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 12482723886) (lf 127005875314855) (lf 127005875314855)) (node (lf 121509793849541) (lf 1022399588314824718) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076843046387410583718) (lf 8191210130727875624974) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491))) (node (node (node (lf 1646761) (lf 3539315) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 12482887738) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1022438072832983078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718439) (lf 8117306065240637866006) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572884127876) (lf 13691314252) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 15301640270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321749) (lf 666609714691473420) (lf 6510321749) (lf 6510321749)) (node (lf 7986667575) (lf 8117504229121800667168) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858191) (lf 17046683655) (lf 6375858191) (lf 6375858191)) (node (lf 1035937878814244998) (lf 136354072559706) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025113761) (lf 6124994650483552600078) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 990906273405468732) (lf 3162391) (lf 3162391))) (node (node (lf 1384615) (lf 14362001454) (lf 1384615) (lf 1384615)) (node (lf 8707854109071898083468) (lf 1022405086275698708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 5903633724897170210836) (lf 132506789404841) (lf 132506789404841)) (lf 3457357)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 12080283700) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901283135817486237712) (lf 972859989528608790) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 614443) (lf 7674584206371291693076) (lf 614443) (lf 614443))) (node (node (lf 5301739535) (lf 1089543) (lf 5301739535) (lf 5301739535)) (node (lf 11363716796102272647188) (lf 13690847308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061472918) (lf 124809334456380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958515) (lf 8191237156723686408214) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 1106004) (lf 2214797333) (lf 2214797333)) (node (lf 8523341871) (lf 1144037459110920276) (lf 8523341871) (lf 8523341871)) (node (lf 52232909938767) (lf 8117288045344570212364) (lf 52232909938767) (lf 52232909938767)) (node (lf 16712114409) (lf 7969876235535350530084) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 139653278580836) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 8191075022739054264334) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 8117459212916736180292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 102266795671606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1022431475360464928) (lf 1728595) (lf 1728595)) (node (lf 9224444023323630321834) (lf 999880487445430292) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 376837) (lf 5436088337) (lf 5436088337)) (node (lf 12282388631) (lf 125358016593996) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930377) (lf 1022438074980466758) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023635) (lf 8117315077937450762272) (lf 2023635) (lf 2023635))) (node (node (lf 14630928522) (lf 15033491552) (lf 14630928522) (lf 14630928522)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479638) (lf 972854491232043020) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140203773386943) (lf 882802288551755824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412490009117514285188) (lf 1080962874132037678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 1022413881831981068) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798918) (lf 8191147080333092323342) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 8191345275000580702288) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 11216124826914795126800) (lf 9371972910223507357750) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51132995510293) (lf 1022438072698765348) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211047) (lf 8191345242015231868948) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220755) (lf 12214919222) (lf 1220755) (lf 1220755)) (node (lf 2039989) (lf 1117010363385823310) (lf 2039989) (lf 2039989)) (node (lf 14832853195) (lf 5534662810227242549260) (lf 14832853195) (lf 14832853195)) (node (lf 16712114357) (lf 8117423164328507850784) (lf 16712114357) (lf 16712114357))) (node (node (lf 1279072875734892564) (lf 1144040758250029158) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 1026932878649892996) (lf 9150666042126304673878) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555735073) (lf 5534689832924518449166) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 936853181466918972) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 5637783598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 7969885230639977381902) (lf 66527500755045) (lf 66527500755045)) (lf 3547567))) (node (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 3691405331) (lf 8855401027962940342330) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 1022421580829409328) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722499121) (lf 7674638250666331865110) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 123154362794062) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 16107044942) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160135155916) (lf 8191020978444014092300) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114783975) (lf 8191327234213792120864) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288081174635397134) (lf 1080958476085477420) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1646665) (lf 8855464099248444571744) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 7231799294908138962958) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 999917870841004092) (lf 3293463) (lf 3293463))) (node (node (lf 15637749925) (lf 15033172014) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 1022413882368851988) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789388457) (lf 7674521155976508391444) (lf 132506789388457) (lf 132506789388457)) (lf 3440975)))) (node (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 123157382692916) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579145) (lf 1130524462816133142) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056429) (lf 7969741118750436147220) (lf 2056429) (lf 2056429))) (node (node (lf 79174434898054) (lf 11543830572) (lf 79174434898054) (lf 79174434898054)) (node (lf 16443154597) (lf 1035940071327039564) (lf 16443154597) (lf 16443154597)) (node (lf 66526426882133) (lf 972881979761164350) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007699) (lf 8560181045397803286550) (lf 1007699) (lf 1007699))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866551) (lf 15301640276) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376087631) (lf 738667308729532428) (lf 6376087631) (lf 6376087631)) (node (lf 2056315) (lf 8560081975002093977638) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 9372063008604333998182) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076771388835266596) (lf 7674584203072756809742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 8560226106682844512324) (lf 3359023) (lf 3359023)))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 963870381587415094) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 1130525562998865952) (lf 14698602707) (lf 14698602707)) (node (lf 7584194605) (lf 7674701299961603538964) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 139647037456430) (lf 11879456911) (lf 11879456911)) (node (lf 12282290327) (lf 9150666036628746534988) (lf 12282290327) (lf 12282290327)) (node (lf 1117015867454570648) (lf 1022438075651555408) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859795) (lf 8117360113933724549152) (lf 1859795) (lf 1859795))) (node (node (lf 119859250872458) (lf 15301640197) (lf 119859250872458) (lf 119859250872458)) (node (lf 55531042054213) (lf 9371927891819419615318) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 7674701295563557027852) (lf 1843297) (lf 1843297)) (node (lf 1148555359906676926) (lf 990888681219260464) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368103) (lf 100060793061422) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 1022431474018287628) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407277777095) (lf 972855590743670798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 8560280160873489334360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3457393) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 9372026953419035902006) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726246480931749908) (lf 1022413883576811558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523735143) (lf 7010483406417541988374) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 12483338298) (lf 12013723795) (lf 12013723795)) (node (lf 2039961) (lf 1080983764853276750) (lf 2039961) (lf 2039961)) (node (lf 1810525) (lf 7010402336126691033100) (lf 1810525) (lf 1810525)) (node (lf 8121147495) (lf 7674728328156437577760) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128791) (lf 16107233392) (lf 4228128791) (lf 4228128791)) (node (lf 56630687948871) (lf 9372062999808240975958) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288929) (lf 666610814203101198) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 1044939574134423612) (lf 3227913) (lf 3227913))) (node (node (lf 2751782949) (lf 639022) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1022425976594284558) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642341) (lf 8117504219226196017166) (lf 66528037642341) (lf 66528037642341)) (lf 3293509))) (node (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 9371954898024021098554) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1022438073504071728) (lf 135804250415303) (lf 135804250415303)) (node (lf 7583965233) (lf 8560081966206000955414) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546404981246148614) (lf 1089614) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 1008923970718318676) (lf 4094074925) (lf 4094074925)) (node (lf 15034196172) (lf 675616913946230796) (lf 15034196172) (lf 15034196172)) (node (lf 16577781943) (lf 747687702123823140) (lf 16577781943) (lf 16577781943))) (node (node (lf 794657) (lf 98967589650476) (lf 794657) (lf 794657)) (node (lf 7047028807) (lf 126458870415456) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714698912) (lf 8117243010447808053262) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440927) (lf 7969876249829001691198) (lf 3440927) (lf 3440927))) (node (node (lf 1400875) (lf 15435874350) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1022425976996937748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 6493974571253223391252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244369))))) (node (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 100067638165556) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434573) (lf 1022438071625023508) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150666052578913616040) (lf 8117288049742616723476) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 9372026955618059157562) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 124807723647036) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587504) (lf 990874387568099350) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 123154362794068) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 14362001492) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338139) (lf 8191029985643268849676) (lf 6510338139) (lf 6510338139)) (node (lf 8121131097) (lf 8191147092427720228900) (lf 8121131097) (lf 8121131097))) (node (node (lf 2617548835) (lf 8855274919476792344620) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 9150621013826612281444) (lf 7047094345) (lf 7047094345)) (node (lf 811075) (lf 720654009731645454) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 8191246185913173721150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 9371981916323250487348) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 1130493677161185312) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958091) (lf 8117360107336654782484) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 9060335662) (lf 2214731791) (lf 2214731791)) (node (lf 34638307581975) (lf 9150548943038434689100) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 1022431477776384068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023669) (lf 8191327228716233981974) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 14362402902) (lf 14563877013) (lf 14563877013)) (node (lf 1450145) (lf 1144040757645852756) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 7231916387398939181068) (lf 8523604047) (lf 8523604047)) (node (lf 2056411) (lf 1044926379994873894) (lf 2056411) (lf 2056411))) (node (node (lf 125905424130211) (lf 126455380754476) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107553867) (lf 1022395190134030348) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229124) (lf 8117315068041846112270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522863) (lf 8117504250012521594950) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 12214501430) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 981902380672499858) (lf 124805576097828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177933) (lf 8117459186528457113620) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 100064618463286) (lf 11879587985) (lf 11879587985)) (node (lf 12282405017) (lf 117653516222542) (lf 12282405017) (lf 12282405017)) (node (lf 104576584825608357357961290) (lf 1022439175700070488) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131109) (lf 891800691847692320) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241394701) (lf 1144039658738401380) (lf 6241394701) (lf 6241394701)) (node (lf 97926681115943860034904068) (lf 8486529212276024311894) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338129) (lf 8191237151226128269324) (lf 6510338129) (lf 6510338129)) (node (lf 8121098337) (lf 7969876242132420296752) (lf 8121098337) (lf 8121098337))) (node (node (lf 88859811120682653817520134) (lf 102259816349742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114897932) (lf 1044959917515800588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266394310) (lf 7674701296663068655630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803))) (node (node (node (lf 1646737) (lf 3424627) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 9371864826031473524794) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449731119) (lf 8191075027137100775446) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704687637) (lf 1117004866834595916) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751533025091634) (lf 15033172046) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869909) (lf 5534689831825006821388) (lf 6241869909) (lf 6241869909)) (node (lf 8523800631) (lf 8117459193125526880288) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228046863) (lf 1144050653854679160) (lf 4228046863) (lf 4228046863)) (node (lf 127008023060679) (lf 125358956118106) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212065) (lf 8117234003248553295886) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195157) (lf 990900775847247932) (lf 3195157) (lf 3195157))) (node (node (lf 7046832169) (lf 1008923970718318638) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1022439170734014478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835916005) (lf 8191345238716696985614) (lf 136904835916005) (lf 136904835916005)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 1022424877619511318) (lf 62127843434513) (lf 62127843434513)) (node (lf 909355) (lf 738671706776043540) (lf 909355) (lf 909355))) (node (node (lf 918828891447050372) (lf 3277185) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661720085) (lf 1035940071326990412) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 138001997414460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085497268139327664) (lf 8117423158830949711894) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 136348502523988) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 1035951066443415636) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701903) (lf 7231844329804901122060) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712130793) (lf 990882084149493796) (lf 16712130793) (lf 16712130793))) (node (node (lf 11476983971) (lf 1035922479140945964) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 9372026978707803340900) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 7674566188674247294990) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 8191327250706466537534) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 9372062981116543303732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653840) (lf 1022421579755667488) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056395) (lf 936830091722719252) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 125353251864622) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 8486529206778466173004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509721) (lf 1044959921273897028) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007219) (lf 8560289131788860375062) (lf 2007219) (lf 2007219))) (node (node (lf 14698373267) (lf 14630838362) (lf 14698373267) (lf 14698373267)) (node (lf 13624713411) (lf 16643981396) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 8560081960708442816524) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523604031) (lf 8191210143922015158310) (lf 8523604031) (lf 8523604031))) (node (node (lf 99517413531813) (lf 136350985551916) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 1022407284762116108) (lf 13758980235) (lf 13758980235)) (node (lf 9003074083391570215076) (lf 7010555459613533536270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 8560280150977884684358) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 1022431475628900388) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906480301) (lf 8560226080294565445652) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 12214255621) (lf 1204243) (lf 1204243)) (node (lf 2039991) (lf 1008923970718318670) (lf 2039991) (lf 2039991)) (node (lf 12765696389844703002698) (lf 1044959922884509788) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 7852564533) (lf 999887084515196960) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241624085) (lf 15436128358) (lf 6241624085) (lf 6241624085)) (node (lf 8412634141899923931268) (lf 8855473100950141190230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321753) (lf 8560226075896518934540) (lf 6510321753) (lf 6510321753)) (node (lf 3416479) (lf 8560289146082511536176) (lf 3416479) (lf 3416479))) (node (node (lf 127005875298467) (lf 112155421147182) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1022405085873045518) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 8560145012202737745934) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 1144016568389845050) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 1044959919260631078) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139654084813030) (lf 7010510428015306260502) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 810731505810817156) (lf 1144026464464650316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819325107) (lf 1080990361923141710) (lf 12819325107) (lf 12819325107)) (node (lf 6510321741) (lf 7010429357724455305228) (lf 6510321741) (lf 6510321741)) (node (lf 17114800375) (lf 8191291205416773091360) (lf 17114800375) (lf 17114800375))) (node (node (lf 1288081174635479062) (lf 17046757502) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 8486466154191170060422) (lf 9372063002007264231514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 6493929531958414721038) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 999913472794427452) (lf 3211543) (lf 3211543))) (node (node (lf 15637749927) (lf 1144031961552699438) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784583) (lf 747678908648046612) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835915977) (lf 675621311992741908) (lf 136904835915977) (lf 136904835915977)) (lf 3490125)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1144013269855010868) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 1022435872735952918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 109412288176133264657432618) (lf 8560027921910960783380) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5301985295) (lf 139647037456389) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950764670996) (lf 963882476215369804) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798001593970114710) (lf 127558583386172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974947) (lf 7969885235038023893014) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 139646903238740) (lf 5972893717) (lf 5972893717)) (node (lf 12819325111) (lf 1035953265466703956) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 8191075021639542636556) (lf 69825364451415) (lf 69825364451415)) (node (lf 16712114393) (lf 792724797909237798) (lf 16712114393) (lf 16712114393))) (node (node (lf 29140078370853) (lf 1144008871808499756) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 131956831289446) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 8560009904213916385294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 7969930296323065118788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 918834384776822838) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1022435873407041568) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 1044916484390223892) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1089582) (lf 5436219409) (lf 5436219409)) (node (lf 12819292327) (lf 8855473095452583051340) (lf 12819292327) (lf 12819292327)) (node (lf 136904298930329) (lf 1022439174492110918) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023603) (lf 8191102054232423186464) (lf 2023603) (lf 2023603))) (node (node (lf 14631256210) (lf 1035953267681312868) (lf 14631256210) (lf 14631256210)) (node (lf 8338874188302428700867) (lf 8855419057754612645974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139653010940122) (lf 990868890009960460) (lf 139653010940122) (lf 139653010940122)) (node (lf 1148555360443678942) (lf 891809487940714544) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526037914533249156) (lf 12080021550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 124803965485068) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798886) (lf 8560081961807954444302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 8560280156475442823248) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384583) (lf 3506539) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795094032) (lf 9150620988537844842550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400632900) (lf 1022439172210409508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523751535) (lf 8560280123490093989908) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 1144014369836744758) (lf 12013707411) (lf 12013707411)) (node (lf 16711590057) (lf 14362001486) (lf 16711590057) (lf 16711590057)) (node (lf 14967070931) (lf 5903597691702104670220) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 8191210140623480274976) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279072875734892556) (lf 16107044869) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 6510321697) (lf 5903624714399380570126) (lf 6510321697) (lf 6510321697)) (node (lf 3383707) (lf 972881979022753852) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981128999046) (lf 117653516173358) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301325) (lf 124804099702798) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498665) (lf 8117459183229922230286) (lf 57731273498665) (lf 57731273498665)) (lf 3178821))) (node (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 117660227125306) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 1022424879364341808) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584161873) (lf 7969786155846221561878) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691192343) (lf 131950321729614) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504365) (lf 16643981390) (lf 33539064504365) (lf 33539064504365)) (node (lf 15034196186) (lf 8559955859918876213260) (lf 15034196186) (lf 15034196186)) (node (lf 17114783959) (lf 8191345248612301635616) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 11543101484) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 125359358771296) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764496) (lf 7305586271203111387150) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490077) (lf 999920069864292412) (lf 3490077) (lf 3490077))) (node (node (lf 1450153) (lf 1144037459110920238) (lf 1450153) (lf 1450153)) (node (lf 52232104501263) (lf 124804502355988) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835899593) (lf 7969669061156398088212) (lf 136904835899593) (lf 136904835899593)) (lf 3457359)))) (node (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 9371954894725486215220) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353741) (lf 999881587292880918) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941707) (lf 8117315071340380995604) (lf 1941707) (lf 1941707))) (node (node (lf 9664848006) (lf 1144008872278605868) (lf 9664848006) (lf 9664848006)) (node (lf 16443154581) (lf 1080976068271833164) (lf 16443154581) (lf 16443154581)) (node (lf 66526963769431) (lf 1022435875420307518) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 8117504223624242528278) (lf 811091) (lf 811091))) (node (node (lf 1253527) (lf 1080981567373705302) (lf 1253527) (lf 1253527)) (node (lf 139650796044470) (lf 1144039658134208596) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604059) (lf 7674584201973245181964) (lf 8523604059) (lf 8523604059)) (node (lf 1040507) (lf 855775192826740774) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 123156845821996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443769540) (lf 139653412798566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307766132933) (lf 6494001589552452780046) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408175) (lf 8117540277710028996676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 1008906378532208694) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (node (lf 7315693645) (lf 7969849205141493235732) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 12080021509) (lf 14026940559) (lf 14026940559)) (node (lf 16577388711) (lf 131955086458956) (lf 16577388711) (lf 16577388711)) (node (lf 1117012018962432152) (lf 1022439175163199568) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1859763) (lf 8191147090228696973344) (lf 1859763) (lf 1859763))) (node (node (lf 2214764557) (lf 15301910628) (lf 2214764557) (lf 2214764557)) (node (lf 55531042086981) (lf 8486511197877514797142) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338141) (lf 8117423153333391573004) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 999895880608219184) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628540153895) (lf 100061195714606) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458639373) (lf 1022435872064864268) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805324288199) (lf 990869989521588238) (lf 135805324288199) (lf 135805324288199)) (lf 3473719))) (node (node (node (lf 1384581) (lf 3482023) (lf 1384581) (lf 1384581)) (node (lf 11879686289) (lf 136351656640566) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 124805710315558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449927759) (lf 7231844335302459260950) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (node (lf 1116992775226982552) (lf 1117012562409111630) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 53332555817045) (lf 7231763265011608305676) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147479) (lf 8117450185926272122912) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612439) (lf 16643981317) (lf 6375612439) (lf 6375612439)) (node (lf 98530627489893313900199942) (lf 139652339056726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510223393) (lf 7010429358823966933006) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 972885277557686332) (lf 3260681) (lf 3260681))) (node (node (lf 3288670247) (lf 139646433083438) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1022431474152505358) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 8191291195521168441358) (lf 62129454227529) (lf 62129454227529)) (lf 3342661))) (node (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022439173015715888) (lf 119311441649815) (lf 119311441649815)) (node (lf 111225344864161882050265136) (lf 855766396733718550) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118207768879251) (lf 638983) (lf 118207768879251) (lf 118207768879251)) (node (lf 1423171021246464044) (lf 1026938369496236116) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1826911) (lf 7010438364923710062604) (lf 1826911) (lf 1826911)) (node (lf 16577650871) (lf 7231871364596804927524) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830169) (lf 819749695416352812) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 9371981940512506298464) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976446263456) (lf 8191029986742780477454) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473695) (lf 8117450202418946539582) (lf 3473695) (lf 3473695))) (node (node (lf 3154485291) (lf 16107044910) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929432590) (lf 1022431474555158548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 720657308266528788) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260753))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 9371765743541136310324) (lf 11611234443) (lf 11611234443)) (node (lf 44535523155985) (lf 1022439171136667668) (lf 44535523155985) (lf 44535523155985)) (node (lf 893003) (lf 8191075026037589147668) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 107760394469436) (lf 122609976533143) (lf 122609976533143)) (node (lf 8892402629997261095088) (lf 999881586957058070) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963870386017198214) (lf 125353386082388) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228341807) (lf 1144031961552699476) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001999) (lf 6493974566855176880140) (lf 53332690001999) (lf 53332690001999)) (node (lf 8121032793) (lf 8560081973902582349860) (lf 8121032793) (lf 8121032793))) (node (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 126459138850916) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 7010483402019495477262) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 8117504245614475083838) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653896) (lf 1022408385615937568) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1958059) (lf 8560081965106489327636) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 9060384814) (lf 3288473615) (lf 3288473615)) (node (lf 11437512784544503578662) (lf 117661435084876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103972048137830297584074776) (lf 1022435875822960708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056437) (lf 8560262110191096102934) (lf 2056437) (lf 2056437))) (node (node (lf 1319065) (lf 1144031962157006934) (lf 1319065) (lf 1319065)) (node (lf 12752126112) (lf 1117024657037197396) (lf 12752126112) (lf 12752126112)) (node (lf 123710025195735) (lf 7674638245168773726220) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056379) (lf 7674701309857208188966) (lf 2056379) (lf 2056379))) (node (node (lf 99517413499043) (lf 9371981911925203976236) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107521035) (lf 1022398488668962828) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229092) (lf 8191102044336818536462) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211569) (lf 8117540278809540624454) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204817) (lf 3506535) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169870) (lf 8265105215404137693238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972369477) (lf 137999715631140) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177901) (lf 8191246162823429537812) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 100064618512438) (lf 14027071633) (lf 14027071633)) (node (lf 16711606453) (lf 131948912214094) (lf 16711606453) (lf 16711606453)) (node (lf 12765696389844770185298) (lf 1130525566756962392) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8121131093) (lf 936836688792485920) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241624097) (lf 1080990363466727526) (lf 6241624097) (lf 6241624097)) (node (lf 125907840311491) (lf 8855464093750886432854) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 8117459182130410602508) (lf 53332689952801) (lf 53332689952801)) (node (lf 1729451534196801632) (lf 8117504237917893689392) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 88859811120685952419553286) (lf 102260219002926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 666610816820346894) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 7969849201842958352398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955))) (node (node (node (lf 1384601) (lf 3473779) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 963872580610670650) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194343) (lf 8560009908611962896406) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840614172431630340) (lf 13690830853) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751533025091626) (lf 1144037459110920270) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241869901) (lf 5903624713299868942348) (lf 6241869901) (lf 6241869901)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375530511) (lf 17046683653) (lf 6375530511) (lf 6375530511)) (node (lf 127008023044291) (lf 126458467762266) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 8191020979543525720078) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 999907975236206652) (lf 3277077) (lf 3277077))) (node (node (lf 11342766245) (lf 1026938369496236078) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 1044959917650018318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 8560280120191559106574) (lf 136905372803303) (lf 136905372803303)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 12080234548) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1022425977131155478) (lf 62128917192781) (lf 62128917192781)) (node (lf 811083) (lf 7010501419716539875348) (lf 811083) (lf 811083))) (node (node (lf 918828891648401540) (lf 3309953) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716799950764785700) (lf 1080976068271784012) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798002144061571222) (lf 124808529051708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 8191210135125922136086) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 688133) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 1080987063388209236) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338127) (lf 7674566187574735667212) (lf 6510338127) (lf 6510338127)) (node (lf 16712130777) (lf 999889283538452516) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013854883) (lf 11543363628) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 136354743648356) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 7969714093854136991758) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8191345265104976052286) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 792728653582860428) (lf 139650057355316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 1022424878290599968) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056363) (lf 972858889278554132) (lf 2056363) (lf 2056363))) (node (node (lf 5435957261) (lf 126452763508782) (lf 5435957261) (lf 5435957261)) (node (lf 12819292339) (lf 8855464088253328293964) (lf 12819292339) (lf 12819292339)) (node (lf 136903762043081) (lf 1022431477910601798) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056439) (lf 738678303845810208) (lf 2056439) (lf 2056439))) (node (node (lf 14698373259) (lf 1035951068658057312) (lf 14698373259) (lf 14698373259)) (node (lf 14161584323) (lf 1144050653250650196) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479638) (lf 855760899175579660) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457101795695841518534718) (lf 8560145025396877279270) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 9372062976718496792620) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 1022408384273760268) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 8117540284307098763344) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 9371954895824997842998) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076821) (lf 1022435873675477028) (lf 51133264076821) (lf 51133264076821)) (node (lf 1080994217999302828) (lf 8191327227616722354196) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1543675923) (lf 12214902838) (lf 1543675923) (lf 1543675923)) (node (lf 1482921) (lf 1026938369496236110) (lf 1482921) (lf 1482921)) (node (lf 14967087323) (lf 1044959923018727518) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 1044923081459990560) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241624077) (lf 15436144742) (lf 6241624077) (lf 6241624077)) (node (lf 1026930679425286276) (lf 9150621006130030886998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800609) (lf 8191327223218675843084) (lf 53332555800609) (lf 53332555800609)) (node (lf 3482023) (lf 882809985133166652) (lf 3482023) (lf 3482023))) (node (node (lf 819747502366670982) (lf 1008918473160097838) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121509793849485) (lf 1022407284896333838) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 8191237152325639897102) (lf 1908841) (lf 1908841)) (lf 3244349))) (node (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 1008908577555513402) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 124806381404208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1974385) (lf 8191102048734865047574) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 9060384846) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819325099) (lf 15435874382) (lf 12819325099) (lf 12819325099)) (node (lf 6241820749) (lf 7231790286609372577804) (lf 6241820749) (lf 6241820749)) (node (lf 16712130791) (lf 8560226086891635212320) (lf 16712130791) (lf 16712130791))) (node (node (lf 1288081174635479054) (lf 94563234857004) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 1035945575462789254) (lf 139652607492186) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 123709890961569) (lf 675618013457858574) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 1044949469739221052) (lf 3227927) (lf 3227927))) (node (node (lf 11879653541) (lf 14630469678) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803301) (lf 7010438369321756573716) (lf 136905372803301) (lf 136905372803301)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 117659824472116) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901350691461164236816) (lf 990874388038123542) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958125) (lf 747678906030800916) (lf 1958125) (lf 1958125))) (node (node (lf 79174434898054) (lf 11543085061) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170917) (lf 1008918473160163404) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 138004279394364) (lf 1777753) (lf 1777753)) (node (lf 974931) (lf 8117459187627968741398) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 1008923973335646294) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 1080989262411497556) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 8560009903114404757516) (lf 6376087639) (lf 6376087639)) (node (lf 16712016089) (lf 8117360117232259432486) (lf 16712016089) (lf 16712016089))) (node (node (lf 55528357437477) (lf 8486466138791496826924) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 9372026979807314968678) (lf 14564335817) (lf 14564335817)) (node (lf 107598382910851810972958756) (lf 6125057700878335901710) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506477) (lf 8117504248913009967172) (lf 3506477) (lf 3506477)))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1022438072430329888) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 7231979442191768993812) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 1105966) (lf 9731956877) (lf 9731956877)) (node (lf 12819292311) (lf 9150621000632472748108) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570696) (lf 1044959921408114758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056419) (lf 792721499374354464) (lf 2056419) (lf 2056419))) (node (node (lf 14631256202) (lf 1080989263955099748) (lf 14631256202) (lf 14631256202)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 139653010940118) (lf 999876089398919180) (lf 139653010940118) (lf 139653010940118)) (node (lf 1148555360443678910) (lf 936845484885508144) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526040113556504708) (lf 1144013269854748718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132727140421) (lf 1022424876948422668) (lf 51132727140421) (lf 51132727140421)) (node (lf 108203214782563297027211302) (lf 855761998687207438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 8560289163674697580624) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 11216124826914660876304) (lf 126456051843126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632852) (lf 1130525563267301412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211023) (lf 6493974572352735019030) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 14161191059) (lf 14161191059)) (node (lf 16711590041) (lf 1144031961552699470) (lf 16711590041) (lf 16711590041)) (node (lf 14967070923) (lf 6051171644292049518604) (lf 14967070923) (lf 14967070923)) (node (lf 136355885383860) (lf 8560145022098342395936) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1279072875734794252) (lf 16107217008) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 56630151028807) (lf 9372026971011221946454) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510288977) (lf 6051198666989325418510) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 990896377800671292) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981061849222) (lf 123151745400878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 1022421578547707918) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 8191246159524894654478) (lf 66528037642343) (lf 66528037642343)) (lf 3195205))) (node (node (node (lf 1171595) (lf 3187075) (lf 1171595) (lf 1171595)) (node (lf 12282405043) (lf 119859250413626) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 1022431476434206768) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584161841) (lf 8117360108436166410262) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838675991) (lf 131950455947342) (lf 5838675991) (lf 5838675991)) (node (lf 4094124085) (lf 1144050653250650190) (lf 4094124085) (lf 4094124085)) (node (lf 123160135155916) (lf 5903633720499123699724) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114783927) (lf 8560280130087163756576) (lf 17114783927) (lf 17114783927))) (node (node (lf 270361) (lf 1144008871808188460) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 9371972933313251541088) (lf 5436416071) (lf 5436416071)) (node (lf 8302034753247350751392) (lf 7674521152677973508110) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 1044956066809086012) (lf 3522845) (lf 3522845))) (node (node (lf 15637815465) (lf 15301640238) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 1022421578950361108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 8117243013746342936596) (lf 136905372803273) (lf 136905372803273)) (lf 3490127)))) (node (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556881) (lf 1022439171270885398) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 792714902304587796) (lf 1941675) (lf 1941675))) (node (node (lf 9597698182) (lf 100064618266670) (lf 9597698182) (lf 9597698182)) (node (lf 134702322458773) (lf 1117004865827668044) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 990896378270679102) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 8191291199919214952470) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 1117010364392734806) (lf 14563877015) (lf 14563877015)) (node (lf 1564849) (lf 1080990361923141716) (lf 1564849) (lf 1564849)) (node (lf 69825364418639) (lf 8191093036038052151308) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007707) (lf 936839987327369254) (lf 1007707) (lf 1007707))) (node (node (lf 88255274378863047984037892) (lf 9371954890327439704108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 747675607495917582) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440943) (lf 8191345268403510935620) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 12214452278) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 7315693613) (lf 8117423157731438084116) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 12080685108) (lf 10805715085) (lf 10805715085)) (node (lf 16577388695) (lf 136353133035596) (lf 16577388695) (lf 16577388695)) (node (lf 9150593986187843141784) (lf 1044959922079203408) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 4093911061) (lf 15301640199) (lf 4093911061) (lf 4093911061)) (node (lf 97926090784102505085681668) (lf 8855446079352376918102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 8191210129628363997196) (lf 53332690018385) (lf 53332690018385)) (node (lf 8523817073) (lf 1044931877553012784) (lf 8523817073) (lf 8523817073))) (node (node (lf 56628540203047) (lf 963870381587218478) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 1022438071088152588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805324288167) (lf 999877188910546958) (lf 135805324288167) (lf 135805324288167)) (lf 3506487))) (node (node (node (lf 1646725) (lf 3539313) (lf 1646725) (lf 1646725)) (node (lf 16174686381) (lf 139650191573046) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 137999849848870) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 7674566193072293806102) (lf 7449927727) (lf 7449927727))) (node (node (lf 1466515) (lf 112159246368844) (lf 1466515) (lf 1466515)) (node (lf 1531963) (lf 14630469710) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 7674485122781442850828) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121147447) (lf 8191237162221244547104) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128783) (lf 16644087928) (lf 4228128783) (lf 4228128783)) (node (lf 98531217821732469624815622) (lf 8855446081551400173658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106389051217826615441096736) (lf 7231790287708884205582) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293449) (lf 990899676335603772) (lf 3293449) (lf 3293449))) (node (node (lf 7046766631) (lf 123151745450030) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 1022435872199081998) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500738633) (lf 8560226076996030562318) (lf 66527500738633) (lf 66527500738633)) (lf 3162439))) (node (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 9371972912422530613306) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 1130525564072607792) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074417) (lf 891795194289553430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782161559) (lf 1105998) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 1035945568885194836) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (node (lf 9372063017957162926262) (lf 7305658340891777351716) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15100813465) (lf 7896026213243641315372) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 131956428636256) (lf 5973286981) (lf 5973286981)) (node (lf 1013430876934635680) (lf 8559964868217642598414) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490079) (lf 7674737351848366751806) (lf 3490079) (lf 3490079))) (node (node (lf 3959791659) (lf 1144046255204073518) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644899552838074382) (lf 972858890016981012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 7010483405318030360596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p33104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x288c370842c988f0bd40cd8c46984b1c9c5058a79033631442ad8c248f8b1b843748a5e885b315c0ff87230e3610b415487b90f8221ec3e987c5110e0b8c17a8a2f0cb61cba216c7250e461c6c5258a5f149a28dc32d872f09be0e8c2164c5784da09bc5024c3b930e26944c089b10dca09bc32d872f05522f0e44087bb90e61eea297c7250e461ae435790d3092214bc62b8c7f198e30ec5e182150ab62672869c6b90d5e13f424790cea1a31b34432c87310ca1a8a867c7250e46432e8598b6f15f2144c5ae4c6398be432416d8c629ffb1b8432d8491091e13f41aa872f20be16ca631c5e721961c9c166831f21623ff446e894f116e234c1848c62a19b426c3e450cb8e4625b416d90b0a1871b9c23490450b6542ce86185152165430e59c851f15bd325e0948c8d818a01b2644c3091385317e42690c90d6e1abc31187270d0a1a0c86181f5019232240369011008a23742e3894f05a6097c4608c5f05ea226a644c72711b60b4c12f88bf19120bd444c4c89806200cc64b8c470b223222631c1bf18c5213686486b70c461a9c16d884d0bde1a1434185a50b4e07d4064803300da00440fa82d304be06c262fcc9718be16c4646484da192188c42681f50bf21a12864c6af0c461a9c2fb8683218b0e5c38c484d85b6431416d86230d121a142f384010e4a1c8c38d862f0e4e2e4c5b28a7d127a25045c3806d05a6196c06184250842287c11a8b7515d62acc4d081b90a060e9426f864103fe0bd4623884d042a31c2863c0c700d9431649e89412161430e35786a702561c62860c80308ad42fe026819f217b1e143ac50bb9f9e1ee23aec04d0eba20723fdc75b10da1fea85cc26100d91e1e4368786928b250c4a2806ca16f138c58d50b5825601b209bc7250e4e04d609b8015026942ce28c8ad4a1630994131806ca15f0b9c23684cca15b10ec1998368a1570b0406c811d020920460f0819c8efb0a1c14283ac8ef71c7c13782eb098e11b63e687d3105505c63be83fd0aae15742368171102221cc3bd477d8fe61fd4439885d10221df4236855b02e142a639186f30cd61cda84bc6eb212d429e4398810a10b421439b442d885a213a852c8310fed428e09581f521430324036509f8fa61f3284ec7bd21372174422503f8c2a40fc3e45099a0ba18ca3f7c87d0fdd411e2c19046a12f03e4156509586b616ca849c083067a0f0a848ce3f027e3b4a819c39500d9213e411884f2065423e3ae804ca11b213c43d87f0a11710e423550898b8218023aac7550f21421e322868289271c9c3348492a10b1ad4179508390a61852840c6690e6941ce8398810904321f4410507f80ca41f60348182a0f719a439d5079812a372a83bc0d9021112ee24c846a896f12dc03484baa0eb03e418681bf1cd9124e18b873a891b124c359848ca0e721cc44050718b0616da837c6f50e6941b669f81491eb141ae0f681e70b4d41a62c4858d03a140ce262869d0c2921361e090330fca1a74414c755109a18523cbc7ed10621e5a3a8c7511051419e43d8822a0cb01fc09683af00410eb61d683a90041418e2168822a0c30074099505fa0a2220282ec58b0b1a00823f5c85d0fd5416e31d84050742020c1e050598c9a404a82bc43709c613123d2c5870c96404a3a6c5830c2a213c3a6879d108221fc12585b707ea1cba3a7c5830f8a1f243a6874f0f3a2104429824b0b6e0fcc30a47538ea61e9281ec27f207941562da90538f3e41464398842a09f0804121504d83fa093c121504b8c4e185c11850498c4e188c1794fc59f8a1852823c35b0b6d4116422885d1025410e39790290485410630a8827207f2174429503d8c4e188c18a82f2a077097c1185039840209bc1755037823e040a81ac43508d140ce26283c12063208443e87e49e9b19ec33a8f4ca05f1c743979029049140b642e87a0a0571c74100830904961cbc814c7a110ba220a813c043039d1d7642c875ca04b0cac1b540d581ae0354360502384f20bca810c1030dfa041280fc02f0da603c280ec6b50d7e122a80dc47108ee1b0280cc02f024601b280bc18903653b6e80986330e4a04ea76cced906ee0dd476d4ed99dc60df476c4fbd9f7a0dbc80ac38907160f82809c727040a18ca808c04303d601b2074c0d3024603a2242c3ab0c65120624284810d81403e022838f00d9403616e85e503693bbe33b867b1ddd402e016900981a60a640745007810e0224802c64d0461021e01680868f0b21e43c24fff80863ffa800c1e72001400e19083251e614006021818903a53ffe0e9800900d93ff602181e903a91f7e43b87de9ff710640364ff985d605cc7fbc7c510f61de27fac307012a05ba7f9c2d905b601b27f8c71d0dca0c443974fef873201b27f6c86510e61f1a7f5c0d101dd3f6638e830b1fb23f443974fe980c212e27f3c7ed0c2a1d4442a4fe581ca39227f1c87d0f8510b63a6887e884f109c032842c9fc33d3c69783b91ea5088e32082229f971604366863f1f953f7e13c82a09fbb161c2d24fdb8dfa1b027ecc71d06160be40ff82e69faf0e4c38c4fd581f205b27e9c34700413f4643f8fcf90f61f12111c08304453f3613682e29f97066c2cd4fc9872a180a7e3c61510fe3f1643d884e9f871c7c1734fc18ea222127dfc08302a93ef619883708bfb141c1d0835b07ed17ee2fd806b0bf9) (ReplayFast.packedGroup 6 0x161c2d345ab8b0e16aa2e5c5890b9517262c485c88b8f16242e345c58b1217120d8c031036106e601881b8836b00c40da41b7806206da1a6c03306990d2e019834a86a300cc1a8434f80660d3a1a9c03306a50bce39382f28b53161c2d445ad8b0e16b277ec0311df9188e3218622a0d3010c834508da11a1852878c4bd0af91d2e18b813480071d2c00150ef816a0ddc62850ed8a5204d2875c4cf02690cce1b6858b06661b02874c62b041608243608fc1887a10fc0104f699ed23b1c2ab8ec89ed315742ad8f688fef1c7433083fb0e5e3f043fb50e786620daa872c6a90d621c62871c71f0e4229da870c6630a4a02547f890290495437e292852315a9437636885ef0e31087e31f819b043d436e28890d98a3a2d8286bc71f0e3a2dba86ac0450919434e32f86e10e5d433e2c6862b036a08ca7ebc5810b062e1a286c3a108060fea284cfd70a1a142456a4fd795ca147c5a045a58da23f5c2d250c98cc6196c4fd50bd987615fa82acd3d1c7e04f47694fff871a0e4c19a4c3b896630ea644cc89154213945544fed896212427e6ccc7003603640e882c09dff3bfc0a0814519e53bfe729813d1aa13bf602a801103693a466858dff02963b4a71ccd5d1c760fbc71c4e0b9c96359c1f78e469b2f372c7c483ef1f09331e020804305813236006800f0265322627784e716111f0e2c1865f0dd206fc2da47558eaa1f0a63fc19b037e3bea429c58910a5317e376809a8f2b21743ca4c41805a00cc20e83ea90c708047e648538bce1bbc427484d908a06ec1268242908b179c41cc6670d091fd618d809a8897112c7ad447390ba1fd2225c5911e9d0fce23986c0812f03e4491404f812e179c4a685cf0066188c49e8581005e013c004803100ba22d40e8865f07e60b3446786e9037e310477e8e0b0b6a210443d886305a6179c4a688cf0dd200cc311893d0b0222fc366826b0d46112c48847b38e42080418082e28f4315cc0c1428f851e20e442e87b287e70fcc0198623127a00b4018819b11321e6e12f82388e9b189c344471b9fda1a8a317c65f0dd206fc82a82488b6f21f43cd40978062025c2db8589129a013c004805d116a074461f81bf0e9916de04b86210d0a00cc311893d0b6e097c44c45b783360fce16988be839f076c636409b8cd21cda04bc74d0e361a94027800900ba0a8c04b8931013625340e7884e81370a8c48886a50066188c49e805b000e013c005805f085a16bc04d8969210219a42958683020623ec1b58923083a03e41ad88e9067a3a4204dc6d3117e00cc311893d00b2017402d82a300be16bc7ff8005009e002c01888b50b6e1a1412f889911f60dac04d83f28b6f22d402c805d00b60a8c02f85af1ffe00b4002804f001600c431388fb06d6026c1f9889904be08ca1f9c1fd0c7e066c1f9409785461c6c36988bf0d4a00cc311893d0b020164002804f001200c402e842d116a073c427894d037e1ba432f8097061a214c4b4871d0a221cbc441885d0f42211442685b70c5e0d5444c81fd0c7e066c1f988fa90a700c433486850e6e097c18b889911b60bd40cd8efa909f199c2e3471b885a1c6c4b486ed0cd21a1418f87368e371c6c47d484d8cb6093412f88b511320c3c0df81fd04851c6e38d850d0a3e24c449188438de212ac38c471b8e36097c317471b8066188c49e804f0012017444c871b129a1bbc33385c7059a073a38dc63f000a013c02c809b116a002402e85af03a21c6c3a6c2cd119d1c6e02f800b009e16bc1b586e103fa198438e802d00620c3c0df83f32086084c10a8d2087e71b84330871d061e06fc6cb8eff07e61d32311c5870c4518be0168031047118b642188730fe5188e36885ef0b4910b6216802d006200cc62f85e70b9e213439287230e3618bc31687270c461004340823310a610741f484db0b0224ac4b488db129a226449888fb03fe1b8432d863f0a060e94427887b0fe2210443f83fb0b6a1cbc12088b490a7179c2c087250e461c6c39388e90c7a24ac4b488db129a22641d181ff0cb61854429885d104e23ec488851920ad318e42e88388c4710b4016803318be179c42687250e461c6c31686230e4e1a241f28581125625a446d894d11d21b8432d825f0c7a0e8c44c88b503fe0c2430a885310ba220c397851911f51d6e436875b0099314620a87fb8ff60132623c04d217a06723b5c8770ed530ee25a806c984b049c6464b3390f6218c3514ad988ca23c23b2c8790ec92b5e23383f511e113fe56c84ff0a02140c56b4ad995b22b9c2898b4295b3145428c8acc91bb2b6428f8b328d731ae446e8aab09c62c4246ec4dd09be2a8235ccb61155213a458446af812a2be2297c42500d910b621682cd0e461c9c29786af15120c3c4e546af860a0c04501452f8e461c9c5198c8914bd10b662f87170c46318c34485e70bf2173c426858f219218bc16982db059a10b42978ff3002206d4118452f8c461a2431780c3046910b62c781b90a5e01b4063842c8a5f1c9c46e889b188e2302216c58f03721604391871b0d721abc03680c3084a1084297836f187610b40798c51184a28bc7fe8a2298a326947fe89b098771c943918c3b184a266c4d88519131d30966238c2498771c943918a2f14321464507452f8d721abc29780f3085a13f424590ce885b1c8c38d8727187618fc6128c47145e)) (q (ReplayFast.packedGroup 6 0xe8412586158ea61852824c7390e761ad4824518d8df21b028c5c6d51fb946263689130900b115c402880ea30f1bb439c518580de00828bec31722fa1cea8c0cb692302136c52c8ba1223b2bcc8c183a5223a21fa8c1c6611fe1460627a84db14b214ac5b48b5515e603e43758439074a131441287bb214e11bc1aa835b172a1bcc854866b0b9a0bfc18b81bb150609bc156517f81f211ae24d846aa2fb189c811517b81f20d6c2375179835e169a8bbc6e9037e1f0c84ed09d054d45d62c186e910c945ce1818a84874f19941d343d987b218ca8b8c24d22dd3a2e07c8e8aa2df02543328246a2db09bc84b516b80d6019c2605169812a19942865167a25211aa25dc435097545963188234a2c70e9404a866507f5458613782e4a2bf047c08349c9861a0c0c4e4515d944e0bdc541477b887208043bd515b83d607528acc06300ce060a8abc6a50d5a412439b5155944e0bec4d45099825e04b41779098886301842184ea59d4a05646f151538236040a8a8c1af229f192c2d6514d862e45128a5c649069d45260ff82e6a28f081417947fb84f21b02209c7fb082501e603c809ea28b0814811514380e6021a8a0c1a7046144fe093806ca1a70eac869513d89ce1322898c6ef226144ee3ba8154a2730cbc1a551378de619ac39a5073a0e611aa89acc630b251ff619e863d0d9610d422a88091006318c3fe859308d2173c899c3550b8944c62f2906aa25f1d44263506b8b8a172c30b906b204e06242d3512d86560da2895c63d09321b2c21a84e9067a11541df87eb101144a640a8860a24f19ac37985cd0b8a44960f68604a24707b4813502181b24082890c38d071e1c622d2c5f50b49447e32483491fb942be19e90aea23b419c264511b81b2446608e8102a22f00741b5511583023fca889c1f90bfd44460fc86029f030e9421c882310813a5674a81651f01443e234910da14e2092885c7ad0ebd442618587cd21e9441e06f8289002e04c2882c077013d440e3af87ad04a944062e990438c7a410a857c4e3215e215287fc0fb0ed61d5a87ec0d9026143ee3768734a1f309b41754fbf82f63efa87bc59308aa202c41d45fd880617f2877c0bd013943862398826a1a713c426c50cf83ee17fa861c43704bb0e94262425984ba096403650af88aa42ae4038824a12b123c842c0d90205420e3af87ad04ad415e246848b087e040a826c52708761362821c33d0b2540e60628182a05f080417540bb817602721d3c1fd10b5000e1d3809100061d5a42ac3a310a905c628781709ffb1c747fe474f8cca1d3a815c03d21dd403639090aea0131c74821500783e240327fcc7211ff13fb62c390ce9f9b0a0c7e64fbd8b06430a3bdc3030ef5223e66390aa90fb198c817487b805a401a43cc30d21c116962c385a48c5f160c31748778dce4252439c723210921c6331902a90db01147de45fd8cba17f2435c71d21a51fd639187f490c71c84431479b8c8e1e6a434c6f11fd92046014881090bb19648264859860240e242ac71f20ad20fe091900885cf1c8417345938b02164a2d9c5830b65067e014819e834300a40d0419d805206721a0c02b06810cfe015833e868700ac1a140fb807203ea073c02701cd070e01d81c2838b00ec0e241c1807607021a2c02b0689071e01d81c686bf00f41af435d807a0d721b0c03d06c116d62c185b48fcf21ec3f3480590f6201241ac87b106920c643e8854901b21f441f47fd90fa20323ecc8590fb11eae42c87aa8fc721643fe47d390b21f8a3b7c86d0edd1f063e987c08f6f1f4c3db47998fa61e623c0c7d30f011dde3e98776902b20c440a480b9062202a3f6c8310fd91dfe418877e8eeb20c43ba485b90ba420a425c85d10b520de43988708f6321cc3d8480790e6201a3eec873106d1f463e887dc903f1f4440f48018fa22002416c82d10951eb641687ac8f1f20b43c74789905a1e22433c82d111d1f5e43c87d6800721dc001478b90ee1e2a351c86b0d45218643486a290af219c351485590c21a8a30ac8570c29214642a86148ec3214430a404d8ec201323afc75f00991d663ac804c8eaf1d5c02647cd8f9a1f4c443872ea1eb147418582e50d421c7417386130d32183439790f390fe208e43d882309990b8e39082e285d71c8417542e58e420b92174c72105d11cbe38e872e89931c7c26444cd8e3e1332262c71f0989131e38f84c689971c7c26545958b0216522ccc5810b31165e2c085968b3716042cd50e7808a439a7ffc58b1ffd40de020903698bf1c8c62f409b8e46026a427c589109d31063228c40a15b0114856507b8e4641ea840c723210141be391906ea043010481041e783ce409a835c58720d540960229024a0ef010483b50238e4e408a80bc1e7202d03a601780e8a017048c80541d1808607420e9c04303a5075e02181d686db01141b64371808a0dc21b5c04506d50da6022836886df01141b747398e461ce239bc7230e6d1cee391873a8e6b1c8c39a473d8e461cf20eac04303a906ce01881b289b31c9426c408d805a0232044c02d011106462c68190866b162c19a40ef805e03ba075c02f01d5027e01f809e8b9b16242e64feb805e3faa082c041020904260208108820f0104083409d807e027204cc03f0131022e016808a811f00b404740ed805e03b2081c041020503c601780f08b4f) (ReplayFast.packedGroup 6 0x4b961f6846115894b8e2288c0697ef2fdc2288c98a5c304840784b798eea1f2a590c5870b122c9c54dcb190ba22c8254cca9f1536174c54c4b738b0e163446e4b7196e62dc42ed8b7896e7174c2eb8b72a5bf3f8c3d752dd8b2230ba96dc0b121054b6601e8039181d2bfe2ad8c3c95fb161c2c48aff0ba62bf2965c6b10d7616242c5836b0921152e2a98c370a9630d22a9d2cb0ab2154c66152cb9976153c65c482da59620b296bc61309954b562c3858d03e606d287bc63d067a43da969cc2f08a230d2968c2610d114b3e2c3858b069d3fb602c8063018603247f6482d9866155c61a475f905a1d7a966c5890b1611d41b652cb8ab6157465c52c987a24b1e1c8834ca58b096c0fc86848a97152c61952b3805e4aca961c87f1f9e0b92960d2c1177e04f460252c1828205145d352bf997e19ec64052bd818610a2862c6b10d520e6486251218d621aa489048dd83e206d227fc72909fe237295dccb5198a119460f52b983d2074295bc3ef20554ad66668141028a30245e292b381a601c482e52b19056427c17252af87321a04064842ea2f31b548bc5089871e42223aec75d09454ab63e9881ca557192c7ee52a9871a12f2844c1ed21114a9e195834ea54b1f6440e52a38b86074a950c0c1010d4a7e1208f149a4334841528cfaa0d71ad43568fdd065641aa94ec28504120bca94dc5cd22461712922c5ad03e63f72207c40f0816273277dc64d046d39a67848efb054a39a2362c6c524894a66376927ca52f031c0648326a52b34dc78782151e794a4e3228421017e0f9a948c5250a22275a947c43909994a362be81811fe617dc945c3250d154a26081848ca50f199c2f38682a50b19a493e5283862e42a2346d0b10d171a3430b868aa503191420e868290ef160c43b527f82ca361293ec3170e6d49ee37a87388bb3078c2ec52798a52461a93bc3170e7149d618b9186a4e710ec2455271834e4922937c64b046949b619b8592a3671c9c8d9526b8a4e434a934c27d01aa0a82933c6f90b8949962f186670d05498e334906ea4c31c1c22a525f90521e4292ec52b226d496e6318826a4b31fb441d52578a521cd292ac39506a5494e1358830a4a30cdc1df524f8d261a3c3dd82a8a49b0d6c7de524b84ee1b027eac3111fa949267ef812301d5491e0d7864b046149162ed8592a2f3192c8bc51998e4e4662921c7c3037e21243e082aca48317e4027806c8f43031c3d051e78e221c2c36040fd8036005407e91e6a46f035491b523f8482070206dc0dd01b61b0291ec0b90131039e22880cf01cd48ee30b862507c90fae1f5861d07c548e61ef83cf0c6548de09080ea838716c40e15235854a16c40e25233804a02bc3ab52318b760daa917c5bd08f60db20ccc1990685483e1ca8645241d48b638b921d2457190c300478b8ada1a223c1c38f0b820daa2eec45106520cfa128c75f0f5a09422ecc03b005206142ec81c30f161e0c3ab85dd033d48a603384be93ab143c4ea5227818610ba4eac50b13a948961c7836ea447185c31283e6a44304a425f50bf8ba22d3a2ecc0290bb2174485f521f80d6018c217521d8e2e180a90dc6f70e71486630e86310461485e1e483d70c6548560fc839b0e2e1812909c115019e119407d5211a136215a907c59d06994836141827d05b9482e06f86c0a413062c0da429f83e6006c06a829f240f16840da52058b461812901c0d301d50afe6ff81491d810ace15f82b30d8148062d1834e890f121c1b451ff80e202228fec07d02652c1e1b585e308552c065818b070e7e2c028fdc59f069d47e603780b7013147de03980c3011147d60f781b4a3e707c40d95033806640ca8f8c43b091d47be21c8435161147b60ee81c6a3d70e0c65f51e9996231a42d88cc8a3cf3f042474837906e22028f2c1850339478e11481b2a3c330241468c58a3bf0c1c1008ff51fee0b9a8eec1bf10f1476e1aa846ea3b31c9c13f8fdaa3af049407851d5910247128e9c129097247460328182a217133c88551cf87de11ba8e6c0bf011d472e08d8106a39302e404e51c780e204ca885d10b16d1471618991c38cc61cba402c0e5052112ee24c843509761b3c0728804a38310d48bf51bf8c7a46728dec0e508b511160708445003204ca8ddc0d9020946e613582a8a36f07f48b751b58dee0c6c39b4fc384023f0a8d9c27f0d8146c617b90f4a013198c80451af84fe0c5417951ad873618128c9c19b0d9a165288ec26b10c9442e885911ca303184c175511d89b6464a885d10b098644748c08ba1062627f28c0c751110a2e8457986610e5e1b641668b9ea217442c15184c32301442e52c86f706321cdc32890a9234a136c8c9882710561e0484f910b150546ae36d8864a21711cc816871f12b225544fe8b9515e60c1c1008583074a02548858fc310b6086412351a9860e40ba885c30704020e94332809522c63fd41ff916f02e6092c059837703ba095c087910aa34f0c6c37b903d0e6d469652c831b0dee1cdc3138a59234709fc17951a1898613d28cfc437098d467619e859aa33706bc150519984f243a4811519786aa12428cac3a50cca0ffa88ed11d14b22da4541871f09b627f442c87cb0ea2464e26483a515e5447652c918123262e845b484db2239464e18b89fd061a41e6882907915e546460df9096a31f1f043514753812a))) (q (q (ReplayFast.packedGroup 6 0x12606c8e7103b200746378c710b823cd40cc828b04fa170c06b8e1f05320a849008f3300923ce40958717058a0e6c80d84c1267e3cf40c0804b82ba3ada024c329009601243b480e708a2163c3b387d906850a660cc829903b2006c14d8f0303b64d6a06bc5c3033209f414c81d9003631bc63880d7053a4d143608f150b7e074a3b4c4650096012407384510ec61d9c3b487df0fb2207c25184a50e024dda2e1c29900361f4a0ccc29903b2006c2e1920d0b823cd414c80d91ce2012c0ec801b003a31bc63887651e7211940cc858f222e074c78a81db1e06480479983292546387c22883430faa1f7c3b5835f037a484a951c12301aa1c3416e5131a54a128a88bc0d91ce2076414c9131222d066606c8e7103b2006c00e8c6f18e206d478181db1e2a074c2d785bf01aa387c0cc93788ecb04ac38b82dc83330ca4025846506be1f843b287d70331483614c80d91ce2076400d87d30e26445e16e8123024e387c803d0891d6d1f4e0ec85c28b83076414c801b0b82170e79f81df26b5170690685c30e020a6406c8e71009601240ec8007003600746378c710e1a0e3c38987170b82035479c8f151c3e076c78192011e66114488b90070516039c3b4881f0fa612922e0c5c103a5483616d85c28fa7007422f83688b871f4c9518e1f0532036473881d9000e4df475b8127200648342e18f1503be3cfc80780b902ca36aa2e1c1d9003631bc63881d30b864d9a951c29903b2006c6378c710246035416e934525463c529bec0d9211239c23e9c29903b21f4c16e8061024e4d2c75b5373803a0da29add0271e294d2e9ad809d1b55422609e934b1a451f4e35586a518de31c414b86d51e06076c0f18f1521123cfa14cc01d05323c0c0ed81e31e2a3cfc3c187d2a4d30e3c1b547d39e6a0a6478181db1e2a0af40f18f3f05060a8c06c8e71009601240ec80cd002a003c003801b003a31bc638926907360b1422f8fc101f61b043b891fb0fa64dcc79952699e6a49a479c537780960764194835d06be0cfc2d784030c020e6479b5269819a036473882a30092119407d876d0fae1d9414c8f0303b63c5415e81e31e7e0a0c934937d1e660ca49bb819980960124073845103314df600e8c6f18e20e541a7859f26cd49a614c8f0303b63c5415e81e31e7e03647388049003a31bc638828b24d21b5414e8e1f01ce4de6799829f872a0d3a14cc2a301b239c402480cd003a0a7c37d82bd0dfa3c540ef8f3f058a3ce49ba8f3508ca03ec3b687650fae4de414582991c3e039c9bdd2011e654de602581d9003606d42c785a31e660ca41a1845126ef03a470f5375871e0db29b9c32906be16bc0e842b58e0e129214fc29f1e7e077c78a82b51e620364738801502b6059475b923d1b554dc60d892ab03694dbe33a8416a6db02fc9b4c3db01110a7e14f9368858b04ac38b936e853f31bc638829f1c3e0a8c00e828b052e0b1c162843f24023ccc9b68f3926df0e6c25e536d81b239c4024801d01ce1d8c3b592131e6a4dae1c78368a6d331bc638828303b2006c0da85a126cf038436050c7801e001c1c890c6a6cb02fc044536386be117c0835361817e021a9afc0991b554d761d983b90112348a9adc15926b30364738535788a20d2c799535586560e241a55353872612e29a8c37706b94d3e0fc806ca69b17bc3218684a69705649a4d1f91b5502de03780b701110ae61e9808881a3034408242af85720abc3605347872e15cc25f534583b60a64781534380e221ea98dc0d326354d06369827920354cfe003800f00d94cf6002800d00d9407e80f80eaa6770354075429785360a5c360533980c201942605337872e4cd623a8368a66703b480fd01f01a94cc614b81b4a65f07e4300532d80e601d4319447988f24caa900c39524014b4632392d0a657047c8dd5329816e021a993c02d017e01b2992c7d70fc117761b980650faa17741d98088a6470184034842f0c8a10a2902c39524094c862b28182a63f047c23c810481bb120c06e8104a63b036481b531b824a03aa7f4c0651fd106860ed818503414c661c4912c9fdf03247f75317853a03a298ac231046e030404453138c56161c2c68b210112018c06081b504614c462328c20a61f165441ac83510814c366648543199d4c2e03b905c964318ac5905305858e2dca97ec0a517b92c8611b930504692c562eb8b149577162497e8b21067a2aec55bc5d1156d4bf62ed85d3156a0cf458f52f9a5f232b41be8cbe839f4bf40e78c58a3cb0a348f25309822e044c600530780de0262982c5870b1a47d2981c125098142fe05a80a717b92d4e1c9834e9693161c2c48b53217e2d22980c11901a203aa97fc3d501114bf60f181df187d4bee015802918954be61c283811949311e0c28c46a5ef02ac0598bbaa5eb0f6c1a852efa5de2ed409e8bf4a5df04fc97752f3801a01440444ac7958e301a972c6b10d76122c5f58c33186230d496992e518714bc614c8b72a5df050c5d34c5b98b632040ee8c6c98b707940ef8c5aa59b0e3496645478a8e30d461c853f1865151e2a38cb90a8632f22a3c5590a8e3312976c12b071a1302563c58918122ff45f98bef0cf22fec1f685b115d92a3e5748a8f067a2b1a975c68122254ba65fd846517d14b9e3379112969f1f241744b4d847a2f9a5a2c5870b122d145a785db1699) (ReplayFast.packedGroup 6 0x4849014559864215623e8c019003a04c22acc54d0ab11da604a8313049e36b23b3c2f705c915663b38b3109da2a842ac8ac9068a2c241d584db2526060c09487d100ee1da23e8cac901321da64f080950626371a3b3c4db068a2c242768aa107561d9c26c87250a5a2c148e98ac90a9a1da404d92930cd2191435886f30dee18cc591886d20ee1e3e03e835b01323a546e9476995922ca43b5840b0ed11dce05f877180e2021a3b4cac9220a278404a8dd88ecf0d14584843b160a474c3b38b3109aa1da23b5c0c720fa10ba3b4cac90a16461c596910513c2127404a8de28ecf1104221891312221d9c097929d00411d9e21d8b050a161c9435d86b30d5648dc538830b088604c403884d50ec734fc0a58e40868b13841a247579bc63ec41f78fa88b87193404383ea8ab31d0c59443d18d661aac38c439d83363c0a1b0c35b0ba63ef21a2c4e516210ad608e82b70205024e847881d094d012e32185a680934d64024845f009601ac03380931e7212f4031800f000e3fca0e3c0e12415024e024845f009601ac00e846506d23cd2024c09300923ada0e2c0a31a45033612081c68093400c02581eb1e2a07c4781818503f23cfc0358049003a0a9406687730f1e071491a85af06d63cd2066c0cd01f604340698e1e853319242d340e7844e18ca049c04b00c64d2a025c0d30095022e1c6806c80970364738803900963cfc14c8f39070e0f4470f80270092033400d808b1e6a11940738eb701263ccc1a280a10172031c3ab8dab1e6e1f7c3b583ef06c203ec2d882a326b5024e14c8f3908ca012c79f838707a2387c228832901263c0c2c883430fae206c15a4345868a3cdc09390c6868b012c79f82991e720f4470f812700720e1c0138049002a15642278f3b26d2348c057908f103a060c29d8707094d039e79f8f39070e005409e81410ed2170c6918f3b073a01949b4408b9ce200543b1806507160e2479b8f3326ba022c14c8f391c3e114401c804b1e7e0e1c1e880270092006c84787590ece1f5c07383450516163c2c881b51e05156601c80270ab21dc475b4559816615623b8c039004e022c3ae853b0305022e057808a8ec739c401c804b1e7e0a6479c838707a2387c9b9845f0b863adc3b887d31e79170e0138049002a007409e81410ed2348c79d8f370b861d8c2acc5590eb91dc63e88f3b1ce21f6479881650ee11f6687584cf0aca1f5618b85348fa3387c007814b0fa11f4e0ae81671d6e1dc68e48daa8ed304f40a08d231e76177606192fe838f16c40e3429985323adc9ac90891c3d0a6600780070252036473882991e7a15a42ee806d017236ac0b290028bbb04a48e842998bba3cd406c8e710072012c79f82991e6e0e1409483d11c3e009c024846707da1da41c98f3306520d743ef87572466022e054808a8ed3003c003806d0172059c6d545dd81b239c4094800f000e0e3403680b91b5617040b38f3c8b830e3409484750ad212e22dfc56f03050f4670f810d26b10a661cb85dc847315bc09484c08097012c7818e1f18de31c411c80e301ca1da414c8d2302963cec06c80e101be39c42e083d11e7215bc09491e709810f462e08039004e012400d801d18de31c422893571e660f441a78f370b1e167c05783830d82423c3ac87710f0a068478a85bf03a60a8c37e921326ea3cd214cc015001e02fc04482991e7211442278f3307b63cea14cc39b05311da69be8eb68ec711449ab83db1e6508e670f80d91ce208e480345c3814202cc8ff83d51e6d08e670f876301b239c46378c7101c2037c3b48d2302963cec093933f04723ce48f385c28473031c79b80a1021a00e40138049003a0e0c2ab875d08be118c2328f3d1e6a1594267836d064242a4299422f845e187c11c4769801e1da23e8cd230ed3049c9934763a6b217061cd8f39072a3ccc1c78f3506520e6479b837300ca005423285c10fbe4d441f7935e8097012c9ac45c38ade1302045d3491a45012e00e87631e6a0e3c2e18f3301160dfc1be8f391e6e4cdc79e804b0bbb04a4063933e81171d8c79a838f1c3e0434013801d011648bc3b48061002a003c003801b18de31c438b85dd058a0a8c7e0829705b91da6003900f02523adc1c7801d02ba4cd479e408b8ec63cd42e18f331c3e3ce422887690116006c0d8858f071e043401c80270092003c3e9804d0fa20d141d987d5200e018499380c71a460ee479b47d5802a001c8078089024e348c09e8eb68fa70e3c003801d18de31c4050900f024e3adc05580b31a463cdc1139231242e2c1a045c7690b1e387c3b18f350b863ccc228810d0072009c0248015000e0a2c0d780e70ece1f64847834501420ecc807808b024e348c0558eb68ed31d8c79a85c31e66387c0868039004e012400d81b50516039c3b3908f000e0284807801b036a0e3c00e8c6f18e20b5c30085bd052e10fc1b447639c3e00743b487d31e724dec049c465021a00e40138049002a006c19484510ec6039c14581b50b1e0d0c3ea87d70fbe024c3ac476388ca00e402480150ec61d9c3ef908f01270d74050809326bd1f4e70f839b02564cfc38b84c10302401a3b4c3750b863cca2eec39b00720124066812b267e0b14050845f21fd170e00e92008b83043401c8049002a0e641ca8f371e6648cc2ee8d22853304a49934199899e13d206bc5a30c01)) (q (ReplayFast.packedGroup 6 0x36415a53b18292052c765502b87da40aa9d7cd911cc6059c77a53ada7563ce474353ab82ba05646df53a9a74a05249d3cdeb1c0e059c6aa53a59a2a33540b38cf6a747048c90153a1886e146c9cfc3a509994e7628d88549adb05846b641ab8daa06aa9cdcb9f27332e2c2e98b94a72f176c5cc43dd88a638f21e6c3cd07ba18ca9c9c43727254e5609f814319e94e4e1d184caa7234cb4044538fa62a01c411b538d906220ca9c5c0c1011d4e2630b93878c4a0f829c2cdbd1d960564742538381ca38a20d5c6491fba06ac2d350618032418282ac04d10021042748d0551d2205040a28ceca70301141b38020a6ff07ac0e8537d81861dc29bdc5d117394de608f8104a6ef175c5c4537380fe01c41f3506b838e04ca198c6bf0d6a41ac2d193730b760cc43d25373a536189419a4b6da6aa3f741c7924496b72db457b851316b54d9e80e9037a06e1252922d2450c063f729afc63b04414d7632e835b1f0241c29adc71f086e2cca7e9c5a71f9216b20d5c1ab1fa54d6684d9070a6af01c404651f3a6ae034c8f98fdea6af47cc924535184be4d2e3238688a693080413781bf04870a9c1219347a05a1ef28a0c20322814d1613784390e3645829a0c3ab0c8a42624c8ca9f0106264299bc24d0d150ec61d88020875f11041d784d8a0b30eac82c53358b12242482e4ffb883e3fea998cfcf05d518561d2861522dd4ca63239317840a08c210fc1fd043d4c4e3768736a13b06fc84e930f8ba61f0a97fc2052345213642688528faf198c29280950fae1cba935c43b24d547d63268efb23ea08d2962c017003604ca956c71d0cc60804184885b0f92209c17586a10995497e12781fd24be0882953c01704064c5268dc08305f6346a952c6370ba24c3c951452f884614ba951c5d10f851d9e1368766962b176c58a47538cca1d4a920c5f72481426639390989ffb160c7fe433f86fe0cfa25dc4eb09753e0628d8f80a2ff1bac8bf50e98e4e43a27dfc4ed1f7d0cce0228332a4cb0184901434386f20d0a066c1df0199374e2918dd2a487186498940fd80b603f291bc6e92485470637591c0a213147488450af8d9642ba8e8c26f23a1462e335918a9e6b0e4479a51e583b6479291ac6472589070e0ef81c2a45b0e6c916521d83f24872885c4fd221545a62879168a4670e4c25e40d783e6035a903c1f3240d48c60949346823307c499840d182320342902c1f324091d960fc87649fdb18647f646c58c6e1b12590c619164148be1c7923090ef197443b520d8c864992243c38b090d47ee1ca91faa3c707bc8f151838a4a460a42cc72110b120fe017883e8feb1bdc3fa520b80de4ca28a8c389254d186e1c992ce885b1b548a841e78c3610b20c4c18903cd40961c49024a02f00c480b51d183fe0c14171518b8de64a6a8b1c31b2345384e13e8e12a263146c8b1512d8dda4202893c5f1223d445e28c84c890e70c5c43950ff8df6173285ac39b098112960fa90b486870444194846506864a9425244a38246128a14cc34b05320d3a863c0c3011d14fe1cb84bc86df0e2c1b740d7872a035a251d31726750d76230853f06ba4ab4251435d88c20fb41ae50bb807204443ad508f8362462c0d9419f830a067a844c6d10b4d41f6255848ca00f03043b84fef818e060a7eac0c307aa47fa7dec12903051e8609487a09f57004c1a74fa98366007c9004f3982c235ba196c32d06953cd601980c307a601b4009834c9e671bc424a4f0383ee3fba74ac07f00fa18ca15cc0c30571384e13d80209c234b7c148481d825a0082156c26f055a42ec171433fa2620cfa3fdc7270ff51e3e1d083be8ed3162c2c486bb0d62122c398c38b06d5156632c824687c715641f18b1088eb378c2328dd687c7156440e84db068a2d8423a84d9126613bc5558441024e0f8a23ac4db0ab220741a28b6109de2aac23a87690e6213bc55584db0f1e4a4c583c127030521b6189881f812a35723c7cb8317021dae39f8b7e8e632e04499893120fe45643ec8b4109361cc43b5878f160e44b41b4886d07c2006440f4b078cd61bcc2c487250b9a449c2e2864907c20f9c31983470b3e01cc0c681c700411e3e5bf8ae516822e045bd836f0c060d6c2eb8faa8e632b943ec881b16821c9494986450cd22c1c35887310de618cc5bd836f0f1d2c1e5728b4101360c6404e89f3160e29323b4c4db0ab220741a28b610fa613bc55589330ed21f6416986ed1682206c4f98a1b15ca02540728e1116fe4a4c04d809d0632354c07c8a4c9c231bb483f91590cde1dac0938321264e488c39b47698ab20d145b084ef1556207423a84db024e1da26ecd1c513e5374e7ea8781110e3fc22e1c5c307c11da65c1893320fe45640c1932707c602e406380c525260f9c436801d08821f445bf864d133a2b9429b86f10922040c18a876913e536b618b91569aaf09fc18a914687c741fc8ac8183264e031c1f14c7188861362583c0f9012a35e21f1c3e322960f9a436c3e307ce1924953481f8c9a4d8240ec34509de2d841d58aaa88eb04a40c18065098202fc06380b923a60d148ac84db09de2d84555872508761f4c1f383e309b21864324864d08ea2dd41a7899d15ca007c3e881b32682286c072819b1c2638441f78d568ab313ac2ac47d78fae05ba40dc11b23751f6621d852d09b11f5e3bf88848fa7) (q (ReplayFast.packedGroup 6 0x13eca41c0e91c7d383e50d8b750e4e4164242899d0412066c0db80e91c1d43268648b82a82302546db50c999364a748a291f30d4a04b481186270c3e07ec09786df04ae1c0439f893113e62dfc1878e8b2822512c342868907324cba745c2570e0212dc83b8e8b16812f0e36f89f321922dec18781bf0e5e2f0c153548184be4ca29c6d38d0d89463621d918ca87710b49e59179035e3f2400c806303ee50ea8e8c2f923a148d60f8904b246951fe0df87c70f760a9aa3ec25f205151ee1c58428a21b006c098483181ca20c48865479862228c2a34c5232381326e64d8a7928f2095ca34547999360c0c53c5469860e27029acc30113e944fe9ac88129937095ca348a79227e2934a1090a919361c8436386df04de2d045bd843516661ee4a3d513f84ae293453c86df227e51e2a3dc9f328ef1b7ca3b547997062dec32d9479213e221ca1b872ea8f321644f9513f94f22e0c39f8b7f04de1b7c89f8b8324c22b9289fc667126224cc17c899d0c8e097c9a88685064e031c2f485eb227d51de0df82a6a8eb175ca39c859219a1f0a8eec1fd23b951c68fc90ef07cd515e3219456a8df0804a2a546d840251ae0df8752a8d3438ca348a79284e13d464f82570d8e29345b086df086e21949ed87c725ad182e305872e99371c0425b85831936126c59e546984ae29341378a78a5af4b5c175510d8f5e0a42845c0f90a2e422c88684c6a7730e849dc51018d8e4402a33d31d09295196829824aa8c706fc2da5461860609bc390843728ba1334a2fc6130c1e1c6c175512984de126c21a86df0d8e0c0c8bf8c9b22515176181826f27b5516e2eb85b2a8b30a4414a869f043b084410e885aa87f1474263541f8c7e21429f0c60f09954d960908182a66f1bf418c941ea58701c49b252618cc20c2c29292c30e5d0f16041833d0c7e318c3f5879520860f1411091d98b9e100499b519d8dba4102860c43b23b141063638435093620c486044c588ae42ac26250298c7a467482181930b9e412c34247a9867a4984821476f8e4246a49ed87c727c2133213ac4730d1210048984257854641045c186d90e7e50fc17f831514f227cc12b8b410a46471443f8fcf0ece0b0c50d425793e608045c1866308be2b94a1b9029012a1f5c8e28fd910e205dc0bc887f110a077412b8fcf0efe1ea417581730ede09d407d544b93e60934814cb8315ca50dc8b79029238950fe8208b83287e29e41618a1b01ca27cc1898d57133a0b0c50d82fb058603a4714543fa0821b1c5c1830b0586286c13680e505ee38443b350db82c236da6ecd0db28961d444428dd8a0831bdc18c8fc30e6e1ce48548b7f0ca213f45bd85d715ca4104a108b41086a126c9265041863242a45bd85830dee1cdc57286511f862dfc4f98b610e3e0e94a1f8a791aae26740fe863b284e41049e9543f863242a416182df287d515e2f18684a8ab19941d08828a8a7209c9fac3a527e9514637b944f8a621ce2a26c25f064d512e5b090db284e467aa24c6270469511e3218fdc87630ebc1d884d8a88b191c11a54438ba6464aa20c26d04020ba26e3c307012a371aa1fd0e30d8e2d8453c8a1b15ca2dec21b826d274246ac412543da0824e827e1c6f70632026a141c3071f850a061408282a8770224117538ba18e4e2c34454398a5a498aa1bcb830a4a2b929ffc26f238210d49ff880ea86b10d4a19d1750f8d50c62778aaaa85f1f643129418a85b00c401782a0a8571ad439e5071837e41c2861c51921854ffe3908fcf27fd50a637d884ea0c7418c12e50d9a1b22d8c28d8ae6a84f0d145b054258d56125221ec48f091a10f41b55423825e04b482e54218dea507e2968738a83b1364359873ca837286c88e8a4ca5bf4b7c3b354198a5a41ba9ffd3ff1665505e04a85211bc53a2e24d8e8aa82b372474681591da5504e1c88352a8234e0494d52538dbe494aa03c4dd280d503e33585c4a81b0e4c1a94fe79fce1e3aa05c033006216b2a04c6f50915501e28090c2a15f10dc85753dd886a4f72235c43508d550161d583e6a357160c8d554038dfa43a2a00cd35042a3c329e6c3e7279a0fa29ffc6110d3e0b8a9fec4ab0de247c28e7c0f90dd6473c0b953fb825a135482e91b29d37174474d53f9867a1e3a461c0e511852fde5fb8c9ca7ef1bbc2e253f58cca216a9f9c043008a17329e9c43727a521760df885c8b6b194c2eb86db0b694fc637a9272a7bf160c9ef40d581aa03ba3dac80b0f694fbe202878ea24f1b5489353ed88a23bc29f5c63f0b25218622a880b10c14fa62c1865d10b54f9e21d86c0a7cb149c939428385060082362c33d0d89208641084caa7c71f1c26593e18c1e219298ac1af2796006498a53df8dce21929eec49b08ad4f6e39088251056219484f93d98c220baa9ebc39306954e4e2719392a7ab17447c0cf8110ed4f4e1d284caa783138c1d193c09df33be46ca81671ccd4f4630e8631046d4f3e018802d045d11ae36e846aa79b10641a753cb885a45e41ca834aa79318e431b8ab2a78f007409d519b8daa466a242c6450909447636f911ca78b1be442753c39d7636c40ac8e768443020c3208220a78341049c953bf9c6234d409e8ecaa77b126c5ae53bba2de4e84833879ca773190442d4e5d9aaa059c6f54d899b12059c72e53b79cc2059c6c753b59b0a39640b38ecca767) (ReplayFast.packedGroup 6 0x47dc9a85457a4c22b2289ac5d710ed215e42b8707226950de39f8b68a707198428c872ea5bf198428f872ea31b4b7c82bc6c704de0a4238dc6631c21182e305871b20ad44a62789456a0af0c1439482a322520c740749056a253463450b505785ee4e0a70bd46b025615e238dc60b0e36095c89482a31c2e098c380905705b9385e293843b05461c0407481f505ba12b408e848f0df2385a894c60b0e360a8c12b8701225205fca1b82dd03f21a2c2b8904d290b18743128684a27744ec3e55437a5c205fc18282a30e020c8416e948503e207e40f58e170df2171c825897b286e4e0aa43c2f71369385e151915b0e7e2e5451389fd22ba03940df8e16a90b09bc36391d10f8e1ec439f8a2705ea2012894c3270e520a8c18e5057823a149c21d8069095a123424786f90fa20daa7ecc06300c20b72305c25720ae182c8944c1d89e20b44a35460b983a1cfc305825f231a266260ec2a30e520c74126826f0e3a1b7ca4291cb183a07fc18289eb23a20be433187c91cfa3f648168167048d521618282a30e520c7436f918d05a227ac08382f90cc63b0473e815d1fb144a612b82a30e520b44182826f0e3a1b7c18e8107064e05d4a428c1d8a4644a42b48c1ca90b27ac3eb8ad4a9071a2c162857e983b1c7436f86c7086a51a429180f9101e3074599460b860a09bc38e86df0d8e2d54291843528d2203c853860aa8d715e429f857aa0af1c6c12b873f20ae51ac126830504de520c12f897504020bac3e4902d22de263aa41c24d04de27f410082eb0f9240b48b78af2a8d71b7c19282a30e520c74293830504de474417c87c71eb23b043dd815d0551415e12b873f060a1b7c15182d1059e51aca4187290a4e0c741938175030252149e7809d20ae22dca0d88fea0af149c297806d0d1612a41c7848d2042415aa42c9750fae263aa41c2a3060a1b7c39489fd063a0c9c0ba87d715e551ae12b81ff041a0a8c394926b060a0c7419391cd23a20be43e4909f1e6234bc3ca8887042a3c2493581930446460c5494e118cc2276a38dca770e363842a33c41d0d15384650c830504de1b1c70889ee8e371cfc38e8b6928ce2ce415189ef28a616042c18b6516ce190c36a85e30b4e199c7ee81890e3548462c192110f854636182826f0dbe03e4a34918d102d519e18286df28ce05d44f787d715bd21d643a909b0f85519e36f82d105461ca4496892b060a27bc18e8663064e0934858934916ce17a437c866728c30d942e25457883a15ea430c581067a2182a1bc2f712f546de6ff81471c510eb612791b6868f19241d68347004149be102926ea8631be4247541b812a14946e54347868e0f829f8c2fb271b07f4127822084af095c1988a4ca6bf02548ca508b827e326a745c6c70b024e3243cc4e5086e1b7c24d908a8eab080417c8083049e0b8c3aa935e8e374c642e4433186623a2c19886c705fe1b7c43c871b27e229e4a188b609c23039417b8e1110c54fc653d8b630e4209bc96bc43709ca4f6c96b53418dea14b421d9263226e2db4933d46727e11c6e198871b1d170c5c745471b8dbe0cc417f82570d8e1c047458a790e42499c25b871b13e5499e137852d226e27cc42c87c70f7651dc5bd471b968210d424d80f90e3546363e082a89d1721e45c14dd98b12463243cc7290ed61ca438e833105fe095c3638879155627cc3318e8b15ca50dc8c180950742220c4408c6308e6426c3dd83ff06aa37645ba926716f6160ca3b941b0f85499e33386f90bc617126ecc6c7261e410c5bd85cf0cce499a43cc6df10f2130c6ec48798e521c7436f833105fe095c36394570e4e4d045b089f316ea3a2c43c943716f647142c188831102426c3dd94770f862b94a0dc6a10b9e4774a0d9179133921e62c386670df2178c2428ae5109e07ec0dd8878a6830cc4a2b87290dbe24cc5b089f3286e4714441909b261e2dec498866726814756239840107f93a2e36f8b411d16148c85391d4a8af1ca4198825706390a4607282f70521514e13786df0d8e10d443287c710b1512e0d68600906b4c3c41a91008f531b1c3d4543184de10dc38f86df0d8e27cc8d494610f8e13f48d5913716f54f8e137871f28ba4b5e9f192d6a7bb09348db53c18c8e1a12924c4fd2381182e440860b1665449e3339456a187145ca304e8ba8d22d0238dc26f20ee2164609871a8663095c1988a4c99371b1c9ee433199360cc412b86c7215241248ab84fd1d16509c4f98b6116f61c7c21b919f0b062094861941a9d170cc4a108e8aa1930c342c1946a9d173a2c4f950c3993609e4a16833112663a2c37a9198a13b07d480c4e8b861a3a2a707c06104cd327e13c82a101a64922265d067086e132c307935a86632e0c3b583310986326c4f9830f068a13d464f8e0f14360394a414e0f8cc61c7c8a29023133a07ec30f86271c1e2aac32093c09c1f24c44998e0f224e0b4416790b100da10843444e0f933a0d1438f8b7515ca18fca2990c297871be494d433196c22e0c12b8c9b1c1e427450d80e513e60c3c50d826b126224cc3b58643253a04bc096802101de38a417d899d228e097c9948331286e2f0a3b5c76b170542765c18c9b2046189c30f81fb0dbe1cfc1888b7f28961a241939297160d383e5b090c917061b7c64d873f16ea286c5bf826b01ca27cc187909d16f616243338e0f2862))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40aa91370e0217ec81f86df05be5084a0c82ff0c2e52943e8910527920d441e28611067a176c6e88fa30642058477046119fae1c844fb8b8728da2baa1e2c721157227445498201037e491a1e0c4350d450b9631e94a082ab05b4305815506622b0c1e083c502aa0cc43a2860b174218445c981af05ca28ba308c26f0dbe182c0aa833102da2b0c1e084eb0e8a2e8439086a3086a2d7457c87e90c8e0f165bc89b0878313ac3a28ba10d8e0bdc17c8a2f136206bc5a78b9310760cf431e87ed293e2be20aac16d0d8e182c137853b158613bc1e0866f0e9222343d5830305ca28bc308949b0f921f2c63187950eea2d3c4d881ff01060f14111822102aa2e4c0f0824d02f2449c12a918d17392d3e323825f035e40a45c946118c160b9451783c102da2b0c36382f91362191c12f81af17263f8c81443c585f207fc27786c7078a2d3a1e0c60b02da2b0c27786c70dbe09bc3908ba123ee2f0c5ae843509363a2c5c987b5145e526c3e3880710ca11543088337078210b44d847b581ca415c3da8c9a8783020c31c87c90f8e1fac3ca88650442183c33d83c0978747dc305816d15862e8427787010546526c17287c9145e318c3f586c517262f0c4d8905b15f147de3058ba102da2b0c36f826f0e420b7c17b82f9145e26c48fb8b5d086a3a2c5c987d1279547de30582f913620bdc517816d0e020a8c5e1860b02da2b0c5d08b930d8a3f8e4198fe310b2280a5e1c64b17853bfe77f8ef51c0e052c68a518d8dbe46328d5c2e5142d4636137947f0f6541be29486170c3a410692b86b309b140fe16f81349bc7080481f87b299cb1fb49f74c1da832189482648618d120b3c8fb480f8c4a13623f4cac309d21b1c31e94a10fd21f7482191010b9e203c5ce4857a2d242943e5480f8df2203a351c6c70d45203e33386850d061714132836508511a8e2c08861067a18f442b43a98de6503a0b6c16d05cb0c0c8c64239883a0f9c1f5922307520a7c940416d85ca1c0467286a3101e0cc43a2849f0472285c181817b02d9203e3518ce505ca1c848208a19142e14a489b8a23296e26d2351c2e50c1628ba172c70104de0b941988745093e1a8c4078239060605ec0b689eb10b21f1c3e587bb0efe51dc5a8913709fa3fd456a4239983a0eac29687d924c6441457989fd295a143c04a907f0472378a60ecadf13de305e0bd850f10b23fdc7fa480f85ca0cc436386df086e13749f146a385ca1a8a0b6c43522fe03e428588170f0205b2351c3310c1605ec50188590f961dfc57c850f1fe9110e20e868885cb3074672904105ca10cc21a94b516710b9660e8ce520821b1c36f826f0e420b9427e852916720c0c40742e58d8e307467290410e0209bc39082df054644dc83792d709e2434c83b86b308861ce409882ff00e203e43518c1705ca4ffc3e3852123562bba96bc72116ce52dc4f7506f8d8e09bc39089eb16a250cc42c5041a4d65244295906f226e1944181949299cb1b1c36f843709ca4f8a60ec6c70c161b7c137872106064b5c5b7926b16ba10d460e84fd101d3076305830304de1b7c96b8b6f24d62d7407c84f10e020b7c15190d320ee110c09880710d46305c9ff852115f1305e935814f029a30743e98ce48d4703e421a86c70dbe09bc3908c171a061a8c820909f0292526a908c43524210ba6412882b10ca427c30882e8a7ff0c0c36386df27fd52de2c19452a96b14a486953d989de2b0a407d1c1101e3f3c9ec54b389ca2dbaa4ec069293952c63349350a95f1c84a2989f6a2ff142c8bf54ad93fa2bcc0bd94ab812a143c6c95475a94e51d4a54d18d1369529e8c68a22a94b508417f870105462af44fe8b95106a46345c58a2726831b549a054a39f9e2162923c74f10b106be12f842d035e491c825879b040e0ae49a854a1867a527a7dfc5e30b512de6a4d8b791f7d4c56030842897874c549e581af28764a9c313836717853f9e1d08fe6a93f100c3c7549d80c210aaa4dc26f06060b92a32c1bf28ca4c3aa4cc3a12119525e33585c7281e06ec1aa824b07fa525685287a2a9272da45b38adf13de0254a318201037e519280ec7230dea1b0424a901d023e036c08153e386064f8a3d9c26f0f6552462959262a7b34f64599548f86560d328c0cfcf20ce4602a46c49d16094ee633093b8a4db1a1c1f085cf24d9522e09f8df6a3034604266546b96464c3c4f054578c4a0fa29f0c7210cc6080442d4ed39da6053c0a38d0a9da73b4c0a18d3ca5af1c8436392d6a0c74e0c28c9062a45b03e459c516183f21a2a443c1f92459182e3a0860b06622c42305c73f060a45843058b69110e21644fe48878e7e1b7c84f888727062bca305c73f22c21d0416f84c30c162ca28fbc2d10a5d45868b0948d060a1b7c13793e110b227844ed86c7086e13949ed93d2a2c3458417b82f90e820b7c261860b1426264c12f864715921984a2b887f23ee0eac278841d0fa20f849a8868b2402412a8fbc6470e422a848fb83a1035e2c6c2c0863d1f8a08044f05457a3062b228b0d45722c24f8684f88870f961d443e383050dbe5234a3584e5291610dc9f05161860a4582a46c74105be182c584548b8e821b7c137872105be1b1c305843710c9515e3a082df0986182c36f826f28ad522632391f6a8d72c249c18ac892f30be417b8978a3ef097c117904b0462) (ReplayFast.packedGroup 6 0xe1405781150bc11826369903f0da62804369860916d62cb427286d31b3a29743728201150e451417f8b2d0c122dac21b906315e9367636982011aae2a1a304c2c30da61f9c3048d9d04be26b2304c6d30c1240fe4d68d9d83fa2802304c6d3207e2a1c35681fb05e60bfc52e86e50c122cb44b0895d12be258c3f3866f01ee1b0c354820d0c8e4ca411a914115ea064c8fc90652306404c4418a010312199c63187d7012a2e642cd859502ee06fc19d85d525b6367281fc6d3207d1f9e16186d30fce2e7c3a18b8121fa2dac8c98b5924d62afc52e8af506221b9420283a10a4a46fe3fb91ab812a28028c9c7e70da6297457a851f0622460c07c88850efe280404a8172a06f1aac3529037091544fe89f846ea2cf12645ac512b89ca467a87ec6d3165a1f9c07b85810da62e7c57a863721fa2a1c1d2865727421c74413875110b622140fd9183235e297287ec3a501ee18dc2c086d32742209c9f08a00a0af10d424c91669f37174443b47e78fce415c3698b9f1f362dac89590fca2cf1c8413780f90dd6459a87ec6d30d4a2bd435594b517022cb43568a01012a43f454382c305e6441452e8627061a1cf427584cf1b9143f63698af50d5643f48c6c2c314b944ae36986ab1f362dac18b8319150e280452e8af521fb52d460b8b80a08703e47fc4f9b81ee18dc3698b2d0b021a9438f8af50cae0e945008f9b062e2a1c100943c9f3718dc2c08f9b17021ce4854852b17324f545ac4f9b8cae410a3f3c6d314021b4c07b90570daa1aac57a8b9f0cb22cb455f833d0c6e10141d08095163e2dac3f3916907f60fe45c084fd0a420d545ac9409226e3074254856d0bf62e641a985d11f351f9e3f887e709de4fba58fcb1f2739428e064842aa0af1b4c5d150438e3e0e94a03882710b607ec8118a87207f08045005029871e07cc3024b2785de42649c781a720c92c6e413847323292c5e20093508ce719a492b40f78daa1b4c3528b1b171e03dc12b867317262c5c04d874517152c7e8709130962f0c5c18c8b168ce71b543698b8f163603dc3a0825681ef1b543698b8f01ee2e4c36c8673058629444fb831115d644143eb80950a4a36fc09f93a31acd24fe39f8b8a8ce713f436a86d3171e03dc5c986d916360b0c52889f7238a220443f90a720ce47045a5852716ca4e8457540f78daa1b4c5c78b1b01ee29f48be852b0a522d2c5b288790586294207bc6d516361b4c5c7816d14a227dc3528aeb0d8603dc10cc3190e7103de10083070cca025449d893f09fa14ac2948b4b16ca10d436e871f074a4e849dd900d104e209441593db205a11cc85387810d3e092c89883ff08d63fd49fa81dd06ee03dc10c867325b52c5e528816d14f929fe529816d14fd277632b865913b92c5658b8b270ba62c7a54dcb1515353f9e35586a50a521364312873c9fc7175c2e88b8e9faf0b3418e4fa78bde1a2a108c2110785330620183a122551d7e33486ed198117863af85e09f47215492d85e29f3b01dc87e4ee1871a0db2745c0770261376612f94449ba30c64a284cc18c8617bc9a690dd0b4a428c3414c4787324d3a5e1c64514c52de60f4818d204d2d3e23983fe9113076c62341398d82071c2688138851f0bec147435d86f20d723f4c4390a2609723dac3e7200e49b2221c64508851eae12d92348f2b18fca214755827a4ec2242c725090903f602980fc8d471b8c96f46118e4a37622f1c6cb237d0f1629393fc87831b2c821418b8736487208cc18b02310ea62e785d30b8a2e72198c0630c090a3e31f919303360a3a111c6450d0906862e98b8c82db05b40aa83c1078a068411191270bc64834132947b0751088e0aa903f05be0f040b681a109f61f4419884eb093e1c043349419096e0dc47d381af0602055481f83c10cd250640b683c503420cc427584fb0e0212dc24f82df0fa20dc47d381af19821c84a298754835f27ac4fd835b13b506861e2858f02aa40fc1e0866f0c161b7c390853b0a521d2489b907b11120bfc3c2861109de1a8c10087ab0f6a514c2c194a701f206bc42c89a50f920be43ca82ad0342088a3d5c6a302aa0f0483d82ff226e0f1481f866928321d568d58b51035e463417c89988d4705541e0907b05fe44dc81f83c50cd250643638b7929520be40d789748c2305541e0913702da40fc33494190f550f160aa903f078219a4a0c816d0e020b7c3518529066213ec25b849f09d61f4466083511f3a184419e83c48d47055481f83c10cd2506489b8fd70c2213bc35183c5a95e2d2a1e0c155207e05b438083c5078214a419884fb096e109c3a2849f09d63ebc55e840315e50f061e283c102aa05b4363870104de44dc3f48b4f16f20c048c694a7172a50ec3aa89a496f309bc39089eb13f650d4a4d4b4f82aa44dc1e283c102da1c0439082f905ee2d3c1808b79287646aca5b94a696f30f1436386df04de1c844d489a51332175c9084b4f92ea50ec4da47e982aa44dc1e2816d0f571c8455c89d1296e2a9a3bac4051fcd0f161e08155207e05b438082a32842506417f86170cd64d04a3a94a4878305b436f826f0e420f143ba83310e8a13ac55e8b8b07822d521e2c155207e14b41e24775a07e05543908529226e3f5c1e2861109de1a8c4fb945316951a8e36f826f0e421a8c21a8b51106a27aa308c16d0e422744a298aa6878b)) (q (ReplayFast.packedGroup 6 0x1ed60a48f5e8f1f143c57047538b8a000c56145c583c62a842e28a6302da28dc303c3192151171600192831585101e333921c85cf0bfc8114003800614940f182e714d6182c93642e783c61cfc00184fd080e0b9c07b85c5067a1aac288825721a6149436a90df15e623ec1618a3f025e276c04f812d106a40dc57791512702181c4c79357010633740b081671a1a33fc0bf81028c0f069c3a945c5800613f420386ab03c60b9c288825721a61494549440780061474001839f8a4a2b7a19cca770c16292a173c0030a4a2b2214bca6f0c16290a139ca6b0c1628fa071c49f04ad000e0f186d90e3a03dc2c0828b0d8646344c982570e7e000c4ac8955058627f452c8313238a220c440887f18c61fac40387bb214e419ca348b5504e62af431e833d0782178c2ef870709de117422a8af301c61a841d083a70f1e0a9c203888884e749ac5b48af3086e4e7a001c1e305ce264c36c800314d609cc53b843713960c4c272906284e70b9c001899303c6463412b8a6b0cc21b6407b8273083a13c493589cb14ea0c4c24d84350fae0d840ba8a810afe0b1491a427380060b9c531899303c6463412b8a6b0cc21b6407b86a504e6149c53a849b086a0d84540866709de1ff2139c2e70006264c0f1918d04ae298c07b833d0daa1f441a88273052e261a139c20d01064d5c6a2421190aa42bc413870718c60f02001c1e3231a264c12b86d90e3a03dc2c086d50d861a94161871b048e220c440887f18c6000c8539067076618f419e885522020f042f18d9d0b9e08441398a3f15be2bbc4c794690cce171456a935722a2149c0418d4484e711cc1d08095074e0ffc89989a484231c744ed897509de0842123cff1238a270a001c71b03c646344c982570db21c7407b85810d86318c816909b073e49b447e88ff11f223ec54989db06223fc4987841d110221fc57790a70cce48d4a3484430f6a4d442e785e9049a2b7c4c793eb21624d6c31f81fd06760ce4085827104e616547e29009048e076c001439f83c646344c98257052e1c6c16181e3231a264c12b839f13a2270c7f8888110fe429c833946913d649ac9d089ee873f426c239871b0586078c8c6899304ae1c7407b85810d4a0c4c04a839f07fe0d5430389898c7e0e9a303c6d91302262498789a50cce173422181bb049a21f21cfc1e30db24714442877f1102429c04a8313205a318c161918d1326095c3098607073e0e948b792d71302266c4c49469248d4b5e88282c303c646344c9825725ae28dc5549469154e4d5c2938ce3042e36fa96bc24d220a078c8c6899304ae1ca407b86c30d561a94322841d08861a2c33385cf27d6165419b821302e60f846df80f309e214e42b08ffd16cd49b61618a3e8f6b03dc36186a90c8a1074278926b075641643da863f1331496624d843506c1491e9358998a46b199c940521d8c8e2c9a173c2e703c6182c16189c285cf48740f186d90cc60804184872f10fe3f3c173521d83c6264c90e918d04ae182c14b82c305f2260290ec1e30c161cfc908c2c314b121c60dd887123ef025457951338cce44ca8ecc64d07c1464e1618a44932746340f18b1113261cfc14b8b289327078c4c991718e7e2ca24c9c0f7132618fc8c68b1103c61b6438e858113c20b0c33191c5062607f4522888310b640b484d946b0cce464c22191711591464e55083a1159146363a081e2a28314d47c750fd8cce27f2861d259294140fe18382e69e433cec6de823d1e411a9e09a91ff040a08d214bc6d50da61aac35486a70d4a191c12f93cf052e0b3c16885e1209614bc211868527e61802108c7eb074208449dc4d9d8c8e51f24b0c0c123fd21ae3b8806500c2060425e857e8ea708143a947e788a238a23a9c647271d182610093f485d714c484041e385d61f9c36981e3174619a459680f70b021b0c3528fc3250a495c840941914ba2a1c5c084fd20ae2d62175c6d31402078c5d18b2d0fce2dac1758a871f86297457a885908da4e82175c6d30fce078c5d186a525090a6e37590c283c71b4c50081e3061e46320f1c6d303c621ac4d641e38da6280457a87e70d8603dc337895d12c22cb4304875316d614740f18abf0c8a0bac54382052776093414d823090d71b4c57a875316d62804304871d01ee160431f93f51106460c8c6475381ee1b4c6ce86090fce40fc5ac8abf0c7a280438e85810ea620cca2a8af48ea72afc31e8a010cc61c7459685810782173c57a83a10ea6149442d81bb11064f144358b98a07f1b4c07b8d9d157e18f450086630c121c742c086e30a464714441885b07422bd26cec6d315ea280430487e71b3a2d64369926b170240fc372918ca07f05ec36987d71401367657a845f0dc61a8c441902d22de09343eb817502f62e0420e84f129050bae3698a010e3a2cb407b85810d860bac5ac86e3086a148c8e2888110ca09bc8c642eb8da618246ce8a01165a0bac5b5926b17022bd4288817b0fae3fd434c93310ef10bae28e84e5233e20ac3a8909f110a0bac34c91c49b3b1b4c5008609165a1f9c07b8abf1b3a2bd27d1c6010d15367631e86630e3a160404a83a128aa14944288fc5106642943ce83c107f647648b745e18c8e412c344444b88963c220f1c3a309c610dc31e833d0e3a16047d18855215e209c4128c630fd6216c40383c107860efc32d845b03c6) (ReplayFast.packedGroup 6 0xe944138473048a44c458b898688930b9c00181e31b5a1022206c2c3080d0fee1fd8a48881329640b68a82880f0b9c00181e3138605b46d689ca87f705b453a43f9807622221e1c72106750d4e334908684930924266433b8a360e9430487c9104e0b8617091a885cf464c0718a7104de278418081e30dbe0804173800301ee1b0c3528ac90cca0254a328b230cd644dc92b84fd0a562c2458291ef0edd05f6287817c85cf2c440718a710006078c564874516523f0c5228c1713c10a762c0863d293214320bec307074a0ad40be87c9104e0a72170c6a1099905f60be80950cca0e9418382010e42160481684730c1209148b7824b226218dc0ee840925b50ad61d28ff50ef2419c7e7829d899a1a848174249905606763c0817281c736b4001c00301c62cc20cbc6672535061e04a93d30a362c6a071c00315f2000c0f180f70d86061c5d0819d21ae2dbc21b851b074a084456186451406065c12b80e309ba501c413882508e609144039131136211542009351066e13d49c341978006280c07b81e3033a2dbc28d821115860e9486b818717421b54369841d0bbe209c0cb824513624d4412f86670d16512c82542458b0226220cbc0031406067407b81e3030e2e842ef8827213609143338b9d261e065a122c003140602540ce8b6f0a3603dc0f182111586061c5d085df104e11cc8ca83552136107433283a521ae160435586a5250217a41cd8753173a1a6c1d38609261e12444d88a8914be451408082b4833b000c501800306a6078c0ce80e30d8609145ce86db05861c2443a8a5e848b000c04a8665030e2e8407b835303c6067412b82491586143c07186d50d521a943338485048a17341aa915100e610041fe8473105e13ac0bd855e80e70eac32293510d120f9403992a0849318f41e084e92185091600181871742199404a8667048a187c0c686850bd60b0c81342458376000c1a980f70d52093412f89b103fa09143cf87dd07822b0c1fc8484833b000c0c38ba112d225b40f180f70daa1aac35486a5033a19142f184f124d6434c8a8823909fa280c332869b0cce1734242928108862de40f6839501820b2c036419d80060d4c07b8581158618f41e08833033a2a24501872128dd06761a980f700062b0c1e0883b0fda20cc40683a1067a18f40c38ba112d225b40f186c309de424c14e844927f20f0c4d880810c8e4514102823508ba441426784070ca219fc5018b9d012a16cc1f68de8830f06740c3881303c61d1412b800301ee18dc1a986ab0586297c1248ac327b20f0419e8ce51075092693590d324922d720cec187104e000c2ef4187833a435c0c3419d81ee18dc1a986c318c6164c19b800303c61b14561859510961d1412b86570d5649ac8698b5d0936067400189b10d56434c93584f101ee18dc1a986d3041e092443583ea849310042b383d70cfa08541098d32841f13c41d5850107d2107c3b8419d89e20eac326850128e2280c2b3856b012a363c6dd81471bc1061e00187a9030e000c361835303c61c2436f81978586297a0c3c0030cae03dc2c0863716de0e9442d81fb0bbe20ac3bb88250a3610dc361835318c616540c985930676078c3628ac3109611cc816896712d60a2c2508703089a1144432820f0cfa10340c381db032e26c477d808102ae280c170809515120b9c1244187830e259c4b5828b0eb21e140ce83a71405083e32b867b03c2083c1fd8785014e1d623d4c86f20ce177a107c1e1041e061c0ce47538c7e4d444d8469b95f22e7492c8b5c8bc7191420e85008bbf2dbca5993d28a030eac27883e088bb2c9c8a244158c620f821dfd02d209d0ea6167902686cb05b4542435383c6000c59883a904ae13ac1a941559512055452f435383c6000c59883a901c6095c35280f706a60d542ed8ba10ba62e7433385cf06ca2dbc57c8501280e0e9485788270ea611cc322868308020fdc3328a0286cb000c57c81e300062cc41d480e304ae1b5435280f706a645441aa85db1742173c2e98b9d109e199c4b4896d0da60efc1b284150d061a2c3228ac3067a100c7ca9339094910560f180031662038c12b80f70daa1b4c354845d0a1e105222ecb310d0a191c32293231362405c56192bd09820cf46a18f45042a3c4a20ac401037609340648429090a07ec5018665012a0ff4a4a8244877f1a94427866700062cc40f180f70d522d7428383bf0ea61914242868507f30b0c5bc43bf89361b743fe43a98d4a078c07b85db00062e842e785d3173a2cc41fc8667075226c494086d506a6454450193d90bb62e842e98b9d0cce173c9408ac30c7a0efc41d87ed0f52424a1dfc5db1742174c5ce86670b9e4a04561833d0c7a14ec2ef85e308ba20243f587a9077e0f0c057821b190e1a6c3a484150fc622323d4c3a115f1117622e8af90d3707f431e8581074251543f2909288bb1a6c3d443f98006078c07b85db174210745618af9166218f420083f909de4fe21fcc003140619941d086a503c603dc1a983550fca1fbc04a83f888b70c7c17943a98c8e1a0a1a9c5d30bb62e845ce866707510a7636180f7067a18f41e0883b0fda4fe41d083c310160ecc36a835324aa117414e87b508b5117636180f7078220ec405833d0f6a1172224c6970e0643da14ec449053a390a1a9cfa122a20d441a98fad003201941f780991bcd))) (q (q (ReplayFast.packedGroup 6 0x90e2c485870bf607e469e8fa10c020e6c1c783730cde411c2c681d30c4218ac35e861926a21a242248325063e20b41798242947328e45518ac102da2992121c24313622f5617c8a8884874bec6158c91191e311462e8c8b022e02cc01d81db009a314440083ef082e2f549058bb483ff2e044cf8b7d14f627d452786db04de07fc32f81bf0602090a849c0c1210f4cf4043505d873626ba7e2c1f91a7926be0fb85c49347161c2c489af13453e861618a2f16e63e843158587207646bc7e24fad9f5a28ba81dc62b0c3240ea827c06508360222823c5870b1207e48234bb5976a32141dc8c8ea08f0e5430050438736171281fc06500c617127e2cfc5151140de31086190d1140a617a8a888c130e9430441ad806218ac30c8235035a030c036501787a60d32804c5870b1a00c40f790b9036511f62c4858b08fa0db24d7c9af0ba6269a597c55b185525964a985d312c92c9659285d3165d401696e8c229fb74dec5c94fc59f5a26c417a8c449f430b0c51785890b0e0b342fd8ba117360b0c5b98c59192a47847d08fad9726066c4d84fa18c56186411b896d25653e5609f931b18113d761928573257d2bc6329865715e13d165f9845118e93c4e2c3858900ca018c2ff4e438b12162c9344b9b8b12390c2ed85d11735390e2c3858926ee2e424d5c19b135532a66298591195138c631485870c32162c1c88e2f87ce0d426f3c0d9261536b61cd85fe969b2d3463647038e060d026cec397085d2c5e58b8b809b1f1bf418d87389a8717a4a304d3d87321712686cd0d0aba156c7d74d339a662e7c7f18b989a671d149cc4d0d9de2155c7754a2d945a28842e98a2499ff28bc0728b3099cb187c313868499bb000ca169198990f0434841418b8c06062c1cc857c983b45c4596476b96f21dac5c08743173d1dae3a0876a96f32e8c58b874517412c9e3a08b1b84ae2c4258bc25716252b861cb852f09810d161a284eb161129ce38a901a94d30bec45f49939c3e050475b4989848a209a140c2811fb52566376925691fb17dc2fc806c91eb1bd421d884e91a3015c02984b8911b19ac37993f29113014c02b84bc90eb0fbc6bd48738bce4fda435c12b09711fbe3f788619742149457941a98c9606a4953485181e60f145cf484f8082011424a484b91ee23d4010483b8a46149456848318d6a4d9a3f7c83b106213f4534852114e61bd421d8319226e1f443f7836b00d20e3484a483b862e20c241ad05d0e4a000c360844124e20082418c83109fa4122418c831284229ca418c52114d120be18591c51fa240ba3ebc3130fad205e044808f0c8e4cb2045c0450115202e7ab8d3d029238fa3f2c2f9010644ec3f242e589d20b923fed097268e092a3fac26f20851fbe37a843b24cd1fb633281bf208d1f9617c91488fc704748dd47cd9ebe38c42288f708f6b0e8c89e47a98e3e10dc36788308ef307d4133477581ca390a39cc52b0e711d4e181916c8e074c941af46d5827a34ba369c0e5067a38aa362c38b06d91b0e07c82ac86c31b9c1b0469b8dc21cba304c51b0991177e100903e8b8b16242c386008b2742a40e8455f8b021c840ff941e8a1b1b8c291872e8a0f0e94428446983f20b7222ec1eb204d11260f981b2881b37b40ac8d5a880f36dc76081591cf90d8632e904685d70e9488b42e78cd221ca14ec2792746466a10cc0710041078e39293e6833b1a8434b83090f9a40ba0c6c00309460a82071c5cd2052171a039c3192435000e0f182e700e6112412b87450986103422f800301c606346e88408831b000c3528073081a1124261845f05d501ce0398adf0d4a000c03982e703c6038c535816d147e0c647e1873915e614a43a2825681ef38bc2298f5c80e7078c173840d093610d400180f70d4a01cc0c6821904ae141c3a2836115060c5c22e418d80e60b9c0f180030d4a063412b819d0ce61fd453b418d80061a9404d831900061a9494281e3080e1994352800305ce103422f90810a7614c407b849b086a13f41b0809b05fe1b745408a33012a03e48bf817110260d542399169031901ce0f182e7081a126c21a845f0dba000c07b86a90d4a1c840b6821904ae141c3a2836108ba143484086690a62157c2038a57012a1994100829d146e06342428355263211a403991d51025157e20680030d4a0b9c0f180f70936095c3a284350a0e0d8418c845c8a1b0c6452c445da152026c5ca421983c60b9c206849b086a000c07b86a5033a11741b084fd0431117622e8529043111763038b6688930b0c0ce43618cba0d820cec0030d4a0b9c206843503c6126c07b858101c6101c0ce8a3f119e28cc46985210cca0804183836114ae19ac92b8a4b07864eec31a8637049a2184224419d81c60b9c20681e302da29ac18680f9012a1484235819d102d063600186690d521a940cb85cd0b8a06342424455840a4012206c2c305ce000c0f1840d1b5a0fea206c003081a0b0c17381e301ee1a9422a84490e8a095c295917d0d4a000c0f182e7058603dc206845508921d1412b852b0e720bfc355874504ae14ac89b85db08ba05b45358a81012a518c41a862f108e298c33d90a5296a44c453b445d8cb218dc2c08a33147e1c8410083c3149652d460e8a3709b60cf43ba44558cd25244a0c8257250a11540b688d1119a292c0be8a3e88ab438c5358a77280e) (ReplayFast.packedGroup 6 0x31d465690092225230e0508065056e3264151803b0f1a161c2c4875908fa32b499793050e2e312c6538185070648fc65280bd17b10d661518c6500761e343b680270d621af435b85890d523034160810d019e03ec22f831f18ea07744b280650142230c199875917b2328c11e835923d9259604e832117b2056461748c38d621af435b85890d52019405080bd0666230c3ac495388be16242c5846308ce329c7708ca292a300ec0ef8758928b0524642493f864a30ba46bc0af014632945ec803f1e05230e6528377194522ee03780a1013111f61b98a1d06f611f465148b980de4a82340c2ff0d011cf61998ca28dd332ac340c73d0e5a06821fcc0a501622f4a1b2c93f171d0c062e985d1173d0a2e017858d0b1601dc069802083ff07b40e941bd945e06b617b8a88834306f40d08c9503fe06b41928f95187905560aa8b30835b06f40d08c950c3207fc310868519020a2c16982cf16f20c045d086190c5608c4169812b0d621aec95f8f5d072e15b42b381ad109e385a180c5870b1a06cc62c821313610a2e0de81a1190232547d08a1518da1864315858916e631641188213134e260c0df897683433e8450a81bd0c4218ac2c386190b1226ac14583010d0a06845cb8a5b05a606fc5b98c3f046222e2180c28b13563e8431586bd0b12093418f82f306ca0fe45cb8a5b150a1ba432f830126910fe60fa81ff02563e8416e8619037a1884341804f072e25b4858436583ea07fc09581bd0c421af42c386190b121aa4169942d03421a0c1328397216225944a2428b935607fc09581bd0c421af430c86a9051607d41b282d3285a06843418265072e22ec036436583ea07fc0958fa105ba27fc30c81ff037a18843418265009e0e5c45d8ff2851726ac30c81bd0c421a144ff41ff837a3e8450a86a90d621c640ff81a118da16241458b9714b606fc4ff428b851606f435486b10e3207fc0d0836516f206f47d08a1518da18ac35e86190b12325417988d7063e32041fc8b731fb23164118809d04262d344bb43f98d7a18ac179831f0c4218a430c86a905a250b4167895321323fec11a80c30d4d0d9635486b1037a1c640ff81a10c561af422d92be851706f435486b10e3207fc0d08cc91f4228546368681195a4b3c034806b06e60e4416e8cbf0516230c62c8029192a0d9495f8325187a045c0598bd507f10d9652d8b9f06ca2caa461c1a1037a4bc46048c95027e05240a68c3d178a3334038936c8d0306f435486b10e3207fc0d08cc90d024bc4604845116611a060de86a90d621c640ff81a119924e8c4a841ff8d521ac40de87191f42188431586bd0b0e18642c4858d0b161a0c342824d04c60c7c12f80c905e606cc4fc81ff2502108c1a888c305421a04656895119911a062c38589134626dc51690290d0127e62c68587037a1864310868504c6097c0d986bd0c560c7c17983250d521a0c35887191f42299452989a3136e2a8c10d8a7f13f23eb41688f3514ca294c2c890050ab6329a551cb2f192129fe5d5855b1779294e57f8cc891873e8450a9019008a230a512ca25186106865cd85870b122e7c0d08b96870b294c1c383851971294e8f58cc89453161c2c592c8944b309c2d88c3c943b0e041c38ca6942b16242c681d6940f2e0c2758b3093f329fc5c849f5976e2ef42288ba6936f161c2c48b251639254e2c3858d0d5247ca46bc8d712a606fc45d49ab8b0e16247ed4951992a1af435482a123c230242288a14922b4b4c5f548d588a2302244ad00518791a066488c8508a22fd2121cf4518f106f6340824305a64b542c38589037a444c1cc862b0c3208c444a48b9971a26ac51448958b0e3eb46268c430cf62e82340c1f90b123e842c681d30c561af418f82f30d0231843a3ca5f14060c0454446819f42297c340858917391a060df8a02837b1a0429d82430e2e1c042c48fa10b1a07e40e986190cde22e44cf81bd05b6099492041bd9f421ac435d8589008200fc022889511ae254c2488901124e0d6c6578c6717b632c46078383037a02a485d888b0e8d22e612185f70e2e16247d0858d03f2074c72188b911873e842c4804111ae254c45d92cb037e249c6348c0b08ca319a45cc24305a617dc34086210c321a2421285891f4216340fc81d320323fcc46a8951117224540df88c317dd267e2c3858907324baa340c2430e2e16247d0858d03f2074c2c38619140e0b4c16d92d5133e2a8c1cc91130d0227d44db8a25193a31cc2ad823d185a28745eb49b78b0e27e445c88bb136e01b40638a64944b161c2c4839922261a0416d87170c32090411d8a2517a62876063803f248127d655185870b120e64889868104860b4c96a8fa10b1a07e40e9862b0c3230fc1188fac933f3e8435e85870b122df45bb89f5149e28740df8c61187e0c040cd8a7b228e267a512cc290ab631e2503c2430e2e18ac30c82d3063e0c8496a8231144a2e0c12182d325aa0c8438b85891f4216340fc81d30b0e281c4168ac114ca0e640df89f9117226da503cfa10b0e294c12187170c561864169831f06424b54503823114ca066c4c14a258b0e16245c48b7d144a269c0cd8a64984b07e42c385892226309481b4ac198d2156c6134aa384860b4c96a87170c56161c30c882d064a08c47d68c4d0aae313a532cc4f0ab6308a4dbc9b71176066c7f98fed12ed)) (q (ReplayFast.packedGroup 6 0x104c04980b31976051c647409380021b1496780570b0e454439e8413069a00cc95a8a5326121aec1c285530d62161c2c4875909224b6452d8b4b16a224842ea85d30125296e52992e902822592529ccc302823002516c6b10d522bf438c8b02943b161c2c485db0bae24d239ec73d000102c605880ab17651d76232875c942300f401d8c6692cb259465949f981664bf24efcb0d0ba62c2a4d5c25714211f866649311196d1db65a48b450bae174c5a345c1a2b206d2243c3b306a10d361a68001090e1e342e0448780021db400089ab090e186c35886210d76161c30c858b0aca1cd40d0873d21ca1a0c1a8915121a6122c4d344878c36161c2c587e1053e121a3f0c0b9260e1f824dbc675257d1f8630c86290fc106160c28b8093571e3400049a78b0e16241b290b3198a333c38383011731121e5f386190c421a0c8728bdf090e2f724d1c707173d260e65f83ef196d07062b581c092ef161c2c4841d22250aee15d8a148fc30f9c3f049659986119460c49538d1217ea2e0c61b0b8125462c391508d6f1aec358849119661adc6614945822a415249fc00111af161c2c592f4917318842c386190b1217ec4d786888fc3161c2c583508827161c2c58391202d0d36000858908260d3445c807105721f82461c167183122e600088b91c624b3a45cc0010b1228a43f0d0250fc2070e0e18cbd07de32d23f0c0010c36162481286bb0d62122c40d8ad50f4f4aec3d3846108c6303a3d3ccb108ce30521a6c4130d8a000435886bb0b1230e45f5834d186640941f88c310c3630d42a3848b08c215f4566475980820364048434d8b0e162c1c88a29069a30dc1e9875888270004209878d87224b3a3c2cbeb186e1d660a58baa8dd3031c7de44138d8a00042c386e922a21d64209876da0fe4b3a209c621006e161c30c858b0aca15a49678351053e015c1b98e3107661a0c04880d917d230846078c11182a009c08a867507de02a420947598c421ac435d85870c32162c07992cf06a20a7c30d806500d20dcc83f83b309224c8434190e50eb2495c3b6878517fa32e465d844f08ca2c023c2c03701520fbc3c28c011992009c086867508251e162328ad48edb43945fd8cb1196e32cc227870716591d6635886210a7249f409a46e98002186c374473d8b0e162c14f46e9800217062e092ce8827161c2c48ae915da175420945c1872a30f461a8c330d62188430c86a90b811b16000868181a61a0235bcccd18321c1c2328b488d034b3c03480ea83870fc41fa8cae8003070c61780010fa62fe22e0c7190d06121e3838675173d0dee35886bb06b301040228490866700fc8c242b7872e12e2145c0bf0305070e0008bf92602070a12ac3d509f5086612b89de838730340008bf902b2033c5ec41c182423fba0c2c5870b122dc207dc7310929033e01f828a819b16242c586c4812316342c5802d043100060c28001018e0c8464c8b070d6218842b58681195500060e08c7501223194013803b00021e1406781dd01f630bc08980cd047a44145ec40cd994a19ec066910281f7070463a809118ca0c8464c823b0c42329430c86890cf627f2067cca50b0e163405a80a9015e31d45ec8bb723c622e46428c4b041a4792066c37304a90006000809183d641a2000c00118ca0334606810d128a009c01d83590eb2028404888d6800331940668c0d021a2514013803b06b21d6406780011949033e05a80b3127e31d2000c0cd06b23034632878d0fc2033c1cb838b0732329c6518cad08ca070c2d8800106bd033e63280cd181a04344a2802700761db41ac87590d621af435b85890d52033c65392cb0666328c15b9212819f31940668c0d021a2514013803b0eda0d643ac812b019e117c4a98cab0ace12e2067c0cf021a03ec15bc2a519320c7c15b8c7486b316242c5837304aa0d6423e8cad06f60dac651447d83f21c5c69e435986e61ac435e86b70b121aa4653837925961cf212ac5870b12121c65240cd84aa3264066831f18e9033612a8c99019a0ade05882b6819b31940ee80cd04aa326401d87a7004e0d642e0875886b3161c2c4837308fa0d6465645c182260ade1908c2e819b04740668c650076009c2c38589056e31d40ee823d17b2040c00a809900ca028405c80bd185e32940898759090f0e0c97c8ca70e2e4cba15bc255063e326212ac2ff04aa0adc18981a0856f1ac4310873684ab31943d381c118ea077415b8ca5016a19ec12a42b798ca070463a81dd0c420bfc08e80cd0f4e1ac42c385890e6e06843968cab21de0adc5ec8cad014e0e641acd2e704a90ade23e878d0fc2162c2438ca30b62070c000936283830c940c2cc2f027e3212066cc650d6218841ac82b719321ba415b8c9905461e342c38589030a044c08a8c2f194e170498f8ca3002a0334656871707364cba066c0cd247a2f620c2c2b719320a8c3c680270b0e16344618945038232b423e895112ee0614625803113062f6405380a312c9260e0208de692ef48fc46bc09d17b1070646182b71932047402082a300761e340fc89771896061491f81c117b208ec04c8c75000a01bc99e8bb706e6235c3ac497783f2161c2c68031260a01b469e8373194a1d6405780b512cb2edc8f18c74928b161c2c681db03ba312c63a91e3128a2eda461c11d0082161c2c480651186076c0ee81df1896) (q (ReplayFast.packedGroup 6 0xb7239ec09712d11b4e37b83190e6d104e02c803100ba0834127819b04ce3c1a1dac2e52062501a1cec1bf06c10db62028b1e867f44dc2958368812f0db44748911012e0e8447d4097812e255c0168031067e1e6c44c433f86da23a41da833d0c7a025c4ab839d116a198c38e81fd10b61d843e487dd1f9622fc19f8935119e474446d43b586da23a445a8413113207f432083b4882700c404b8957005a1e6a1dac09712ae1e341ce88b50cc61c7442d888312be1b6445a91c50a4a23ea1cec5810b0624f445d894c86db025c4ab88b50066191402788fb0e7a257c62085e30db2136c488892b086e0c4c8314097916a19bc1ce873f12be016402e8267082624f42c08637076a23a44fa88bf1002016c017800700661b4c46d8d57119e24441b6833d01ca040c6f883c5012d0db6474836d005e00cc48884f90ee91b4e39f895f00b219bc02e839d04ce104c49e85810c6e0ed447489f5117e00bc01982f70da624421dac05900ba099c400802d006200cc4a8864d11b64f441f484db09e224ac47d83a525590e7639f895f076a23a4416893d005a00c41178899049e19f449a88bf14d20e7233ec007000a04c21dac9f5076a4f3c44c43b5917e18e439f895f0caa1c7401680310066093c53493f101061e6468c8bb11a4a497c42f819b076a19f449e85cf112927d639f82d312bd25460168031040a3bea49fc0e5193521ce33388729177190c45d4935805e00c446bc0031fbd22ee01880331f7d1b1613586c4912b1b442d5482d8da200c401986490b59104e018803308252006498874312ad1e36019893d0c46255a3bac33d0ee91cf64af874112611b162c090d08d03066c68d45d5842e3c122d4c5610e69139e95884c6890f3b749f68e0488271b448a744118dea47c21fcc35b20690e16467816d11b50db6273892a86a31b2c87b434d86d612521a2c03100661924a0585a90da2180a13bc6fd000609dc0f1433f800609dca1643338a46149447842bb817a10aa15bc389291d01ee03d809e83bf475c001933a830b08948a140cf86321ce2066cd330309028626c8c88809b0d14a13404783be013409380cf008e00b4050862b0c320adc06692f101d608c4007801503ea3fec04440cd8d62013406782b70ad61aec2b980cd0f4e12442b585730642073c58242b781422c1a0efc04701421dc2067c04d008e02840678001066e18ac35e8619016e2c1c190850103b30bcc09a41cf8d62188439a81a100020cdc5fb872d25c63312067c325217e2f4c0548c76809b011c0268001066e161c2c4858d039e30cc0ec8091019e010c0228bcd014e30a48f1899f112a289449a41d9809a073c619804701a63f540ec8c36839f011c02681ce83b32fac0a68c2a839f02a445d8bcc819f00b42c6858b0665011e02381cf015a028c0678bd2839f011c051804d01420c9404e8bcc83831ac435d81cf0921033e050809c808f01345d58047177207040668bbb0152033c5d240cd8ae60332067c047177207040ec8001066e1ac431086290b0e18642c4858b01260f945dd80b51766033c1c6836d0e6a12ac0d089af178a1a0c55d8364819f000419b8bc117521ac435d85890b162ef4247846326ea2f1406789f5145907660268bab014215ac5dd80a9013a2e92066c0cd039f0e2c96541c1808e2ee40268bab0b12162c83f836a808f2ea402381c102ce2e920e0c04d23922eaa023c1c100020ca45d4804d1756011c19b8bc1039e2eec09381d90a7615942b48bbf13ea2ef41db8465067d07660268bab0142060a0e7c1cf21de2e920e7c04d1756029c1928bb283832ea40268bab0242070422f846708ca2f045de8569019e2e9405482b7177507060e08bbb016a2ecc0268325175507060268bab019e2e940538bb30382267c5e28ba506aa000435886bb0b0e13f41fa8495159e164420941c183822f02026c0ab009a02945d290ef25ed013602688bb13f101362c6804d0b124ae405288bb039e2f7c0498bdb000201344cf8be70b1a161c8f18bcf0b221ac42c486a917a216c40ec8719170907664cf870717cd073e05288bb01262f6c000804d133e2f9c2c6858723c62f3c2c8802d014216241cb81cf17a216c449a84a4839f010c25240b197ca05745e540938b12162c398404d87f247e405840018002186c00085870b160a7c00080930b0e162c97a804c80df161c2c68c5b23c6073a026c04d0d02077c9d1834d00de01340ec906880df01bc62d8c0b02b202ec5e8406f85762fbc09e8bae809b4e8c02680010126161c2c58c0106a20f6c3628bbc809b00040498a29069a05d441680010b0e162c2438001012628a41a6806f0126000451483850d021754208878d069a045c4a8893f11ae0134400873d27462fea39eca291422048c9b7873c94232ff420b83ef0cf22f2405d8bf292a3024c0008a29070a1a042ea878d069a045c2c3858b004e013440086c525ea0004514936f177510463c6834d022e000451485870b164b3c1a8806907b64bdc46b804d100210445dd813d0e79235e0138029004a104c5d3478d94220aec96c406f814227e497b806f26d11a063c6868117891e3600088d701251a061a68001027a1a04604473da4062ff2362c13d069917564a88000812700043c680928aa707e48194413a5e22eb2049c0010b0e162c30c80930c5238ba049c34d0002) (ReplayFast.packedGroup 6 0x198c39786e50c6a0b3452b46358a061ca431a853b098628fc5358ac9062a13748a0463590a61c7416683a51466062452280232902501c52889891301141e26f8503110a196c3d1871d1146233433182010e5e1a543728a57109a18d42838a3e919b228c44285031c221cbc37289c291470b3426f469b91462a1a26fc503110a1d0426f8a870d361cbc34c87cb114746a450044df8a761ca428188850e82196c5cc88d9119a29740e58b590df2228c4b188bd09860c5429a8f8f09be15342a88555157e3e347c48ed50252108403648e78e822bd2466c503110a1d0437288cc91b3140c44287410dc62336397869b8cc6280232dc65b0d3522f629d91a08397072c2f59428916723ec3444897862e317a41ec6f109564372409c071026120361c8842a8fdb1bb433946cd8da21c6219dc94b0676257449d86d10d9a259c37688f911661fb41698719117a173c16688cd061a16623f6c4970956243c49086e706b6148481a8813059a426c3f688cc8f6f148c07c90730b2d1b364ae82d3117a0b3446686cd1102460c47c46cd84d600a401387b105261b3c487459b86b614846eb459984d645da19dc33b12b90d8637893e486770d8419d45978a463fc21b0c2cd119a0d84365890e86c318f401580290b3620f43db836105a622f219dc94b12ba0cec47343618052009c366826b05250cee459833b12aa18dc2cb8833101a4a8c516433b883a22cc514892906760d844b386e109fa471444188f918c624a438f802900560e9412282d3112e22f412f86cd0d16173c2cc43618a5623e449086e71f024d742e881bf12aa3f0c466433b916628a4494871f0b060d844b39187225a23e418b895511b218dc19d4361916622440148361124212ac16988bd0d9a0b3446692a512aa10744ab436186c222ca514ca2912ce49ac4908361862623e41b081bf145b0b344664a29805214a48c3912d0632243c4aa88cd0d964a922cbc029005617442cb4a119f4a0ee46a34005800a30924fcc00515c123f600288fc906b001441a408b800a022a140c00505011d7e002875e8d1b00143464347800a0d1a1d8c005076127d6002940293bb00149fd49b7800a4e020d5c005035525de0028ffa92d3001499a452f800a14ba4afc0051c252076002881c92af00149464951800a3c0a4a6c0052569250e0028fc0927b001488a4935800a4262498c00521d1096600282589257001485e4923800a30ea488c005192d1df6002877c91f7001485848f5800a4192476c005202123a6002900e80430014010406d800a01b23aec1110eb9236e07c83a50872025412448cfa67a04c245fc2170426335a351c21704263472103c235040e0814098436186c2417c35148bb800a0e5c85047f586061fd245ac50b20ad22be186919083bf04a40ef483184f2337215ac6bf10610a5e18382b4851f095c14b40dd8d9a0a3a03ec07d01b901662028058819f1bd406748ad880226da454c39912ed0676331819c85231b3c14844118a5a104239cc6f50e71228e3338d42914319544ee47fb80061fea150c00305411b5e00186d6913b14b447a48998006481a44ac6f3292d224e29091ce90db1c849a246158e3e18523b7c3070edd08e6322823890bf000c64f48398626506a148c26d052120163678804905b1c7c9fa48018d92494a3eec6c922391e6655d80008f1b08a4803477596362e023b0c43908de465423988128e7b0014a1146818e7e2e0233ec15f02ca397a316c6a50d561242311c045008210ec2ffc6f109211766072886c894b0114020843b1e65104e74c83ef1d3d0fde0af815b1af90ace022803f023b3bb46c983ef1dcd040e42a925b0781037600282091039036e08e80dd0566040c083848901b50e1e04a865907fe0ff4309867b22dd0e162f58838868b00147f9433f800a311a128c1dd007204441c385d904a1077e83f84be82fb01c42678132813301940318602812f16cc31683f680bf3e0c6e483ef1f0d01767208d5d02ce37ba02dc12503bd01661d0865707ed013e11f823d1e5500ce6d88da504763722018c019278d00be001827d054100b600284a48047190c2f79088801744c487093a0801317a43414007812a360a002c005126a19f2002c8b500be1cf400390a900ba188c017800500b2026445f804f11f623a44a68345127a17fc2e884131132254446d8095060e3732003c73d06320c5c003895f070a2442003c8b5005e23a4003805900be013c04b842f0e7a0c5c0168023006620b491d9419112623ec49888db125605f449e400780be1cf4018831900b6001c081800900160da48c58680812f00c439e831900b6001c0818623012e0cfc340805f00160dac017804f00ba228c45088af115220b41ad80f9115a17fc74d468180be002c1b5894d000a016404c88fb124602541ad80f91ae900c639e8319119d00be47d88b500b2017c02783b30856001404c88bf005e00c434080951b3635841468db88d031014311c04f12ad087e127821e867f1bb402f800b012e0dac02d8007019e14ac2559288812f0024005805f0c0e0cfc8c5404f8ec222fc02786450c2e00cc311802d00621e6c04b86810eea25a444c929905ea236a340c02d00621e6c04b8fc3113a250c34088ec8eeb233c02e8009204e214c0198623005a00c43cd88b5113224f463f894c8ec3017402d873d1f86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb43918bf31887204c62386d1038d309e7f491ff0e952346468874b23a61bb4a278737099e310c9c48393184d1d2e3a591d318951d2e376874b289d312e26787548c270c343094c4780e22eb43e88b5298873fa48ff4bd997b23b42620ca37147e29145288cc1149130fe91983ea987719bc618cfe91b3930be1d58530985b193411a4c298c2e515a613cacf064d2fee5fd8a4c8edf10e43b74c259a1e053c7634acf818200b2057c67b015d02960528677159d305633b8ea097f71d1452e44bf80ae014c25f4431872e159c21884be960342a48884aed960219dc5764bd797f62f5a607cc7b0cf632ea5fdc67b17f5303633785890b0e36b44564bfd9b5e19dc6ef4bfb8cea3d2a5ebcf470cee3ed2027c43909cd00ce027803317ae3d02456d2bf115a19dc63b4b3b9dde2cea5fcc15b02be35ba5fbce6302ca36425eccd3b027a38ea5e9cbd317ee051c5ec4bf79a0e053c75d4bd39e763adc0a28d228c372f4c30d8ce90286387a5e9ceb71a0e05246fd4b1d963a2f4c6bf4bf5875e418230dc13d027e348a1ecc61b07b12fce30d8be89773051c0a28d30972f2ee45cb4bef9e7a3adc0ae8e7097232e446b24be98c3218a41f04bdf8c3218a41f44ba997523b3a5edceeb1ed6050c6a44bd9828634a25ebc2411e2d2f561c98501026900f601c803c865b0e4c1964bd382ba37a25e6c06b17992f46032806109792f3e1cd8603179b019c25e432f87260cbc14c4bcb9b3a0f925bbcb771dd52f2609582dc97734e5469c813d1c692ede03592289767340c09e8df6809f013c0194bb195fe057c5c842379e9236bc0b38e72845718643158236844b08941158632975f18643158234975b170c0444ba7974e2eb409f81471ca92eb67bb81411c692ea675b86791d8d2e9e7678e09029a3bda5d2c61d22c92e6e30b94488eab2e945cd875519ce053c7024ba5974a050c09f814719e12e969df8141028a33aa3aac14d0eaa344a5cdcd090eaa37f25cbcecf1c12052468b4aad8bb6175c5564b91827a05046704af18caa2bc2205c6791eed08b6526840b147d039e11680e6971f3bb46c683f51dc52e367f19397170d04ee00b813a804b009c015802519dd2d8e9b8920916c50ac615890690d812c7e0ad81591b8900f601e8b1e971300041178bb318de32044e38c42970b4eac7404b7d9b2a399c0b28ed696f337ac6ff81651aa904ee00d813a96972d2c6c644158c3e10525bbcebb0cf23bda5b8cd770cfa3a225a6cb4d1c012d8e2c686c0969f084c4d04b4d9bf619e470441e9808607a40364b49806e35ea1d4c43927c502ce0c480b3075115762a4855c926728043a289f2868716441a1427b8e8624ca059c27b054102be33a8e7a815336bc33a8db4814b34b433a8d268147029405480a281572d246c640a9815e02a466a40a39a1e028c6c640a5815602cc0528cde9697397c0b38eec969319f47684b4782b205746d94b459c0219d47044b3b9d7219d475f4b019c4e19d47104aff96022bfc6a94b039b06395c0b38ebc90db1bac436432b92c61cfc4b642b7872a0cac15b85e506d527c613d827d12be26dc19a49cf82262c0a207c66f081e27c44e74b2f808a0e24036418f831e40041504b25842a268258fc0371ae91d7601c875c963b05840ac8eac963705840ac8df8961705646824b03822a0434730410f821e045c6fa4b0182b2057c6f74aff82b6357257ec23b047e3562567c67b1a991a063378b79159e1a02576c67b1c992ba632586d11fb91e3e09493528a0b14143c74ae18c3218a41f24acf8a761d0c5bc49f584fe27d23dbc6e30f6d26e618983111371137e21b84de854f06fc1534ac187464032508c401158228447c94ac187760edc6a04abb90e62a02309c1bf0a420d6c3094aa381f239b253fc5fb071e409492247e98872443c3f44a7b8d9e46f2534c127018e0cfa263c4390a2e131a532c6310c4e14a48204613812a199484b87fd0f7a184c5a74a5b822211942534951a55e12b44a84a4f80ce383a518d02d07590d4621a8350945b37cc70081591ac128863b38fd10a190d462778350851310d4375917a83a7005c144418f831e074a4aac26d144113fe4aa84ff1686145c5b147e589da05ec3f24289802a0a22510c26b146107b602181ed00d925760bd91de8d471a8c4ae48cd8292050c70345d58d961b3c510421ba52a1754109821b1a5517562ea8d1e8fef41b472046d5812a1fda15fc6d5057e342a36ac6d5027e23322aec55d0ab63ec24f8c9f1080a275a514cd371c6604f476649c7843627062c889a093130194035826692bb3c2c10a8d30917f22fc6cc821519b1255e33b8f4892ab1444285850516750c161828a7b26b2293a182d47906120c144e0494b92963db42a48ec6929715142ae8ecc854f1b9415349499e52156c758493b8626271a36ac6d51c5124a60c0817f068a23f4211928a921f109421183448ea709bc48787529243018c813490fa3021ee247cc3170e71236632f9070919b37fc0a18cec886301a421848bda7e62522451c395109b0cbc1a747a383ea07c4117471d8cf602d420b45038b0e1b4436044df89be140c89745078612470a26fc503110a1d0c26f85070e5e198c4fe45078dca1d043a184df173e0b3452c44df89be221428185070e361cbc3728635859a270a283c50709be22f428188850cb6) (ReplayFast.packedGroup 6 0x344e06191fe866301941984d0fa2e6296261fc31114b12a1661f8a849a1b000c9254d07849e278a680c2d30ed533de1c8838b066933c67788ea302b23782677c30b062228ca675cabf09d22cb20aac155174533a616582c900d9339e29b853c99c30c2c18989ca99bb521c4e54cd78ab6330a662d24300e22c8265ec1451d81329e7318ee508ca3bc2638c2151d5d15266538d0c8a7b14f42a442d785ae31c265ac8fd0e31106e210841b00d932c603493148a9332c42a085491de1329e2a885550a9a3ba229ec53d194d32c67dc855b1de932b677a81430ee23542655c3a521e64e0a653c54d0aaa3bca652c751099931a62fb8c68994715342aa8ec8993f3dc42ad8eca993b364c0b28e6493e3000c21d89f0993329645418c9793fa305c5794c8f8ee23bfa5c8cb911b21322e90b868889c313845b441978df2065a642c1e503c207747804afd95fa386411e8d5c990331cc7d14c7f965a1d045984bbb80020ef41db8bba9173188430c88b90d0531e6334934a98ef2c9c589415b98ee056c0ac8dc898ef3a340af8d7a86732dac19c8b6e98e70e6c1cb868a870300041c08375196d13163228c7284c310dc262425b84b609840364c758c3a189434443c7878e1a22639d23b0d1131c616a806c8a0f3f442834017802e44323f2c2ff0fc931b6135880498d317bc7d588fc987f2a0c18489fc950b2a1418389fe97fb171c1a64b7d87e20fb46c54a97a75e30fc75481591bc927c64f88610846f2e0412b8a96815302bc4ab8b7d046e19d40544b7d8cf62ff2057c0af16f9319e05f8fbc94b703648e344dfa75a4ed226ec4dd09bd0de61bc8a5a98cb146c9af4c618dce4d7214bc51b052d076e090828a821f044c087419f83b6067a1b0c4ab06c12256332889484a300a4128418b83f2062a35bd0e50d6d1ff618687fc8c2b199430a40978cba025a4eec12f13b931363a18b109887297c3a18a4c987f05740b08d7a8a0b4364288850498533f643b84bdb97b627ca612c1f303212f6e3a18a02979f44e49aa84949773031c2174b178d4a5092147cb81051e2c5a5c2ccf7029637aa5adccd50296355213dc27b12d9255e7a689571f6d2cde7668ef5029a381a556ce33028e394a1ddc3bb1f6635441dc8f9e87ab2ab41ea4add96b62b7428c851515a52b7656e851f166d0eee1dd8d45076e352a1ddc3bb077a3e6255bcbdb17723092558c2ed0639253680387548863253461e43df83e22f221eacab71561047e98d811e8647034c8e342bb872e0aea0fbc0c70ae6367208fc11f086230a208fc431187e313408f8c5d026a13c425b411f886244dc08f8c3f189a0f545e783df23f20f6c191866f03ee2c7433a8b4b145a04fc5c241f781820e6c38881f7219e099c11485ac987f10c4626811f18860f2461f4c438646310c6304c4d823e25845e7c323023e31348fc8431226e19bc5e74c61886215ec25b4c3f98ba30fa626c431023e1bb48fc90fb0c42461c191872318862f2c0388711038e204c09982ed09a2479a621c431023e43ec3129187062e30fe038813518e204c2191cc3f0646047c21881df0ade01c462e813502620eac63843238252047c05f818308621c8c337832321f618942b79187062e18843768c42987f4b0c08f4b4794f20bdc50d48cf9592139456f4323872e15cc91340a98cf63d3405481671cf5047e218866f0646233c61f811f22be1bdc39a84bd07262d1a61fc32317a2027461f8323096e15b42b784310cde313262ec317209130fe2188323119e12dc61f8c31176530fe0949231187d30c6877857a97fb059c5fe48cf8862233c614c07322bd2f3e5e78bca919f0c8c6148c310cde233c21880bb189b44dc5e78b1d0cea2ec2618c325185310c489b83230cde2f445e7809d179610c419184b70cde44dc5e792310ade2f5e0528aed02962f5a5e5cb030cee2c7658e8ef8919f0e5c851478f886e139a191c43106460c7c8c343238cde10c487d8323168e0e4c3c7812b0972461c18b88cf083e441406548cf872604ac16c933f119d2d1e312861718520f942b68c3096072d1c581478f8c4a185c6268fe90f1e2f2a626c56f0ae6488a191c431230e4cac62680bb0646314662893a9276931466288143027e2c6c6684c51a7563ce45144c4d8862461c87d86ed0e4619bc6268317220a314462e8c61096612d406586210e2a0b640e388ce98c313ec6284c5d8ada109a628c431265631346284b47968e35b473c4c51a20a2ece77f8c51275e05745d94c5198a205840ae81411aa531469d2814b274d31362188321230d30be5cb86770c352ec65168b4b027a2ec2218d31b08612fce6dc81591d011d2e4af82a0886310c43a58bf317a21dc25f9cbf30a5210c403881350266037c613c317228d3056326901302692ec6680815919bd10c65f98567086215841f583930e9604ac25e4b0196022cea5becc151ce510c621890ed17e52c06052813d15d910c6337874b17e615a418b8b010ac210c423c910516f92c061cd8b0096fb0c5c5be8bb11d212fce25b874b984e01c43a585610ace14a437687230e2a30bc5f9906a988f19d433d8f3e985f1c5c6174c3b8cea3922617c74b0a52159c2b08c2723fe32240608bd6984f1d2c2b485610ea92df65be867501551d2e61d874a91a30a14010474b91a20c5c8758c27185e234418b8fe90e96)) (q (ReplayFast.packedGroup 6 0x180c3b8935700ca19141f088b90a6e47ec14046038d1617845b98899171d17ce20d8d12881703a4205459385921bdc2c9440b94de04d42f9852d0fa2133c6cc90a91b36456483f8b0724422ee43018fd90dee1cdc5cd922305f20d2c1f18f5f01ee34d47b5840b07722a72537c0e90be63f0c7ec81350a5a2edc583852d099e1f8c04e8d991d22056c6838a6e9a8733840de4b8f850214da2f9c13501d2135c26780171b3a1dac58380c71b324a4c3a694450f5a35145c78d9f0be6350a6cfcd3b060e29e25c7cb8f1ead36760748d9b826a133c1938d9986421d5264cc77519321d144998bfb150e305c57a4a6f9702095c10c830714dd102e2058f3a9b2b1a2c915868895b734ec63b8adb18fe03947118d63047a386a351d3391f7917ce2f985510d45363634586670c01265625b832292772654185893a9b17034c4094d83818a4d926bbd21f193e0b725dbcbb7179127264e48a588b27164c1604d758cd214d26b6d01506d5358605f8b068817102c7b54d0f950a25e42254c47988e3dbc33b8f3696fb2df46874d5d8116123a6acce41027a3b5269dcd3b13e509460198f411e563c447c88e8d1b923e2c053825084a719ec12987fe9aa31a2c344838f0cce0daa6a6c205228509ee13d895a9a6338b4698813d1d8d352e39f8154881310245cf4d478be62672119c443083a199c3a682329a8b286c2f982fb15b51d3630f874c9a87522417c85f328023cea69dca010e82280a119c68b0c8e131406b82329a3742447ab4b8f9a5e27060a58e28828b05140a08cd089c31b6437284e084373de47878f61043627025bec23b1a7502d605380b51b71044601b8b7c821f043c0884b7d847e440a592c62916492d7e68d8a0e961f1a94355848e94ab3ebc72484511f2d13863708a5488f7138458784e516bd0fce23d83f295c32b840a381411bd92b86a458e84939f2df45c74111939e2b840888dea99f7009c0148e0c94db33ec72c4a41948229b2351c6a31e6d12c625884af00d934e669c91469a83015402982dc99f737b409e8cfa98e334246388eb69a7708fc6cf4d3982324c5a69bc1f3036126ae4f089c302da272a204c409165103f64d58b8081df03c407791d701f934467b984651d0d343e94f8daa830b03040c29238845b08b452c43f98dce0fe2683c54d0aaa34440a58e02966b3e942328e9c82a30ee40a84abb86aa0d6c55d4b2b9a1e2d7256dca2f0e8228aa4cacb2b1a0e265255fc1491ee51d8e4f7830914ed1b46a4092c503690be636882f914151b4617d82f7130d147e36885f5223d119e23084671d0514663b18f8e8a2b147c28c851515a1147e56d851f16691a568ff8d1317a215f21d3cabd0e7e2afa12ec1fd074a1c7c12e86970d3a3f1c9c1425d874a1c7c12e9063104e1a541d343e7883a19141f34d219a4234ba696ca2f05f626c2695ca0f05f6263a548ca1705f626623c9c0e50f26201c64d479781ca0982305ca910c1628d2110c4ef0f2e0882047c2f704da1b3c0474d27a7e21e5e3cb905a87f72d641fd8b049a4b2e349cd497b940627f439f8a0085f30bdc17c897a95ef50dc5b54acb965a182c522427384e62bd2520caf7159605b4520486384da218a68ec06d11f60e1268acf671ec6118c73f430985ee0c225e0caf30e7e2bd2431c0e52339086610c8b808fd310e436e851306b609743f4882721361c1c43b482181e20afa1e6c60f10410ba69bf82c0812f0d6c04b408f8e420ba203ac08f010e347491c83cd0c8a01d41f045078dd609bc43243098612141c4314a299872301c09e8bc0919b28a44668d15027e33ca114c0c10452421a680c2d323ad33ae10482850321339e11f82411e312c9e30e86250d05112e2258f30964b1c9430e862507564e420c7c1eb031e0b72570c10f139e380a552c25f27812a7e000833715c12a5654a849f22cd2a56a468b2c8f5b07c40d8449d8f5a13a4582849d19d51eb654f8a95093e2a922aec7ad0aba2c9a3d6c55d1de6151477445f393621d044d6444b88963c245928d2e84a71eb412945f18be617c4036420397364d341014cad9e7a36fc11e8f22918f231c07c8902966f1c4c38686c0964f155c2a08eec953f127424c8a9e96232c6c6b34aad8ab630da191c32319ce2b9a191cb110a6e2ab477a8a0901d20c8c50480d31eea04bc1d7802124062c9c0308cac941328247ba43239eea0c8c6924b27834e52046804aad99ce2ab450382d3164e2e02556c53701d2349c59b814d155934a61028dd8961734545858ce29627372c74781591da91f3633380d70d1503de07b87cc9623339c5888b129a4b050c6a84b1399ce2b9c67385371a4a2d1c0748b131eea3dcc2278e329a4b339c69282d318ed349667385371a4a31345738d279eea3b3407481411c65349663b8fd7289931de5c0825718ed2b9e2848b430a422b9a5fbc1431a05056e0ad8bf72829348e074875496230b4c161828e9437267417d8a1a95572aac2778b10989b286c4ce82f514f103de07b844d089e38aa1eec3dd1ef52c4e5898c4d161d347e0738d1d8186431c8a192169a1f1d045ac4ca3a00e0c9a3cdc309205d080e12f86470f3608d43d182030369327e0348061085d282659b813f1ca526166518c9e92f325e44c282fb141130fe61f8d0e9a370bdc5354d1989d627825a6c14d028e2d3268bc4eb1651) (ReplayFast.packedGroup 6 0x1d640e0836f0186181440b86b10d521c64862899f002a18ac30c823125aa0b5c1f4854d15590fa600089051276245a1b0c1230f0a1814000833700e218a45d686b10c421aa438c92d11e25048e0cc8015802a4c6c1b080150d62161c2c486a90e3243140fc81232226109499f80ed85a603b21b0c3ef0aea0d8424f4015802a11243c28001066e18a430c83e90d760fbc26c862121f632240d08ccb06421cb46504449802a11242b78b0c889311241b0c001066e005431486190ae20f9435486b10e3213e439e837b06c24484002473d87de188487d81a100020cdc00a86290c320f9435486b10e3216242c5881b26ea1e9c1698321059a2c845488bb51372320a224cb0d002b1cf468084490e7a005431486bb07de1364259857b018632341a248a998aa1cb462440158c521aec1f7844909b21cf42558001066e02fc2b98be9175a02dc644801517c2332c9bc88c288931cf425584b307de1ac431086bb0c3215bc2b685a903421d6422490d3191a47e4567878b115222b40fc8c0c9153145461c8be51077056460f44498b12162c39e84ab1dc21d6496c80470d6218842d481a107de15b42b7800100560cdc2c391ff12c24d5c03192d1041a30346d6883b25f230e463e8c070892044c841473d80e2000419b86b10c521aa439e8995017e4b0c5d688a90e31265639e83ef0af1205e5298c348e7b18ac35e873d03b34b0c19084f103b11cf67ea849f87de15f201dc03b0072302a224cc5b03ca078450a930518b10fbe9d183ef08922c321f7c49f00020cdc31085870c32205c2b092cd0966159c5f492f3016e1cf45678c890d1232ec6598be1181e0fbc5474817893e18ac35e82f3063e205a49dc45125d1205e224881700e2177435886a90e3224ec16992d49277188431586190d123c4c43d449f893e43ac3028001066e01c422488170ace2fa41699242902f1ac431085870b121aa438c857f0732267c689844322251a1e16980e8893f112487593a30f09112600083370aca15ac5f492c30ad2439424f85650ad604d429483250d7a1f4c00083370c42161c30c858d175e1a2422482a106420be464180f7127631ba24fc62b0d7a0a3e19082f284fb09f406b8003051e1c9c06d428f84fa0a3c1e9c0d910250a3e87593010ea909f61478acb01ae19a413e83d30cd2127c12f900684fb01c43348723026a04c46c584d704fa0a843c68d1f093d17ce5c0825713bd152600789a2830b03040c28816851f2b2c14793a314de035c46b81f104f21c9c00182d10a6e406c63b8549171e17ca147cacb00e2035c8758135026247e4007899504ee0a3c18e868702b52ede6aa814919a92b6e56d815a972316c448d4b8f92da1d044b14b8582460b3c99f80ea95b73b4c65e8d2e95974e8c0cc8754940f1d6498087848b7b188430c85bd0d09277602b80550b89268e02980ea8b7b3f1434444898b7a17ea03dc4d5088901e6334864500f201ea241c48909061fea1e3c645078e18ca49ac6430c8a483c963868a8fb30994313861f11f617c43418391288d1f5652f874114b91a1e50384eb0c032b2c53840fd97f6296206bc9a301ae03f49be86210c32401c2c485870ee2018c03286010d0e1814456910a81fb035c07e86bd0c560bcc18b876b0f8b188481d825f25aa4f02302c001066e4d5c9be8be8893f1a249a5864526ad0f4e393937d1a26081490b40d7833203f44d180d70ee64b0c32680bf1a9a0a2c094805322b241fc03883d31772127c18b929d228e037c3be81331db60d1c1f187d90cd618143ba8d33152a3eea24fc3d30ed5121e0a68aec87a703f44d180d70ee6355c05f8d4d258647e4a4082e70a6a121433381890ee6097c145812925c205d463b8adb18fe0f4c24f87c517310f4e69d8adb18fe127c57a87d71745035e24380d7134603f41e983171fb201a46a08771228e0c9c06f802d02fa10bc3014487934603f46ab831519450f4e3b580d7934603f44ee83d3062e035a1e9d44d1851035e07e89a313ba47e43ea8c292902402c07e89a300e2520412f8647031214d43d58fd91a822f2426b893523fe199c1e9868b01ae2eb21e9c3d318ee2b6c0bd8c7f0a9a121a4eecd571f864d5c803877126fa1914032806300a231d4344868b0a6e14d433386010dfa133c4ee859f07c12d6e5cd822f174a1e940da407b80f618ca586d2ef175630ac0a48bea953b01fc26b81328f0b4b043c24a6f899e14d23eac4cf0fa9268e0cc8d23134603f48ac876b024e469c16e49a39a460c944d14a439d0a05946de49a39a46268c07e4a2d9c9205246a449a3a2b2049c16e8fef0e9a46ba33ecbd9145a19f4055813d19bd05160a28e9102be05945c2815a828b2e440a28b5a930b191c334939101864b42205c677134503f6074840b064a03f2205c0fd026a312c803825f1026036406f80170ed6164c64c40fd8816358407480fc80d301a403582dc92ab1ab495581188503044c96d40fd8816204c06c80df002e04d426782810a5a03f42c98bb71aee180e2a487748b270c642c940fda3f201c400b87d11f8619a47ec8bb723fe1dc41118c790b9e0e6415c8369064e462c17f80fd168e33745af817b012a364410cc14d1aa903f607b898501fa08645868a4312aa45da140c76b0816204c0078017026a135426784d70fa21c94193831d00e20b2416585f30d16))) (q (q (ReplayFast.packedGroup 6 0x32fc1db8abd074e0684295811e87df0fbc049449f8126122e1f786210c321186341822a87df001431085870c32162482e8952871b00142c3858915310dbe00285870b12349216ac03b199600142c485870bf6333466186b10d76122c65984610ed9095600285890b0e17ec01d8001198633346028451039d08c60028c1c845700142c485870bf600ec6928ccc8127024c9d1803b0afe107421280d1807647fc3c24093a74600ec2bc857f01221ac431092570a5600142c485870bf6024c315813522c641dc35b81db039e10c2048c1a12746024201dc03b00a2014c06885bf0455048e0208045000a27741bd81b70fc2161c09180b0845708ac06883ef007508ae068803b00ae001435886210ae2159439a88b9065602c2068c03b01a208ac00289dd008a010c02086b10d76161c2c4884f097e1e9c48f89171232246c2e9930d144908ae01d81c1899e3232091ca1d0f3224e2068c03b008a010435886bb01a2213c091856d0f4e2492091c03b01a21aec358884f00a6015c00290f081a3001401d80570ac2158c45c80b1000a1ac4310832b24ae3232058c37b000a277402280410b0e162448e8937128e0c043f0403b84aa070401d8d8306de0b5412a81c1024600ec115823104560324978909d01620e2c068436f85aa09540e08123007600144cf89af071e03446c1854681a31ac435d848b01a21e9c5a042d58382048c01d80050d621aec25b9303071a090e980849483830b5419281230076070416a803b000a090c1b2d1591a790b5616a8b0c8457188430c822a85ab00ec091825505aa188430c823104571a0c11542d5800a1ac4310905d133e151c39a8c768503001481f4255824600ec35886210c321cd412a8281000a3f120e0c6190c421a14358873503810a0634281c084ab188430c86890457001431086b10e6a1daa058c0010b0e08ac05882d50ab633245de89c7189d075e06481d6846300ec12a41d7872e00b20e0c0050ed5048e0cc803b8076048c06481d70382108c84e41c18076075c091899f0c421ac42b18735034215b400281c083af00ec2b88fd51619070e3838adc8247001401d8123038618643108685084617140339202838715b431086b10ac61cd400285890b0e17ec0d081c1838213c43b489a6838352749014123807600142de856d0c421ac42b187350342024600285890b0e17ec0008c1d1a4a070a01dc0050d6218842c386190b12048c2d481a10076070435886210b52068400285870c3216243c585fb0121070682e86830123349431086190d062a7c0028001197e2f141dc83a68077048c98d81230076161c2c691e30d7a0a8400281f5063e2f2435885891f9a024201dc1230d6218842d486190f1600142c485870bf622b40d0862b0d7a00ec0e082a106de45748d78c288077048c2b786210c321e2c09580050b12161c2fd85610c5616341188b7303e20b0c0eb8759012200ec1b280050b12161c31086190f1617ec037820d115a000419b92f90d6216a40d085610ade00ac2788085267e022c2548ac70a2a30e41408c7c86cb1d6400286b10c421aec2c591ff0d2a01945fe4243800a18842c386190b12254a0ecc33d06c9073e00285870b122a6c24f4123824615940ec81cf095e0c9431086b10e6a068400285870c32162434485fb25e20c845c488ad048622a410989a8895f4bc411541cf8246159419286210d621cd40d080050c321a2419081ce86df00142c3836f06c9073e0e78c1c83b3048c31586bd03b1048e0918a9f08c711242be4243953e001400083370b0e16245da836f192a0f545574123a56615f42678123200e1af418f91470269048e0028001066e18842c386190b121a242fd88ad08c6127c09182430816324409f8c00893f00142c385891629118e00285890b0e188430c86890bf6325461e813f1811112626784f887df014c028818287d311343ae41db83b600021b7c001188a164464a43618c5618641188001066e161c6498c7b199a314c6548b4e869b0b4c62640b1845600042c380b085af0b5c61a854d186d0b5e2aa8cd685ab156c64841db889a114c60041c391aa33220e0c001066e18642c681f1211d06de000858711c2240c19e89188247000419b8914802b2c245648b231f022c12002c015000a048c0948fef024600540e08d8305a60704091801503b606da0e0c005024604a400a90390d7a0054002812318ce000419b86190b1a2ebc0db82a10e2e0b5484741b7975e188430c86890246001400a8001066e18ac35e85870b1216340db91591b5a303419082f32626343a091c0051a020014586812326fa0e5c00a86210d7a489c0e082a10f1a11f49e041c182462c343e2937c8247070416981228383001435886bb0b12162c0e181c1095e2c343ac834c8383070c00a8621038228a428490fb034107060e180150c4243ec0e081a0838700540008337161a06645f4860505a633120e0d1f90a122f9461c87591075048e8eb80048163308c6158bab138e30f2002c6870162048c0328051018e00148724123802a2c1a058c01500021ac431486bb024602c426c8785102e1d64247804d180a332c61b8c1908a2150c2318afa81632c3409180150d621aec2c4858b04aa1d6424780b126ea4392058c6bb0d621d64247854700020cdc97287a723f22b340e180b0824716241b081230f0a) (ReplayFast.packedGroup 6 0x6341618d57145e33fc4d88d2d14f609840a9815706fe12840bc8805052a1a7c0ca821d0eb6195c4458748831b00043938b3116de136c57c93d3104e426c41283a509fa2e8c1d98a5f031a000c13c8a03258a1204882809508ba067c0cb8b9d037e0f2c3e1419f94be2e8c5d0817704ae2e720c6ca5f0dbe1ec44038b310d8e2dbc21b90d7145e33fc3ee8a7b04d61b14130858506fe31b4149834105f61f6c962878908ba03a40cf8bec82ef000437c8727000609e43fd92c508ba0634240843f253605f42e592052475042e23184f116de0edc86b84db0de22cc421b845f0a760b4c2be8a2f19fe13f457c86cf074a4f4c1308827104a20ac2398807213e29ec08582cd14bd042e5988a2f0d9e10dc1359175173a043c5d0810b151206f4a4d410f8c8a4a1a085c72706fe33fc380810b094e20643ef810f18ca280a087c32906bd042e000810b02ee407c08780db16890f2e3838da287730b6436843b788c613c429c857c871b187c313868287032e641ad8b5886df0dbc8828b97221619d433e437b80020c9c157831c86df07e47e4436582d229b20e1c1c3057d0d861898a00865f4d4412f87cd29010c0613588ae820b0364810927302090b5e350804684bb1984189825c85ab126ca0b42b1810602546684289a1d615f2140c2a301f241dc73242318db608c212bd463140509565438b5914ba1dec500424384fe1f8c2c9423796224e9a118c65328b5076e0ed822ba76e05840ae8d7883b73a9477941c3838623320ecc3110626270a0ebc61f211d073e7a983f11b6d070e0b1816b176e36120dbcba3277a2cc20d0cd591a7d036e000871301b5048e5c280e881a313f44e740cd87960f62048c26b012102c6355832e814307ac158409384f220d2048c30f054d01be2898760808f1b9c89f403b860621b2015c521051100161858a2080030014000805700a600ac2608001045600ec015c0050002277403786210b0e18642c4802b0ad215cc02386831a4900ae29d800100560762000c001012200ee1f1806e800300ec0498ccd0002024403786210c3202843418685072e098c48840a1800a161c2c480cc8127024405080018076024403780930162000419292f106c1000601d8cc3000230142288255199a0cdc5ef80050c42161c2c6822323c61c1c6548b188163000419b803b17d201bc00283648127024c0db803b01a22efc6618001180a114412a8ccd000a02c4383899081a3095403791cd01631884552409380760244037828101264d9460240938076024c5df81491925024e00285890b0e17ec03791cd04be16f2048c09300de00ec00083370d6218845f485730ad6107439a80908127024c037800500021ac431085870c32162405885690ae6048c39a868303420f541db8d25197d02c601d809300de18a435d8c8909b21f4c961856b03b62eec550409380de00ec00083370c5218642c4858b01623334068809317d215ac20e8d6d05a9034603786210c3215cc23040938076024c5df80d1036f1f4c03740d18076330c037800500021ac431486bb180a0954228838d077232ec2b5908109b2332c3b481c2816300ec0008337024602c45f480d0824700142c485870bf601bc2b9839b1171034601d800101262efc0588cbb077201bc3e9803b198600046028451154102c6534806e81274b0c037c0050b12024c021804513ba01bc512894e80df024c2a4809300a6015c037803b000a130411581db102e153c48240a1800a45ac05040938076024c037800500020cdc99c916b025601b41cb8be900de001499c931b01a102860029042812700ec03780050b12161c04982d70be5024e049803b0861024e01d800500020cdc0498fc517d1024e0028fc5007601bc2a58aab00de001401d854b046e16242c38cbb01260e3c99740938076000403780051702095c1dc8bbf0d621aec0498afb0eb21242049c03b140e2592037c0050d621aec04980a10056159c4278888808f011401f86bb0d62213c00289dd008230845f38cb715ae333a015c00513ba0114020853b0002161c1bd802b083a075c0db87e1008e0cf44a04047801e0034002858712d224342e98906805708ac01d800513ba0114021804100020cdc3588621024602c45ef806f0056073c50e844d23d222f2015c381008e00040158cc918420fa465b422b86f600144ee80450086010401d8589199a31ac659896517210286002809313ba188430c86830141076601d8001066e2fa400289dd008a0e040208047008600ac1bd81b712ca075c5dd83b700de32e465783e91821075e0228041000a27741bd81b70fc2010c2c488e511c60e3424d91e88143024c01d8001066e2fa40918041007e122c0508301076e30cc608815917b9028601f80450076000419b8be9000a277465f8be7076e260c46f409384560dbc04981d703b2107405041d9807618a430c85890b1607646b685670c421ac439a81a1000a000435d823108a60fbc09282430a7d0fbe00285870b12349460441d98c421ac42b3873503b206821eac005074d076600280010b0e08c40ec83a684570dbc00285890b0e17ec049905d0c42110c0eb80a18ace18a435d803b0141075e310809306de1864115847d03ae1a12180c0050b12161c1ea8aaf06022ad21b7c03b0af60fbc310861901261a0c24f803b00020cdc5f4800506de)) (q (ReplayFast.packedGroup 6 0x3a1a059c09116de0dfc023856301661bf4939838b027a1094674413d871609dc67f8a2f01d213c456184db174218e457c842b0742195c05e813d1512062c5018307103d062e39082ff0ece280c3e48201012a2f1c42d413d945e355c4d88d27140502ce0488b6f027a13c4561804702aa02cc04780e919fe2be47ea90ef1a5226c41588a028167011c2b1809116de04f41bf84f1293a02cc842848d07163f6421540b397422be40aa8a5f1746000c13c861121de480c50180b3173a02540df85d7031636a21bfcb5d027a06dc5d180470ac6136c1bf82c3166228bc0748cff1c06393c5ff8c0302c6218c71e831515110dfe0db90ef20ee076a09ec047121e04f204bc6e7012d04f60488b6f09e2011c09e82cd06f30f14a4e9084827b0b345ae809116de13c4023856314be03e457c949d0a42041c7328fd5240604f2085c60b14c103fe21d84230dfa49cc247836b01fe042a1bbc3130da904f6682813d1bf10d967ea88cc833f0afc1b288cc82a7102c58e4091808e024420e8419083e100426d8ce9068a0ddc28e819f0ea22f044428153230629621bbcb3115f2002c50140018002120a1b7c001078d0d7e000898484fb000413e434180020fca03ac00100e90ce60008b36844b0004112430180023432175c00119150abe0008c1481cf00040734277800209da02dc00100b50a9e0008a7283c700040f14139800204e2149c0012039035600080d485230004860428980023a52130c00109090976000905884af0004251425580021fea124c0012665071e00081c6848f00041574245800246ca121c00123cd08c600092168397000480d41af8002404a0cac0011db506360008632830b000436041538caa1cfc7f88a5c8217072c2974091898613e2047c2cf05a214ba03cc583231e22ba023c28900f2024423184f10afa14ac59c91ef0afa14ac59c8adf09fa0c5c04790a914962d9c916865d06b6011c0df89ee805700ac8228876811f4b1413f831b0dee363c854808e81474b14047d37f111d01e6048846309e2136c2be84fd0a56067c4138825105611cc84d8807213e054c03c80a31f86181c085817918ca0e040c28b0516a229d421b86db011e0b0c50b418586b62a0459185df21160a5a0bcca0113fa27ec0d7823082170b0c0ca40a389fa067c415909f0f0220948538807104e11cc295824507f609544d59131048e21642ef82972116291203cc00109b613f40cf8825214e209c239852b0e461ca427883b30a760c5c85492c5048609140bc913118ca0ddc085866f0cd201e422181850146105c3ff88670e91042e26d84fd033e209c2398825214e05e4632835510561e04085818d149229743f48a56848b2bd456a8ac910f228fa0a9c4db0afa13f40cf882b213e1e0441290a7104e11cc29582d302a6065416682452262091c62b91a8848f29d451991ef061a224a122c9cb19ba526c4e1419594d6276c5af85de82a70b4c26d84fd033e20ac3c08825214e209c239831721524b14121815302f231941aa818d14920d6c52b418d812a0c340b980f9160a285c074910501ca38e20bcc9eb13c227ec01589c282a7067c41287bb15aa054c50789db06022bba0bbc35b18c9055e4e289d9137605b44e9410ba046451419390770c3e18c49d1900706de0f92048c10b02f2118c278815716d61b6439f857d16d213f456f89ef062647144418881205a426c3dd81770cce2d9c04883390ec60b0c50c409193de2b7c584809114960b0c18a8a1901d244142ec417793de4d4422193dd133502468ee8091261e06344cd4157821605e40ab851d09b6067c4158751213e221428e871b19c21cbc34c86d90d35055e085851d02f20edc22f846309e2435c26d857d033e1d44442817709b614740cf882b0eee20943d888270a76091438d819505fe0c4ca268a0113b627844da89750d8e0e9407282fb28b2055a0cac71b0a3a067c3a88885104a201c32d872f0d2e1a3c36c8b2d15ea28ac50083a50329091626d851d033e1d44442910b17821cfc8c18a5d1aae26b431d825d140105de000872700060b0c13c84810e36091c27092c5032e05da0c6cb65053a28620bcc10b08c613c486b82d30afa05e45848a19031a29dc1858767043b1f1c3d88290831b286458480e5059a27bc56f866109fa292c7f888810f76220c239902d143209ac18886e5161202541538b67021e442c1d6838713360d541029189258a47d40748b6507b647e43628d5f088e358a0bcc3b70216118c27890d70afa136c0bc84fd05a61c0422f853b033e20944158751100e427c442818d043a1a5c34786990dc21cac1d282450ece29c44e5819581ca29ec0ca8260848b26d43cd8a0a843b33849c1418d941e46c453541798afa13f416984f10a76136c0cf88270ea222140c68645107a4a1c1dc871b1fe2054c1d281790dc227ec4d28245170d067e304919f15910636885865509fa117c26d8ff102a60bac4128807031a1a5c34786e10e560b341d284fd0e02291450280e514f609844e1819586fe0e940c3809506520d7c12487df10320de20c6c65509fa05e67f891c50c69054e1668a3e8217118c598810b09e22dbc1db853b09b615f457c93d302a6055454482c3104a1ec45988291145d054e5988b6f09b62be49e9882b0eee20943d88807104e0e9427e8ba30d8e10dc4b5896721ae) (q (ReplayFast.packedGroup 6 0xd5c44e84bc86af0ccc195c0350656256a199c8eb06ae3234252800d00a2022401a805300ae10ac19984b8887f2474458854f11ed0cce020803f191a1294007800d02620b7c01a85491762233419987ef090610144804357801a0144044803500a60114009804100ae060c2b9856f20fa0d2c1dd833312da120c4ad430f866624042908926856701140208ee71cca3bcc1598ad8836303ac46640f582ba361a025c669031900d62be804b1aae234c01f88b7040a0b9c4b6830f0dca34a447f92f304be0834448866f00a6014402180350082025429291831106426c0d8894f0aaa23643e1887d1ad60d5c2e781e501ea4b6ca3381831b0106c6007800d0cce0974099404b8afa22dc0218041009622347e19285062e155446986f5087e2492025c58512c625b436c857d116e198c44d80430022010402a83130b060c542a3827f0582253c35286fd0586249446081b10a1a220c631909b0f2a250402585cf0a9616ca2c1c96d116e0c4c2c289630cc6011400888d30b06065c492850d1102429ca3489128b07234c44d88b70b06253a2c2c89b0afa22dc0228873112e0b344a7896d11a6160e8ee88fe8afb003400781308aef01140208f851d1e11947c6454b8a9623fa2b1c045007e11940ac8dd48ab700fc0208cf08aab155445b45599462220a2aac94f037e234a2a7c0950a9b011401f859a86371bdc18d827f198d152e1ad894e813f0c5404f4547808a010c33390fe88d30ce4234454388761c9437885028a7f037c46881308a2b36240b0815d1ae5144e292851b16dd14265e08af8897f1ae454b44b58006257c0c244afa2f210b41678fc8894f198c286409f813e20e2251c0f91d2d12860ed844d018b3b7c6e781591d2502ae0558b1f16e102e65c180c515f21f4c2878af9017e02e450180951b7e338c0a48d66818b0c841698a0300c203c405c80c507c633fc0cc8e3f1c4a08fc6b244618716489a209ccef0e8d01662d88058879f183c947439981b2454a1acc57f0af6072c16242998b764892139c39903d9096e38b90b4845342dc5b24225830613c4099813501be451a08dc1f911d1043e2098d7c820709ac91b4075830205fc036402389561bc401188430d560d6403a890f0d1501d603a84ab004607d437888430d560d6416d80b30a5e128203ac3250956008c345856b0451011e1398b30804712ac0118929121e1042011c5cf107a12ac00c84610c4613f44a08913125a040c4754019844a49ac011841d04b608940238019083a043c0f380bf0532159408d9389082a110c12f8074823717bc8128c691146046c4344299844a008c114c46112510896011841d053213c411485390afa011c1e7801902fe02fc0f385f70bf217bc993933d210e0894169874d1dfa21ea14cc645083a08a401185750a721404023857f017e00640bf8c68844b19fc11242398dda0c7c04d4047803217bc11c84f1008e0a6449480190bde08e42788c8c8533107412dcc8d082108a6376866901360c7c2214047803217bc11c84f103ce12ac385856f00b6158484084a28047006425582c4803300644949467083a2c9c02383e70c8a0f8402b8013004642241a7402380a6015402b82288033519c20e8b27008e0f9c32283e10afe12d4259801900aa004c5a9822900450066a33841d008e15fc25a84b304b62c9c1f3864507c2030449181ef21120d3c00c92a0808f0a6420e804685331074a33825f0531128e86588cc853312cc25a94670c8a1a0c0fa8715212648ec34682d3002600443d68298808f519c192804689430c942bf449f895614ac2bc449b935628021fdc3fb13562b243098b2287531bac1d4448b8a2e1dba242d16f074a208c3ce42e18a360e9417044838956047a240c0b30af111f6059857688cf15941db4463800627d48d7446180824352223c0d7092510fe1868aa2886308041838ff51fee43e220fc6f103c5105e3908de2882302cc2bf43f381ae01ca1f7c52f11650fa60df85b520a621721edc5d71f010f6610086e7037e1b0a1eac23d1e390f2e543874115110f1e32b8828829f053c0a393a4877312a425688fa876f1584059437f858a1a2a057cb3b015e05744ab4379816612d4259856d0e2e1a321b2c095205a11cc898867b0ab10a0636f91b884e7040c5c942358de2250c12a40798dd601e20c5c66906be4e2a0a9c06303de1a9a09ecd1508ce3442059c0470ac60244039813d21de02cc2788fd518ba054ca4890770846109409183fb011e137c466852116bd054e039949d18ba43bc89b90850822076c0a9842b07322c74205870716062e7c4c48b8d15ea2e645008b59150e29748bc8c570c25054e064809902a62c0a09ec0470122158c87780b309e21fb44ac9187293a185c3138319063e3f548429187062e0b4c26f823505f102ce0238091026a158c62e40918122011c059813d050202cc09e80470ac6062c212842319d2011c2b180b3027a062c1b28525159209cc0478a0f01ca03a42928fd521de34a488d8d2b275a39721b2c0470ac602cc09e818b011e03a41b2418b83160ac62928bc0850313c420e8af6831752747ea9203119904f6023813d031613c4166890f06f1062e02384f9083e10641a2413d808e243c0238091016604f4278856305a6527407890df06c904f686582cd1672158c52580f91faa41dc1408d050286) (ReplayFast.packedGroup 6 0xed21e1c21f067a130c00c853509ea0ed628280e91662139467f8e5286a7520407492c50b82282210fcb310b1e0cf42618353043e52cc5448a0319fe081407492c523ea47e457c851b012a35946b3846709e9087e4d88a2f0c7e16046968ba11406087c0fe879115f21c7c1d283c686a72e842c0863714060f0c57c433d96622b0c19e8a2f06a62094403827486a74e4c5614275886e139453d424d8a2e4a3a0a9c205271e4b140a981b483f7353c55f8e4e80df29ac5418669139601bc531801914f209d453b941904c229d40fd8a710cca44b427e86ed01360bfc24c8435049a173c2f3924d1501093604a866904460d4c126840122de22543cf83f9150101be4e58a83076a01bc7e18a32876b2a0c89681b10a5614b41da406f94d6025454181b114fa19a453a86eb01f213044ac8a77157601ba260ca7514d629e46608a7084eb2a0c0d886ed013619a418f8a6b1396130c29d8a71076a501c5e18275104d0ed65358a7714f229f41da8a70897304bc055417d82fa0afa25ac14d09bd12c60e388128837467c26483a315410c0637e830087f3429c1fc40098012199c20d806307dd0026333842300111296187868b0afe0994131803e89471d342328ce482674dcc09944a18db2471441b870881731d0c05c400d801a14fa241c00d09690ede00683b688fb003423e4481801a1202208c00d082101d6006807488c700342314467801a119a11ac00d0469023e006808e877300341dc40ff801a03fa1bcc00d06f10246006809087df00341f740b3801a02ca23ac00d0fb111960068a68887f0034258441b801a34721d8c00d0be10eae006909c86af00344f84347801a32d2191c00d06450d16006841a867f00346744333801a1d2a195c00d12a10c6e006890e861f003449442b3801a154a03ec00d00f909ee00688ba84cf003419f4259801a27e2120c00d11f9024e00680928383003434641b1801a1d7a0d7c00d068d06ae00683b0832b00340d5410f801a25da075c00d0a5d02ae006881c805b0034016406d801a4c9a02bc00d10610156006903280a700344a14051801a24f2022c00d1261010e006825880830034495403f801a248a01ac00d0ef9008600688f4802700340104011801a01b2007c345001b00d40288057001a10bc0298051001a060c01a80550022099c193857d062e003a008c00f0afa0c5c008805300a200340c18326802315f4007831b111a014c028800d030600fc020831f0156451c646801104d222740ad88b70aa2245c479892f0c262322008c1c10021003e006803504f50036007800d02620114393804325e6015c029805100aa421c3268011035e159c08780130656323426a82ed0a020d3c3878502808b010c0288d4d25e6015c0298055210e193400881af0ace043c01a8045001e003400992ff0656323454e81950a020d3c8c4866c808700440d785610086014c00780eb0ea906be0d7845f021e004429c810f06560b340d78043008206c426d8549087e25b446989130caa03e421a87b7089e2b846f541b1802206bc02180450082133c2ad8ca70ac6152457041af802232342938924821f00442948c8c80873234008856b0aca15a40ba85290a4e24940288045001a004c02b832b059a010c21f891311a613bc475810f075646241a785c2821f25b45788dd280870cac0288045001a004c02b8043164a2eb41a79189008a01042a584a311a5010e009805700860fac8a594048087004c02b834b11d6043c021840511fd043e0228041166a3eba021c549006a011401f8041121623dc4658a5501f221d45084011808a01040d7848d006a014c02880570022060c2178043021e157448b410f8a42142c479404380a2015c01a8011085e014c0c18045008206bc24682b302f6245c08788f28023014c028800f001a0c3c044835703620c3c02b803500a210ac1ab8333021e06bc021803f008200442bb84651afa39bc12088a488cb06bc022803f02ca11d2008c33306ae0144006800f006a015c187842b021e04c40ba801300220034007803510960c5418b88c51142374c480410f835e0114007800d007e01043ab810f08ca03e46eb809502ca15dc0988315113d0cce1ab8057006a0144187842b008a01040d7848d007e2384478891d080a0ccc6ee4357808a01040d7848d124a148447f430f801a003c187813286670254455430fa1a61acc007800d02620c3c93b832a861f003c0068131008a01040d7848d06660d5c93a830e86af15240228041035e12341ab8e471bf2393c232892486af0d5c07282d311810d5e0228041035e123448188ef1212153404a88a68667003c006813121a61acc2a484f10756011402081af091a014c0288043002600fc02a8057111a17342e5830f0c2e17949e688a3210e0d5c54b81db046e0ccc0a089031dce119473243578d7e0c848a34333835e00fc02084a1152d06be64681af00a6015c26084a5097106be1ab8333191a014c022804300ae434c93586b3097a0c3c0d787170b9506be0d788ff0666015c0298c8d24d612f42a48045007e0104705810f05a60b3446380e5118106be1998c8d06ae13c4007800d026215241d5803500a200fc02085731766323c1eb866d035d10fe01a895a86af323401a888d113a047c1ab894686670034007833302650d5e01a811f087d0cce029833300ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa67428ae1028620fc6818e6b26fa00a40f08e9d0cf64b6c1c1931b1d45029e73b87d31bee0ea496180e11d0a3a346bd823f041a029c0938d6104a61eac0fc81f11d5639ac33b828d1365094e29d83b300da043c1b98e9d04a61c72070c7d31bee0ea47469145074e03840939145026a4b0c14594b50586104a1d4c3a31d090e9e7428813074705246814391856214241c6c52116b90dc61d38ac2850701744768b7c82a30b3c008405999120f1c02c8151157a2aa45538a0d1572039461d828282a305d40a88b9515e62d54513835b01ca3914830837082a318e41c683a310aa209c412882b0fd6201c3bb8391080a283c072815104e90e469288a54871b2b7c50c84051fc901665508b090f6a209c2398b09159200545918b051652016463043439e1a3ddc7b88e851ebe3d9407b834286bf00e45a443538642408a1a8c30f00460b6c16c835101d60b14208435185b603ac252434ba7ae0d2c1c88574869b2b0c5988b5d06a22e4a17ac25505861bfa0e9c1d300190b9621c8752855b1bb436642839f022a4a124c4e50f2d08e60bf8181064a0ec434542298b9a4dac2e342238c4a4f32101c56b01ad079e92a94130d1507160f380a70389079e6d580ad19b106c678f8f37047a36e20c5c3e30065025e7968f43047a372a037c5570a8a3e32027c9492392368201dc03b0642317a01dc223012e27440c582231f86225c01d9439012e2a9c114806f03620b4c027854d04de184c55c41b180de088c7e1803b2872025c5538229146e0d4c55c418b84463f0c01d9439012e2a9c114806f139a28d40d883531519025e114806f1f8600eca1c86ed210214a404b81b103162b344eb8ae306a628f20c5c097036208a40378fc3007650e437690810a52088c02081e70472080c3238c7905a6062c124420392de262c4be8353131906c603782d3009e283c17a898e812f01bc3769081007614a444b82030b0218f404b82d3009e0d34141897505ea26d204bc22900de3f0c01d94390dda420429482230362025c5a0855313e60d4c5bd42499962092462542299f8600eca1c86ed210214a411186690082179c9fb88530d160e2c1b48429003e248204bc06f040618f42c0828308060e8401d94390dda420427e8669008227ac4fd80970cba17f42e790a52782157c4ba420380de3f0c01d86ed210214a40d8820304510a0e1d08721040245a4332908c847301bc3f28c5e845329445ba89f710ae1eca101c06f03620b4c02789a105ea287a037c8970cde01ba01dc8970cde01bc44b803b05a60be4027c2db0cd20104101403b809e136c11186ed210213f462f82ff1f8606c411c86b9093e0a0c8f78229156628dc55085810d9600ea114c22909c60e8c56085810c7a29144f0860d082d0a0e55384e3160908e602782231f8606c44f78b6514961ecc3e3858109b61ae4584849f0d962ce48f7835e809f088c7e186ed210206c40278239155227bc59c8b6514961ecc29587c915be2d8458487eb05c908e611186ed210213f411c82830f961d4420d42398dda420427e8c5f05fe3f0c4e1826f0f1e2782027c2230dda420427e8fc304721bb484084fd18be0bfc7e182ad23de2b04027820104de270a156cfc313de292c07c8c5f05fe08043d98353055a1f1c0dd924f10a60ea45b34239946e27443bd8aa8840731e49e082030186099a111c0410cd219143448421044617dc0074041847201021afc7210a0d062e391818a86a70c341ec43478e460d7a119c01904650c161fc8d1a84070b4c101419988ce066215ec56d06a5086e117821a84f708bc22540a1857a0282131c7011a95080e12f82028083098c132832504f60104132800f0bee09ec1c68b2705b60c7c1e882cd064a0c1494e82f30d5a1ad435f80df020e0d1c7ff8013013a04bc27a804d02b50c1612f8687200e097c192894d04ca003c2fb827b164e0b4c18f82cd04be0c9427d864507ca0e4c17c8f69060a0afa13dc2db07a2098c19280eb04f60d1421fc4fb06450f46378826504c610fc166800f0bee0f4412f82d300460c9488d848f0a6a133c074894c853f2e4c14f8b6e8ab719141f0455591ce2be214bcb6915060a5c5794553988229322a8cc4314b1153e3ea8a4c8a9b260451982f51409152e49989fc8a93290c7ab454780ba0764696435d86ba3d6229fc97b060e0c4c544452fa2ba06f439f8a2b05ee2a1a24cc41300bb126402e81491a7e336c0b38cfc856b1afc35a8d5d05690ed660e8b3086bb3d547a98e291ea23d3c08a83b506520d7228bd1551a5a1cfc51582fb13590ab637582ac83db0e6c0f6450d87220d2a282c1f30b463ea2264c6ef0df212f2262c5711fdd13060b38f59160e02fc69f81490fa6390224ccf591cfa059c6db43f9a36e05040a68ec087870f0c1fc815d02c233f48fc8d7087f32c4c8fc8d3e87873b5472d8d0b02ce47e46c343b58fce3d3a16bc61301f214841ad82d6808300fc059804086a715c4059429f853e130c09a433d883a00646c68442853f2cc4272821f067a163c26183c3053e520412f92c5036a07cca3384f501ae14141a9429f8786087c19e858f09860ed41fc8325083a1dcc34584c520c20a7a1fcc21f067a0f0c1da841d0b1e2cc427284370baa160420884971362280c67f863f03fa115c57c882d10110f1e8eb92e108210ed626184f501ae) (ReplayFast.packedGroup 6 0x15ac39c852924460162045c321064a3fbc0cc92230316103c1f18a2d1ed5011603482cd00d6068c088808b00d201ac08892e10089022e166839923920c841928b071fde02e450d8182808b04dc192818100ea119c2b58bd705661c4c38685ed0bea0fac0e3866d0c9e2a740c682f1008a01ec19c406980d647249708321064a0b7404580d708ce01d40348115207a46d428b897b0a1202546ad8cd9029636f208ac0d7026a14a417c850912f614fca084069973600dc034897b0a7e14242979410811701ac16e91c925c20c841928073011608bc0718017036a192c10380d90a7e0172045d1c900d6009416e807325c20c8404582f90a1214fc6db87f707ea3d42045c06b05ba01cc8e48321064a4a743d685170a1225ec04a88391b5622fc4d8402580d604dc192802500ca060408a808b045e2e6c5d280e3026a005c3e890ad06d20dac0da84d90df2192c1448207001a04e406c85030d462c3a045c115004a031c0c0806b23920c84192808b002e074c0f282cd230e0be41cc90270305074e08a80250302074c0f2cfd900e61daa0e9c08b12f20454012818123920c841668399139236dc2608e7c81170454012818100d60c84192929d20921eb40e9876b059a068c045839914b2097c7348d21042a26a20e9c1150642412401280c7030201ac3b581c5864241248e492e1064a0b340d183990a8e060e5ed8c4316fa088c12f4115804a031c0c0806b25c20c8419280d7059a04440aa80370229055609b81350fa243ac26a8bd703a611a208ac0250302035c088806b059a4b841908325253a068c3d6815514360664063818100ca0c845eb811501710556190929d0f5a060406b82cd0732031c0328c47033204542a880b917b6097c127899c822b1c4c85492992226185c91182b70b590446166839900d647249708321064a022c0888115253a068c3d6910b04c9045600b90eb204e1eb41324111811629641178b9b03124c4c6908037187e43ac4e0880a811745548ae8037a53a2d6a012c06b23924b8419281830022022c59788e906e60e2c012932104a5009629d92e1004a05548aa80e322b900960128321038a311c088803702d605a46e08dbb1b5635bc20582cd073100de01283211b6e400c7a98f5b1fc23d5471481cf006e07944a24111838a07ec79e8f591c663de46df81e5022a0442129c32107d62f5c129822f17362554034914722ba2a1407b8fe11541094e8aa80f71651088e33d8dc5047a3c9a0f5c32112f614fc6db83d5200501a6369931300d101ae16482d903f245640f8806300d60c84192839925c2094c0f58c47098a080c15291c917ea0a3409a84991fce1cec837842b0b4e088a152c7a10ee64b0c03882b92432412c15780f7283a0ed20f5c2c904a60e6416c81eb22b207c40318321064a296412f82a50ee64b0c9a191f900e2089490c904b055e0814532853f12f60f546db42a5864a0c840f582c90732094c52c825f03e239a497082d903f2018c03587a31a4247241528215050625ca152d1c925c20e649908203051f311c132428da0920a0c4bd426594b23484734825f042a25cc57e814b1e41097e7988e71054a3c52129d2e105b207e48ac81f100c60c84192823f0f460be48aa851720924c841018bd6847f0c943b992c3268601c4112921920960abc1028a650a5d08de0758fee84272e6c9e0846526a1068e190929d204d04667908119027e3644759823d1d7504667128e1d047a3592071c0ab040a038c05f934325860c8494e914511ba147c00740e3815602fc10293431aae049c19081f1228a0b7206acd57015602fc10280d5064245141ef934281ab081414780ab017e081438b800f072625549a140ab815608bc93781a7258a2372055c1a70232038c1028c2d174a08bc8eb821309b2035405584b3034601d43aa4213834e04640718205288a30b4937822f0e4e503426887a30e1e485438a8b628233084c102926f023208ba109c0e305a60814109926f045e237423e8c2d174a03549624213845e49bc1028213023304641474213840a511461682130af2109a109c205185a02cc27d41a785a6038a0aac0a502922bb2055c12f015613441d7411794561cfc51740e39aae045c117926f1736081461694450f460464179883f01c617ec19082df0eaa186c5cb88cd09f219dc3f740e383120c8407186f902aa04ac8d692a90b910556240843e822f2e6c18b8116829f2a5c0a784de82874e9c58d8d5302ba08da08bd42b228d0356096812f0e4e13ec1d784d900261aac35981a7253a03546cc40e18c020552025c72300950106020832504be038498d894c8083038412f826500820c9408b827d0afe108c1d583251299045e0708041064a15e429e877481c30c7c1928041014e038408b907b0176010419281131a75045e0208774822705eca55855481c30c7c19280b30082029c12f900701764c6c0e140a788ce09f2014c0e11836044c08b8029014e451c8a28e630d5a1ad406a8ae0822f044c192815a82270c7c014811306422b8473141138fa6398c0898117107e115208bd26523fd044e5fb8e8481c33a148fc8d030292050c6fb87d31cc500a673b8e850052085c68187731cc6084c735883f15c100a60978e8501c2398c014811702263a8c98d8df680533a1473b812f01c2398c1af802881c31f4c9b083a31bed)) (q (ReplayFast.packedGroup 6 0xd5c44341058dae17ec8928611099217341b3800c81134d5c03880890c960cc203fc52700ea1874826866f016603dc246843b28620af41e2807f071e444203ac0f7078a19bc293926b0876041403a9431161e123c2468111057a2db4244807fa3920c94054407580ea49ac08292c301ee0f14293856f0ae64134a17832d239201fc337837080ff19bc1dd8509080a3a740b38dda80eb03dc1e2866f09b650bc1da926b0a4e03dc26d942f0222041433781f7095a12a43e9904d00fe18c41d792c3078a13bc192800d030201d45eb81ed03e6064425c8a3902160c7420985250a31044629383af087650c424687310ae9041607b866f0a4e49ac240931b020a0af468982bb176504162938481263612b425480f7078a19bc935857b09a6041405b896126ae01c40448143015202640889137022e03941da41118222026421684c9179d0446a0683570bf504162938481095203dc1e2926b0876041437a9137092a0dac93b87d0820b4c6c337850906e210148828bb081ef149c06ec399263a120206dc52b0525029613783030872517c126843928b9025e0528096818f08c468940bf858641da05ec2cd223502e627684eb154102c61928989149e12f405940a1823e1202047c4ab0901022e29480d680d3009c16980530822180c029802700821d3416984110e4e1dd4034855c80df37dc0ac8d64804f010463982d304f2014c3a690230d16000c393931b02560b1485a81cb06820d6415081f900224ecc23191050196009c894861126ae0a746404027831214ec345866f20c213e490083b302862c0c26f813f16963b6438e87ff10ce1d24013851d073d009e0138e651b263ad4773810d03ba4ada029c0b900a601bc16190770142022c04780b1064643bc7ea84cf18a102c619283210946408a045c2cf0116048411b408b811e43bc050812f00a60b0c83b80b905a601bc29b83230bba34a4020808b0a6e2b9c08989d48143014c05c8539058641dc03790ef0142408c167929705a2099c1a28ce5064a02c2050c08f00a602e403782cf05a20c841a280a08173014c18b928505ce124c16792970d6618c4168808f002233dc03e85308163120427b84be80a7014c37a928480a701bc1698053018e109421080bd01860b4405c90850eea02c49018c4b18a102e600182910eea02c629a84f30a79014e16782d100a646bc84282d300de03ac008838b091a3fbc13e405385a209e40018631041608141048053016203240fa8475002206cc67b82a101a6004a058c2ef016102d6168815081630b4416780eb1fde0c9a052cce71b4e08ec6d940a189ee0c8a037c2d304f201bc09582a103e20962045c4df16062c2c10b8d4680df049416982cf04b101b6120868a80d7049c012405d84aa1f442414059a2c20cf202ac66f193d01461f883ed1b8500fe3578a02807b4134644403782d605a46bd40359f1e059c6e44025864a0c840128773017e4b0c1458071044a00dc01a803d0566519a01ec321004a1dcc961828b017e01c41128037006a193410691c925c20c94035806d06e600fc2b4838900aa0d2469c8135002e204c1e98529036a00f482580510e020b349fb833b204e104c1288059009238a473e8c47016a32146434059890e4572028c325004a1dcc961806b00da0c8414580bf00e2089401b80350692193469c8017036a00fc09a852909aa472409b82dd0dae028411f81ea806b193428091d9082a04d401a82f2807f19340718bd50ae900de012828b25861074035810e804b47249708321064a009410980370f423fbc26280c70846107418d820317ea0cfc83d850d0732151c07b828300ba26f418889e2806f0c9401284a323920c8410992e1026e1a2c01b803f059a0c3c62f80db00a234b40ec805900d311242678d7506dd01661f1880a80a3317c1878535099e0f8c2a4403f804a0c943458037007e07e463a84a30642084c97082dd01ae3f0c8d1818108ce0acc1f382f901ee2a845988ce11fc100fe38b856901ad00de01283250d1607e401b82cd007e0e6c0088075267100fe19280250426128c190803723460b3417c87d1239241ec345803f1aa2046c3c18645126a060469d8cad16fa06c40e78fe100de2a2a01fc135002e4724192832120f61a2c0fc8105091a04f401f805100ea17a49bf4051a3920c94190907b0d164b8401f818105660d745be89ea807f2cac69d8b4310722b3201bc02523920c94190907b0d1607e42e784a304264b8416e83990eca3e9c2f385f70e1a151c0ea843d244a04f402c803705e609a401f8b7d00b900fe4da897101ba279a01bc7d1069d00968e492e1064201a41668399006e461c24c832100d200dc8c382cd073201ac380802523924b84192929d01c61eb42a3803f0f423fbc26280c708ca043c4068bf5068612e4644403f86424b848e48069059a01ac1cc8037230e0c940718547253a1eb40d1802501160144246813d014a071401f8181056502964f48ad110722d5a028c321059a461c2a3808b0eca1c3c1c980b100a21254435408b80b21d9438a85ab04f600fc147821b16fa27fc2b7929080b3123409e835d16fa27b418889be807f2bb40528149188d00de03482cd00d64b841908325022201140aa8037007d01162b58fee807f01a408884fd00d60b348e492e10642068c02290a92532022c0c0803f08ce) (q (ReplayFast.packedGroup 6 0xb7c1314013802a1cfc00e8a5f00ce19bc284845f076a004c5b782c3145e087c4bd93a106da209c4128473100e3194013827480cf19bc00a873f076a004c5b78a5f16ba0b0c0334013802a1cfc52f82c30025018e1d68af880271cfc00a866f076a28bc0098a89037a25ec10e944080271cfc00a8cff145e19bc1da8a5f003a2e7437d807f062a355c13f89b11a5a25ec0fe824f00c62d740db8099158613c4074812f025a223c0e6801308822fd4122803f220a1b5c6b18567035d026627787932719018e00a807f0cde49ac284822106e1007600a873f14be01fc33785af0bae007454483150586355c4d8806316de33fc05285270dfa49ac077837126ae020c6768cf519e602640b5809d19a10296161873f002a33fc3378d57136228bc2eb85af036e02945c985fb033603a47288e15179a06e2052c0150e7e06dc5ae82c319fe19bc1da8a2f1aae01fc0528809213644d457c40a5886a1b2449f845909de0cdc5618649041d018e161831500c60226035832680c71cfc00a85af0cde018c5ae82c3076a019e2618cff2966326c85584c680c719bc2618d5713120cfc0318067258a0742033c6fd04fe0c54160810123fa116a00ec0150e7e007452f40319c960af4729401d8e420b7c00a807f0e7e19bc4bd853f040200740338a2f04da1424018926b06e218e41d093e90f9206b41714067802a19bc4bd82df0a7e007413b80318e7e00545ae85d70cde14241c8887706b600ae42390a50059007639f82df002a19bc29f897b16de01f457c401580fe00ac00a80cf24ba1ce400482ff020a175c00e947301f5007606782df1355005603f802b01b614a40448015020a42a418f82a30de619ac00d80f701f20b7c05280308037041c0848067003a006c8138228806319ac379811f1cea00c409d86770452462c3c18ea6814b03e4181826f0dbe1c8438282a9014a1ee4a5189ee802b036c03f802b011205b429485af0bae0052044c52901ee042c0448104821714a4854860705fe270c07dca3f00fa292a044c5af011103de4f58ad501f62ce2044c52901120b0c07b410596ce27ec57780fb860e01f207bc0f713de2b7c50c8307226a43343b340f78dba0f6c4ed8a0f0d9209b4245408994ae022451f40db823e01fc03980db149201cc4e18481239228fc16a8a4481b701cc89b802b05be05b413783fa81471acca5a40918dee42a406d402b805603dc854807f005603dc39c8091149229d403986f704fe14a4051409180fe00ac07b8739023e02442948073090228cc0bf917d004903de18c83171465024603f802b01f6024451f80f714d503ee5258a7701ef1bdc06dc27f01450246290811f0cde0e94947882708e6426c0bc913522622a0452b8401258a1bdc13f841110360ba2044c3db149500ae03f8089139623e418b89eb2152276c4fd85d700562782044c07f061a022489b86f30cd6497427e852924fa29d453b88db14d5022618682a300fe022454088f9062e2d4407c8aef012a0242054c77f02e5024683b91051ae1022618682a300fe19bc2eb81bf28c60fa4420884920ce1f0404489870b32282c8ad80910d2609c42578a7d0bf64a947978f25063e0bf478d87cf0f0e2042048c2a3115e29d40048a6b14e24e8453b4089a8c6211c852830d07d223e418b808918ba119c03580e9060902268a6917d131e266427e835b005901fe3a2877480fb01f43e4882705c101f61008364805b025432c83fd070e19d43cf905110ed009e1ba83290e05002629380dd0012149c24683c5004e01d42408111064a06040bf811b057a1a2c20440278012149c2408027025a00248a98110804f149c47c8009012203740c0817f091a009c0a8836300fa0d4a013c00911f201ac048400980ea149c935843b0e4a12ac00482df004e1be402d825501ba04b40978495136e0a140f186d700d601fc15e920d0fde23340d49356804f00b423f852700120b7c25684a900ea10ec98d812d004e06ac03f818102a201aa03fc52724d615ec689807f0fde3bfa013c4d30ade002447c82bd263600b435a84ab00ea149c9358089004e02a2044c2df0e4a1fbc466935723fe3f6433680e7054100b600484a90956149c21d8255025e02240f1800d05da2fd42b78fd9005a0c9a044c5270876037424a84ab00121b5c12a872500b623e4254807524d60dac8738bf5057a15bc04480a9895a12a43b281c081130b7c3f7866d119a1e949ab40098952149c21d87d1001244dc1b5931d162e036a004c5270fa212a421d808901ba12541b5852701520ee406e8089095a12a4255926b0e4a0024893861d0c8e1b5c8269357038e078c15e856f0262070403b85eb01960ad2054c4ab00ea1022044c4ab00ea1a9420484ad095210ec39283b9011241342b7837a81131874312948503f20fba040c081078501fe2118425209a1894318861d0a4e0ebc21d8111095a03ac044807f0d6a0e1407d40898c4a18c403f948504e6309203fc32b03d207bc5fe86b5032101d607b83c50a4e49ac03a861d209a0af403f866f016e258404480a880ff01d430e904d24d603dc1e286170cde50641b88509080a149c03f931b0ade0af40828b0101762ec2082c5270cde03dc1e280750c3a413415e8617283201fc2b7931b24d60dc42028113095a12a4082859d02161d92089c0771761042e03a861d00fe) (ReplayFast.packedGroup 6 0x297c3e18b9c80530144011846709fa1c6c03184e5225644144158751213e22147f8872f0d321b6457a8a0114ba02548d480291b91018e56480510046018c36c8b2c80c70e9403184fd00e62782031c051004613f424b84ad0952159c5648b2d13c2070436c85cf19561a4425040518a56149c27e8051092e11c42558477076a00142848b9f0d8e2da41d28249144e095403340518a56149c03a806300f201f40238b6f14ee286413682f724c21b94028407d8a4e14ac03a806300f213f403e81bd15120b3452f949b0f961d448958b3080fb14ac27e807500c6149c03f88a100fa2d7c5358a0f061644241368697119e139a03ec52b09fa01d4031852700f201fc450807d01060c2c8848cab05ee10dc509408389fa0e9403989ca80fb0e9434b86e50e561334415909f00fa0b34519407da36201f44da407fa2ba2bcc5d08a8321ea0e9433091090f961a5c6524079800a14245cf852f16d22e8454186610db24422031c075000214ac29390d709fa01e40238b6f16d2286400286f1059a018c5848a4b13de1b3c372826b230601cc44188810c1e40b42398865070e10cc8cb407980ea01e403584670de2104439382db05b2095c0878d130ea901e629584fd000a14245cf8ba1074a1b6403989fc80eb14ac29384fd05a600142848b9f16d22e841d286d912f601ce3eb837702ea1004208406797421b64541830b195606744fe4001a6020002031c31100a30b3452540478a4e2b7a000c52714b6119c3aa8527026a0004035404388fa0ebc07f402d9b2e01446e283f51efd009e43b8f9b0b9e0ab4528401d95a62b14533816d1475006e2898adf0a3a2be2009c85908da4a3a002c0050026006c5438317003a2d6447c86f524f6015c06b401d80262bd4009801b150e0014013802b0a42007452e402b80e60b0c045401d80262804186801c804f280422f831721522e645b5809118c206fc52e401d8026001400d8a87062e42a422f838117322804015839c8037004c5008013008e2d640168b990086006c161801d14ba09bc0134047802600b45cc801b000600143378af5003a01f45b5852d283210ec13b82930c2e29748128a7f28e63f74692402d8086001400991370cd642a436982ff140229740168b590a5a2bd403e8b6a805b09bc10090a905fe44dc27e866b0de61bac07c802d16d646a417284390f8e06ec85391db0b9900b607c86eb21520bfc33586f3226e00b457a8355012a17340dd87fc8087004c32c8a008037004c515801b165900b62948af5170202540b84027915e51cc0df80430f79006e0098005003a09b439086cf00361a5c21b843516d62d642968a0100e644dc57a820114ba2e648179473037e19c43a7401b8026001400e872100362d6457a8a0100fa2dac2968073226e29745cc9433205d006e0098005003a1c8422f811f004e297414d8b6b01f2117c3908a0100f22e6489b86f30cd614a400d8b81152a304c45a402788be001400980730da613f43358a0115ea2e641c093df0fe600b200ec307140100160098af5008e004c013801d0d0200145ac926b16d6018c6ab8a87061601f45004063802600740138681000a2d649358b6b0a4a26b431d8a010626093c0fe86150d3a1212002c01d0026011c0028a871aae26b450083130ab2129a002c01d0026011c32a8005058628aa023c66f0026007432a804714ba2d642cb88850efe0c4407c852302e646ac2844047803a004c3378a5d06221b9401386550d0249ac5b5851d0e5e21fc833912b1839010e33b83be806309dc0044027802619bc1b8801d004e2d64284840507420d8429186e3002646fa013c0130cde0dc40138b6b0d02149c00482770dfa28ac07783b509de039400e86810cde142415884050061009e00e866f0a3a1ed441384730a1210140134029862a2a1a013c0132262280200ec013174500568828d8480271cfc00a8027145e004c151807f003a2dbc03a8b5d01f219bc1c8897b061a0a043df881523820ed2013c013002a0a8c131873f002a19bc4bd8013061a01fc151801d16de01d45ae80f9017e009c4d8824f025e0ed436380430052011c2e7812d032900a61da837126ae13bc0418cf9016200a2023c649007e4414107885f0a0a35fa021c63b1726176c42f81930b2a20cc2db8062804f04bc03a829d172604b42ed80930dfe06dc1a6825d0b7200fc8828d7e803b004c00a873f0cde00745ae887907690076013873f002a00745448013054601fc021800101b9010e39f8015004e00745448067053a2e4c2ed866f12f6004c03f80430cf6142400583b48087011c06d84a9095a010c0d380e323f22c0a023c29d12f60c340018727098613f42338509007e18bc5ce86f9076a011c0e3800b15861004326813281b71204052c32501c5019e009873f002a19bc4bd830d1362093c0fe83b527762be2013c4c300261b7c00a873f0cde28bc13583b5086e52cc013806718d9009e337873f002a004c36f8a2f04d601ac1da86c9098652cc265886f086e33fc05280270e3e01fc69680db01d2125c25484ad0e12115c021867710062fc440040db8902104427e840112f600fc28491310fe21fe483387810c12051c0b740a5802a1cfc0098099861a280a033c7a9079a1eba013c4c321962d7413586c90e3e1b7c07c843905021ee483383cf1665007600982a3002a)))) (q (q (ReplayFast.packedGroup 6 0x289c57989fd16fe05ec218405181461daa015c0791506014452c80130056325c5bf4079802614b44fe805114b20c3418b907880a34cdc009402b819e0022009c9fd00562e843318b550a461b8c189872f110640b402881bb0026296403c8a831aae26a40fe91f7049501e64fe802b17422d5429186e310e20142015c01314b20c640078dd10026296418c8027005501460098a5900a22e8418c800f0586009c1f9405196aa148c5aa86e313fa004c52c80790b5e02a45138309238a0c4c54188831102355c166805118c61ec44d48b9f0d4a1e545c5801314b2355c1668315059203a403580b10c924d5c0d0910b0ea902c65138b9f0d9245547e98193052a039459440a98026484203cc01314b20b0c0098a59172a1bec0288a8313fa2d543718309144d01464fe8b550dc6471444090a70026296418a827f059a0b045cf80f30169004e5aa82a300a22e840098b7f0a1602a418b90a900f102a60588a8280a32d5437582a30a460c444fe91c510fe3f3c0548a8300a240ba054cb550a461bac4fe91c51102429c07c8b29086a02a423740c596d2015ca1f40a9818a1ca45aa8af301520d6c5ca40c596aa2e7c4fe85230dd6471444080f9214e02d62358b2881532bcc5d091831102429c59486ef16aa03e457985210dd60a8c21a80b508de0d5405485cc816b2d545798a5901f21bac0dd80c517420c4405a40c5862e4a7422e40bf861a27f205ad18311021eec15540a98a42296407c86eb0cd643f45d091c5062602540548884816329645aa89fd040247dc3fa401395e62d5452c801316d214a489b80788027148400783a5062e27f40098a8280c702c40318dbf02be3d62058cec11b0a05ac766406382c6436a027cb410e862d72013c0b10dda1cdc328918709fa317c854800f009e0b3452c8a49147e08b452b89c3023e02541ad83fd0fe64144013404f816242a4007804f016a27ca027c0b1230e0b4c27e804f13d626d437580f909762782027c2a3215202c48c38c5f00f2047c8ad82d309fa0c340318b5115aa06fc04a804e80c70c3407c8063141e2bbc08185cf0ba20ab4575406381f21bac0318a2309762c8a05acb4115ca018c5bd40b1a84204d4166911b28421bb439b86272152003c8ab82f3220a418435f80b1009a13d4011815a81631c64934849081471ca4166855081371d34333836e80ff1444696405ba1be2b0c2778b3080af2da42728b288047015c1928181064201ac16982c3059e02d402d839318e61f4c011807f20464a740eb88d68127437c57c40578dd201ac02b82d303bd015e049812920721a2c190817500d60b4c002876b0a96508437a8057052d024e094825a81230f2c60b855481170b4c035408383f208cc20e808500b615fa03fc56901a901f60519256808702cc0214035806a3a32039d3550dfa12341c98bce80cf01cc9424025a7662a5a007d0a90e72003c01286f72436026c2948af316aa27f45ca8b69074a05dc3f890670499009600790a90e7201e404d806721da41ea007c7390cde047c00286ed230e49e498984670c2e189c03e8025064a15fc064800f0ef2408c2d2841902a50096193800500fa049c98986272046009203ec00524f204d203cc07916a901d603480f080e70c5c033c6ed000a01d403986f70de601e483d807d0ad6049c37b86b30d6a1c8c033832508d21a2a03cc07914b101f603a86f720f6119c37a90770d6a44143768c2700ce3f640748771028901d603986f70de61bb4002831700ea41ec07e807993fa2bcc0318b9480eb1bb400280750de62e5437b80fd062e01cc37a907722b641d44fe40758dda01e2039c0730dee1bcc37a86b5062e451c4c5897f132e25c404a830d037e44148ad8da080e701d437b86f30dda1bd40398a4717022cf44f2830d07d22cfc249807980ce035a039c6f500e62a9c03e807916a901f63348041088501ce03a86f51682190437b86f30dea01cc249852914922d444f58b3915aa07f438f90c880e71bb437a807280eb14ec37686f500ea01e42238b5480f31bb400240758dea1bb40338073800a2d52033c3172046014c3a6832500d1018e0df865f05ad017e0b380f480b70e6c095801080a32a0c1378a58808f1454062403f807e011c7be844f1c6d011e228844d1c7d00fe1ee8f8a807b12c43aa40299026070a011c0050811002e37b86728003149c295800b00520bfc02880410046000427e803d140628041888ce1138609fc96286fd05d2199c893844313ee274410889e0807b002c17f805100820004295852706260c341838a5f15121bf4161827f258a0ba4893829e80532dbc18989ee801701440208023000214ac233852709fa002c0238b6f16d627bc33086d90e5e220c84d80290d1631d42e7803d0c8a110c1f08667072a2d9c3e18a4b0dfa00fc2088ffd0472213201fc051008213f429380470a562dbc0118b6b0db200a434585cf092e2c2436384a0807b014402084fd0a4e002c023852b16de27bc0118b6b0db200a434585cf18ea1984397888308e6318c04a846715520e841ff8355007e15a423b803d220a2f8c02f805b026a4b1408c8315224500fe208823916ca0f045844029880210741bb83a11551002e028852b08ce149c27e80291662280c01f8af900821394895800b220a061c41384011b9204d4962835521361a2c18a81970b9e) (ReplayFast.packedGroup 6 0x394a0c803b096d024e04990df0719033637b80f2818f0b0c003406385a6018a056c03b05a600ac003405f82c6017a055caff16f1017e02f8d7102c2396a052c4ff0a6600de01b8b1280df01bc0a140659aae01940528fd9018e02b427e831f015647e41029343223607c45e4822b01b615043ba40c7814a001409e40a5815a13f405240ad814601946ab8067015a035c07180ab23f2001408f8189018e364c75e8eb5047a34ea063c17b0ee902b606380e3000a02b2063c06700ca08142338001000a03540a2853909ae02b410192c302de0f82056c205028a355c0328fd902062f248ff80c50821021e724813f1dd5020602493c280e71d547f5814e80df12d454b4015802a05040a3840c802b086400a4065840a408c1908063800a01a202cc9f3012a2b92024c993028e05346fd403980e208141138d8b000e1f44199403787ee327201aca6309d229c2014c40717f200e2013c9b505f625d2003c06b000d004e01a80371bca05947544007800e009c0098029001e2d1c0bd805901763374a558b5e8053001c1938007004e004c05d8d4301d200a40e180d90101009e0248007026a133c01380e9060a104c1668004804f003c01380d680b3001c1934049800e009201cd27f1cb1009602083268027018c7458f9d23f2034c0cf4007826a009400380e91895001e0038813026e47e41e980711b1604d401284d709aa133c18f801700b22374073873300260124002803905722ba2024c31f016a0454061833f0639004e00b813700e5001e40980df1b1604d401284cf063e01648258007032a001406b80130209001e6c591f907a6204c5d3814b000a00e433b82d905b6344c024810f16be2d1c66e817b000d01668fc83d31b16204c09a8025099e0c7c9be8059007202d202cc071010e0184032808d26fa362c09a80251026037c26a831f026e0654234800501ae091c088859f00b100e65d38039169a2ddc09f806e807301245d4867917e5009618f8135026e4ecc074816b032e009405a8117018e051417c90ef09bd009601c93b3004a137c877894a804b00e40bd831f2766065c074816b002e04dc17c9105028605340a48025274a3f5408d8073021500e60cd831f2766065c074816b002e04d409b81210072441426f8143168e052409f90d3274a059c082807391320dea01cc31f2766065c0cd812101d21f4400b813705f234dc5f784df19f647e43aa88cd14da00e40ae8d091bfa3abc63880ad021a078484190ef1d8e05541c1902b06fa3b247628ec302561d9491780cd00e648ca090c0e902d604d405a812109b20af43ba419b863e4ecc0cb803b1fad065e0748005059a441c0ca8bcb23f230ba0b5c135026e1aac359816a832b04d409b83390e261c340b5c4d10079031e0638fd5101d058e02f816302d635a20c9c575018a32220c8c005018903de29680f68107023c00240138106004a021c0430025062e1bc801280830104009409b8136004a0c3c55b002501d603a801280f301e4009400b8016004a0c1c4a30025016602c801282f30d44009405380a6004a025c04b0025027e04f801280d301a400940a7814e004a036c06d002505de0f38012807700ec00941758472004a0b9c66f08c1006600c801280af015c009417187de004a0b7c32f002505b61f3801282d336540094167868e004a0afcd750025056613e801282ab1d340094153964e004a0a8c3b10025052e5528012828b3764009413da89a004a09dcc73002501460288012827319bc5274133861e004a094c7ed00250486a428012823f5204009411ba962004a08bcce50025045682780128227096400941118bc6004a085c5e1002504260e08012820f52440094105a912004a081c7ab00250406894801281ff3f0c00940fd84c2004a075c0eb002503ee896801281ef498c00940f5a0f6004a079d081002503c62f5801281df17a400940e58cd2004a06ac6470025033e3218012819319bc21740c5883a004a05fc425002502e62118012816b1a2c009406780ce02d2051c041014502d6009802b80560012058cd1913e502a605c8aaa81470014009409f861e104202fc16900bd01e6020884480af01041bf40518c8a0baa015c317004d004e0098b7f005605ec02b80511742469457980bf00562da4009847b0c1220ac3c08b7f02f601e40b7809513f90146009802b16fe2da40288311013d0146394801300a1027e26e8b2880af0a5c4fe40138026027c02b8463013e02a45cf807900562da40098a83019e2e8436c830b13fa06746558af280af02a45cf8a270d92027c0158b690026033c5d080a3092e2ca421b805701ca115c85580c48147028c00940a98026027c25582c701470004051409f80260004009809f09560b4c051c06b0901027e579809f174229648c1887f20ce00ac5b48b29086e031204fc01311f2102203cc02b16d2146c579402b802600ac03c8b7f0012033c43040798056143c579402b8026028c13b8079099e2bcc293802b174227f48828313012a2dfc04f83151a2e3722051c02b1742004c03c8af314b21b942938b7f02f61f5c4fe409f950645744ae407993fa004c03c800916fe00ac5d08a590dca2bcc0bd87d680f32bcc0158ba113fa01e4541812f013d01e657989fd012a004c13b8a2700562e84136807904020c4c4178ff90db2214203cc01304ee)) (q (ReplayFast.packedGroup 6 0x1042000c0010006006c034875502f23f6401040018006010401c800d016a104400082c4800b0b4c01b4003800a000c011801501160344009831f0039008e01180390005008e0118003003202cc393800900260bb400280830e1e1c5422281848047000c00a857b004615d200ac003002a15ac00c8038802b000c00a800d0901005600182bd0036159c06e8029002a475a014c75523f201ba00ac0030ace018c01c4003800a1a1c0458003002a13ec05487551a26021c8ff80c100c202dc00d90850cf64f0a00ac0330006005426782d300563f5426880288057001c01588cd00260bbc18f8c2d005900ce00a803d015a0c8c21d803d015a0c8c3aa801b006605cc02a90850bfd00f63aa801523f2006c98e806f09aa00cc0618397019100ce001801500531c94169800700260bb418f8339007d0056045801b026a00ac9628013063e013427a875523f2117408c8bda8007000c04582d3002a13d43aa91f9008500560cc8755009a47e452d9384800700540458003015a006c267907709be47e45368c4301f2013a00ac08b000602b400d8755064641dc8fc8029270a0c7c02482d30cee1d945d3400381161bc4392801b0066000c09691190eaa47e49c280b1002a025402c84eb1591000e0038003007900ce21d86f1099e011c267801b09f600cc69890ef09be015484240478e4a006c03891f900ba137c0969118808701cc52d806e807f2cec09f8aec80370b0c00d80068073002409a40378eea00e40638036807300140084033899e00e40198401007e1dd40bd855d26724bb404e80cd0aa900fe169800700360b4c00380390802004c003911b05da1344392831f067202bc05a403b9a5a009c69584e10fad00e619080390032031a01cc4cf011600e401984010fa6134400c91cb064a1c9401d805d0dfe001404d403b80e201dc24c40398072006403e87748073006400382d3006610ec3928019000e0c0400c80378a9e024469d4033815a00ca016c07f1435006619080138032022c19380190026006c0338041253a00b481191450176082c88d8235007e0292016c0410036010c05d802d228e0a1c88d80e9060a05f401b402d8272401c410401981460c9c00280390027004c016800100760c9405d8018807700ec8a280888077006c009800120ee00b40218047009602743b8803b15b5012e0c083268027006c009804b01ba00da025c013005a30c2009d1c9005a006c1cc80130076008c0048192805b00b401d8046805b006c23380dd005900c63b280b480370b0c035804b059a0b0c00d80d7062a00b688280368037012c16682c3062a01ac16582c901d2001402080eb003600dc05380010059006e18a804300ce47e43aa84670062006c0d0404b858601ac98083151aae010c65182be8087010c16680a305fe012c193404380ce010a025c03b05fe011e02083270112060c811404383b2026452f403f827204bc09692a1007e03b4625403f806e4c040e140398082060c1908b07204646bc7ec403188ce0022016c04b0afd0036018856b005a1a1c00640318ad6119c01887550322344a018c005017e02e4091402d800243bc2b5846700330c9c3f180410052056c0a680050d0e02aa006c31f21de119c3aa8d13003200345d3867727660202006c4670eaa4df401c8d13079204dc1eb818d000201c403d82b905320cd40068338803b0004016801d00ae1042016c467263615fa00ec01d08ce000409b807b0afe11e40408677174e090c388870b05da00f200ec46723f243bc00e402180ca1dc200ecbd30cf62ada00bc3b70011003e01d800b801215a42b5809f0aca149c29487250fa61354020817f030205d405a86d702ee003c005800705861bfc0c28ab1082600fc070400b830200242b58041016a05fc293800f0a5215a404f84d505ea01aa004c0092392010c00587d3008e00c440d80170ae20314689805300b60c742098020802f011c018800300124724011818102fe010c020813300161c942ba80b509a2003c17a9225002e016c37f81ff030a2ac4209802d003a29040ab8523012d016e161804780d60022021c0090077022c00240218026016c28c40098076023c01d8083007600240188007052204bc9358065011a10ec02184ad0952441401084d9057a042436b81510082032a010c03b0062001c00482910dae033c02184a9095a1894010804719d606942d0811302a5011e0e481708077441402380a1007600dc02387250902017c27884d12636024c00280d105da090c466896117950346002807d85a6001a02fc481263600ec0374047807600dc18f804708fa012e16280b4808f040401d82bd1a26053a01dd32b090100ce002800a8023002c09a400f81e203bc008400b8066003c19080330a52010489b81290016041c072807d090204ec8af8bcd17a212f40b481250ada43bc0a183af06962a5c8ff804708a62a841de8035a74a2c2c0ae816119a500ce033805f099e036c190803b0eea017c29680ff00ce010426784d701b203948548327024e03443e991c9031e03f402580cf02ee00cc24e80350936371c183803f159100ce02080330935036e39180070006056437693a3007903461928182819b034408e405f819a03d201bc05f006d033607b80fb0eea036406680fb064215748778a9503b5033607b80cd20ed017602e800681b3) (q (ReplayFast.packedGroup 3 0xc06a801300d20bbc1768137000201040749105262e051403c80bd05b6005403785350a6e13542a1841f054e0ce446e862d016a007c398401580063f54036808509f5003600180690002006c00a80d701d23f6488d809d001900568828003002601a417782ed026e000402080e9017a00340cc875526ae4df402880b502be135419c400d8002137c0a18a1b00fe009c09f8d93012a34aa000c001002e04d405982bd0006006c034800d017600c2006c001002e119c09a800300d2006c0c5806501ba04dc059931b057a050c26f8149027e00d40209357013600ea000c003004a006c18e8001000601d40928481001a) (ReplayFast.packedGroup 2 0x10006019c00640038032000600180110002001c1698135000a002401b4005800a01c426b90eb000600dc0b6800a800b1f4426b90eb00060104003813101a600bc0938045016a48040c3800f006d0006006800700020012006c00d00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33104 : (runProg 6 (evenMask 217) (s33104,get4 s33104 0) p33104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h77 h78 h79 h87 h92 h94 h96 h103 h106 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33104 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5310 u62 62) u87 87) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨Z2716,Z7076,Z2716,Z2716⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨(R u121 Z1276 121),(R (R Z5579 u62 62) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6486,Z2226,Z2226⟩,⟨Z2904,(R Z7251 u94 94),Z2904,Z2904⟩⟩,⟨⟨Z535,(R Z4552 u103 103),Z535,Z535⟩,⟨Z1564,(R Z5757 u106 106),Z1564,Z1564⟩,⟨Z2403,Z6758,Z2403,Z2403⟩,⟨Z3052,Z7499,Z3052,Z3052⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5100 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),(R (R Z5850 u62 62) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6933,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3467,Z7777,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5407,Z1100,Z1100⟩,⟨Z2072,Z6226,Z2072,Z2072⟩,⟨(R u117 Z2742 117),Z7112,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,(R Z4206 u87 87),Z334,Z334⟩,⟨(R Z1339 u94 94),(R (R (R Z5670 u62 62) u106 106) u126 126),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2258,Z6586,Z2258,Z2258⟩,⟨(R u57 Z2928 57),Z7281,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4613 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5780 u106 106),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u15 Z2419 15),(R Z6808 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7593 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z888,(R (R Z5181 u62 62) u126 126),Z888,Z888⟩,⟨(R u53 Z1874 53),(R (R Z5871 u62 62) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2601,Z6962,Z2601,Z2601⟩,⟨Z3540,Z7813,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R Z5463 u103 103),Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6351,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2763 53),Z7142,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4308 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1393,Z5706,Z1393,Z1393⟩,⟨(R Z2294 u106 106),Z6673,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2945 121),(R Z7444 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4688 u62 62) u126 126),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1735,(R (R Z5800 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u64 Z2460 64),Z6856,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3270 64),Z7656,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z938,(R Z5215 u87 87),Z938,Z938⟩,⟨Z1948,Z6018,Z1948,Z1948⟩,⟨Z2649,(R Z6999 u94 94),Z2649,Z2649⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1224,(R Z5521 u103 103),Z1224,Z1224⟩,⟨Z2194,Z6414,Z2194,Z2194⟩,⟨(R u53 Z2820 53),Z7197,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4480,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1452,(R Z5731 u103 103),Z1452,Z1452⟩,⟨(R u14 Z2352 14),Z6727,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u57 Z3010 57),Z7466,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4723 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1790,(R (R Z5821 u62 62) u126 126),Z1790,Z1790⟩,⟨Z2481,Z6895,Z2481,Z2481⟩,⟨Z3359,(R Z7745 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z6086,Z1971,Z1971⟩,⟨Z2691,Z7027,Z2691,Z2691⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z5336,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2035,Z6162,Z2035,Z2035⟩,⟨(R u53 Z2725 53),Z7080,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3888,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1282,(R (R Z5586 u62 62) u126 126),Z1282,Z1282⟩,⟨Z2234,(R Z6540 u94 94),Z2234,Z2234⟩,⟨(R Z2909 u128 128),Z7259,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4572 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1568,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1568,Z1568⟩,⟨Z2407,(R Z6783 u94 94),Z2407,Z2407⟩,⟨(R Z3076 u28 28),(R Z7522 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5136 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5856,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6938,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z5414,Z1114,Z1114⟩,⟨(R Z2078 u103 103),Z6302,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2747 117),(R Z7128 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4218 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1364 u28 28),(R (R Z5685 u62 62) u126 126),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2273,Z6614,Z2273,Z2273⟩,⟨(R u121 Z2932 121),Z7287,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4641 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6825,Z2430,Z2430⟩,⟨Z3211,Z7600,Z3211,Z3211⟩⟩,⟨⟨Z897,(R (R Z5188 u62 62) u126 126),Z897,Z897⟩,⟨(R u117 Z1903 117),Z5962,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2609,Z6969,Z2609,Z2609⟩,⟨Z3547,Z7824,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3792,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1154,(R (R Z5479 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2140,Z6366,Z2140,Z2140⟩,⟨(R u117 Z2785 117),Z7159,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4344,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R Z2319 u13 13),Z6682,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u57 Z2950 57),(R Z7448 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4700,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1750,Z5804,Z1750,Z1750⟩,⟨(R u64 Z2464 64),Z6870,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 (R (R Z3288 u32 32) u62 62) 64),Z7675,(R u64 (R (R Z3288 u32 32) u62 62) 64),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩⟩,⟨⟨Z945,(R Z5231 u87 87),Z945,Z945⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨Z2662,Z7005,Z2662,Z2662⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R Z5538 u103 103),Z1235,Z1235⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R u117 Z2834 117),(R Z7205 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4506 u62 62) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1472 u13 13),(R Z5739 u103 103),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2359,Z6736,Z2359,Z2359⟩,⟨(R u57 Z3014 57),Z7474,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4730 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1813 u103 103),(R (R Z5833 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2487,Z6902,Z2487,Z2487⟩,⟨Z3420,(R Z7754 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5281 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨Z2698,Z7034,Z2698,Z2698⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5375 u106 106),Z1082,Z1082⟩,⟨Z2052,Z6210,Z2052,Z2052⟩,⟨(R u53 Z2732 53),Z7088,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z3966 u62 62) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1311 u28 28),(R Z5660 u103 103),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2239,(R Z6550 u94 94),Z2239,Z2239⟩,⟨(R u57 Z2917 57),Z7265,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1572 15),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2411 15),Z6788,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3092,Z7535,Z3092,Z3092⟩⟩,⟨⟨Z859,(R Z5154 u106 106),Z859,Z859⟩,⟨(R u68 Z1857 68),Z5861,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,Z6942,Z2576,Z2576⟩,⟨Z3527,Z7792,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1124 u94 94),Z5424,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2082,Z6322,Z2082,Z2082⟩,⟨(R u117 Z2751 117),(R Z7133 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4240 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u92 Z1369 92),Z5695,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2278,Z6634,Z2278,Z2278⟩,⟨(R u121 Z2936 121),Z7414,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),(R (R Z4666 u62 62) u126 126),(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6842 u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3256,(R Z7643 u94 94),Z3256,Z3256⟩⟩,⟨⟨Z911,(R (R Z5192 u62 62) u126 126),Z911,Z911⟩,⟨(R u117 Z1917 117),Z5981,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2623,Z6978,Z2623,Z2623⟩,⟨Z3566,Z7834,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1205,(R (R Z5497 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2151,Z6384,Z2151,Z2151⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4363 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5721 u103 103),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u77 Z2328 77),Z6713,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u121 Z2974 121),Z7455,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 (R Z674 u13 13) 14),Z4706,(R u14 (R Z674 u13 13) 14),(R u14 (R Z674 u13 13) 14)⟩,⟨(R Z1763 u106 106),(R (R Z5809 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2468 64),Z6878,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3337,(R Z7734 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5256 u62 62) u87 87) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1961,Z6050,Z1961,Z1961⟩,⟨Z2667,Z7014,Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3860,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u57 Z1250 57),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2216,(R Z6456 u94 94),Z2216,Z2216⟩,⟨(R u64 Z2870 64),(R Z7228 u94 94),(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4520 u103 103),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u77 Z1490 77),(R Z5746 u103 103),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2376,Z6744,Z2376,Z2376⟩,⟨(R u121 Z3028 121),Z7479,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5064 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1817 u103 103),Z5838,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2495,Z6908,Z2495,Z2495⟩,⟨Z3427,(R Z7759 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R u92 (R u68 Z1010 68) 92),(R Z5294 u87 87),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1986,Z6121,Z1986,Z1986⟩,⟨Z2704,Z7045,Z2704,Z2704⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,(R (R Z5395 u62 62) u126 126),Z1091,Z1091⟩,⟨Z2067,Z6218,Z2067,Z2067⟩,⟨(R u117 Z2738 117),Z7098,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4182 u62 62) u126 126),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u92 Z1328 92),(R Z5666 u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2243,Z6570,Z2243,Z2243⟩,⟨(R u57 Z2922 57),Z7275,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4600,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1586 96),(R Z5776 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2415,Z6794,Z2415,Z2415⟩,⟨(R Z3099 u128 128),Z7575,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z879,(R (R Z5163 u62 62) u126 126),Z879,Z879⟩,⟨(R u68 Z1863 68),(R (R Z5866 u62 62) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2584,(R Z6949 u94 94),Z2584,Z2584⟩,⟨Z3534,Z7805,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1128 u94 94),Z5453,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6338,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2756 53),Z7138,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4250 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u92 Z1374 92),(R (R Z5700 u62 62) u126 126),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2290 u106 106),Z6654,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2940 121),Z7428,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4684,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1720,(R (R Z5794 u62 62) u126 126),Z1720,Z1720⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6846 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3260 u128 128),(R Z7647 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z916,(R Z5210 u87 87),Z916,Z916⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨Z2644,(R Z6995 u94 94),Z2644,Z2644⟩,⟨Z3574,Z7843,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1219 96),(R (R Z5504 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2160,Z6394,Z2160,Z2160⟩,⟨(R u53 Z2810 53),(R Z7192 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4413 u62 62) u126 126),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5725 u103 103),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2342,(R Z6721 u94 94),Z2342,Z2342⟩,⟨(R u57 Z3000 57),Z7461,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4715 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,(R (R Z5814 u62 62) u126 126),Z1773,Z1773⟩,⟨Z2472,Z6888,Z2472,Z2472⟩,⟨Z3352,(R Z7738 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z970,(R (R Z5265 u87 87) u103 103),Z970,Z970⟩,⟨Z1967,Z6070,Z1967,Z1967⟩,⟨Z2672,Z7022,Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R (R Z5570 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,⟨Z2878,Z7235,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1508 14),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6752,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u121 Z3039 121),Z7486,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z5084,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1827 4),Z5843,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2503 u128 128),Z6912,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3462,(R Z7766 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u92 (R u68 Z1016 68) 92),(R Z5302 u87 87),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z2000,Z6138,Z2000,Z2000⟩,⟨Z2710,Z7050,Z2710,Z2710⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2032,Z6151,Z2032,Z2032⟩,⟨Z2717,Z7077,Z2717,Z2717⟩⟩,⟨⟨(R u14 Z248 14),Z3884,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1277 121),(R (R Z5582 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z6534 u94 94),Z2228,Z2228⟩,⟨(R Z2906 u128 128),(R Z7252 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4556 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u15 Z1565 15),(R Z5758 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2404,Z6760,Z2404,Z2404⟩,⟨(R u64 Z3058 64),(R Z7502 u94 94),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5101,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),(R (R Z5852 u62 62) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z7778,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z1101,(R (R Z5410 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2073,Z6294,Z2073,Z2073⟩,⟨(R u117 Z2743 117),Z7113,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4210 u87 87) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,(R Z5671 u106 106),Z1341,Z1341⟩,⟨Z2264,Z6602,Z2264,Z2264⟩,⟨(R u57 Z2929 57),Z7283,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R (R Z4614 u62 62) u126 126),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u96 Z1640 96),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2420 15),(R Z6819 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7594 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z891,Z5182,Z891,Z891⟩,⟨(R u53 Z1879 53),(R (R Z5872 u62 62) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,Z6966,Z2602,Z2602⟩,⟨Z3542,Z7815,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R Z5466 u106 106),Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2780 117),Z7148,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5707 u62 62) u126 126),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2295,Z6674,Z2295,Z2295⟩,⟨Z2946,(R Z7445 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z666 14),Z4690,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1736,Z5801,Z1736,Z1736⟩,⟨Z2461,Z6858,Z2461,Z2461⟩,⟨(R u64 Z3272 64),Z7657,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z940,(R (R (R Z5220 u62 62) u87 87) u126 126),Z940,Z940⟩,⟨Z1949,Z6020,Z1949,Z1949⟩,⟨Z2659,Z7002,Z2659,Z2659⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),(R (R Z5530 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨(R u53 Z2821 53),Z7198,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4496,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1469,(R Z5733 u103 103),Z1469,Z1469⟩,⟨Z2353,Z6728,Z2353,Z2353⟩,⟨(R u57 Z3011 57),Z7468,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4724 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1793,Z5822,Z1793,Z1793⟩,⟨Z2482,Z6896,Z2482,Z2482⟩,⟨Z3412,(R Z7749 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5276 u87 87) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,Z6088,Z1972,Z1972⟩,⟨Z2693,Z7028,Z2693,Z2693⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R (R Z5338 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,Z6182,Z2038,Z2038⟩,⟨(R u53 Z2726 53),Z7082,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,Z3889,Z277,Z277⟩,⟨Z1288,(R Z5656 u103 103),Z1288,Z1288⟩,⟨Z2236,(R Z6542 u94 94),Z2236,Z2236⟩,⟨(R Z2910 u128 128),Z7260,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,(R Z4576 u106 106),Z546,Z546⟩,⟨(R u15 Z1569 15),(R Z5768 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2408 15),Z6784,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3086,(R Z7525 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z845 65),(R Z5139 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R (R Z5858 u62 62) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6939,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z7787,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1118,(R (R Z5415 u62 62) u126 126),Z1118,Z1118⟩,⟨(R Z2079 u103 103),(R Z6310 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2748 117),(R Z7129 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4220 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1366 u28 28),(R (R Z5691 u62 62) u126 126),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2274,Z6618,Z2274,Z2274⟩,⟨(R u121 Z2933 121),Z7288,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R (R Z4642 u62 62) u126 126),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u65 Z1689 65),(R Z5785 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,Z6826,Z2433,Z2433⟩,⟨(R u64 Z3218 64),Z7601,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z899,Z5189,Z899,Z899⟩,⟨(R u117 Z1905 117),Z5970,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2610,(R Z6972 u94 94),Z2610,Z2610⟩,⟨Z3548,Z7825,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1155,(R (R Z5486 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2145,Z6370,Z2145,Z2145⟩,⟨(R u117 Z2786 117),Z7160,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z384,Z4356,Z384,Z384⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z5716 u103 103) u106 106),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z2320 u13 13),Z6690,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u57 Z2954 57),(R Z7449 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4701 u62 62) u126 126),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1760 u106 106),(R (R Z5805 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2465,Z6871,Z2465,Z2465⟩,⟨Z3317,Z7683,Z3317,Z3317⟩⟩,⟨⟨Z952,(R (R (R Z5233 u62 62) u87 87) u126 126),Z952,Z952⟩,⟨Z1955,Z6034,Z1955,Z1955⟩,⟨Z2663,Z7006,Z2663,Z2663⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6434,Z2212,Z2212⟩,⟨(R u117 Z2843 117),Z7211,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4508 u62 62) u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1473 u13 13),(R (R (R Z5741 u62 62) u103 103) u126 126),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u14 Z2361 14),(R Z6738 u94 94),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u57 Z3015 57),Z7475,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4731 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1814 u103 103),(R (R Z5835 u62 62) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2489,Z6904,Z2489,Z2489⟩,⟨Z3422,(R Z7755 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u92 (R u68 Z1004 68) 92),(R (R (R Z5283 u62 62) u87 87) u126 126),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨Z2699,Z7038,Z2699,Z2699⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1087,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1087,Z1087⟩,⟨Z2053,Z6213,Z2053,Z2053⟩,⟨(R u53 Z2735 53),Z7089,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z3967 u62 62) u126 126),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1312 u28 28),(R (R (R Z5661 u62 62) u103 103) u126 126),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2240,(R Z6554 u94 94),Z2240,Z2240⟩,⟨(R u57 Z2918 57),Z7269,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1573 15),(R Z5773 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2412,Z6789,Z2412,Z2412⟩,⟨(R u92 Z3093 92),Z7541,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z864,(R (R (R Z5155 u62 62) u106 106) u126 126),Z864,Z864⟩,⟨(R u68 Z1859 68),(R (R Z5862 u62 62) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,Z6943,Z2581,Z2581⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R (R Z5429 u62 62) u126 126),Z1125,Z1125⟩,⟨Z2083,Z6326,Z2083,Z2083⟩,⟨(R u117 Z2752 117),(R Z7134 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4245 u62 62) u87 87) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u92 Z1370 92),(R (R Z5696 u62 62) u126 126),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2285,Z6638,Z2285,Z2285⟩,⟨(R u121 Z2937 121),Z7419,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u77 Z647 77) u78 78) u79 79),(R (R Z4668 u62 62) u126 126),(R (R (R u77 Z647 77) u78 78) u79 79),(R (R (R u77 Z647 77) u78 78) u79 79)⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u79 79),(R Z6843 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3257,(R Z7644 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z913,(R Z5204 u87 87),Z913,Z913⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨Z2634,Z6979,Z2634,Z2634⟩,⟨Z3568,Z7837,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1206 u32 32),Z5498,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2154,Z6386,Z2154,Z2154⟩,⟨(R u53 Z2807 53),Z7167,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4364 u62 62) u126 126),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5722 u103 103),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u77 Z2330 77),Z6714,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u121 Z2976 121),Z7457,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),Z4708,(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R Z1764 u106 106),Z5811,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2469,Z6884,Z2469,Z2469⟩,⟨Z3339,(R Z7735 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z967,(R (R (R Z5258 u87 87) u103 103) u106 106),Z967,Z967⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨Z2668,Z7017,Z2668,Z2668⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3861,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1251 57),Z5555,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,Z6458,Z2217,Z2217⟩,⟨Z2875,Z7232,Z2875,Z2875⟩⟩,⟨⟨Z493,(R Z4528 u103 103),Z493,Z493⟩,⟨(R Z1495 u94 94),(R (R (R Z5748 u62 62) u103 103) u126 126),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6745,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u121 Z3036 121),Z7480,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R Z5069 u87 87),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨Z1818,Z5839,Z1818,Z1818⟩,⟨Z2498,Z6909,Z2498,Z2498⟩,⟨Z3428,(R Z7760 u94 94),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,Z6122,Z1990,Z1990⟩,⟨Z2705,Z7047,Z2705,Z2705⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R (R Z5401 u62 62) u126 126),Z1093,Z1093⟩,⟨Z2068,Z6220,Z2068,Z2068⟩,⟨(R u117 Z2739 117),Z7102,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4184 u62 62) u126 126),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u92 Z1329 92),(R Z5667 u106 106),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2245,Z6581,Z2245,Z2245⟩,⟨(R u57 Z2924 57),Z7276,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4604,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1592,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1592,Z1592⟩,⟨(R u15 Z2416 15),(R Z6796 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3105,Z7576,Z3105,Z3105⟩⟩,⟨⟨Z882,(R (R Z5170 u62 62) u126 126),Z882,Z882⟩,⟨(R u68 Z1864 68),Z5867,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2585,Z6953,Z2585,Z2585⟩,⟨Z3536,Z7806,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R Z5455 u103 103),Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z6340,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2757 53),Z7139,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4252 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u92 Z1375 92),Z5702,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2291 u106 106),Z6658,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2942 121),Z7430,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R Z4685 u62 62) u126 126),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨Z1726,Z5795,Z1726,Z1726⟩,⟨Z2454,Z6850,Z2454,Z2454⟩,⟨(R Z3261 u128 128),(R Z7648 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z917,(R (R Z5211 u87 87) u103 103),Z917,Z917⟩,⟨Z1939,Z6006,Z1939,Z1939⟩,⟨Z2645,(R Z6996 u94 94),Z2645,Z2645⟩,⟨Z3575,Z7844,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,Z5505,Z1221,Z1221⟩,⟨Z2161,Z6402,Z2161,Z2161⟩,⟨(R u53 Z2817 53),Z7193,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4414 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5728 u103 103),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2348,Z6722,Z2348,Z2348⟩,⟨(R u57 Z3001 57),Z7462,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4716 u62 62) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1782,Z5815,Z1782,Z1782⟩,⟨(R u64 Z2473 64),(R Z6891 u94 94),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3353,(R Z7739 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨Z2677,Z7023,Z2677,Z2677⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3875,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),Z5571,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6478,Z2223,Z2223⟩,⟨(R u64 Z2879 64),Z7236,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z517,(R (R (R Z4546 u62 62) u103 103) u126 126),Z517,Z517⟩,⟨(R u14 Z1517 14),(R Z5754 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6754 u94 94),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u121 Z3040 121),(R Z7491 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5086 u62 62) u126 126),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1828 4),(R (R Z5845 u62 62) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2504 u128 128),Z6913,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3463,Z7771,Z3463,Z3463⟩⟩,⟨⟨Z1023,(R (R (R Z5305 u62 62) u87 87) u126 126),Z1023,Z1023⟩,⟨Z2001,Z6142,Z2001,Z2001⟩,⟨Z2713,Z7070,Z2713,Z2713⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R (R Z5325 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2033,Z6154,Z2033,Z2033⟩,⟨Z2718,Z7078,Z2718,Z2718⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R u121 Z1279 121),Z5583,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z6538 u94 94),Z2232,Z2232⟩,⟨(R Z2907 u128 128),(R Z7253 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4564 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1566,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1566,Z1566⟩,⟨(R u15 Z2405 15),Z6761,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3064 64),Z7509,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u1 Z814 1),Z5111,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5854,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6936 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,Z7779,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,Z5411,Z1105,Z1105⟩,⟨Z2076,Z6296,Z2076,Z2076⟩,⟨(R u117 Z2744 117),Z7114,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4212 u87 87) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1358,Z5677,Z1358,Z1358⟩,⟨Z2266,Z6606,Z2266,Z2266⟩,⟨(R u121 Z2930 121),Z7284,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4616 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5782 u106 106),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u15 Z2421 15),Z6821,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7595 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z894,(R (R Z5185 u62 62) u126 126),Z894,Z894⟩,⟨(R u53 Z1885 53),Z5954,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2607,Z6967,Z2607,Z2607⟩,⟨Z3543,Z7819,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,(R (R (R Z5471 u62 62) u106 106) u126 126),Z1152,Z1152⟩,⟨(R Z2131 u106 106),(R Z6362 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2782 117),Z7154,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4328 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u92 Z1423 92),(R (R Z5708 u103 103) u106 106),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2316,Z6678,Z2316,Z2316⟩,⟨(R u57 Z2948 57),(R Z7446 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4692,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1738,Z5802,Z1738,Z1738⟩,⟨(R u64 Z2462 64),Z6860,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3281 64),Z7662,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z941,(R (R Z5224 u87 87) u103 103),Z941,Z941⟩,⟨Z1950,Z6022,Z1950,Z1950⟩,⟨Z2660,Z7003,Z2660,Z2660⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),Z5531,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u53 Z2822 53),Z7199,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4504,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1470 u13 13),(R (R (R Z5736 u62 62) u103 103) u126 126),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u14 Z2355 14),Z6731,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u57 Z3012 57),Z7470,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4728,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1799,(R (R Z5826 u62 62) u126 126),Z1799,Z1799⟩,⟨Z2484,Z6897,Z2484,Z2484⟩,⟨Z3413,(R Z7750 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z989 4),(R Z5278 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,Z6090,Z1973,Z1973⟩,⟨Z2694,Z7031,Z2694,Z2694⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5361 u62 62) u126 126),Z1076,Z1076⟩,⟨Z2040,Z6202,Z2040,Z2040⟩,⟨(R u53 Z2729 53),(R Z7085 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3890,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1305,(R Z5658 u103 103),Z1305,Z1305⟩,⟨Z2237,(R Z6544 u94 94),Z2237,Z2237⟩,⟨(R Z2911 u128 128),Z7261,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4580 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1570 15),(R Z5769 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2409,Z6785,Z2409,Z2409⟩,⟨(R u92 Z3087 92),(R Z7527 u94 94),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5143 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z5859,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6940,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z7788,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,Z5416,Z1121,Z1121⟩,⟨(R Z2080 u103 103),Z6314,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2749 117),(R Z7131 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4230 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1367,Z5693,Z1367,Z1367⟩,⟨Z2275,Z6622,Z2275,Z2275⟩,⟨(R u121 Z2934 121),Z7290,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4644 u62 62) u126 126),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u65 Z1692 65),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6827,Z2439,Z2439⟩,⟨(R u64 Z3221 64),Z7602,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z901,(R (R Z5190 u62 62) u126 126),Z901,Z901⟩,⟨(R u117 Z1907 117),Z5974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2611,Z6973,Z2611,Z2611⟩,⟨Z3550,Z7828,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5492 u62 62) u126 126),Z1182,Z1182⟩,⟨Z2147,Z6378,Z2147,Z2147⟩,⟨(R u117 Z2789 117),Z7161,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,(R (R Z4361 u62 62) u126 126),Z387,Z387⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z5718 u103 103),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z2321 u13 13),Z6694,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u57 Z2955 57),(R Z7450 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4702 u62 62) u126 126),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1761,Z5807,Z1761,Z1761⟩,⟨(R u64 Z2466 64),Z6872,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3331,Z7685,Z3331,Z3331⟩⟩,⟨⟨Z958,(R (R Z5247 u87 87) u103 103),Z958,Z958⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨Z2665,Z7007,Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R Z5541 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,Z6442,Z2214,Z2214⟩,⟨(R (R Z2857 u87 87) u103 103),Z7218,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R Z490 u106 106),Z4510,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u77 Z1485 77),(R Z5743 u103 103),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u14 Z2363 14),Z6739,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u121 Z3026 121),Z7476,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z4732 u62 62) u126 126),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨Z1815,Z5836,Z1815,Z1815⟩,⟨Z2491,Z6905,Z2491,Z2491⟩,⟨Z3424,(R Z7756 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5284 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1982,Z6117,Z1982,Z1982⟩,⟨Z2700,(R Z7043 u94 94),Z2700,Z2700⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5381 u106 106),Z1088,Z1088⟩,⟨Z2055,Z6214,Z2055,Z2055⟩,⟨(R u53 Z2736 53),Z7093,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3970,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1314 u28 28),(R Z5663 u106 106),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2241,(R Z6562 u94 94),Z2241,Z2241⟩,⟨(R u57 Z2920 57),Z7273,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4586 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1580 96),(R Z5774 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2413,Z6790,Z2413,Z2413⟩,⟨(R u92 Z3094 92),(R Z7568 u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z875,(R Z5156 u106 106),Z875,Z875⟩,⟨(R u68 Z1860 68),(R (R Z5864 u62 62) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,Z6944,Z2582,Z2582⟩,⟨Z3531,Z7803,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R Z1126 u94 94),(R Z5443 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6330,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2753,(R Z7135 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4246 u62 62) u87 87) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u92 Z1372 92),Z5698,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2287,Z6642,Z2287,Z2287⟩,⟨(R u121 Z2938 121),Z7420,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u77 Z648 77) u78 78) u79 79),Z4676,(R (R (R u77 Z648 77) u78 78) u79 79),(R (R (R u77 Z648 77) u78 78) u79 79)⟩,⟨Z1706,Z5792,Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6844 u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3258 u128 128),(R Z7645 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z914,(R (R (R Z5206 u62 62) u87 87) u126 126),Z914,Z914⟩,⟨Z1925,(R Z5990 u94 94),Z1925,Z1925⟩,⟨Z2635,Z6980,Z2635,Z2635⟩,⟨Z3569,Z7838,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3808,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1207 u32 32),Z5500,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2157,Z6390,Z2157,Z2157⟩,⟨(R u53 Z2808 53),Z7168,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4366,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1435 92),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u77 Z2334 77),Z6716,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u121 Z2981 121),Z7458,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R (R Z4713 u62 62) u126 126),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨Z1765,(R (R Z5812 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u64 Z2470 64),Z6886,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3341,(R Z7736 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5259 u87 87) u103 103),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1965,(R Z6062 u94 94),Z1965,Z1965⟩,⟨Z2670,Z7018,Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3862,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1254 57),(R (R Z5557 u62 62) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,Z6462,Z2220,Z2220⟩,⟨(R u64 Z2876 64),Z7233,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4538 u103 103),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1505,(R (R (R Z5750 u62 62) u103 103) u126 126),Z1505,Z1505⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6746,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u121 Z3037 121),Z7483,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,(R (R (R Z5071 u62 62) u87 87) u126 126),Z758,Z758⟩,⟨(R u4 Z1822 4),(R (R Z5841 u62 62) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2501 u128 128),Z6910,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3456,(R Z7763 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u92 (R u68 Z1013 68) 92),(R Z5297 u87 87),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1995,(R Z6130 u94 94),Z1995,Z1995⟩,⟨Z2706,Z7048,Z2706,Z2706⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5402,Z1095,Z1095⟩,⟨Z2070,Z6221,Z2070,Z2070⟩,⟨(R u117 Z2740 117),Z7103,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4186,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u92 Z1330 92),(R Z5668 u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2248,Z6582,Z2248,Z2248⟩,⟨(R u57 Z2926 57),Z7279,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4608,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5778 u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u15 Z2417 15),Z6800,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7588 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,(R (R Z5176 u62 62) u126 126),Z885,Z885⟩,⟨Z1865,(R (R Z5868 u62 62) u126 126),Z1865,Z1865⟩,⟨Z2598,Z6959,Z2598,Z2598⟩,⟨Z3538,Z7808,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5457 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2759 53),Z7140,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4305 u62 62) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u92 Z1376 92),(R (R Z5703 u62 62) u126 126),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2292 u106 106),Z6662,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2943 121),Z7431,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4686 u62 62) u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1729,Z5797,Z1729,Z1729⟩,⟨(R u64 Z2457 64),Z6852,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3263,(R Z7649 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z926,(R (R Z5212 u87 87) u106 106),Z926,Z926⟩,⟨Z1942,Z6010,Z1942,Z1942⟩,⟨Z2647,(R Z6997 u94 94),Z2647,Z2647⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1222 96),(R (R Z5506 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2162,(R Z6410 u94 94),Z2162,Z2162⟩,⟨(R u53 Z2818 53),Z7194,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4416 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1444 92),(R Z5729 u103 103),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2349,Z6723,Z2349,Z2349⟩,⟨(R u57 Z3002 57),Z7464,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4721 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1787,(R (R Z5816 u62 62) u126 126),Z1787,Z1787⟩,⟨(R u64 Z2474 64),Z6892,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3355,(R Z7743 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5267 u87 87) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨Z2678,Z7024,Z2678,Z2678⟩,Z3641⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z3881,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1271 121),(R (R Z5575 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6482,Z2224,Z2224⟩,⟨Z2882,(R Z7248 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z523,(R (R (R Z4547 u62 62) u103 103) u126 126),Z523,Z523⟩,⟨(R (R Z1522 u32 32) u62 62),(R Z5755 u106 106),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨(R u121 Z3041 121),Z7493,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5091 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1831 4),Z5846,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2505 u128 128),Z6914,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3464,Z7772,Z3464,Z3464⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5308 u62 62) u87 87) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2002,Z6146,Z2002,Z2002⟩,⟨Z2714,(R Z7072 u94 94),Z2714,Z2714⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),Z5326,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2034,Z6158,Z2034,Z2034⟩,⟨(R u53 Z2724 53),Z7079,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5584 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6539 u94 94),Z2233,Z2233⟩,⟨Z2908,(R Z7254 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R Z544 u79 79),(R Z4568 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u15 Z1567 15),(R Z5760 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2406,Z6781,Z2406,Z2406⟩,⟨(R u64 Z3069 64),Z7510,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5113 u62 62) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1838 4),(R (R Z5855 u62 62) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6937,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1108,(R (R Z5413 u62 62) u126 126),Z1108,Z1108⟩,⟨(R Z2077 u103 103),Z6298,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2745 117),Z7116,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4216 u87 87) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1363 u28 28),(R (R Z5678 u62 62) u126 126),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2267,Z6610,Z2267,Z2267⟩,⟨(R u121 Z2931 121),Z7285,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4620,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5783 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2428,Z6823,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7599,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z895,Z5186,Z895,Z895⟩,⟨(R u53 Z1891 53),Z5958,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2608,Z6968,Z2608,Z2608⟩,⟨Z3546,Z7823,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3791,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1153,Z5474,Z1153,Z1153⟩,⟨Z2138,(R Z6364 u94 94),Z2138,Z2138⟩,⟨(R u117 Z2783 117),Z7155,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4332 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u92 Z1424 92),(R (R Z5713 u103 103) u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2318 u13 13),Z6680,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u57 Z2949 57),(R Z7447 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4696,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1744,Z5803,Z1744,Z1744⟩,⟨Z2463,Z6865,Z2463,Z2463⟩,⟨(R u64 (R Z3285 u62 62) 64),Z7674,(R u64 (R Z3285 u62 62) 64),(R u64 (R Z3285 u62 62) 64)⟩⟩,⟨⟨Z942,(R (R Z5225 u87 87) u106 106),Z942,Z942⟩,⟨Z1952,Z6029,Z1952,Z1952⟩,⟨Z2661,Z7004,Z2661,Z2661⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1231 u87 87),(R Z5533 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨(R u117 Z2833 117),Z7200,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z464,(R (R Z4505 u62 62) u126 126),Z464,Z464⟩,⟨(R Z1471 u13 13),(R Z5737 u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u14 Z2357 14),Z6733,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u57 Z3013 57),Z7471,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4729 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1805,(R (R Z5830 u62 62) u126 126),Z1805,Z1805⟩,⟨Z2485,Z6898,Z2485,Z2485⟩,⟨Z3417,(R Z7751 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z999 68),(R Z5279 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,Z6094,Z1974,Z1974⟩,⟨Z2697,Z7032,Z2697,Z2697⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R (R (R Z5371 u62 62) u103 103) u126 126),Z1077,Z1077⟩,⟨Z2044,Z6206,Z2044,Z2044⟩,⟨(R u53 Z2731 53),Z7086,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3891,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1310 u28 28),(R Z5659 u103 103),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2238,(R Z6546 u94 94),Z2238,Z2238⟩,⟨(R u57 Z2914 57),Z7262,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1571,(R Z5770 u106 106),Z1571,Z1571⟩,⟨(R u15 Z2410 15),Z6787,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u92 Z3088 92),(R Z7528 u94 94),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R (R Z5860 u62 62) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z6941,Z2560,Z2560⟩,⟨Z3505,Z7791,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3761,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5417 u62 62) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u103 103),Z6318,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2750 117),(R Z7132 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4234 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u92 Z1368 92),Z5694,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2276,Z6630,Z2276,Z2276⟩,⟨(R u121 Z2935 121),(R Z7401 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4656,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u65 Z1694 65),(R Z5787 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u103 103),(R Z6839 u94 94),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3237,Z7603,Z3237,Z3237⟩⟩,⟨⟨Z908,Z5191,Z908,Z908⟩,⟨(R u117 Z1914 117),Z5978,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,⟨Z3563,Z7833,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3803,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1186,Z5493,Z1186,Z1186⟩,⟨Z2149,Z6382,Z2149,Z2149⟩,⟨(R Z2805 u126 126),Z7164,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4362 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5719 u103 103),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨(R u77 Z2325 77),Z6702,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u57 Z2956 57),(R Z7451 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4704 u62 62) u126 126),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1762 u106 106),Z5808,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2467,Z6875,Z2467,Z2467⟩,⟨Z3335,(R Z7733 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R Z964 u87 87),(R Z5251 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨Z2666,Z7013,Z2666,Z2666⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3859,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z5544 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z6454 u94 94),Z2215,Z2215⟩,⟨Z2859,Z7224,Z2859,Z2859⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4516 u103 103) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u77 Z1487 77),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u14 Z2366 14),Z6740,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u121 Z3027 121),Z7477,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R Z5062 u87 87) u103 103),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R Z1816 u103 103),(R (R Z5837 u62 62) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2493,(R Z6907 u94 94),Z2493,Z2493⟩,⟨Z3425,(R Z7757 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5290 u62 62) u87 87) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨Z2703,Z7044,Z2703,Z2703⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R (R Z5388 u62 62) u126 126),Z1090,Z1090⟩,⟨Z2056,Z6217,Z2056,Z2056⟩,⟨(R u117 Z2737 117),(R Z7097 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4181 u62 62) u126 126),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u92 Z1316 92),(R Z5665 u106 106),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2242,(R Z6564 u94 94),Z2242,Z2242⟩,⟨(R u57 Z2921 57),Z7274,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4596,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1583 96),(R Z5775 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2414 15),Z6791,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u92 Z3098 92),Z7574,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z877,Z5160,Z877,Z877⟩,⟨(R u68 Z1862 68),Z5865,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2583,Z6946,Z2583,Z2583⟩,⟨Z3533,Z7804,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5452 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z6334,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2754 53),Z7137,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4248 u62 62) u87 87) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u92 Z1373 92),Z5699,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2289 u106 106),Z6646,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2939 121),(R Z7424 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R u77 Z649 77) u78 78) u79 79),Z4680,(R (R (R u77 Z649 77) u78 78) u79 79),(R (R (R u77 Z649 77) u78 78) u79 79)⟩,⟨Z1712,Z5793,Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6845 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3259 u128 128),(R Z7646 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z915,(R Z5207 u87 87),Z915,Z915⟩,⟨Z1935,Z5998,Z1935,Z1935⟩,⟨Z2639,(R Z6992 u94 94),Z2639,Z2639⟩,⟨Z3570,Z7840,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1208 u32 32),(R (R Z5501 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨(R u53 Z2809 53),Z7190,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4368,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1436 92),(R Z5724 u103 103),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u77 Z2336 77),Z6717,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R (R Z2998 u106 106) u126 126),Z7459,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R (R Z4714 u62 62) u126 126),(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨Z1771,Z5813,Z1771,Z1771⟩,⟨(R u64 Z2471 64),Z6887,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3351,(R Z7737 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5261 u87 87) u103 103),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,Z6066,Z1966,Z1966⟩,⟨Z2671,Z7019,Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z3866,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u121 Z1265 121),(R (R Z5564 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z6470,Z2221,Z2221⟩,⟨(R u64 Z2877 64),Z7234,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4540 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u14 Z1506 14),(R Z5751 u103 103),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6749,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u121 Z3038 121),Z7484,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5072 u87 87),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1825 4),Z5842,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2502,Z6911,Z2502,Z2502⟩,⟨Z3458,(R Z7764 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,Z6134,Z1998,Z1998⟩,⟨Z2709,Z7049,Z2709,Z2709⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R (R Z5406 u62 62) u126 126),Z1098,Z1098⟩,⟨Z2071,Z6222,Z2071,Z2071⟩,⟨(R u117 Z2741 117),(R Z7108 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4196 u87 87),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1334,(R Z5669 u106 106),Z1334,Z1334⟩,⟨Z2254,Z6585,Z2254,Z2254⟩,⟨(R u57 Z2927 57),Z7280,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4612,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5779 u106 106),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2418,Z6803,Z2418,Z2418⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7591 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z887,Z5177,Z887,Z887⟩,⟨Z1871,(R (R Z5869 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2600,(R Z6961 u94 94),Z2600,Z2600⟩,⟨Z3539,Z7812,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R (R Z5462 u62 62) u103 103) u126 126),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2760 53),Z7141,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4306 u62 62) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u92 Z1377 92),(R (R Z5705 u62 62) u126 126),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2293,Z6666,Z2293,Z2293⟩,⟨(R u121 Z2944 121),Z7432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4687 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1734,Z5798,Z1734,Z1734⟩,⟨Z2459,Z6853,Z2459,Z2459⟩,⟨(R u64 Z3269 64),(R Z7650 u94 94),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z935,(R Z5213 u87 87),Z935,Z935⟩,⟨Z1945,Z6014,Z1945,Z1945⟩,⟨Z2648,(R Z6998 u94 94),Z2648,Z2648⟩,Z3578⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3832,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1223 96),(R (R Z5508 u62 62) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,(R Z6412 u94 94),Z2189,Z2189⟩,⟨(R u53 Z2819 53),Z7196,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4472 u103 103),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1447,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1447,Z1447⟩,⟨Z2350,Z6725,Z2350,Z2350⟩,⟨(R u57 Z3003 57),Z7465,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4722 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1789,Z5819,Z1789,Z1789⟩,⟨Z2476,Z6893,Z2476,Z2476⟩,⟨Z3357,(R Z7744 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5270 u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z6082,Z1970,Z1970⟩,⟨Z2680,Z7025,Z2680,Z2680⟩,Z3642⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),Z3882,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u121 Z1274 121),Z5576,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z6484,Z2225,Z2225⟩,⟨Z2892,(R Z7250 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z529,(R (R (R Z4548 u62 62) u103 103) u126 126),Z529,Z529⟩,⟨Z1553,(R Z5756 u106 106),Z1553,Z1553⟩,⟨Z2402,Z6756,Z2402,Z2402⟩,⟨Z3050,Z7494,Z3050,Z3050⟩⟩,⟨⟨(R u96 Z803 96),Z5093,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),(R (R Z5848 u62 62) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2506 u128 128),Z6915,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3465,Z7776,Z3465,Z3465⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5309 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2003,Z6149,Z2003,Z2003⟩,⟨Z2715,Z7073,Z2715,Z2715⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33104 ok33104)
