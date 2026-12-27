import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178765) (lf 6789068428839538032652) (lf 90117)) (node (lf 29140078338083) (lf 981886982274367546) (lf 846777896021721124) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 9371909854331165917228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 1144040757645852756) (lf 15101305041) (lf 15101305041))) (node (node (lf 1384593) (lf 3178821) (lf 990873291411587086) (lf 1384593)) (node (lf 11611234467) (lf 1080981567239487574) (lf 114361826410558) (lf 11611234467)) (node (lf 12249124497688531386436) (lf 8855464071760653877294) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528037642281) (lf 1022413881831981068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 3457393) (lf 8560009907512451268628) (lf 11879456909)) (node (lf 62125695672361) (lf 981879282806915100) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151171) (lf 981886979388588090) (lf 5839151171) (lf 5839151171)) (node (lf 7584211023) (lf 1022418280818081818) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 783720902088310828) (lf 999890387076431898) (lf 14563877015)) (node (lf 16577405079) (lf 139646433132572) (lf 16577405079) (lf 16577405079)) (node (lf 103971162662587912732344344) (lf 9371972922318135263308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131093) (lf 103366441852984) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1204359) (lf 3211543) (lf 846761401736445964) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1008918475643289676) (lf 846777896155938854) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 9372026947921477763116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 8855464093750886432854) (lf 1859747) (lf 1859747))) (node (node (lf 10403045515) (lf 3490127) (lf 846767998940528654) (lf 10403045515)) (node (lf 11068532859376786292748) (lf 119855693889626) (lf 120960775290942) (lf 11068532859376786292748)) (node (lf 130306960629901) (lf 1008905279020580916) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110232232) (lf 1022407284896333838) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403111059) (lf 3416479) (lf 122058408362004) (lf 10403111059)) (node (lf 16174686381) (lf 1144009971319816220) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486623764) (lf 8412679170193105797178) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129722695761) (lf 1022418281220735008) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698111123) (lf 1080958476085460999) (lf 990910675612794906) (lf 14698111123)) (node (lf 1515701) (lf 123153356161052) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 1008923970718318670) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986798679) (lf 124809066807384) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1613957) (lf 3162407) (lf 8560009903114404757516) (lf 1613957)) (node (lf 15503581351) (lf 123154228576334) (lf 936852088397889584) (lf 15503581351)) (node (lf 5973352521) (lf 9371783754641110941742) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 1035947769116541018) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835723) (lf 3277145) (lf 999906878945787918) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 1080989263820882020) (lf 8560262142076933308496) (lf 8707655931444491223180)) (node (lf 1712209) (lf 9371909858729212428340) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 1022401787740766228) (lf 1941707) (lf 1941707))) (node (node (lf 99516071190675) (lf 94560953008135) (lf 999887088273063958) (lf 99516071190675)) (node (lf 1466515) (lf 981886979388424220) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 8855473085556978401338) (lf 135804653084887) (lf 135804653084887)) (node (lf 132506789224625) (lf 103365099675684) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805764239) (lf 1008901980485435399) (lf 999895885037305888) (lf 10805764239)) (node (lf 1126002723126591642) (lf 783720901215895596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160135155916) (lf 125352379449422) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056379) (lf 1044959921273897028) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204817) (lf 3424565) (lf 120955674804236) (lf 204817)) (node (lf 15637749927) (lf 123151745449989) (lf 1044956071641022512) (lf 15637749927)) (node (lf 6107537483) (lf 1080959575597416494) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 9371981942711529554020) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3424613) (lf 7231817312605183361044) (lf 1187857)) (node (lf 97318524510351) (lf 1144040757645852679) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 9371981916323250487348) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194605) (lf 1022405086409916438) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429642899) (lf 119855693643804) (lf 990906277297782806) (lf 14429642899)) (node (lf 134702859493557) (lf 5637783580) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 1035940071327039564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 124809335062566) (lf 2007267) (lf 2007267))) (node (node (lf 1297054836503805968) (lf 98964972666932) (lf 990900780410650656) (lf 1297054836503805968)) (node (lf 1515681) (lf 1080958476085739564) (lf 1515681) (lf 1515681)) (node (lf 193520556769360) (lf 1026940568519524436) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089185) (lf 1044959922616074328) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 7674512144379207122956) (lf 548871)) (node (lf 55528894341157) (lf 1035930175722176517) (lf 972880884611612708) (lf 55528894341157)) (node (lf 125907840311491) (lf 9371927868729675431980) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 8265123247394833252438) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1646761) (lf 3293509) (lf 6125012664882062114830) (lf 1646761)) (node (lf 12550791339) (lf 117655797940231) (lf 120959568150598) (lf 12550791339)) (node (lf 12249124497688531337228) (lf 1144009971320422446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108807751488355205353373736) (lf 1022424876948422668) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027202705) (lf 3391859) (lf 747678906165018644) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 94566053412892) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 102262635085882) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 1022425977399590938) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 837764092583575559) (lf 846777895350632474) (lf 12416458905)) (node (lf 135252279705766) (lf 1035945568885194780) (lf 135252279705766) (lf 135252279705766)) (node (lf 123709622509769) (lf 1080976068808933452) (lf 123709622509769) (lf 123709622509769)) (node (lf 958517) (lf 1022431476971077688) (lf 958517) (lf 958517)))) (node (node (node (lf 1335443) (lf 3326231) (lf 990876589812301836) (lf 1335443)) (node (lf 1368103) (lf 1035940073407561804) (lf 999906880556400678) (lf 1368103)) (node (lf 1035937878814244998) (lf 8264952088618760306734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304280612) (lf 1035945570093285462) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3342673) (lf 846773496498749454) (lf 13624369291)) (node (lf 95119232770189) (lf 1035951066443415557) (lf 990900782826569796) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1144013269854961716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 103363623280654) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3539325) (lf 7305793440084505690132) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 963869282075574300) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 9371909862027747311674) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510795824) (lf 1022425977802244128) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 981886983751221386) (lf 810743599364210734) (lf 1044957169676255258) (lf 981886983751221386)) (node (lf 1531963) (lf 125352379449372) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 117655797940302) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 14899708003) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3309863) (lf 999890386136907788) (lf 319495)) (node (lf 3288670247) (lf 126450682937351) (lf 1044938479454978096) (lf 3288670247)) (node (lf 14027399367) (lf 8265060175009817395246) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1144034160576233562) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 999913476015652878) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1144039658134208517) (lf 1044956074325377112) (lf 1433647)) (node (lf 62128917192783) (lf 981883682867068980) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958091) (lf 792714904921833492) (lf 1958091) (lf 1958091))) (node (node (lf 98966046916740) (lf 98959536390151) (lf 990888685111476246) (lf 98966046916740)) (node (lf 31339638579237) (lf 102262634922012) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 958563) (lf 936838889090973732) (lf 958563) (lf 958563))) (node (node (lf 14966546583) (lf 1080959577006932014) (lf 990893083829141536) (lf 14966546583)) (node (lf 12685058221) (lf 7896044227642150830124) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862875) (lf 1144040757645852750) (lf 140202833862875) (lf 140202833862875)) (node (lf 3113068) (lf 124809469542470) (lf 3113068) (lf 3113068)))) (node (node (node (lf 598041) (lf 3227961) (lf 999913475881435148) (lf 598041)) (node (lf 12416589993) (lf 126450682986501) (lf 120958897029176) (lf 12416589993)) (node (lf 6107521091) (lf 8265105211006091182126) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243941) (lf 1080990362460094566) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3457383) (lf 999883789603913748) (lf 5435957263)) (node (lf 131403384938639) (lf 1144046255673950320) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 918836583800078394) (lf 132506252353737) (lf 132506252353737)) (node (lf 893005) (lf 103364160151574) (lf 893005) (lf 893005))) (node (node (lf 2214797335) (lf 125353386082332) (lf 6125039693076896153626) (lf 2214797335)) (node (lf 103915996881045) (lf 125351037091868) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 8043744298613848326220) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 103365904982064) (lf 2023651) (lf 2023651))) (node (node (lf 10625756950164750401552) (lf 1035926877187244037) (lf 999913477223612448) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 981879282807242796) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1144034160575987796) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195139) (lf 127558584352872) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3293455) (lf 8559955859918876213260) (lf 286739)) (node (lf 88255274414894044227608580) (lf 102263507845178) (lf 999907979933827108) (lf 88255274414894044227608580)) (node (lf 1026932878448541828) (lf 9371954890327439704108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 981902374564741206) (lf 1859683) (lf 1859683))) (node (node (lf 1812045835) (lf 3227975) (lf 6125039686479826386958) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 1144031961552699399) (lf 120960776110168) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 8486340042399976734772) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 120955675107340) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 3375481) (lf 7969786154746709934100) (lf 3422724115)) (node (lf 11879702701) (lf 95662746484764) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 1008908577555513402) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194343) (lf 124809334964250) (lf 16175194343) (lf 16175194343))) (node (node (lf 32437539397651) (lf 94566926155820) (lf 999900282681229338) (lf 32437539397651)) (node (lf 135251876954262) (lf 1008926169741606940) (lf 135251876954262) (lf 135251876954262)) (node (lf 123159866687640) (lf 119852807913550) (lf 123159866687640) (lf 123159866687640)) (node (lf 16443547829) (lf 12617277502) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3211553) (lf 6493974566855176880140) (lf 1089541)) (node (lf 10847144907794660253702) (lf 112158239719431) (lf 1044957170481561638) (lf 10847144907794660253702)) (node (lf 1646665) (lf 837765193840148526) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 1144031961552978006) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 42333143965709) (lf 3359063) (lf 846777894545326094) (lf 42333143965709)) (node (lf 130304007577765) (lf 123153356161031) (lf 8560226106682844512324) (lf 130304007577765)) (node (lf 44535523139599) (lf 1080962874132299828) (lf 44535523139599) (lf 44535523139599)) (node (lf 909355) (lf 936826794463068174) (lf 909355) (lf 909355))) (node (node (lf 29139004497941) (lf 3441023) (lf 990910675210141716) (lf 29139004497941)) (node (lf 3959840803) (lf 1035926877187244060) (lf 3959840803) (lf 3959840803)) (node (lf 12617969311018801217558) (lf 9371927876426256826426) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16175194289) (lf 1022435873407041568) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143888187405) (lf 918829990421299246) (lf 999890387479085088) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 1144040757645852700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 119854821228622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 114355853721662) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1368199) (lf 3457325) (lf 999895883695128588) (lf 1368199)) (node (lf 3825541157) (lf 131950455947342) (lf 999907980739133488) (lf 3825541157)) (node (lf 14564270277) (lf 1008901980485697582) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 9371972933313251541088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9961448974183116652550) (lf 3539291) (lf 6789077440436839301140) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 1080990361923141637) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1008905280631341108) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056395) (lf 1022424877485293588) (lf 2056395) (lf 2056395))) (node (node (lf 10256777027746147745798) (lf 102263641554972) (lf 972880883672088598) (lf 10256777027746147745798)) (node (lf 64324987297813) (lf 963882476215304220) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 981896874993238092) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 1044959919126413348) (lf 974931) (lf 974931))) (node (node (lf 999887088542466190) (lf 95665565057031) (lf 936836688792502304) (lf 999887088542466190)) (node (lf 174830805049390) (lf 8265060173910305767468) (lf 174830805049390) (lf 174830805049390)) (node (lf 17114603743) (lf 981902372551442516) (lf 17114603743) (lf 17114603743)) (node (lf 210015244697710) (lf 1022435876628267088) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1253511) (lf 3359035) (lf 1044957168736731148) (lf 1253511)) (node (lf 1400875) (lf 8053751815) (lf 7674728341350577111096) (lf 1400875)) (node (lf 13758980235) (lf 963865985822670894) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 16845865059) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3309929) (lf 6789122476433113088020) (lf 3288604689)) (node (lf 1071953480082866318) (lf 139646903238776) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1080987069898653840) (lf 8265060181606887161914) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175177933) (lf 1022435872735952918) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 131948911755271) (lf 720660606935629850) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 139646433083420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 963882478497087564) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056371) (lf 1022424879364341808) (lf 2056371) (lf 2056371))) (node (node (lf 2617548835) (lf 1144013269854748677) (lf 1044956070567280672) (lf 2617548835)) (node (lf 14161600707) (lf 94566053740588) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 123153356161108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 6493893502061884063756) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 5903651734897633214476) (lf 1204357)) (node (lf 125905692598437) (lf 112155823800325) (lf 6789194543922755797030) (lf 125905692598437)) (node (lf 56630687899719) (lf 9371972904725949218860) (lf 56630687899719) (lf 56630687899719)) (node (lf 811043) (lf 8855446079352376918102) (lf 811043) (lf 811043))) (node (node (lf 9597722763) (lf 3457357) (lf 990879888481452046) (lf 9597722763)) (node (lf 26941055082509) (lf 1026940570734198874) (lf 122058944577598) (lf 26941055082509)) (node (lf 121510062301325) (lf 918833288083767348) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110461640) (lf 1022398488803180558) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 3187075) (lf 990893083023835156) (lf 10134659219)) (node (lf 16174686383) (lf 1008901980485435420) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 102262635135034) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1022407286104293408) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707979) (lf 1035922479140667397) (lf 122056125956122) (lf 50031738707979)) (node (lf 1405154423310975000) (lf 1144034160575987740) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 190221619183690) (lf 131948912214094) (lf 190221619183690) (lf 190221619183690)) (node (lf 8121147495) (lf 124807858847814) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 565253) (lf 3195173) (lf 7674566187574735667212) (lf 565253)) (node (lf 15503532199) (lf 117653516173317) (lf 8560118009296671146032) (lf 15503532199)) (node (lf 7047028807) (lf 8412553062806469427246) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 9371954915616207143002) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 936852086116188174) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 1035953265466703877) (lf 999917877820325958) (lf 130304812884133)) (node (lf 100949364581849158054887438) (lf 8265105214304626065460) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13355938164704931299370) (lf 138003474399246) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 83417800140907063963435012) (lf 95666437472263) (lf 990876590483390486) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 918836583665713180) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 9371954898024021098554) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16175177905) (lf 1044959918857977888) (lf 16175177905) (lf 16175177905))) (node (node (lf 1279039888305586188) (lf 95666437783598) (lf 7305703374689027883040) (lf 1279039888305586188)) (node (lf 1126003273486450858) (lf 6862972516317008347180) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890977997) (lf 123153356161102) (lf 123709890977997) (lf 123709890977997)) (node (lf 113643491687329514818043960) (lf 1022431477776384068) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335879) (lf 3211569) (lf 972880883000999948) (lf 335879)) (node (lf 7046897705) (lf 139646903238734) (lf 8560226095687728234544) (lf 7046897705)) (node (lf 15638143177) (lf 963865983540953134) (lf 15638143177) (lf 15638143177)) (node (lf 135805726941351) (lf 1080987063925211232) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 96216999387275) (lf 3440993) (lf 6493947549655459119124) (lf 96216999387275)) (node (lf 34637770743823) (lf 126451891093509) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901283135817486237712) (lf 1026919679140855860) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941613) (lf 124809334915092) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 8926167068) (lf 7305793441184017317910) (lf 118207768879251)) (node (lf 101716973740197) (lf 1035940071326973980) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 963882476215369804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 679987) (lf 1022424878693253158) (lf 679987) (lf 679987))) (node (node (lf 122056126677134) (lf 918833288956182580) (lf 990899680899006496) (lf 122056126677134)) (node (lf 1548465) (lf 94563637772332) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1080981565829988436) (lf 17114587351) (lf 17114587351)) (node (lf 17114783967) (lf 1044959922079203408) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1253509) (lf 3162431) (lf 846758103335731214) (lf 1253509)) (node (lf 3020251147) (lf 1026938371710943318) (lf 990910677626060856) (lf 3020251147)) (node (lf 1679437) (lf 8855419035764380090414) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 1022401787203895308) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715087) (lf 3285391) (lf 7674566191972782178324) (lf 10805715087)) (node (lf 26941189365801) (lf 918828887084204060) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 918836586618650682) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 1044959918186889238) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 139646432673797) (lf 999887088541499418) (lf 5973155865)) (node (lf 12416606375) (lf 125351037141020) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769429) (lf 1008918474770874444) (lf 66526963769429) (lf 66526963769429)) (node (lf 9224480056518695862450) (lf 124809335144496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013838499) (lf 102263507501114) (lf 846773497975144484) (lf 12013838499)) (node (lf 46734412161093) (lf 8412679162496524402732) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321377) (lf 125352379449428) (lf 15101321377) (lf 15101321377)) (node (lf 3227913) (lf 990869992742436876) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 846758103201513484) (lf 90119)) (node (lf 55528894275619) (lf 1008908580038639674) (lf 990893084097576996) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 8265123224305089069100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 131949449314388) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1646737) (lf 3195205) (lf 846759202847375374) (lf 1646737)) (node (lf 12550774955) (lf 1080981567373705302) (lf 118759872987198) (lf 12550774955)) (node (lf 12248998395249496195084) (lf 1035923579860729902) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 108807456308923179341512744) (lf 1022418279878557708) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940557) (lf 3482023) (lf 6493992585651732906004) (lf 14026940557)) (node (lf 62125695672337) (lf 1008900880973791260) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586627) (lf 1008908577555464250) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 103364428587034) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 783720896249823239) (lf 846773497304055834) (lf 10805780629)) (node (lf 12013854871) (lf 981902372551442460) (lf 12013854871) (lf 12013854871)) (node (lf 103972048106303450790821912) (lf 8855473095452583051340) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131061) (lf 124807187726392) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204363) (lf 3227927) (lf 693631312589963276) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1026932874152804428) (lf 828753595062485030) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1144008871808794668) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1026938370838528086) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3211601) (lf 7305658328797149446158) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 119854821228551) (lf 122060286918718) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 1035926877187457076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992018976014504) (lf 1022408384407977998) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013723795) (lf 3441021) (lf 882786895388983316) (lf 12013723795)) (node (lf 132503030833297) (lf 918833285130780700) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 8486466146488078221370) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129454063665) (lf 103364831240224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627467) (lf 94566926450732) (lf 999917874867535898) (lf 12550627467)) (node (lf 12416622745) (lf 1144037459110920220) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350227) (lf 1026938369496236110) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783975) (lf 14765490275) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 3211559) (lf 846766899294666764) (lf 1105927)) (node (lf 8486285992611741450374) (lf 125353251864654) (lf 972880885416919088) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 918829986730311726) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 9371981937213971415130) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3293529) (lf 990900779202691086) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1080989262411497479) (lf 122060556337232) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 8265123228703135580212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941675) (lf 1022405086275698708) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 95666571690012) (lf 999889287296352278) (lf 810731505810817156)) (node (lf 12550824099) (lf 1008908577555300380) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1035930176930496570) (lf 122610110881943) (lf 122610110881943)) (node (lf 16174948529) (lf 124807187562532) (lf 16174948529) (lf 16174948529))) (node (node (lf 14966595735) (lf 1026916381478387758) (lf 7305739403486046912544) (lf 14966595735)) (node (lf 12685107381) (lf 8264952087519248678956) (lf 12685107381) (lf 12685107381)) (node (lf 14832845004) (lf 1144039658134208590) (lf 14832845004) (lf 14832845004)) (node (lf 25502318700) (lf 1022431477910601798) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 335889) (lf 3522869) (lf 122055186432012) (lf 335889)) (node (lf 11879653541) (lf 123154228576340) (lf 1044957171152650288) (lf 11879653541)) (node (lf 5302214723) (lf 95665565368366) (lf 5302214723) (lf 5302214723)) (node (lf 9076843046387410583718) (lf 1080989262948466788) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3457381) (lf 7674539170375017906196) (lf 1140973581)) (node (lf 97318524477583) (lf 131950321795184) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353741) (lf 1080962874669400116) (lf 132506252353741) (lf 132506252353741)) (node (lf 893029) (lf 1022407285433204758) (lf 893029) (lf 893029))) (node (node (lf 1761431) (lf 119855827861532) (lf 999913476552523798) (lf 1761431)) (node (lf 101716973625493) (lf 117653516173340) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1080976068271833164) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 138003608813606) (lf 2007251) (lf 2007251))) (node (node (lf 10625756950164750401552) (lf 963869285229969460) (lf 999907979665391648) (lf 10625756950164750401552)) (node (lf 1450145) (lf 94566053691436) (lf 1450145) (lf 1450145)) (node (lf 1585320401054597152) (lf 1035947767908483156) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1974497) (lf 15235530972) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 7969660049559096819724) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1035930175722176519) (lf 120958896865316) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 8412724198492798189612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272225) (lf 8412697199984778100822) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 846761401870663694) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 117656804851798) (lf 122059079778374) (lf 11745452171)) (node (lf 121510062301387) (lf 837768491972378676) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404901) (lf 1022425976460066828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1204243) (lf 3424627) (lf 6789194534027151147028) (lf 1204243)) (node (lf 11216124826914795126800) (lf 1144008871808172060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1144016568389845050) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 1022431474957811738) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 7674674281662374150170) (lf 14563942553)) (node (lf 135252279705750) (lf 1080981565829988380) (lf 135252279705750) (lf 135252279705750)) (node (lf 123709622509721) (lf 9372026965513663807564) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564565) (lf 1022435875017654328) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597587) (lf 3162395) (lf 999883789067042828) (lf 1597587)) (node (lf 10846892702916925472774) (lf 1080976069681348684) (lf 999907980068044838) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 9371756733043346669614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 9371981935014948159574) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7674638246268285353998) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 1080987064797626464) (lf 999907982081310788) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 963869282075836468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 124807187382286) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7674728321559367811092) (lf 7748434236364146507923)) (node (lf 1466419) (lf 981883680853491740) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 8265123232001670463546) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194345) (lf 936836690067718176) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143888236565) (lf 837765192095219717) (lf 846766900636844064) (lf 18143888236565)) (node (lf 34638576115755) (lf 1144039658134208540) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510733373595) (lf 1144031961552699470) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023655) (lf 127555966140515) (lf 2023655) (lf 2023655)))) (node (node (node (lf 581639) (lf 3326247) (lf 846773496364531724) (lf 581639)) (node (lf 3825541159) (lf 131948912164869) (lf 972874282441359408) (lf 3825541159)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 8486529217773582450784) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891447050372) (lf 3440987) (lf 990910674807488526) (lf 918828891447050372)) (node (lf 26941189349415) (lf 1144039658604183652) (lf 127558248792168) (lf 26941189349415)) (node (lf 53331750412305) (lf 9371927873127721943092) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958059) (lf 1022418280415428628) (lf 1958059) (lf 1958059))) (node (node (lf 98966248267908) (lf 98965106622492) (lf 999895884366217238) (lf 98966248267908)) (node (lf 31339638579221) (lf 1144016568389681180) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631495) (lf 1144016568390189114) (lf 122609976631495) (lf 122609976631495)) (node (lf 958547) (lf 1022431475628900388) (lf 958547) (lf 958547))) (node (node (lf 14966546575) (lf 1080959575597105159) (lf 999900283083882528) (lf 14966546575)) (node (lf 103916332548268) (lf 837764096744439852) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101321435) (lf 131949449314382) (lf 15101321435) (lf 15101321435)) (node (lf 25502318700) (lf 138003609075782) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 598057) (lf 3277113) (lf 990910674673270796) (lf 598057)) (node (lf 15637815465) (lf 126452763508820) (lf 1044938479991849016) (lf 15637815465)) (node (lf 6107521035) (lf 8412679163596036030510) (lf 6107521035) (lf 6107521035)) (node (lf 66527500755045) (lf 9372026979807314968678) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 3211625) (lf 8559982885914686996500) (lf 2214731789)) (node (lf 792729753094504590) (lf 1144046255204073479) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1080987069898653896) (lf 918836584202731578) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 892973) (lf 1022424877619511318) (lf 892973) (lf 892973))) (node (node (lf 3825410071) (lf 126450682527749) (lf 6493974574551758274586) (lf 3825410071)) (node (lf 134702322458773) (lf 126450682937372) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 8265105227498765598796) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023635) (lf 124807187660848) (lf 2023635) (lf 2023635))) (node (node (lf 1319065) (lf 1035926879268028468) (lf 990910676015448096) (lf 1319065)) (node (lf 13624713411) (lf 1008900880974118956) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 1026943867054456916) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260675) (lf 5460875833932270125068) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 846759202713157644) (lf 548899)) (node (lf 99517413499043) (lf 102262634921991) (lf 990906278237306916) (lf 99517413499043)) (node (lf 1026932878649892996) (lf 8486529189186280128556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 9371927891819419615318) (lf 827491) (lf 827491))) (node (node (lf 5033271307) (lf 3260743) (lf 6493974567954688507918) (lf 5033271307)) (node (lf 1417261) (lf 1144031962157006934) (lf 122060287737944) (lf 1417261)) (node (lf 121510062301381) (lf 9371783757939645825076) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404841) (lf 124809334849548) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812127763) (lf 3408249) (lf 990888684977258516) (lf 1812127763)) (node (lf 132503030849709) (lf 95663149137948) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972369477) (lf 1026922976333430842) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 124809469181978) (lf 17114734831) (lf 17114734831))) (node (node (lf 50029725442067) (lf 963864887183458348) (lf 972880883940524058) (lf 50029725442067)) (node (lf 1515577) (lf 1035947767908483100) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 123151745450062) (lf 119311374549144) (lf 119311374549144)) (node (lf 16443539636) (lf 107764756799556) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 106501) (lf 3244321) (lf 6789122472035066576908) (lf 106501)) (node (lf 10847144907794593103878) (lf 1144026464464650316) (lf 846777896827027504) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 7896044228741662457902) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 8486511200076538052698) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42334217707533) (lf 3408215) (lf 828740400922951694) (lf 42334217707533)) (node (lf 103915728511117) (lf 123154362990688) (lf 990910678431367236) (lf 103915728511117)) (node (lf 44535523106831) (lf 98964100251700) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 1022431474152505358) (lf 811083) (lf 811083))) (node (node (lf 46731190542357) (lf 3473791) (lf 999917874464882708) (lf 46731190542357)) (node (lf 3959840787) (lf 1080962874132037660) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788950) (lf 8486511182484352008250) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057856721) (lf 124809335013408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1279039888305635348) (lf 918829986595848199) (lf 846773497706709024) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 131949449314332) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 1144034160575987790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164312) (lf 16846127166) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1630343) (lf 3522861) (lf 846777894411108364) (lf 1630343)) (node (lf 7046766629) (lf 8926462030) (lf 7969930285327948841008) (lf 7046766629)) (node (lf 15638012101) (lf 1080959575597367342) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 8855473106447699329120) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9961593089371192508422) (lf 3318163) (lf 990874391325884436) (lf 9961593089371192508422)) (node (lf 26941189316623) (lf 1080990363332509798) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 9371954894725486215220) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056363) (lf 1022425976996937748) (lf 2056363) (lf 2056363))) (node (node (lf 1252047977019793414) (lf 112159112134684) (lf 120958896750614) (lf 1252047977019793414)) (node (lf 11363716797751741530148) (lf 981896874993221660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 1080976068271784012) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899))) (node (node (lf 122056529363094) (lf 1144009971790233646) (lf 120957016981536) (lf 122056529363094)) (node (lf 12685090993) (lf 8855355984270085161004) (lf 12685090993) (lf 12685090993)) (node (lf 140202699612375) (lf 1008923970718318676) (lf 140202699612375) (lf 140202699612375)) (node (lf 1720444884563640382) (lf 120960238510160) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1384583) (lf 3391803) (lf 5903624714399380570126) (lf 1384583)) (node (lf 3154485291) (lf 139646433132549) (lf 999907981276004408) (lf 3154485291)) (node (lf 14698504387) (lf 9371909855430677545006) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 1022395190134030348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 3342697) (lf 846764700808249364) (lf 5436088337)) (node (lf 1071953480082833550) (lf 139646433427463) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898621072) (lf 8412634134196832010298) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177901) (lf 124809334931478) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893717) (lf 131950455947292) (lf 7674566195271317061658) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 117653516222492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 9371909871923351961676) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859795) (lf 936845486160740400) (lf 1859795) (lf 1859795))) (node (node (lf 2885984291) (lf 1144013270325116980) (lf 1044957170078908448) (lf 2885984291)) (node (lf 14161633475) (lf 1144008871808499756) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 1144037459110920276) (lf 15101321433) (lf 15101321433)) (node (lf 3383707) (lf 846754804666581004) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 6125012663782550487052) (lf 1335429)) (node (lf 125906229469349) (lf 112159112200268) (lf 846773498109362214) (lf 125906229469349)) (node (lf 56630687948871) (lf 1035922480349102124) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1008923972329013334) (lf 1876195) (lf 1876195))) (node (node (lf 10403029131) (lf 3359055) (lf 999887087736193038) (lf 10403029131)) (node (lf 59926672416781) (lf 1035947767908483077) (lf 122059078811710) (lf 59926672416781)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461608) (lf 1022399588314824718) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403094675) (lf 3219847) (lf 103364025630740) (lf 10403094675)) (node (lf 11879686313) (lf 1035923578652311580) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610133) (lf 1144016568389894202) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 1022408385615937568) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404224881745549475850) (lf 1035922481221517356) (lf 999907979262738458) (lf 10404224881745549475850)) (node (lf 11511308765289616048152) (lf 1026943867054456860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 190221619183642) (lf 8053751886) (lf 190221619183642) (lf 190221619183642)) (node (lf 8121147479) (lf 114361826566224) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1155205) (lf 3227941) (lf 7969714092754625363980) (lf 1155205)) (node (lf 11745419427) (lf 117656670355534) (lf 103365904678960) (lf 11745419427)) (node (lf 5436416069) (lf 8486340039101441851438) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 8486529214475047567450) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 972880883135217678) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 1035953267547095140) (lf 8560262136579375169606) (lf 130304812884109)) (node (lf 12322920481182758551566) (lf 8486466143189543338036) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958125) (lf 124809469083662) (lf 1958125) (lf 1958125))) (node (node (lf 83418980732527781374738436) (lf 126452897726469) (lf 6789122477532624715798) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 102259816349724) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 8486529196882861523002) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 1022408385884373028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805797015) (lf 963865986695086126) (lf 7674638256163890004000) (lf 10805797015)) (node (lf 1126003273486450842) (lf 783720898397323308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123160135155916) (lf 1144037459110920270) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496542763149099064) (lf 1022435875822960708) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 598023) (lf 3244337) (lf 120958896668684) (lf 598023)) (node (lf 11342766245) (lf 139646433083399) (lf 990910677089189936) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 981880382318870574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407143297191) (lf 1144037459111116896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745239183) (lf 3490145) (lf 6789095454835348815892) (lf 11745239183)) (node (lf 34637770711055) (lf 126452763656294) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298454544) (lf 9371972909123995729972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194661) (lf 124809469132820) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253527) (lf 5637373959) (lf 999906879482658838) (lf 1253527)) (node (lf 103915996995733) (lf 1080976068271767580) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 981896874993287244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13651122103079349665842) (lf 1022425978204897318) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1318945) (lf 98961281417221) (lf 999906880153747488) (lf 1318945)) (node (lf 1548449) (lf 963864884029276204) (lf 1548449) (lf 1548449)) (node (lf 1144037465621479638) (lf 117655797940308) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114718431) (lf 120960775381080) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1384581) (lf 3244351) (lf 666610814337318926) (lf 1384581)) (node (lf 3959808043) (lf 1026938371845161046) (lf 999917876880801848) (lf 3959808043)) (node (lf 44535388921869) (lf 981880384332185646) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 1022405085738827788) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456911) (lf 3375473) (lf 7969714097152671875092) (lf 11879456911)) (node (lf 62125695688749) (lf 94563234840604) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 9371864826031473524794) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1022405086678351898) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 139646903238684) (lf 8560009910810986151962) (lf 10268893333)) (node (lf 12416606359) (lf 126450682986524) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865689) (lf 8486529206778466173004) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007157) (lf 138003474677808) (lf 2007157) (lf 2007157))) (node (node (lf 11476983971) (lf 102263507550266) (lf 7674638258362913259556) (lf 11476983971)) (node (lf 55531042054213) (lf 8486466138791496826924) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 1144039658134208596) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 999877191997177868) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 666609714825691148) (lf 155655)) (node (lf 29140078370853) (lf 1008908577555300359) (lf 8560118002699601379364) (lf 29140078370853)) (node (lf 97926681115943860034904068) (lf 8855419034664868462636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101304993) (lf 1144046255204073556) (lf 15101304993) (lf 15101304993))) (node (node (lf 1384601) (lf 3227973) (lf 999881590177972238) (lf 1384601)) (node (lf 11611234443) (lf 117655797940229) (lf 14765490238) (lf 11611234443)) (node (lf 12249124497688531386380) (lf 1080959576134516782) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108807751456828358694338600) (lf 103363489062924) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879587985) (lf 3539313) (lf 846766899831537684) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 1035922479140667420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 1035930175722340410) (lf 6107586579) (lf 6107586579)) (node (lf 8523735143) (lf 124807187480602) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 810742499852582956) (lf 7969786158045244817434) (lf 12416393365)) (node (lf 16577257623) (lf 1008923970718318620) (lf 16577257623) (lf 16577257623)) (node (lf 103972048137830297584074776) (lf 1035940072535146572) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 958565) (lf 1022424879901212728) (lf 958565) (lf 958565)))) (node (node (node (lf 1335435) (lf 3277079) (lf 7674539165976971395084) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1026932871938015239) (lf 999900283486535718) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 7896017207143898185774) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 9371972927815693402198) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624270987) (lf 3244369) (lf 7674593210272011567118) (lf 13624270987)) (node (lf 97318390292645) (lf 119855828107354) (lf 1044953867785797694) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1080962874132250676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 1022413881966198798) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 3473789) (lf 936830091722735636) (lf 14161207443)) (node (lf 16174686377) (lf 98961281417244) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486509076) (lf 8855401027962940342330) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13577312605488510992464) (lf 124807187529760) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111115) (lf 1144008872278605868) (lf 8560262112390119358490) (lf 14698111115)) (node (lf 1515689) (lf 1035953265466703900) (lf 1515689) (lf 1515689)) (node (lf 122610379350219) (lf 1035945568885194830) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783959) (lf 15235514556) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 122887) (lf 3227943) (lf 990882087370522636) (lf 122887)) (node (lf 1384489) (lf 126450682937349) (lf 120958896963632) (lf 1384489)) (node (lf 7047159881) (lf 918829987132964910) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1080983765390327898) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3342681) (lf 999907978457432078) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1080989263955099748) (lf 1044956073788506192) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 8412697181293080428596) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 1022407285298987028) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 98959536390149) (lf 999890386807996438) (lf 83572884127876)) (node (lf 12550824083) (lf 1035930175722176540) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 9371981919621785370682) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 1022424878559035428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966595727) (lf 1035923578652311557) (lf 7674674284960909033504) (lf 14966595727)) (node (lf 12685107373) (lf 7527109346167288709164) (lf 12685107373) (lf 12685107373)) (node (lf 15034196172) (lf 1080990361923141710) (lf 15034196172) (lf 15034196172)) (node (lf 25502318700) (lf 1022435875957178438) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 598033) (lf 3178809) (lf 990899679556829196) (lf 598033)) (node (lf 12416524453) (lf 123151745449991) (lf 103366441549880) (lf 12416524453)) (node (lf 6107553867) (lf 1144009971320127534) (lf 6107553867) (lf 6107553867)) (node (lf 9076870067985174806694) (lf 9372026978707803340900) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3359079) (lf 7969687075554907602964) (lf 2214731791)) (node (lf 131403519221927) (lf 131950456012912) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556881) (lf 9372026952319524274228) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693645) (lf 1022408384944848918) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 123154362794012) (lf 122060555862038) (lf 1253401)) (node (lf 134702591025317) (lf 119852807864348) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 112158239785036) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 1044959919260631078) (lf 2007219) (lf 2007219))) (node (node (lf 1297089471455658008) (lf 981883683739484212) (lf 8560181050895361425440) (lf 1297089471455658008)) (node (lf 103366442483872) (lf 1144008871808450604) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556769312) (lf 1080983764853276756) (lf 193520556769312) (lf 193520556769312)) (node (lf 17047617760) (lf 16846143708) (lf 17047617760) (lf 17047617760))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 990873291277369356) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1080966174076698682) (lf 936838887815757860) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 8855446056262632734764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 8486484176279750525014) (lf 15101206689) (lf 15101206689))) (node (node (lf 1138699) (lf 3162439) (lf 693632412101591054) (lf 1138699)) (node (lf 12550758563) (lf 1144031961552699397) (lf 120960239239248) (lf 12550758563)) (node (lf 114912724082829) (lf 7896044232040197341236) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659657) (lf 1022431474018287628) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 3473779) (lf 846773496901402644) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 810743593928343580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 963872580610719802) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 972862188551864346) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 918828887084204039) (lf 7969822186842263846938) (lf 14564139161)) (node (lf 1107986675349635222) (lf 117655797940252) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123159866687688) (lf 1144026463994839116) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852564533) (lf 124809335210040) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597603) (lf 3490077) (lf 8559982881516640485388) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1080976068271767559) (lf 999913477626265638) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 7527109347266800336942) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 130307766132933) (lf 1080981566367072342) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1155085) (lf 3424597) (lf 990888684574605326) (lf 1155085)) (node (lf 103915728511141) (lf 123153356161029) (lf 7969930296323065118788) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 981883680853753908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 1022424877082640398) (lf 909411) (lf 909411))) (node (node (lf 1220629) (lf 3383707) (lf 999907978860085268) (lf 1220629)) (node (lf 3959857203) (lf 1008905279020367900) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8486484160886587736122) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 1022431475360464928) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236557) (lf 837765197128482862) (lf 990882088712699936) (lf 18143888236557)) (node (lf 34638576115739) (lf 1080990361923141660) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 1026940568519524430) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023639) (lf 127558584074344) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1171591) (lf 3375405) (lf 7674638245168773726220) (lf 1171591)) (node (lf 7046766631) (lf 131950321729614) (lf 7674728336952530599984) (lf 7046766631)) (node (lf 15638012103) (lf 95663149400110) (lf 15638012103) (lf 15638012103)) (node (lf 108203214755541699262988326) (lf 8855464099248444571744) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828891648401540) (lf 3473755) (lf 999917874062229518) (lf 918828891648401540)) (node (lf 34637904994347) (lf 1144039658134208519) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434513) (lf 8486511179185817124916) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859787) (lf 103364025933844) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 102258473926661) (lf 990893083158052886) (lf 1237015)) (node (lf 29140480991253) (lf 112155421147164) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 112155823816780) (lf 122609976631447) (lf 122609976631447)) (node (lf 958515) (lf 1022435873675477028) (lf 958515) (lf 958515))) (node (node (lf 14966513807) (lf 95665565057029) (lf 120958896832544) (lf 14966513807)) (node (lf 69823216705583) (lf 918828887621337132) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862871) (lf 1144046255204073550) (lf 140202833862871) (lf 140202833862871)) (node (lf 25502318700) (lf 1044959921408114758) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 79791760605869320014184452) (lf 3309881) (lf 999917873928011788) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 131950321729620) (lf 120958627594296) (lf 15637881001)) (node (lf 13758980291) (lf 8486466139891008454702) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498697) (lf 1144040757646000230) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 3228009) (lf 6125039689778361270292) (lf 3288473613)) (node (lf 1071953480082866342) (lf 1144046255808168048) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1008921229187940496) (lf 7896125300132025040954) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315497005) (lf 1022425977131155478) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 126452897726492) (lf 6789122479731647971354) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 131948912164892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 8486466156383682871372) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 138001327194160) (lf 2023603) (lf 2023603))) (node (node (lf 1319057) (lf 1080962875541815348) (lf 999917875270189088) (lf 1319057)) (node (lf 14161584323) (lf 1026915279752036396) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 1035951066443415636) (lf 15101321437) (lf 15101321437)) (node (lf 3293443) (lf 5903597691702104670220) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 990874390789013516) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1144016568860000314) (lf 990910676283883556) (lf 125906229436579)) (node (lf 1630279) (lf 8855464070661142249516) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 8412724221582542372950) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3293511) (lf 6789122473134578204686) (lf 1812062219)) (node (lf 26941055131661) (lf 1008926169741606917) (lf 14899970236) (lf 26941055131661)) (node (lf 130306155323589) (lf 918833285265195060) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 124809469067276) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422740499) (lf 3424633) (lf 7674674278363839266836) (lf 3422740499)) (node (lf 11879702697) (lf 963865983540641820) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369429) (lf 1035930175722389562) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 138003608715290) (lf 16175194287) (lf 16175194287))) (node (node (lf 32437539397643) (lf 981879285692973100) (lf 120958896783386) (lf 32437539397643)) (node (lf 66524279119913) (lf 1080983764853276700) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905540248) (lf 125351037141070) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023543) (lf 124807724630084) (lf 2023543) (lf 2023543)))) (node (node (node (lf 172037) (lf 3277089) (lf 846764700271378444) (lf 172037)) (node (lf 11342766243) (lf 1144026463994478599) (lf 990893084902883376) (lf 11342766243)) (node (lf 5436416071) (lf 8043618181331607306286) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 8855446081551400173658) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3424599) (lf 7674674275065304383502) (lf 42334217805837)) (node (lf 130304812916909) (lf 1144037459580928096) (lf 8560262135479863541828) (lf 130304812916909)) (node (lf 61028331806735) (lf 1144013269855010868) (lf 61028331806735) (lf 61028331806735)) (node (lf 811051) (lf 1022435872199081998) (lf 811051) (lf 811051))) (node (node (lf 46732801155093) (lf 3506559) (lf 8560262109091584475156) (lf 46732801155093)) (node (lf 1482931) (lf 98964099989532) (lf 1482931) (lf 1482931)) (node (lf 103367511405016791359471638) (lf 8855446063959214129210) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 122056528912416) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1279039888305635340) (lf 95666437734446) (lf 792721499508572192) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 1144046255204073500) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 1035951066443415630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466164280) (lf 127558583386174) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 139271) (lf 3457327) (lf 990893082486964236) (lf 139271)) (node (lf 3825606697) (lf 9060679758) (lf 990906279042613296) (lf 3825606697)) (node (lf 14564335817) (lf 95665565319214) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 1035951067651424352) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 999881590580625428) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 1080990361923141639) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 8486529193584326639668) (lf 62127843418129) (lf 62127843418129)) (node (lf 1663147) (lf 1022431474555158548) (lf 1663147) (lf 1663147))) (node (node (lf 1252047976952643590) (lf 112159246352412) (lf 122058408378390) (lf 1252047976952643590)) (node (lf 11363716797751741530132) (lf 1008918473160097820) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068439) (lf 112158239735884) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 1022418281623388198) (lf 811091) (lf 811091))) (node (node (lf 122056529363086) (lf 1144009971319816199) (lf 122056528609312) (lf 122056529363086)) (node (lf 12685090977) (lf 918828890037256236) (lf 12685090977) (lf 12685090977)) (node (lf 14967070935) (lf 1026938369496236116) (lf 14967070935) (lf 14967070935)) (node (lf 210015244697662) (lf 124809335406672) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1646727) (lf 3506491) (lf 6124985643284297842702) (lf 1646727)) (node (lf 3020251171) (lf 139646903238740) (lf 990906279579484216) (lf 3020251171)) (node (lf 14698504331) (lf 8265123225404600696878) (lf 14698504331) (lf 14698504331)) (node (lf 66527500754985) (lf 1022398488668962828) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219409) (lf 3359083) (lf 720657308400746516) (lf 5436219409)) (node (lf 1071952929991475342) (lf 783720896249823260) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8855446076609772716176) (lf 8486421110491804434490) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676941) (lf 124809469149206) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 8053293063) (lf 7969714100451206758426) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 119852807913500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 981896877006602316) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859763) (lf 1022431476434206768) (lf 1859763) (lf 1859763))) (node (node (lf 11208532131) (lf 1144013269854748679) (lf 7674593222366639472676) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8043744281021662281772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1035953265466703956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 639588117061419020) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 6493947545257412608012) (lf 1597573)) (node (lf 125906229502117) (lf 112155823800327) (lf 999895885439959078) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 9371981911925203976236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 9371954913417183887446) (lf 1892579) (lf 1892579))) (node (node (lf 11476770955) (lf 3440975) (lf 846766899428884494) (lf 11476770955)) (node (lf 59926403915789) (lf 1080983766262743130) (lf 120960238354494) (lf 59926403915789)) (node (lf 121509793800333) (lf 963869282075787316) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 1022401787338113038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 3375485) (lf 972880883537870868) (lf 12013707411)) (node (lf 132503030833321) (lf 1080959575597105180) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486623812) (lf 8043744288718243676218) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1144046262788341934) (lf 1022413883174158368) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10404368996933625331722) (lf 1035922479140667399) (lf 7969930273233320935450) (lf 10404368996933625331722)) (node (lf 1405189058262794264) (lf 1035951066443415580) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 190221619118106) (lf 139646433132622) (lf 190221619118106) (lf 190221619118106)) (node (lf 8523800679) (lf 124808529936464) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1220741) (lf 3260709) (lf 990879888347234316) (lf 1220741)) (node (lf 127005338427555) (lf 117653516173319) (lf 882808892869345328) (lf 127005338427555)) (node (lf 5973286981) (lf 8855274920576303972398) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 8855464095949909688410) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017453136398098436) (lf 3211609) (lf 120958896685070) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 1035953267681312868) (lf 122060556255302) (lf 6936768500368374268044)) (node (lf 12322920481182758518798) (lf 8855401024664405458996) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941731) (lf 1044959917650018318) (lf 1941731) (lf 1941731))) (node (node (lf 83418980840614172431630340) (lf 94560953008133) (lf 7969714098252183502870) (lf 83418980840614172431630340)) (node (lf 1532083) (lf 102260219002908) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 8855464078357723643962) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145169) (lf 1022413883442593828) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805797007) (lf 963865983540641799) (lf 7969786161343779700768) (lf 10805797007)) (node (lf 1126003273486385306) (lf 7895990184446622285868) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123160135155916) (lf 1035953265466703950) (lf 123160135155916) (lf 123160135155916)) (node (lf 2089211) (lf 124809335308356) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204805) (lf 3260721) (lf 122058408296460) (lf 204805)) (node (lf 11879653543) (lf 117656670355540) (lf 999917876343930928) (lf 11879653543)) (node (lf 1663051) (lf 1008901980485746734) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 8855473108646722584676) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11745222795) (lf 3514795) (lf 846761402273316884) (lf 11745222795)) (node (lf 91277957880799342247591950) (lf 1144040757645852677) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901350691461164236816) (lf 8855473082258443518004) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 925805) (lf 1044959918052671508) (lf 925805) (lf 925805))) (node (node (lf 1237139) (lf 9060384796) (lf 990900779739562006) (lf 1237139)) (node (lf 103916265447589) (lf 112158239719452) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1008918473160163404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 1022431475763118118) (lf 2023669) (lf 2023669))) (node (node (lf 53328528777241) (lf 98964972617780) (lf 8560172043696106668064) (lf 53328528777241)) (node (lf 12416589985) (lf 981879282807193644) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1144031961552699476) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 124809335472216) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1646725) (lf 3350935) (lf 7231790287708884205582) (lf 1646725)) (node (lf 3959775267) (lf 1035945568885194759) (lf 8560262128882793775160) (lf 3959775267)) (node (lf 42336231399437) (lf 9371927869829187059758) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738601) (lf 1022407284762116108) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940559) (lf 3408241) (lf 990879888884105236) (lf 14026940559)) (node (lf 62125695688745) (lf 94563637493788) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 102260219166778) (lf 5704933395) (lf 5704933395)) (node (lf 7584211047) (lf 1022407285701640218) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 139646432673799) (lf 990882088310046746) (lf 10805780631)) (node (lf 12416508055) (lf 131948912214044) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769417) (lf 8855464088253328293964) (lf 66526963769417) (lf 66526963769417)) (node (lf 991349) (lf 124809469362224) (lf 991349) (lf 991349))) (node (node (lf 8338730055520019054755) (lf 963872583764852794) (lf 990888686051000356) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 8855401020266358947884) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 1080990361923141716) (lf 15101305049) (lf 15101305049)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286727) (lf 3260685) (lf 7231790286609372577804) (lf 286727)) (node (lf 55528894308389) (lf 1026922978548154426) (lf 103365099372580) (lf 55528894308389)) (node (lf 112713432342723) (lf 981879284820557868) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101272273) (lf 139646433427540) (lf 15101272273) (lf 15101272273))) (node (node (lf 1646745) (lf 3260741) (lf 5903651735997144842254) (lf 1646745)) (node (lf 11745452195) (lf 117656670634070) (lf 936856487249707076) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 9372026949020989390894) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807751488355205487591464) (lf 124807187365900) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14027071633) (lf 3359091) (lf 7231862348601457147924) (lf 14027071633)) (node (lf 11216124826914795126824) (lf 1080958476085461020) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698602707) (lf 1080966172667134010) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 1022424877887946778) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 990888685379911706) (lf 14563877013)) (node (lf 101167016493206) (lf 1026938369496236060) (lf 101167016493206) (lf 101167016493206)) (node (lf 103972048137830297449857048) (lf 9371981929517390020684) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 958549) (lf 1022425979412856888) (lf 958549) (lf 958549)))) (node (node (node (lf 1597579) (lf 3293463) (lf 7969687071156861091852) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1035940071326973957) (lf 8560118003799113007142) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 8043591159733843034158) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 107598678076773038304280644) (lf 8855473100950141190230) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3260753) (lf 999890386271125518) (lf 11476885643)) (node (lf 97318390292621) (lf 1144034161046044762) (lf 127558247841854) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 98964100202548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 1022418280012775438) (lf 893027) (lf 893027))) (node (node (lf 12013756563) (lf 3506557) (lf 120956211675156) (lf 12013756563)) (node (lf 16174686353) (lf 98961684070428) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 963872582892437562) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 1022424878290599968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698373275) (lf 1144008871808172039) (lf 122060555894810) (lf 14698373275)) (node (lf 1515673) (lf 1080989262411497500) (lf 1515673) (lf 1515673)) (node (lf 122610379350171) (lf 1080981565829988430) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089207) (lf 16846127292) (lf 2089207) (lf 2089207)))) (node (node (node (lf 188423) (lf 3260711) (lf 747674508118507532) (lf 188423)) (node (lf 2751782949) (lf 126452763508814) (lf 122058408591408) (lf 2751782949)) (node (lf 13490512069) (lf 7896125293534955274286) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 9372026973210245202010) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 3359067) (lf 990906276760911886) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 125353252028516) (lf 122060556402776) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 8855419039062914973748) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056431) (lf 1022408384810631188) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 98964972404764) (lf 846773497035620374) (lf 810731505810817156)) (node (lf 1482805) (lf 1080966172666970140) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1080966173204283450) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 1022425978070679588) (lf 974965) (lf 974965))) (node (node (lf 10403111055) (lf 1035923580733145134) (lf 7969822190140798730272) (lf 10403111055)) (node (lf 103916399665325) (lf 837764093925867564) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025195735) (lf 126451891093582) (lf 123710025195735) (lf 123710025195735)) (node (lf 3113076) (lf 124809335324742) (lf 3113076) (lf 3113076)))) (node (node (node (lf 335897) (lf 3211577) (lf 999907978323214348) (lf 335897)) (node (lf 15637749925) (lf 125353251864660) (lf 972880885953790008) (lf 15637749925)) (node (lf 5302214667) (lf 8043744282121173909550) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 1144039658134372452) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3424615) (lf 990876590349172756) (lf 3288473615)) (node (lf 96218744414351) (lf 1144046255204073477) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579089) (lf 1144013269855305780) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315693613) (lf 1022413882503069718) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 125351036682247) (lf 1044957169407819798) (lf 1677910037)) (node (lf 134702591025301) (lf 123151745400860) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 1144026463994544204) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 1022418282294476848) (lf 2056439) (lf 2056439))) (node (node (lf 1297089471455625232) (lf 1008905281503756340) (lf 990906277968871456) (lf 1297089471455625232)) (node (lf 4765294659) (lf 963864884029325356) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 119854821228628) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162371) (lf 127558584336488) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 999880490532110348) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1080966172666970119) (lf 7674728330355460833316) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 1008900882584829996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8302034753247350751392) (lf 8855419057754612645974) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3211591) (lf 7969687072256372719630) (lf 1006739467)) (node (lf 12550758539) (lf 1144031962022789206) (lf 122059750867024) (lf 12550758539)) (node (lf 112713566560397) (lf 8264979113515059462196) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608659625) (lf 1022435872064864268) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 3252619) (lf 7674638249566820237332) (lf 1812111379)) (node (lf 11216124826914660876304) (lf 837765192095219740) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 981886979388637242) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 1022435873004388378) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 94566926106668) (lf 990893083426488346) (lf 1269787)) (node (lf 135252279607446) (lf 1144031961552699420) (lf 135252279607446) (lf 135252279607446)) (node (lf 1008925627905540248) (lf 117653516222542) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 1044959920468590648) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 6125039685380314759180) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 112159112495180) (lf 999917875672842278) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 837765193437495342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307766132901) (lf 9372026971011221946454) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 24740957921293) (lf 3490133) (lf 999895883829346318) (lf 24740957921293)) (node (lf 97318390243469) (lf 123154228772960) (lf 999913479639531588) (lf 97318390243469)) (node (lf 44535523139655) (lf 1008905279020630068) (lf 44535523139655) (lf 44535523139655)) (node (lf 909387) (lf 1022425976594284558) (lf 909387) (lf 909387))) (node (node (lf 46731190509587) (lf 3408255) (lf 990906277163565076) (lf 46731190509587)) (node (lf 3557187619) (lf 1026919677798285340) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788998) (lf 981886981401952314) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16175194321) (lf 972865487086747680) (lf 16175194321) (lf 16175194321))) (node (node (lf 15944730714125) (lf 837765192095219719) (lf 999889287967440928) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 126451891093532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 1080983764853276750) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295513) (lf 124807723647038) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1237127) (lf 3440941) (lf 990888684440387596) (lf 1237127)) (node (lf 3288670245) (lf 131948912164871) (lf 7674737344151785357360) (lf 3288670245)) (node (lf 14027399365) (lf 963865983540903982) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 1026943868396666976) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1171471) (lf 3490139) (lf 5903633724897170210836) (lf 1171471)) (node (lf 26941189349391) (lf 1144039658738401380) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395977) (lf 8855446060660679245876) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859755) (lf 124807187431444) (lf 1859755) (lf 1859755))) (node (node (lf 1252013892092182534) (lf 102263507337244) (lf 999900282412793878) (lf 1252013892092182534)) (node (lf 31339638464533) (lf 112155823800348) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 963882476215320652) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 124809335046180) (lf 974947) (lf 974947))) (node (node (lf 87971266216078) (lf 95666438078510) (lf 122058408460320) (lf 87971266216078)) (node (lf 174826577149998) (lf 7896125292435443646508) (lf 174826577149998) (lf 174826577149998)) (node (lf 15101321431) (lf 139646433427534) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 972891875365814352) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187975) (lf 3326265) (lf 122060555780108) (lf 1187975)) (node (lf 8560118009301034123428) (lf 8926462036) (lf 122058139222072) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 8855401021365870575662) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498665) (lf 1144046255204139120) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 3260777) (lf 6493974571253223391252) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 139646433427461) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080978823225868432) (lf 8043699252721969889338) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177957) (lf 1022431474689376278) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797333) (lf 131948911755269) (lf 846764701210902554) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 8053702684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 8855401037858544992332) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 882802290632196144) (lf 2056419) (lf 2056419))) (node (node (lf 1843361) (lf 98964972961844) (lf 122060555943968) (lf 1843361)) (node (lf 13624729795) (lf 1080958476085788716) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 1080987063388209236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 6124958620587021942796) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 999881590043754508) (lf 1138821)) (node (lf 99517413531813) (lf 112159112151116) (lf 122060555976740) (lf 99517413531813)) (node (lf 56630151028807) (lf 1026915281094344748) (lf 56630151028807) (lf 56630151028807)) (node (lf 811075) (lf 8486511197877514797142) (lf 811075) (lf 811075))) (node (node (lf 2885804043) (lf 3342663) (lf 7674566188674247294990) (lf 2885804043)) (node (lf 24741897609229) (lf 1008926169741606919) (lf 127558114312296) (lf 24741897609229)) (node (lf 114912724033677) (lf 8265060178308352278580) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1044959917515800588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422773267) (lf 3449251) (lf 7969822183543728963604) (lf 3422773267)) (node (lf 11879702673) (lf 981880382318559260) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 1080966172667183162) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718439) (lf 1044959918455324698) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738724379) (lf 1026915279751708679) (lf 936833390257618970) (lf 50031738724379)) (node (lf 66524279119897) (lf 119854821228572) (lf 66524279119897) (lf 66524279119897)) (node (lf 123159866572952) (lf 126450682986574) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523817079) (lf 108864268427334) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 303109) (lf 3178789) (lf 720652910354235404) (lf 303109)) (node (lf 11745435815) (lf 8926167118) (lf 999900284157624368) (lf 11745435815)) (node (lf 5973286983) (lf 8264979110216524578862) (lf 5973286983) (lf 5973286983)) (node (lf 130307497435301) (lf 1008926171352268890) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 80999653353768227677749252) (lf 3473751) (lf 990893082621181966) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1144037459110920199) (lf 122060556238916) (lf 103915460010125)) (node (lf 12322920481182758551622) (lf 8043744285419708792884) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 614443) (lf 124809334865934) (lf 614443) (lf 614443))) (node (node (lf 46732801187861) (lf 3539327) (lf 122060555845652) (lf 46732801187861)) (node (lf 12550840499) (lf 1144013269854748700) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713690646) (lf 1008908579166224442) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16175177937) (lf 124809469231136) (lf 16175177937) (lf 16175177937))) (node (node (lf 1279038238836817932) (lf 95662746484743) (lf 7231916398394055458848) (lf 1279038238836817932)) (node (lf 103916399648923) (lf 139646433427484) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 1080987063388209230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466033208) (lf 1022425980218163268) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 204807) (lf 3178801) (lf 999900281741705228) (lf 204807)) (node (lf 7046832169) (lf 139646433083397) (lf 999913478297354288) (lf 7046832169)) (node (lf 15638077641) (lf 1144009971320078382) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 9371981940512506298464) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593105863934074886) (lf 3408225) (lf 6125012668180596998164) (lf 9961593105863934074886)) (node (lf 61027123601455) (lf 1080990363466727526) (lf 61027123601455) (lf 61027123601455)) (node (lf 101553310987325458780586000) (lf 8855464075059188760628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224444023323630321834) (lf 1022435872601735188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893331) (lf 9060335644) (lf 122055857520662) (lf 10268893331)) (node (lf 11363716796102272647188) (lf 1026932871938015260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571270) (lf 1144026463994495052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 103365233893414) (lf 811059) (lf 811059))) (node (node (lf 122056529330318) (lf 837768495663366196) (lf 7305793446681575456800) (lf 122056529330318)) (node (lf 1548473) (lf 9371864818334892130348) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 1035945568885194836) (lf 17114587355) (lf 17114587355)) (node (lf 210015244632126) (lf 124809469624400) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1187973) (lf 3522875) (lf 6789068429939049660430) (lf 1187973)) (node (lf 3959791659) (lf 139646433132551) (lf 999913478834225208) (lf 3959791659)) (node (lf 981896882577490058) (lf 8412697177994545545262) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66528037642341) (lf 1022399588180606988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956877) (lf 3457387) (lf 7305631310497920057364) (lf 9731956877)) (node (lf 1450033) (lf 810742494416699420) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8855355991966666555450) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 138003608682518) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 9060679708) (lf 990879889286758426) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 123151745450012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 9371927886321861476428) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 1022435874480783408) (lf 1728691) (lf 1728691))) (node (node (lf 11476967587) (lf 918836587491065914) (lf 6789194542823244169252) (lf 11476967587)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1080989262411497556) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 7674485122781442850828) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 6789095450437302304780) (lf 1138823)) (node (lf 6641602578041397330052) (lf 963882479369502796) (lf 8560081975002093977638) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1080958476622889004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 8486529212276024311894) (lf 1859779) (lf 1859779))) (node (node (lf 13624254603) (lf 3457359) (lf 7674584203072756809742) (lf 13624254603)) (node (lf 11068532859376786292772) (lf 119854821228549) (lf 122059749982270) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 981883680853704756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 1022405085873045518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3391869) (lf 120958896734228) (lf 14161191059)) (node (lf 11879686289) (lf 95665565057052) (lf 11879686289) (lf 11879686289)) (node (lf 12544182333624451366932) (lf 8265105217603160948794) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1974385) (lf 1130500274231050272) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 1080958477495304236) (lf 990906277566218266) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 1080987063388209180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558295504352788506) (lf 981902372551442510) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800663) (lf 118759873077336) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1351813) (lf 3309861) (lf 999887087601975308) (lf 1351813)) (node (lf 15503515811) (lf 117656804573262) (lf 891816092124102704) (lf 15503515811)) (node (lf 7047028805) (lf 837765196256067630) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 1026940569861783642) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 95117487743115) (lf 3227993) (lf 122058408312846) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 1080989262411497477) (lf 999917878491414608) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 963869284357554228) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056429) (lf 1022399588717477908) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840616371656237060) (lf 94566925828124) (lf 990879889018322966) (lf 83418980840616371656237060)) (node (lf 1466531) (lf 963872580610506780) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 9371972912422530613306) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145137) (lf 1022418281489170468) (lf 16175145137) (lf 16175145137))) (node (node (lf 14966595739) (lf 981880385204600878) (lf 990888685782564896) (lf 14966595739)) (node (lf 9224218816401005428890) (lf 8264925065921484406828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15034196186) (lf 1080989262411497550) (lf 15034196186) (lf 15034196186)) (node (lf 2056411) (lf 124809469526084) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335877) (lf 3309873) (lf 936825693676224524) (lf 335877)) (node (lf 12416524455) (lf 119855693643860) (lf 122060556075056) (lf 12416524455)) (node (lf 5302231115) (lf 1026916379263664174) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 1035953266674679908) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 783705509597364358) (lf 3391845) (lf 693635710636474388) (lf 783705509597364358)) (node (lf 97318524510375) (lf 1144040758115811430) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 1035926878395613236) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194637) (lf 1022401787874983958) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429642899) (lf 117656804573212) (lf 999907978994302998) (lf 14429642899)) (node (lf 103916265447573) (lf 1144026463994478620) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 1026932871938080844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056437) (lf 1022435873809694758) (lf 2056437) (lf 2056437))) (node (node (lf 53328528777233) (lf 98961281417223) (lf 7674737335355692335136) (lf 53328528777233)) (node (lf 1515697) (lf 1026915279751987244) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 1008926169741606996) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089201) (lf 124809469689944) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1253521) (lf 3547567) (lf 7674512145478718750734) (lf 1253521)) (node (lf 11745468587) (lf 1035945571099918422) (lf 122060556140600) (lf 11745468587)) (node (lf 44535388872717) (lf 1008901982096457774) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 1022408384273760268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 3441009) (lf 999887088138846228) (lf 10805715085)) (node (lf 62125695688721) (lf 963864884028997660) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 963872580610670650) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 1022413882771505178) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 139647037456412) (lf 747682204699901978) (lf 12416393367)) (node (lf 16577405095) (lf 8053751836) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769369) (lf 1026932873280389196) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131109) (lf 1044959919931719728) (lf 8121131109) (lf 8121131109))) (node (node (lf 1351717) (lf 963872583899070522) (lf 8560081973902582349860) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 963864886311043116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961569) (lf 126451891093588) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 6493920523659648335884) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p39166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c45f9463921e20ca451c8a328c3246c401545f83160414045545d809e01441c6545b820e022aa2cc5870ff701b43fd88c0a8af1fe448788a4a8ab013417a483b921e20ea567cacb159e022aa29c0fd011551460c6808aa89f0c4ca26c71505e1512e96e87872665512628383f1084d511ea1785b50dae143c2868285050200baa22c34506864f7a45ac9171169228646e88a0a8870424045487790fe21da474c90311d124ae49588710fa61d4c1d7544191ae1792a1fd323123950f639382f705d950ee27f859aa8731afc35d92cca86f13fc2cc54359242235aa19c4bb11372474496889aa74f18549d354318f3a1c143e8542f8d9a1dcc2da542d85124f4a9ebc41b0c91236e46d93d6a8571bb405a9318a85302d41fe8486a84f154c1c846c7867a1b1a9f2c45301154b5e3e092d5077e4b5c1a1834527c95096417882b923220aaa11c83528431fec03652d58f821b54146828f25a9507e4198869921e21a2a0ec79f0b2121b6469886ca83713fc29954198cae1a7aa0bc15b01151fce3f987d091ef1bfc3e846b991ee1ae29f1c7c10eee0d0c1a293e30b6d1fbe3f7891ea82b131439448c9867a4eca3f9c92b125e1fcc3f7891d11924e7e9cf94138d521f22a08c7c105120ef2a07c2890dad50369ef86d6a7ff4ffc45a540b925a231a9ebc59d0b361abc9eb53358e161f5a46dc92b125e1fcc3f7891d11924cd23f8c7f111b54bae3e092eaa70301b49c0839ea8130a3c0d193d2a773159429952e38f824b8a2c8c6eb277116362c680870b21501e3e083c0a80b058c0e954038f824b32a00c7c1034e4f422afc7ad02c60e422acc55f0ed615629ffc91712614ff63e193af27f71e7438287d28c9f185432753f98f0e32ca9fbc6e90f9b1e1c3e653f584c2096c31e53f38c3a188412148f58fe623d435c47cb8f964fc635c891d125a23d2467c7f1119d4fbe37493eaa7db1bac9f5d3e90f864c0e48e87f3118e24ac98153e988ca1c2c3a3874b0fa213c42cc53e7924223229f2c47527c711cc01753e185064bca9efc47108da00ba278c4f111914f761e292f2a7b719a432553d9a75224c29ebc7510fa14f5630f8621005d4f4e3e0833d07814e969d2892aa7a3141c2ea85b6a79f1e7c3e853cda7924f2e4928899920622629e4c6e1098a117c05a8484a78f1c9c9e2c91f124223f247dd2db11f54f0e37c9358a7831bfc3e953bf8dba1f229dec79d27771bfc36e93b98f9224749dac7f327694ede14482f0a76b24ac3e853b38f5a058c1c553b18f8e4ebe9c2892aa75b4e443e953ab8eee15829d4c91711cd4e9e20d864ea74b1fcc48e87c8916f23a448188b6a7471ae4466890311ed1b1e36586c707714e8619082bea73f16643a587c6a73b1aac35b8729059e12ea9cdc4f90a5d4e6636e87c2a72f141c3d685d502c615829cac6dd27271f449c8c92b271f1fcc9c6c91d0f854e2e23285988b4311942d053898f924e1e4639385925a247242ac90310a94e0e1ce806d270321ac3fdc8f90ff54dfe1a08779024a0e2a328c3e908510b96028865105ca090a1bbc03f04b607d4111436d86da1d941bb40c580760acc062537d82de043c09c81e526f7205c9bcc91b10614dde28385b0a6eb03ac0f05373823e04743bc405f80c6017c04880b68337000c002819aa6e30cdc1dc536f866a0e2a0a1c03d066a0d040a152d18f564b429b6c76d0eee155a8efc4370882477a9b5c03d030a022a9b4c61d0cb61b5a9b3c1f50442087c3c88370a6cb07d4110536386e20db43c882670d3d4d7e029935ea6c317c427651e580a209fc1408242a3bb097412d82bea3af475c8f2843323b9475e21c843f23ad4d7e1f78426a6bb07ec148535b888e112425153598f820a0c36b535780a2097c04553558236050a9a9c25507314d4608d818502854d3e3df933b018e4d3613f86f9269711bc36b45518aa2152c3bc5349889213ca9a3c73d09e94d16029844d01154d0601d9340a6870adc99d534182360d8c0a1533fa676031c37c82bea67b115c39e86a0a67700ec0624839923620e299cc00f00060004036841d0fea223648c888c89bf137c045533790e221d43f987f1123a233c99ac59b0b3a1d2c999c6a90f954cc622b808aa65f069c98a532d82320522995c07f0b1d4ca627c85650a5d4c9e0d081a5005d4c9628387bf0b6e11cc2145323925a21c211ac33f074a08d41c4532183d6056c0eb531f838e0e4298ec7d125f6178298dc5dd0b8913c63f7892e89d713ac04184f0a633130c22f8484a5a74b4c2db53178986179a98ac7c105060f141de52ef8dda4bba989c3c907c94c461e6870d04f61f5c97883b2a5d3184c3c686e725d14c3e0b1855aa61b0cdc1ba530b8aca178231dc61b0c754c26411890f10194c1e3d68778a60b1efc23785b4a6071c2c23287d10ea21662980c79f25ff1c2c3e852fd841204dc88252fba5b6235297cc78925ef1bac3e252f5923a4b62979c7c1067a0ee2978c92f10e7248443952ef816a0a8a976c32d075d4bae19e828907714ba6104862aa5cf231c46487f30fde247449792e58f861a943e852e3867a0eea970c77d25bf1ba43e252dd89f6166296dc92d12554b6637587c8a5af16d43bb83bea5ab16d4969c50d0a1e00ba968c61d0e32090433252cf87de10ba966c7a70fb91a6e22f841b096d1a6634c80890d35) (ReplayFast.packedGroup 6 0x1002a77c3ff10fa01b2a76c5690a5d53ae48694e98f66539e4728910a9cb238433387b2a9c72424497544787fa511aa70c7ef1225537e136869ca9bb09b435054db8aca5106a629440a9b31b2c1de54d789fe15a496e94d58a5e22d446554d390be1fdaa68c2890771533ea5d859ca99b4dcc0a354cb8fee532642f830ca98f19ac9b3c6e526cd511ea239324a98b4f9c3f7944aa9871fa440554c182a2207c3f54317862e0c5404554bfa70e1f1a34dc4c30d3552e613d94b8a97b1ba4a5994bba70e1f0aa5cc7c5287e0ecaa3fc46528fe4b72a5bc5790bc152d63f885e0a96713fca47c4610b31520e2dc85aea8ff233444f84baa8fb09ec3e5546d84d61a7218fc31f0636022aa23c51d27af22b4465539d8f0215e43d953858fee217c187537d8a0e16ba9b3c3fd0c4d4d862b787b2a69f09cc35c533f8ad21eca992c46125b94c3e025947ca5a700cca41492d8f7e511a490c70f2739246e0d5937c92331efc9694917807e4d9a48ac03b269d243e01d933e921b1e849eb490780a64c9234dc7070d35240e3d6930e87831f041e04901808e51b247cc61528fd23ce379948e91df1bcc9c248ed88aa4d82326c6150c99189e3098626827300d409c46498c2a1922106c0370419083e01b820e841700dc1054401807210021ffc03907fd100e01c8402817700cc05d40b7806602da05cc033017102f601980bc82a3011c0a84155808e05520a9c04702a5053e023814e827b00d409e40d1808a034206ac04501a9034e02280d281af011406b422d809208b2117c049045d08ae024822a84670124119413f806a04fa202c0390809084601b821084630124118413b806a04ea20fc04b083d10860258420883b012c20e464b8c2a192a46fc92111bd1ff649687fc91cb24b447248b1925a22c200ac8f90029221e47c8886908f23e4423483d91f220f2403c8f9100d237647c88ee90bb23e442e480f91f2203a453c8f9114d224e47c88929123243c4764885921e2212422c90f1089208e487882290ff243c448486390fe218a429c87f10a522e646e88b8915f2374457482d91ba20b235cc9030d7123c6481890091c3245c48a4861922e2182456c9171159222e48b88e090fb21f444548d390fa23ca462c87d118922a643e88a8912f21f444b488391a623c242fc8d310bd21264698848907f234c41f47e992361fa243cc91b11051f9e48c87e69083246443c47ff923221023adc90d0eb51ff6483875a80db1ffc03647f78ffa01b23fac7f700d91fae3fa806c802b1fac00a47ed8fda00523f4c7e900294f6e37e861527b518a630986288c57184c31554a180a65282a49c61f2925239e30e88e6a893014ca24544f84fe513a172c25d05c9031608080c4a7eb186c9fa465180a619429e8c7bf27a14dde3df9376a6e31f049b8536584b64d929a8c03d26a14d5601e9354a68306149a0533d84da4cf2121c051048510ae029842a885f014c217442980a610a2213c053084d10b6029842ca59f014c96747dd8f7a1f72966c7bd2599088601f82208b671efc2d945b18f7e16c22dbc7bf0b6d16be3df85ae8b6b1efc2da40cb8076032a063c03b018d07f631081fc87eb187c1fa4149807a05220a2c03d0289037e02680de8ccb1874332532d807a4cb2064c03b0191033601d80cc828f00f40a3414b807a052a31ec61b0c79190630d86408cc7187433146618c3a198232fc61d0cbd087e01f821e844f00fc1134223807e088a112c03f04491036020840c88170104205441180821042207c041081d104e020841287731f041dc43bb8f820eea1dec7c107790efe3e083be8c7f186c31f46438c36190aa44c6f3291150be3df942ea7e701449f947e78fce0052a3ec0f5086a51f2a58c0a50dad52be0368139102e1fdaa56c42b0c3e0fc43bc54ab8ef204aca5254a98d9e0a3c1468779294f1424285802ea94b1b3ca52458782e600e42c354a58d9a02ac9ea54a387e611dc0118510a9430fbc214549f85be0e22a4ec04d00a20bbaa4dc6e704120a7aa4cc33d0abd525e22f84c309754c3e2e7930ea92b476431291aca0c3418489381b123a5524e225845107e952460d581b1205143de89b81b120dd41ce87c9073096643da843d0871fda06bc83952bd88364af2a46c27b286b0f34a46491fa86a247aa47c321058d5236386916ea71f1e1437187c4a70b0c8414182c090a3240c42852ed88ca4b728b5c1af1df545a68b590ef035e40c2876c27b25d940be8b4902f035e43b28b7c7c512574e14495489f9206227a81ad38f206a06bc8b7538f835606c48104871a71e21c22c3c5190b0d522e11482ec909b213414f5489807600fc189827f0581521e1048f42a90b091c7b25471a8e201b21e0c2e10781520e0369471017904d609a938291cf1c4433048c7918e24b446a85e0913b239c48b889ca9030cf41c448e39206238aa3fc7050c91136e26d81e7114e23e441a47f9921e1fe4036547d89b6515ea2b806ca8f71e14371861306e607fc31494798f8a51de4708917124551d60bf808a903f246440f4909924224243ad547383c6518ea3188228b0f161c09d88bd917a205e48d88168b0f10f42c35471a8c21fdaa37c83303d151b60868150a8d70c341ce937990d2216a401d379100551a602780510721519e3c6890b922e242c3ad5465905e202648c8808917f)) (q (ReplayFast.packedGroup 6 0x1b54a0356c98cee1ecab63c6dd27215b169dd8797163d5b0e0d383baad8308fc01756bfa5b650c2b5ec46f27a14f7614193dc843b1e4410e96bb87920dbab5cc5c726ed5a26b448628ad6f171ca4156b5866a5ace3d6838aad63069c97156af81da0c1405b946110b1539e3d994e70c915ab619d937306e95aae43088e112160d5428a87b6ad531ec428e475b8d721d6ab53d5c10fa5089e1338226ad4b114c20656a388364c04499889f096d5a869c4938aad3f23642f0569d8f7a1e9cb11569b8dfe1b7c2688724ad331e1c58956978cce0bdc39356958f561de2b49c5c70aad5a4619b930d06de06140a2568f843a1bdc15f48df91be23f2b46c6770c525a243da568b8cee189ab44c8df12255a1e3be87c2ad0b214c4825683a5f61f42b40c1870b1d555637b955491f723ec392567f8052008c0ac95c6acfb0b6c115567b869e082ab3cc23f071159de09281230ef1204e44b8812aceb03a405c880510fe12cc20e5673847a59c638c82ecacdf59743f5566d8a3259ae086813c895b1aec36484a6894b12b436084a48943128424886d6acd304e41cc886d103558d621983e7027658d41ff566783060512b32c2e92af1598e323822cacc303cca37565f8c8e08bab2ec81f029d596e01980ef0fd515163298545085559660758033008e04343fa88172ca5595e36186d5095159560c480f927c9594e0d8813aaca3043c0d5813aac9f0d8c0a3564d840e100ab25c7910c8559260358067096610740a99647912e20a2b22c51907ce0ffa8afc04b008e457ab21c7170fb90c263fb885f061159060428594ac7f042427a563d829e0044115563b889a10b2b1cc6bb0d9212a2b1bd6370af215bc5f3563797e215945ff55798df255e2b1ac87d103958ce0c58594ac63022404084f2ac5f1b749e3562d88721fe29d5c7ad02c64eac2af476d8f561c641208660891b123424d86d6871f094401b804702d650821c3c38f0eda0e1ab15c173021a58a62968150876f049c04d83b70351589e0938778ac4b043409d5623866a1de20fcc1f904455886133802926e60dacb0fc633044558762a28592ac3704e400580b6ac33181c2cb56178a4e163ab0ac11b0289584e31a840eac23124c205560f821e06bc09d560d8136031ab05c20f2c1308bc3ff8836ac0f20fc40d5605903e0542b01c08f01a602e4b00d461101557fe30384ecabfb0fa420555fb868200baafcc73d09e55766aec880cabef18c4207438d8eea1da41c655f58fa64bc697883aeabe70274af8c103018d57be1318222a78f4f1c3e155ed84ca08829f2c04127c957ae31a8412abd3026499d55e79c9e15946fc55e58e1a31d2af1c79b0ade14baaf0c113029d577e07380e52375577604a80d2abb703cc0749092abb3208c0a75107806a00e401b9106a0fb00d401c907cabaf1eac33255d58e1a09ec8b755d388823f62ae8c1f1045d573e3fb868991061a22ae6c4ff09f237a2ae5d1bf24b6177c92a55c9ab92339c3c78e06ab931e043c18cb4ab8f529c2ad54fd8f1253f2ae2c7770ab5570e14086d6ab83238449855bf83e2082aadec2af044156ee020803b094d14e620a8538ab731f0419e9306865f061c0a54201865e08041ab55b78aca04dcadac4f90a4156ce07f80ccab63205c41055af8e1a1f4aad6c86106a956ae09b8354ab53130c6b748d58aca23549dc55a78efa1f1aad2c77b0f8d568e3c392f6ab431b94ab8559f8512501aacec461090d566e09b8522ab3350844608582ab2f15bc2b28e02ab2b09041c848a3914602eaac9c6e90f9123562f288b111a9564668384c319ed563e03f8144ab1b04dc5da558b84121e34314550789f61e5ca835589aa9a1f1aac3c3c52a5956163c387c6ab071e644855581867e090aabfc5ed0b7d55f613f82c2aaf709fc178557984fe1b5aabbc3e107152f4e3748bd2aaeb1b8c3758c14aae713ec2cd557187fa18aaab7c78925bd55b637a956b8f2218eaab4c6b30b31559e04c802eaacb1c6c3ee55638ade1edaab0c7890f89557e2b48532aabb15a428e555b8ad2506aaacc6eb053d555e3c492e711b5555610e863c97a71bac5e9534f8e1e4d3a1dec28f0779554e1449514aaa31e243e3554f8d4e1f0aaa6c77d0f0e380aaa5c7fd1239508ea1181e0aa931fe44065547811202142cb53b989f24ee2aa2c6d50585550e27f84fb1bb1550607f84a6aa7f020c206553d8d5a1f42a9dd3870b3954e619b8370a9b353643ee55378982179aa76c4f929d954d610e86f70c8554ce3c392df270e4c92a98c277065a0ed2a97c4f90a3954b614183b8aa570cdc3bc55298f0e15943e39527923e17921a5c8ad11c2242c290834b0f6d5496221825928af515c26c55238f2e1df4a88552185065452a8fc09d2675547610982beaa3713eca83548388de520a0dac927105a06d2a8cc7870f3e1594a8bd50d0bc954561e19370aa270fb42055511a5ce166435486af2725543e3c7890aaa0f1e1ca6292e70b3224bca8353ffa7fe14caa86c8d711aa542e3f792db25c9542696d85992a0f1abc3e85505882a14baa81c667082a197aa80c7f711061a0aa7fc1f9043d53f609b852329f71f14457c8af124d53e607e82f0a9ef0fa421354f5a5be130ca5ad4b5124d53ce3c286e3297553963be879b29ae15a496e84151196539432f40d98516036417854f190f2) (q (ReplayFast.packedGroup 6 0x609e1339344b04b026c487582382365f8ab16c04b2c59608600c80210115607e00b801f011560769b9814486b30d941ac8778ac375184b0d581b80fe020c2cb5819808e508ab0bc04702ce1fac40f961702a1605e1f5840cb02b1154c09c53f084d604624e840aa9df012c1f394eea68f115c3009346b01f09b434f565182de594204ec09d013e1b5ac06c4550302150c2c7561388a6584ac05c2db01a15c2612d9708b01312cc069580785a60342c02c08101120324013840aaf7700d4bdd5803806a05cc22097bab003023c23f80baafff03dc99d57fd807603fc04548a3887603a423f808f11461362447c43307ce10741ff8879111d5fee21880831102591423c80c6aff3043c1a78138afef0a6405d57f5889a195ca5057f38c660ddabf8c7f72fdf21b41cc57ed909208babf5c0830102103c0168222afd305a40899473029d5f9e1288398afcb10b42178083004e037abf1c18702894cae041932aafc3091c0f8820eab6356c409d57df81fa11542a380df0eda10b2b98c0f12e615f7637884aa85c3028c17080deafb7078c9bd813aa9ef111ca7b533182124cc2becc2e30486009406f57d7807210f4a1057d5889e5842be9c09501a15f461b39738af9f14b477c57cd81424f52be5cf0f0bbe3c2abe4c5df1f155e8ebd18f82af8f039475957c58e463cb2b9bc5192e6d5f0e76181731e615e5e3388df4aedf059c6c2c10d029d335e30e8cd72ede0ff46c48cd98cd2361266bc6770cd6360c1fe8dfc99ab186c30e8cd519b219c466b5795af2a3f0421d8fd8a90b5e5ca428f50af83004410557bf8e7e1a62bdec17702de3b5abddd421103204eabb3d76703c13c1678281ad1d0d5ee601f803b05895ede0118144af4350843d897a0af6b03acbd9c091016d57be30d86212bdd5ec60c38596af5f05141b857adaf4e0dc2bd5c7750ed20e22bd4c7690eea5e9e1c597a582f604640a2576b838a0bd266fd76b19bd5e8e767834f1e855e86435839aaf3f4e140258f28af3b021410b814aaf373e742ef8fa0af331264063579784a6093479d5795888610fc7dc57939d9e06ac782413f827e1fd2bc8c0eb01e63a32b0dc8172c3504fe40b813eaf1f2d643358b56af1b12742085775aeea388c3388e20aeaf5d5c6ed578b9d0e06c47675789803e01bc063578786c65caabc2cfd90bbe3f82bc1c3a12e555e0604c80de86131c8c1844f539ea63dfc1248f649ea7095c1268f529297112c4a5577f9fae177c7ef577d9dae177c76a577b831a112c2cb4f1383563c4abbccf2703563c1a6a9cd5307fa3662a6fc74129bd5dde3918f78aeeb186c30e8e1f1c5219dc7134ba58c3618745d2577383760e2abb8c18302955dbe30d861d1c065db66fc86691bfd5d4e6b28d610cd6357ab9dc11b02912e96b9d97530ce219dc5d2576b8cd2338abb4c80901a15d9eb2e882eae57186c310972a9c9b3e343d88fdc9c97393472586771ca5393633586711c995d9601180c6aec71894793576182d20542bafc88710495d760789384aeb7012c0238eecaeb3008c0a34b7996f619ac5bc57578c3618746eb866b1ba95d563b487730c3a187c214855caea7186c30e8bad0cd62e9aba8cf332e9f3f542ef8fdcae9b186c310826704454f5e9eb8520ae973c9c28c8f30ae93186c30f840e9297187430f853f08550c261698308928f251c4a5808aae8f124cba2c44f08195d0e1308388ae8305f41c5545d8ed21dd4a2e5725807a5c92b9fc7690eea0e2ab9ecf511dba0d3c7c7573b8c3618745d48bb30cd22ebab9cc18502955cde30d861d2e6e2df2137c23704dd5cde5bd866916f15cd630d861d16662cc43348b2eae535ca459357339d2606c476c57318ff25c2aa69d4d306095cbe08184ecae5b06940d093d4ae57099411157299e423c641a78ec2ae4f3f247ef852d1de95c9608d809b27a95c8e232859cae43115c3a0971f821213cab8ec6ff0f2e1f4aaaac7912aa9506622694188ff71fec2c0571b8fee21b49a957198d761b0c1784893886e0f9c28c84210b06224c460486f8d0a234c437839cae2f0ddcb8497158dee18eab89c3c325c55c460c085470896164aa0cc26128315c3e1f4840eae1b20c440b8138ae1720cc0f3570983ea087ab83c10126755c1616d921aabc713fcaf15703867a1eac1c5570186860a341dc56ff8c86099c31d56fd8df20b12b45c77f2d155bee0808109094d55060839540adf31bc42708407094d5bde3a183e4ad0715e43cb96830bc95bd6027804d03b15bce0d396eda7c65bb2b78d3b10fa95bbe23785b90b655bb60d396ed280d4f8e3bb93e2addb1b54146828f12314ed69da8910adcf1e5cb7387d0962352d43e64af596265b145908b1f0f2e2c4438587d1125e1fbc3e686eb27ba2bd2a20c57928815bae48887b6aa231e7ca8856e9ab0a2c4ab73c70b1621544627f9510adcb13fcb6e490d8c2a2432b71c7e316395b16b6287df16395b869c3859eadbf1f8459056dd8f865b6e9c3938aadb31e6c2b796d78f865b56a7087b2ada719243d984150ac6155ab68c5d30fb95b363d19642a9d71c0430a867129d52396472891cad8b5b1459087e12d995b3e49288f10e495b3658c96cd09922c42b66cb192d322c4c36e87c3124e1fc42f08579163d4f8e2db847527c55b2e2838556ad7f5afc48e546f8ff251baa00d401034e) (ReplayFast.packedGroup 6 0x42c0a8881f2c9220bc8549247038a46cc2ef81e68aa3017c9198259249209448fc824b2436048c8a3806b00ce018c122810b005200ac7b58f6d0aa2046c08f962123061d7432a969505921eb434f842b0c4618bc31a923f247a0f9c0a78821104a21e440784012fa611e485482e73052412c161847f043e49040a080fd3041154602f923304b2492412891f9048a00a40158f6b1eda4434b09923d26c6088cb0f862311260d042a8975f0ef21eb4426575f80be3dac7b6876b26fd154602f923300520d0412c92490246451c0358023004200640158f6b1eda490cb26923f0746529c3d685510ab5593628c83e72c565d7c20148938056017c919825123f209649249613247a4434125921b0246451c03386450cae48fcbf492432c9a14b41ca8892afd300ac02f923304a247e412c92492c2648f4125921b0cae48fc1f38029048a4d8c32a86452c3e4434091914700c63dac7b6986d0b2616340c585dd236661bc3bc81292fd161be091914700c6049cbf4d18303565fa2c36c123228e01ac033810b0a4e61ae210889710520542be8c18b2ff94d8e015805f246609448fc82592492584c91e910d0496486c0919147068e0cec1b893630eba1d8c32b812b247e5934921884d0ac249142fe8638ad2b00a412183412d2959361f3806b00ce5934b3685190c4620644438402ac9b14b403580672cda146440a8819103a223444388c52c9a1602b86d70d03d15ab62ef924129bb112421346398b4e16fa02fc05f23f2091c129921b249218e432b844d29ba5ab43f1977aad5b3db47b5805f23f2091c90d837f0682008c0148019004200ac12992490c72195c1d194a70ef25064318923d0c46042c091914700ce149cbe881508c73017c8fc824724360dfc12992490246008c0108019005218e40c6845930aa529c2b085f30b2d18e691f863924855936035824507ce107421083ff0c8a130c34f8457248118e60858123228e019c2968151104221e440b946100be47e4123921b06fe094c92483412d5a61ac91e83e70c7201ac033966d0a325932c35c06300563dac7b68453081e102c318847926e61de488681292306491424e904b30d306bcc1a56ad80be47e4123921b06fe094c9248123228e019c0158f6b1eda0d1cb56879106ce4434b36923d30c7114c207405f8246451c033810b0056017c3d5837f0f5a486c126924930aa490c1d1923f0a5a0544410881710f2618c1a38363221a59b4c33d6132479618e03582450052088c3118635247a0f9c20185190c735ce488643a3889a10aa02fc3410246451c0338245021600a47b58f6d0746017c1ac87790446188c31c923d30c6149c0a8882110f2619c923806b0a7e48fc1f3840108f217cc2e29244b0cf3db47b587792fa35f44921586587c246cac31cf6d1ed60d041d1805f0ef20d64091914700ce042c4269243029e00a412282230c7248f431197d1a48a208443c812300d65f44886812b0a32101423c85c30b4e491a426c58d0bfa491202fc123228e019c122810b00521d8c08f850b025244348c1814f1042205c02f9243109a617c1a381390b1a06ac8d985ff2489617e10f9715044521360c684510b25017e0338123228e042c0a78821102e008c02f83472cda04e491e81ab23666184922405f80ce048c8a3810b029e207c417882128c2018c12280230052087c11182930dee18ec922805f236606ac0f197b50bbe412c9208499089e213202fd86100be617ac30c1af30bf616c825585da0964914c2dc0ff30b3127406343a38682048c8a3806b00ce0914085802300523dac7b69621221a0e8c11186230c6618d43bc923d0a1604a48c1814f1042205c43c985524861464b28960f080a46ccc28d851209561560c6985687473dac7b69621221a00ac1a383590746142cb09923d30aa490cc2bc4590b256156091914700ce00acb368815103e58ac91f88a3889a109a091c2451ed63db4091923306fa0e0490d824d048e4924c2291f88247048c7b58f6d0496094412c921b23f249241c288a2b0a7008400c844f28b5614623c984d81fe031ac25c1ab2365228ebf996768247091408c984b06da00a409183710f220884149802b30a24924b09923d24660d1c88681212306019c031810b02ae228c8d981ab26f704e49bd81e09147092c90d9419247e0914c2680210032022c35197fd01f2041c38f904b2152490425988a2b0976144924984b048a3dac7b6837d0f56486cc22824723f1612ec25924930a3093412c984fa4360df4919584b868e0464886806b00ce091408580231ed63db4c2796770f22612c34f584f8232048c3ae838106e1613603580670216008cc25c083089a115c22c8453247e4904921923d0a3204f440c88872c8a612623c847f308f031c8255845824a00a4b3b83592c3d21360b9802b3086042c09d881710622064403881500c607a440480631ed217742ef9241308a492412984ed2e5e03f482590a9011e02dc05c80d301a21bb422f870f04e623d442658458e7a13aac21c5193083102c91e583f87d2111c205583d892e13b2c1dc4510b1d60e6077847f017160de3d89832b06b024405c583387c248caa39c16928e60542c18c26d011556c643688269b0b059cad88d84b05f023c07180d2a83f0784a0f839cb05b20c40f4582ba366079c417881f1b0960a604c80f7018d)))) (q (q (ReplayFast.packedGroup 6 0x22c07082972f7610ccb88923e852f04848c18091003211640108181011601a40b78171236648ccc3c987101f2615492090a90a4e151c91f83e72ce908468868f6b1eda08440b3817302e2451c921923330f659da108d04b0126048c886810b00420064015813b052e038407580ef01c646cc92090a908ae61e4045924302fa145491f8211069914568a38815103e58aa1a6c021003200ac21381c52cfd0a5e82580930246042c88686550aa247e402f802b2f7610c414b8479069a10f4c20434da21a15448fc81232096024c14b84790caa042c02f97bb086200ac9219841086661bc91f42978caa042c02f97bb086204ec40d886d1032201c010801900563dac7b680b90122023c8c190a9024204a409391470ef20a5c9218545247e10d492080fd01160634919829d869e5f9a14bc10b00be5eec218813b00565d7c91f82118ca610a2049c655024615448fc910d006a017c085802100563da47b58f6d0422490c0b985190a36145491e924508a6103c205863108f2124c92080ef088250843fa87f925a62064a3088a5053a0a5c09c80b9069e0d34048808f012648cc8c190a90252049cb2a877923661e542ef875b09ba1c0426b4655808e619c8a34211824615448fc910d042249122a4d6770a92164a108c4590422451c0c093468423059c22c80350216612c8d980eb0caa04e41a79233031a084232ac04708b2017c0158819284261bc91f8433086a48f4b0892408423165c2f59246824715448fc910d042204cc09b982b308a412c0d79183248a04840948127228e048c32a9243309717fc0c585968cab048c023803500be00ac7b58f6d0a32610c91e8493081e4904311863101de11043bc94210fea209441c97e1243619543d6962b074648fac22c023004203fc06397d12486146491e9833893a4912be8c4592fa160ae099803500be042c011802b236606ac0d89183209649140908c97228e011c09182c72486604491e884d248210eca108835104a5d84293858d2be317740f3484d82061264af9890e858f1464c21849d247908468868023109a224c8a38211236606ac0d89183209649141639243192e60ac220843d248248f424995f0b057059c02397db806a58d602f91e5821659ba64bc0e101e6583424c9240858f46cc0b3803500be008c0159811247a61bc91f8c97018e01fc1634c97886611e424c94ef01e64902163c1673042165c07085dd30550846886884d1126451c2a891f9248a0844c1082c72c6a490a163c107248203840b38047006a017c08584412842206409e834f306508468868551109a224c8a391e5209649140b3804723f200d402f810b03160624921923306da0d3c09e8819107a0b1c10895bf0c46486cbaf9419247d0b1e02f80af016a5084beb8441247a49042498603192e15f464c42bd857a1b0c16351e582ce47e402f810b00460084bfe80ff2676062c0c4890f0526490c919834f027a205440c881f107a56fc90d91e50cae58ac91f4893804204848c181ab035e46cc825817d2ff921360418431089a115c22c8453247e4904921923d02e6048c8a38121109a612c8c1412388b2490c0b9844d247e10c408596210245213601a805f004604848c181af2096070406390a908f262022a8d10d006a017c01180210aa2451c0909183109a5f6c8d9817d308a61fc44981af20964914bfe80ff0382031c24c9861089a42a423c9241247a48fcc40c0e929dd61fe0be802b2c2648f428c9243248a1164b1ac5ff0b2d224e8868551228e6114c3397db236605f4426805f0216008c010801911265eec91e80e101164d1422b923f248258d40778479308d61167b58f6d02e605c49219233308a61ee2a49854b0cf00ac0258049247e486c0b0844d0cae10aabedc02b30ce15448a38021003261fcbed924108ae055e0ab808aafb715448a3812123064434bed924303021164c3d57db81e606ac0b7810b0a32177cbed587fa21a15448a38121230606ac0b7884d00be042c015808300fe0384c3d92430a325eec025987da47e491c2a98426b0f715448a393478b26150c923484d8aa2451c0158431109a48fc449923d087a490c2a384268aa300ac2a8923f112648f49a3843d0876490c9209815b02a491ab29c08f03620194a30881701720fe4b2958798316041cc1053478aa248fcc379346b0e70d1c1cc586f889a604e0159813248d4d1e2a8923f112648f4886924330de61cc3118519089a059c085802b268e10144409877903e61d6213852702a14d1e0118479018e412c23f9245268e4902c39c167008e00d402f810b01c259bac38c07f2ffa041c825847f248161be449923d221a059c085802904460d1cb36986dacba2052bfdc0ef24815fa60b3810b00520f9c28c975f2cda0d1c111862308065884440575f82162054b10c81f2c5115462a8884d8866224c91e4551a21a059c01a85512486224c91e96211099592624c9244ac430f9c22c804700be042c01080190a4e0544c358821104a191443c942101c2022c0c5858b23661a7c07580f30c46412c920840108f25cba9b1d6470841224e01596128aa300a401598672c56208440b81672c9a59b431183470445048e0b3804700be008c22b8453248248f4b2d97fb2095017e091914700be48cc12c92490aa2113491f8459248614b4229923d07ce115c920806700c6) (q (ReplayFast.packedGroup 6 0x2e4402962d30f9055e886845b0242460c8d981ab117a024c924865524861114108803500be042c0158157209602444ad844f02b21fd4bdd946109ea610a0acc021003200ac0258045247e42a407e842702b2022a4adc8bd0126492432a9243088a0844886805f021648f428c895b2f75055e886845b0242460c8d981ab117a024c924865524861114108805f0216008400c810323ca48f428c97bb009648fc2248156a3cb040c8f248c5839a491a45ec45b248e1d6e0e690a901ca070c8d94583838242a222dc0932492195492184450422443402f810b0056451c023845b0b0648f428c97bb117a149c2969247247e1a2621384492bfe49022c1c45b228e024c924865524860844886810b0d12160c8d9875b117b04ec40a881f12011d6e22288c50d12011c45e875a918b1a24023803500be042c227924101e6530245ed245088a00d402f802b30860b1c23c84932096490407585df2cb658b4a10888d100a229446080b909ba1614007867108411d6e92284450d12011c02f810b005648fc223983f058e124c82588c524811a2601585270a5a48fc22384268b07008cc2e875b247e111c22d9147008e024c924865524861114108910d006a017c085802b0b0648cc0c4982101c203e43fa97bb215251843444583a47e111c222805f021600ac3d88583308622f49208493248922f602388c48b0704ec45e85828eb7116c8a380470126492432a9243088a0844886805f0216008c015875b2c56208440f881702764914c2c904b2cb6490422784933085479601196589187169c2de475b888a00d402f810b0056020c07080ff01f258b4bdd904b21522014344d843011e13d623c80b888b7451c02380932492195492184450422443401a805f02161d6c91f852d08b646cc344923d09ea0384a6046898caa490c0499249088a4434bf491f90c4a593227ac0932492195492184450422443402f802b23ca4904c29844f031248cc3d892450c06124cc2184f5081a160c38f86230d12230ab2cc497018d479601191e52cab412cb22d8592489479604992490caa490c02384450422017c08588c5ac0a596a22dd2492486111401181b12c2e2314825924508b6020cc2c475ba28e008c3ad80830892111c920923d3092491c8f295ff81e61e548d951e58caa490c8868519008e024c9248445042200d402f802928421fd440c88792cda101620283470c46189411191f88f2b03a40e290a88eb7451c0238093249219549218445042244343ad8527118a1e548d94c978f5a571a462c03500be008c01581ab0362585c8c1904b248a490464b82c70bbe1fea3cac75b0a4e451c02380932492195492184450422443401a805f0216008400c8151104e2094414886d28422314070808b031248cc3d88583026e0e7a3adc02b084d195632a923f0896604a32ac21101264924886803500be1d6c92084550caa451c0c0982101c258b44198795301a491a32ac023221a19548d9875b2482585c22a82110126492402f810b004200640148f6b1eda591407080eb01ca022c825814f2152063441388212466212440b8139068e0d3c8fc821f05525e0416495ff05d24792affc455091a57fab22d10d0126492421c804b04225f6ab0bc1b120964914b08c1032f31479690d864704611d6e32a91b30eb606048f291468eb7443401a804b0126492421c805f042219548d980f30fea21e4a1088190216008c014875b3042114491e83e730921004311862523ca47e48a3822302420d1c8c181ab02714796025805f0126492421c8211221a00d407991e4abe3042c0a7475b80be024c9248211221a00d432a91b301e658b441980832be21d6aa38c1ab03c51e562ee865523660844886889303d11d6e3ad914702c2163a3adc093249210e48868655236603cc01a805f0216585a32ac21101264924886803500be0d349208551247e194e92381bf038a460c85480e9012a12ccb16880d01a51546923844b031614fc2fa858e8a3706bc04880ef28e260e2091c121230600d402f8123038242a4074962d101a57721a6c45530f108468868171246605bcc3241238966491c0e690a8812744340108093024605bc0b991b32fa2490a091c0930caa048c2a891f9221a00d402f80210032084492184592fa246cc1a6808b0b26038407b81030a4e42a4920851b1202451c0908547230648fc04a84352a92602228dc81f105e078c2ee8596869b06040c6914724660d3c0858297b0da04e2108c0930246443402f810b0056084409d881510321ffc443829708f260cc91e843d2c8a10141ff923f0c46004c22694190d3e486c322822e852f44340918655012600ac108976500be042c070810330064902108c519247a491422998108127443409186552096024c1088297248605cc3ad810b02761d7402f802b0a36194c1a697bb086e1456213923e869b608492180eb01c646cc854817d069a145491f475b80be042c21884572ff65eea329c5272096024c091810b221a084414b924302e604ec40a881f0a3660840ac8151228d146e08581730276206432a805f00560384c0197d7248248f431886a309ce103214bc65500be042c010801900561164afb923d052e451c0b3851b0116164c07097bb086648fc29f92468a37059c02f818b30de46cc91f84332cb10a5e22c865500be042c01080190302) (ReplayFast.packedGroup 6 0x4740b3910d02d648cc09e91b302ae0556085815482af024c136924904ca47e412f921b011200ac413883f02ae48f431297e1068e5dc20abd7710816103c1b3811f8dea18f208ec0470126020402f810b004600ac0ac910d023a047c0ab81e502a2209440f94212cb600dc825933b2f3a47e20f2c02b02b2443408e811f02ae024c040805f0216008c07780e9209642a499d9829052611e40a88827104220fc43c81e52436096c13091f924924914c2c923d0c4a1004009820c83cb042c07490a901de412c0a888271092024c04080232676022402f802b2f020b2413f8231121e191413384290b05056609e91b302b2011c0f28825006a017c27a9421247a024c044802b088610d4924923f08521a3cc3141e58216054209ec04700be042c0158169027a460c09481270236443401a81e5248203cc0ab94c083cb04f48c1811b221a05a408580232c2e5d8441088170276154404980850112146492192450bf6165a09ec169008e042cbb08825103e20bc09e8405248207942a245518aa248f20f2c0eb209605a42c381e48ca707c411545878bba024c04080892c9213b22c1d23f0c8e49222a2c4052482011c0b4810b2ec2209409e80930112017c01594730bba154491e8039284210cc21f923f249210a43499630880b011c0b4810b2ec2209409e882128c2024c044805f005603cc92284f5247a60448258405081513d601c843b284104f6049808100be008c01581ab035a44348259245023a047cb2280c7247a126401c924101e6055ca10409380be042c01580930232451c023813d236605a427a92410b0e42a407285832486194c081904b0066195491f86892ec22094a1084330a8a48f2344c527248e17c4995465589ea49042c19243005660522c1c655027a46cc2c390a901ca13d492080930232451c0b4804700be042c0158583247e4914bea923d2fae2094c3a4583827a46cc2c390a901ca024c08c914702d2011c02f810b2c522094beb85832479195609e91b30b0e42a407284f52482024c08c914702d2011c02f810b08921154227923f248648f4b1497d71049161e27a924101fa161c82596493051161e04984f52482194c9218583247a04648a3813d236605a408d9183008e017c085802b01d606b42c381e32fae20940a896290a4e5ab491f4653804200640c384550115161e2c1923d0072024c08c9147027a46cc0b4804700be20cc41a87f92fae10c492181873041160e27a92410aa300ac2a2d7d5248913d609e91b3012604648a3811f023a017c08580230056055c108904b09ea00e491e854501ee59122a2c093027a46cc0798119228e05a408d9183021642a42a2923f2bb20d322a2c4f5007248f40158447081613d401c923d0216017c0498119228e04f48d9802b023a047c0ab82113066412a27ac02b0126047408f8157027a46cc0798119228e05a4023963488b7112c045434d812a60220abc431088610d49248157247d084601980f302d2011cb3741579ed63db421d8441247a0d34921413d8126047c08e802100563dac7b6818302ae490409e98212ffa412c10884430876110421a9249247a490c91f834dabee15143bc42118236460c08c914701f242a4048803301c2011c02f8211247e602440692450ff205b492185ff2f61084608c91470066011c02f810b00561544921816d30ee1faa09ec13d2486112c91f8451247a00e422c924902ae49040498119228e0f84919816b00be194a09ec43102ae49040498119228e011c02f810b005605b409e923f088e48f401c82110a4e491c344966e842300e408c914702da011c02f810b02a220940ac9420827b024c0ab9241042248f408c91470a5a05b42188083008e017c011813d2cb65952108c119228e05b4218810b2c4200e408c914702da011c02f87eb02b31e5492341578126060c08c914700be008400c834d020e490c045816d08ae1124924923f0a5a04f44329771068e60dc1cf83a1246504f60498119228e042cb02409380be042c01180210032443401a80932492084432a9243088a116c0909183117a055c0be813d2482041cc29808b247a112428c923f009653bcbdd8479035e611a09ec45b02ae05f432a9243221a04f428c923d02b2012c022923f2152111c07c982082b3008c886845b0242460c0ab8655248604f428c923d248a618445e809324921114108803500be00ac3fa946102b2020c07f98432096101623c983482b34434011845b0242460c0ab8655248604f428c923d248a08440499249088a017c45e80350fd620240be80210032022cc2c8447209648fc04898090b0504f60ab88bd08b604848c180932492195492184450422443401a805f0216008c0148159112606bc041904b248a61340e0985908f242a491e804528421fd440c8879080a04f20acc45b02ae05f445e80932492195492184450422443402f810b0046008400c97bb0276012c02280030012206491f90a9100e221c07c808b088e48f4c1c985107fd055e45e845b0242460c04992490caa490c2228211221a017c08591b30356055c92085df02b248f428c85872f761ec4024984e82b304848c181ab088a017c08581592f76012c91f92470aa653da0acc5df0242460c0d58445006a017c0ac8447247e0b1e025946e82b349140909183035600d402f802b30860b1c23c904b0122))) (q (ReplayFast.packedGroup 6 0x18348f5589f8356463ac4ed73b31375e940e95899835e148ac4bc7a11215625611483930711198638b87a30cc1624e2b48520ad571e04b55588588c26212c48c287047a07f2c47c03f00760af2c45c71b2599592eb25988b0c7962361f6988aaabf1e6caaf588b88a6102a9a5c6f12695622605a86ed0541621e22f8486b10b4e8cc3f5883a23e416c0d891cca82b1bb435c447787d611da1e3c1852c290efe1418337078e0efa2d0c4fb0b41500e3809414893f501c3659402891f123c24f86d6b0ff13ecc3f5881a31e47240d69054ad1b1b6cb46587f88c2167ac3ec09d018d61ee08080ccb0f30fac20858778e061c9ac3ac215005d61c603688a909ad61be3cd85690f6d61b68df91130356461ac33c053084a00bac32c33d27665264c30c25f0485617638d9402b0a31b242db584f8206160ac25c41b257159c61209670ab2b1eacaca58498ce23982c23c4fb0b3d611616198292af51446027804d03ad0fce1f98510ab1b563467256ffadfe1a8431d53f5a7ea090ac21d2f30d964b32c20c02b023d60de042825f028a0dca2a8c7810aa15bb60d385cb2dd960ce32196ff043d60ae3cb879f1bb55ebe04d80caad230cdcb48811b261a57b41b85691866e5a44110808504ca5ebac0ac26d089a1a8aa8ec2812a39604e12087ab0eda0e2433383930f695a5e38c82ed2d2e1982c08c6670e4d4dc61449370b01b0a1c11d81fcb0132dfc6b280b517e1600e37187850c5116c62d885b30a1e11d401758018a1a11cc2d7553b88de4f0a272c4612a764e3a26fc4e509bd5ffe13686a2affb345c5be81971bc950f638c876d0482199ca1e57fb8a0e240abfcc27f0de61b5abfbd2d111461db2b5bc5072d6d533e23094ceafd31c0c3868e04afcf09cc17d92f929365f864298928a87f5584a1f90ecaf2f19dcbcb57db82d26062b29c16f2ca553be21994eeacd305c4b3454d78f36535aa54c7c1295152b602994acafb301fcb0a5605888a5812a97c7872a5d51ce0899472af6b05a4bf35695a7e65a52b26c4372c9914563cb85148423044c108547182d251c2b51c70b2d45511e3c59446923700d448d491784b6245a0bec04f02f9256e1d0895aaf3b05c4bfc449b8932126a1a6c0e906995e6607697f6ac5305b4b14578181d26002bb4c0fb2fb1580e0719602acc70934b31567b84a259eab0ec4592c39590e3d19642ac431134b10561784ce585ab0fc2672c3d5d7e2f8980cab7f091cadf56f988da5be2b45c6db2d155c3e0d697b4ac9f0614b27490d8e0e2432adec2632b79577e07495deabb703d4aed4bd38dba2f4aabac6dd2ae924060b3890091f31e7447c485781ce0c34bb48856961f2bd458756c181325ffab5dc1832c290b8607d82e0ad5b111cb87567f81ee5e02b3ac4512e9154d63c89534a6cb1124a504651888e194291ec03f26c90cee19d923cacdb08a41c4557d862655f2b2fc87712521f1ab2dd83f0cbd596636e8def2cb21f7c6f956598d4a37c43cb877d27621f4210ec33507420872b21c5d92c85514622c8596a84f4b44120942684d309a4a28565584c6087a08fc40b023e103ab24c44101ea1faab22c103019958d6023816d0ff155ae10f956b044158ae0f8820c81ab03ec06f82e12961003e00780d4ac4f0a2c17494b0ac4b0144b6056218cae10a2af5c4532bd5585e31a8222ac0b09640bc87f8abff1bcc3a255f780120ffaaecc1010b0554ae08184992c1953ae35d86cb057d516e42e8834a6fb125cc1f534781fa037a091c10302454cc61359330a48302a405386d6a47f040cb2c523d867200ba91dc3e92fa9486e07e84eca3cb1ba4230848082fb05f4a2d51b38f8254aa8c1c45f09013db62bc87b70ea214726c2d3c50e51256e19a96ba85e7112421442eb85e61b2c17548c58c2a1bf447a48c18ba217646d048bd926e1f5a449c7892725126e3df849b013650bc04e44f589ea128a426c92511c618aa403c61f0c36021c20747958a0e174c2d7475b87424dba344c71f0fc919561f187448b0f03fc2c1c09b267515463d0856929d515263e787e48a8b1b74ab045158efa4e4a27ac6f926761292202c7110cbd08c62da81bf0b5d07962ea937c82b304346c241558f3615bc3be94ea823b059cb124093a84223042c2405f823a451c0b0802b0126022402f85148247125c064405f823a451c0498085011200ac7b58f6d00be10dc2198439248648f492495f70a91017e0aa811d228e046488681212306024c01181592436096c130924900be06ac0d791b3248a412c42681232481017e923811d228e0464886803500be012c0aa809302b2486c12d91f904be48cc09091832ff220643ad942082b30564854811d118a451a0acc11d228e056407291b30386491a0acc11d228e04848c180950096055408c910d006a017c3fc880d301648ea0aac11d228e04648868093010a02240b993472485047608e85270126022404281552486491c2f9858e82af0d0409541298252589a0aac11d0a4e024c044802b0a5a145209ec08f02ad047608e81552465047608e924302da042c0a8882710da0474921816d0126021402f8399073a0d1c3d8924904ce47e41a7814b2219047609e91b3023a1824aa3809282af038c05c41558126097c90d826523f207c413692490112017c0158155104e2124117965f0c8a10a491f411da482) (q (ReplayFast.packedGroup 6 0x611a460d4bf2ae516862d088c131d2175c4604e15a5d65c041214ccfa7ba0cf41e183a10eb60e24bd298c899730cf4a0048c18b420cf466785bf1182610cb668e149183347c9ee87df0b1a1e0465c86dd0f86248c48e940b118265cc27c85690f36330c7ed834a9c2b1e9c3ef878107ae1f1c1c4838b04520534aad4d1f8f4e0f0c3ad92e30392610a667c5a1067a1764c218ccd87ae4eca65cce35199e36dc60692ed270e4be22d0c5a10f02385465c8c8f168604dc3ef87c71a6a249449188e9115a238466698931a3d33363d38d030e02174cb668d330f32639433898db045219243d98393071210542b1936c99731684c9887810f4e168470a997f0fbe661c3e3892311c222b449288e932b264dc37d8e19199a6394338933f2c5e32e463482d1328533363c08ccd1c2e04dcc494e19999e3864729832d312d6566cac85a0b30f1e045cf8b67170a1b742a887c5173a248c38b9982b2ff16843d385070ba6657ccbf8163330b156cbbd8560b2ff65fccc0c163070d65feb6687a727660cfc1c182432a8e156acbac27b076938562d099750f4e1e043ef87c70eb65e94c9883350f4e0e841c482291246238449288e932b2655470a8e4b267d65563c8995506e5656638d9936b2670954b8d59318e2e64da2d0c7810f8e2474a059931330a1e043d387df0f8e2474a05892332b2168438b99831c122e146dac1972ae516863d387df330a65643c087c7123a502c49288e9124665fc27d88e10f0236d4cc085a1045264ccac1839306560e22cacd64332b165ae138943cb2b31e043e3891d2816249447489230f4e17640b18db5045265642af4db58f0265ac27d85a131ca560c1968cce8b432e742d08db4b30b1e043d387df0f8e0cd41d0875b32ea0e240a6822912462474a05955b0e2e5b34cc188c0aab7248c45a892511d2556ccb559838f3615a427c88b511c214bca81933eb2e713ec3c09972b30336dc70c8e5308ca106ca6b597f8f0234ac71a8e091c66330c36e84f90f361854cbec32d2a965582cbdc27f062259c2cbcd40b25d965de491938eb2eb1e9c0b1875ab2e7230497685990ad21e6c65086b3069564ce3c0986f31b6385aaadd55b31ca64cc70b555b9ca638643cc955ab2b31ddc9d59959070d65c612e9768b2df0974194596daaea1f0acb5ce3531ca38cacb4c7ad0a0e058c2ea855aabf70cfcafd55718dca55c2ca4c6d508e611d4bdc802ea6ef17549bb564bb0ea592a70acda11c2e652470a59678ac2112ca5059658a0e174c2db5963af4a1572cb0c03f007a0dd2cafc71b2da31e94b68595d8e264b32ab8c39307fa1e0444588ad2ae24d9c0ff87b106da04b4292595b8a0e17543d6816327664e5ccacd77b0ab5655e06597af051e4f4ab2dc7112cb5655610d82150485596e345965b0c75654e19983310fce20dc105589987fa6262ca8c27f0de60c4cc22594f834e567aab4c90b27ce55a2c6ad42f31aa16d2ca6c7ab11cd652e12d824298a31c3462859498f321c1cca4534d8f7e1c549a659498cd6192aca3c1d703a6651605080de98a31c2c6285943acbe43b2ca0c715281d541e69595071a715fe638a97f8b27f11442cb593d8b2e14262ad85590a1210a2c62c61508ca6312c9dc7bd0e364d32c9cd4bb25d964de2eb92ccb26b1a2c3a259338ad21e6ca0d59319a564bb468148c19c124bb446058d58a1a143cc6a86d6b2570534c95592f8bb24b32c96c22931c964ae1c9936e852f04340b38296b15b4904c5659298e2e197ac93c7a50e3664962ec87dcb0eb010401f8642ac9761d4b25544789f6511ac91c1630bb2075ac49c4f93125648627c955eb23f11bc2545185835646123f6c7ed045564760b0850b02555aa69b383fd2d51646e345876cab071854ac158ff8ad24cfcc7f851cb23319ac6c347af915a1e1c309936707fa242c3d7851c90c7218c49459178ed20cf49e981a328d2067c9ea54a98f5a52a2c8ac09d0195626648e940b30fe13ec49188ad124a2264c4c959cb2271b343bc5911834e630ac87c5b93151643663e82411c85625e3c384f9312d642e260860ead2f23943e2423d847a5a5ac84d23d06e5641e0d7903cb20b0ff48c15903826e27cac80c1a727a563fe33383f70c7563f622f86b8b1f71c3c35c45a1832e1682c7cc7b30a265a2ac7bc1ab0a4163d602880530cc963ce36a82c0b1e3638c4e148478456211c41258ef8112090ac76c461090963ae0c7942cb1d3069c24f58e783ea090ac72c6fd0ce21e6432558e38dee18fac70c45f0971135626a80eb0e521abc24258dfa8ca078ac6ecd3b2ada3242452c8a5110a1002c6dc6710f321ed2c6cc6f50c7d127e19e849eb12f1854c4b5373a6e605223f6c8490fd9603619f980cb1af11fc39458d585160a1c01758d3898a460ac68c6af0b3d633e3738626b19b1e64324541783aa074c06d9416b197185438386b8b193245c1b658c78a0e1de2c62c70711e9630e2e596eeb183173ca0258bf8656063c1da533f8f024cfac37c78130dd557627c955cb17b1c04c5358bb8d6e0ed2c5cc3fd2d1562de04d81a8b16b09041c458b3b0aa183ac0ac76d302a4b4299fc79b267d62c6b428728b15f03cca3958ad825206a2c55c5cb300162a62e596ef30024c9ac53c4c50e49629638086770db60ff4262968b11bf237c39258a3a4d25ce488f58a18c0e) (ReplayFast.packedGroup 6 0x394a3894652fa54d560c19354b4071cc404e5a018ade53d2cffc101094967f627f938ab3f7600ccfcd477271d67de0cb9722b283118435c440788da101ac9ac7c13281628630098a0a6971efc9a5568f8dde64d2ad0c3c92d1d1e2e3c595a097231e745c859178d9e645a9b3c78b26cd562e373958aacdf0124b37434b8f060d2acfac0810d4567ceca380fb03ad43de87b91eeb3e3115427659298f4664a2cf7c8cb11a2242c43b86b5076967b62e4948289ab03c426a59eb8c3a1c443a2809d06425c1acf4d3e7286d679e02580470a696736ce6938eb3cb19dcce859e387fa675acf0c68b0c7d677e1fe89251132675aceec3210e8a5cbc16159db80fe13b2ce6c66b33996766bd780cb08ea4f42cebc4c3230567566e194f51b01674e7308c1d2aaa3382ce8c70109921c92ce7c67717556736a70939cb39721f440e8138b3931f0c96f86dd1b15671e13d83aea8071b7ca0159c59bbe15bc6e859c387d21032ce0c4c10e8966fe2648728b37b134436f8728b3771bfc39259b98e165052c9ac71132692d5e37486e316ad66dea8685e0a8b7516c0f058fd8dd263f2cdac70d04f61ae2b64c77f2d9166ce0789422b3631c2cb41584584fe6112372c77f0dca18a2cd4c4c3335166be2b785e0b35366a498c59ad84fe1c5418982ecb35719c448659a9835a179a48ac09d1229669e26485e085631c2c65242a5854a0ac436b59a58d221ea438884230cbd642e3d987250ac6642a204c6f527be102401759a3882a14d2cd0d8b90cee4cfc6b944098812128ac7fc78131fd667e13982fb31116676377964b8f22592ac7cc8e10f02184cc7c890ab33720e41055999a75e4e3accbc871075d66563338662b3231b743c087c33322249449188e311c263e2332d8670cc9624e3c09892b32701fc194440789c2101c25159918c26552c9c74db78dfe1c2c6db598f809e01340e755adab5a248a628cc510fa15a3e188968eaa07117c3929503096d66369d79300847b0a1c11e598b84f62c0ab47c27f2d1d63e63c0867731f16626b9d8149068a0eeacc3c277282b117ca0a54c78f02531a9f1c1a70baa4f8ca00597f8bae5bcacb9d4a730ce1574a28865eaab7058c3d687630eca556acadc70d09e350ec27893ceb2b31bfc9e75943a48206a2ab4c7d1126255a44975931832e166ac7fc4f931fd63ee04d984cb1470cb41ab58438dfe5da63cb87d0ade3529c2ae56918e221eaccc155f5879a1c3413d95f4accb141cadc555f85f61c9aaadd985276554e6453886aaa0f09dc35c54639216232c2cc525b8daa0bc265cd23d070d328606782f4973b0cd41d083888f2b5b44364879496330a2c17a4b038e1e117c47a4af588ca63ea2d0d46302a5005600a8834860f1b2c161412f860e1e0409785a1163234e465084f90ad22bd43e38923123a22b496d852126022e7257ac33d27ba653c5818c8f15e9328619e93dd329e2fdc6348c8f8dd61c3428a4b19825e1e0492d84f90ad232e4a838b191686323caa881371fb52c663c083cd0f8e15a427c87811246247445688e125b64cfc98086670a422c645cec13719412c665968b19065a1db4c4b8b9caa0f496c09787810f8e0d1c2b484f90f2e1e0449188ad116a2384c37933f04b214840b8839910ca207cbb78532a86b1bbc31d4e399c72554292dc5a1025e1e043e3891d25b6496a9b6c6f305814cce3bb95fb08e616da92dc79725fe3682893c70b0dd614527edc923115a148271cc34b124536ee19083e49a73548419e8ccf07860e84aa995150eba1eacb8083bb2d221b0c1b893f52f4a0e1a65cc12f0f2e1e04b7845a1860e32e42d04d2b8e1a1f422bdc7810af60e5c3db45a1860e394c2d04a9586220b022d0c7bf272e1754cb4816332b6014cbbd844b070e1dd419f83410b2e021403c932103d6074c0d295fb30ce11ccc0082430b8a5da4b3283cb07c904be2d08781025e34e49ee8c111746568c49188ad11c22a5470e84f90ad261bc2908393025a04dc66983c31987333c3ae9538952b0c1c2d0812f197234e2097c5a10f022a5470e84f90ad22e8c3e38923115a22d4470852130de4cfc09b8133025e09641cc8865103e053caaf4a958b422ad418387810f5a2e8c3e389251246247447488ad26464e5c2ea996902c610542b1977b08964dbc1c583870b2e334c195833f068208a40f5813703a614840c781a50ea20ed4c3386b10c9e395a1aac6f305850c1e18385a106aa16fc54a84fb2a4616343c08e1d27ba15a43cd8c111fb6568c491929106960f0c6694a958b1a1e0471c8e0927ba1e5c27c856918063f6cad1892325220d2c1e18cc286ab0c1c2d085bf06aa13eca918a9497231c143274a9787765cec88f4a95a7ba3044ad1891d28164bb46dd43558f5a0cf45c88ccf198604dc9d9839307ae628a183c30706aa1e5ca8d85bf0b1a1e0454a8a971c1213e42b487c725223f6c49183d707b20f6c45688e1069634ac93c43558b42541c3c083551c7134ae99f925b23d6147412c80f102ea10fcb8d48c184ee1baca1a43078b42541c18384fb0b421e04a9183559182065c5d143078b42394c0b185bf0a4e1e046958e3919862e441969551026e248c430835507260e5c1ca93b30682052489390d3223e0f340a987e507960f64413871f0526444c42f83069ca70cd470cc3a12765385e9f387ef2666))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec3b187c5124a2474478932307660f346fd87df33da64dc6fb8deb1b2a1c5c6a199d097db0c6c3c898b518be1a9436e86eb1bee2fb43ef93dd1bf6344c3cb83cd0fa624bc3f795a4b12b248c470892511d21e643bd87650eba192cc4a87b4b16b0c6c3c898b51bf61d743bd8c81173a1f7c6fa82292d2e37dac5ac75d0f220c6c640875b074237d4c5a86dd0dd637dc5f68319289e0f240e083e4b16b1c1428a4e3d8e2a4d2a2ccc2590af217842218abe86371664ac28923116a0c6c3c887650eba0e843ad93b3029a64846354599ab0a247496d85990f2e34aa667c75d199d0c6e18d8c81874239722ccc599025e1f846404e0b8ef61d74a7299830d5236b649187c28b3362d42cc85790636320438b87910eba175c6d685d91c16660c46c85e109921f7c71e59cb8dba1f32c5acc812d9a0c6aa25c4a70b89166627d8579068e1deca20958512462474456940b0a4216640d595728b3313eca62944b2ae64c942cc88d7124611a42f088ad0a3a148421d810f02de672c200587fb0fe4e1c9fb4e5d8eca1d74c5a4d3dab2a5c449684c818f2232040b18e251a771e6c2b49a1699031d743ad492b8e1a09ec1e6892b2b090c6e18d8c810f2234e469d831b0f221d9469e87e3025e39741d09a1b343b4ecc7125a1b8af21e64d0bc4f92eda248cac24e5da86215e43cc83470ef624cc498893511d222b447087f1273a1edc33a86731cba538455f4e5d809601245c84d3d863634e464087910ef61d7469e9a171cc934f63c8877b0eba39741e68d3d342f2e7411496969cbb1c243cc8e5ca9c300d401c85249a77398469d87970e1a0f3472eda130fa50c6e18d8dbd8fc204ba55fc5e50bc205d407997f0863715e418d95272b090c6e0ed8c810f2253846de8e5d0e121e6413d857905920d1c3bd875d173a1d6c1d087df04522b0c55f831b0f9a2494491885511d22384327864b0f6e10e433a8175073221aca1080e501e20b7218dd57507920f9418d824303ea5e941b64e5d8fbe39726decc810af21e443bd86dd0e0660c43e68925124e0e8447887f10bca076cd0b8dbd0e51685e17b82fb07ca0f2460954e18af21deca709a173062686c2855a178af21e44d0b9a1b8f221dec3ef95212a4e65b2a70c5790f221deca709a1b3062685c3c8876507861f7c1dd81a71c79686e55e8abb0a1665fc71d5a19aa2a1b2c3ee5a178fbe34f2a70c5790ef61d94a9994c511ae52dc0799585123a5384a0598312ae6142c0c79a1587860eeaa70c4fb12462474456940b0a3a4e2c96e843b09b211a44524e21a9c24fda640cc81025e1f847108c81025e1e443bd875d1cc22e7411487e32d2e3992c9ec6f132693886c9e8c81025e68543cb87910ef61d943ae8b9d07424ecc11496970fc6388427c856926025db44985a15990204bc3c8877b0eba2e7411496970fc636fad09c92f0fde5612640cc810af21e441a3877b327a1e64d088acd15925614491892711c21fc49ce87b70ce619d42f28175073221ac5d581df28416846b5f9584b41f1c5418c8744b27b1e443bd87650eba0e843ad814d0f8e248c45a99212766387ac9dc6dd32571f0c48e92db11ed32062bc87910ef632043ef8e5d0dba1f0c49387f10bc236f62648dbcb1bb150c2c658318f321b7433896d699031e443bd87650eba0e843ef838904525a5c64087910fbe1dec3b2875d07420e241149697157e2b0c3cc8579068e60c446b89130bca17849ce87b702ea03cc33986752fe160c63bd87610fde53149fb996d1c7a64ec6be56978dba5a5cc72579788865fc2bb6c77b0eba22d4470853332561edaa8bc7010e06315aa80c0f5326535166fb8e030cd637f26a1d7972ed93506b3698e49a6704dc2bc85209a471e1c2bc87972a2d3456a65825504ae1ed2682c45730612d16261930a8a17142c48e95a71a85142e28595011a89142e6a1877d168a34cc2858d230ade1f7c6828d4119eb132436e85e1123e1f0a5a2cb450fc235125a2cb4519ea34549fb891d2a034b6ca805683b2aa0e22a80c50b1a464c04682543382b60e9c1c54b45968a34542858d230f3e350ca1987e31a8150ce2b4878709f21b743e18923115a2384290851d267e5b2409b83f70cce63729ebc5cb290530ee3f7938e941317f4cb4450b941234cc3f1850a94174bb409b84fb27ad28266a194331a8a341461d8a0b14121e5c3be87d1126224bc49a88e10fde1fc468a85792d064e743db85e1334e4e3c079825902ea131ca805433a866635e389992e9a5b16fc251450b8a163502648d3af27ed142e36e8d4303de3504a198d450b9e1e5c3be87ad02c61d6cc6081d71922063c0508d150f86248c48e940b31ae34b427d98470d660d2c2b189030a1606a2c6bcd150efa1f0c49188e10af6249c41688ad124a23c42ee8c3b14162824b5b996919ea2d142b181370f6614940d981b70d0219fcb9898d6a8671f846a086dd0bb21e946828d330fba1b24c9e93d11a5a119468284c918766844d0780cf286564f62ec99270f4a34ccd0880a1038e037c041807f3279684668284c91a86683c49387f11a2a15e42f481db3245683e3e68d14b41b11bccb24c3b8df6683461d870d325e3512d06d9271a8a1c2c6825a0b804a00a40d4563d90462114b1e5a09811e0342d03c2b32bb168163bc81290b5206a2a38c4510082013407d8268a8cb) (ReplayFast.packedGroup 6 0xaa66408e28837334e40dc8d1883e71e7c5c641b9a9e60c6c37181b30f9a248c45a87650eba38643ad9325029a1e7c9dc41b3a75a0c6c37194f31c0e423c49288991b9e678c6c681f30366308c48e940b25da3924493882d124622b4471877b176e0d9415483f70c5607fc1d081b886cb4eb418d86e329e6381c84789251132373ccf18d8d0366308c48e940b25da39241e481f30de60c84a8e8761269a1c44a758365042e090c3b2875d07110aa69d6831b0dc653cc703908f124a22646e799e31b1a06cc611891d28164bb47248bb703e61d842378927105a1fc449188ad0de61dec9a583a103720aa425384c10bce1dec0f993ad29e6381c0d98c23211e248c4568927105a0c6c37189251132373ccf18d8d123a502c9768e4907922edc1d081b906d611bc0ed8db483730f24479836d015a04b40db81b9031e178a847d3ad1c0e0c6c41ec6e30f9906ce9d68e0706361b8c3e693ad1c0e2474a0581b31c924bb46e741b3b16a20f4493882d0fe2248c45681f3275a56946c694f31c0e1dec2378bb70366178ca9b83f71b1a1bc425380ad037214642f245e383565af471884b58aca56d20d9d3ad316a56946c68763176e11bc982883d07ee249c41687f1124622b449281f30de20a4ca798e070bba0c6c37186130ef606cc25380ad2d8206dc28c96bd0b1a373c8c9919d211e0f0c25a84b12a0e352a0d9ce070bba130424c81b32d7a38c42c6856509f214840d89026836706cc28c85e2b16b2474a0593ad318a62d472458c5831e55cc70358b5831e24749918923116a4eb40d38d4b04ee0ed43a993ad1c0e53cc3b2875d1c321d6c718814d277120f649188ad275a53cc703877b0eca20f470c8e30ab4b4eb4703831b29e61b8c9fb89251132678c6e754f3a75a5694a798e5aab4b53cc6dc947929e6569463f8c812bcf50c472a55a5a8f253cc3858d390fae34daa79c7e303e5120622e86c10dc60ff455884810cce6702a6dc5d72ac94f6e13d8af4a75b1f7c0f9483d89f220f2291c4fb07fa148a6fac7630eba173c2b0483d8aca1472231c83d10d507ce6fa846303e6380c37f831b0dc61dec3b28e1930564eb26fac1f308c6380c37f8df51bce0c6c3b2875d29b634641e68c63271e2ab470c8b9d124a37fcc15822911d24f6aa6dc31b0dc61dec3b2940130564e4a9d1c5dd0fc91a1e1e196c283e74e8c6fa868708c607cc37f831b1cc638443cf94b9b3321f42731c7651c311a1e23181f306361d9434394b91a26398c3b193d69a271b6c1fe8d1327ed52e6343831b33324c02343c6ff0d0e51e649787ef18351a1e18d877b0fa21d443cf8da92d6e35541fe93f7124622b428e856332d107ce6e593a31bea3914231831b068e1d8c38586e30c264f5c6c48bb307fa117c9fb8925123a238c44c98fd25b61e2c9b39183090e50c40f9825308861a1c05a999b11d54e8e2a48462a6f71e7ca8d53259a72349a731ce191ae11f5e1e687d69beb118c18d86e327d6118c18d87651b961bfc9c7891d25b64f3c70c8da89bab4e8c9764db58eca1d843af875d07422e741f2836d054a63226cac669121934b626487cd123e4c2a689d3cb31a5317e1e482bc98374e3c18d4ab1a8f24d9a556c791302a39722ddc61315ea24949c7446386361e443bd86e308c62ab43f08ab10b76380c6cd8df1271e5b7449284ff11e2376cce896431a8516ee18d87e1156216ec371877b09f6306cb6e8dca983713ec3f0831b0dc60d1c3bd938f124a248c48e892711c623c4456940b0fe2306c6dc8c5f0bb255cc6d4856529b64c2c29098f701e6333e0878c8382de4dea62fc31b0ef61d743ee96cd0d761b2437d8dc70cd2189c39283f7098234b260dc31b09f61b8c3bd96dc95631b8c6f38e371c8a36c43e684c90e02249449388f10fe21c943348e412c864c2c70845bb8fc20c6c37185bb1562379c71b8d751b62677c3e64ab18fc213ac3bd8ab11c0635946cd84c5258652f42ec8dda95630c6ca79932525da3552556c4631c92381c18d938f1a72352c48e940b1b6a2eda231c4631c0e39bc18d86e30ef61d8c3f285cb29063634ce483fd124a2264c698dce88c70c6c3b287630eba175cb6695650fba1f8436586c90df654542db818f271e249448e88e92646118c6a38dcb1cd2321413d83b50ea60e845ce93b304524e9c716446386364e3c48e9323124a23c4471818f0dc6184c1a3877b0eba317c6418c1b1caa31fc5568ab10cd209eca3e98030e4e0ed42338463049e0becca94c83a71e2474991892511e223a43718c551b8e52e413d8669076a1c9c3a982d127b5306e26499d10e5219a417b8c8305f6306c1d0875b079206ec1f24c5f8a16342469b866933a10c6e3c8831b0eca0e849d98e23199e399c6e087df1cc6317c49387e10fe2393caf399a6999f0c6c3c887650742317c48e92db2766388c9808dc098bf0c6c3c895851bf12fb63ce951a86370c6c3c88bed199e344a5f6cbed06361e44c5a8c5f0ef63654a468dfa9b2b0c6c3c898b518be09ec5f6877b2b4a37846ca87c3123a502cc6299fd1bea590c6ea55a5ab4a063c3b19851b26e175cc2855a586361e44c5a8c5f04f62fb43bd95a51abe1f1448e9323076a1d5c5818d94ab4b0c6c3c898b518be2fb43bd95a51bc209ec3e28925123a4c8c1da875715ea3652ad2c31b0f2262d462f827b17da)) (q (ReplayFast.packedGroup 6 0xc84aff84491b3a6774138827f16063192240c4fd06ca06cc18d86e3025e1f34491877b11c20ff44568f6d2ae2249444c99e306c21e443ae87110cce197cb5680130ec60f6424085c52566163429f85af1b6513f627e831b036619dc00985bb1c0a391c41e891d28164c922ddc4fd06361b8c0d9866b002616ec7218e010f9a2474a0592ed1b9116ee2dd84fd00261d949a78de92a0e3864709534f8eba199c388865f082a0c6c371801303661d949a7812f0f9a248c48e88b52816578c97693679c3236aa9a7cdf3271e248c45a95e3162338646ee45bb8fc62c440d9831b0cee004c9a78c210366004c18d86770cce1db464393dd1a9209ec2dd534f802606cc18d86770cce2c443b68c8704e616ee00981b3063619dc333876d190e13f472386e30b763732992d2ed1b990efe1df959f17e64d3c6324b11863606cc33580130cee4c9227ec1b3063619ac33b801309fa2c44992c7e31cd52c46588831b036619ac00984fd1c022b7457086e30cfa19ec1a387651cae1f34492892311c623845d881df03ba1fdc4368db51c3261bc7154b1183660c6c009866b09fa38043718b11264a395a588c1b3063619dc009866b09fa39ac3788e0108de1decb5b84e30b7238ac251856909f20fdc28e88ad32ed13f63ae866709fa197c3888b10a64b0d84a9387cc89fb13f4588c1b300260c6c33b8e050eca541c70c8e2e92071e6ca7644fd8f225ab423786670ebe1bc427e875d0cce239c237875f0de24da40fd8053002613042718b11084a4c9453a89029623138c260831b0dc6004c0d98b111be637742b794b5271d4c9618d86e303662c460978361162113f6cf584a6890f177422f831b07fa11e437181b3068e1dec9c798a5264a249449188e3113222b49b3878b298e121cc82866703fe03bca9794290ac617f4305851d0a4a525427e81b102de5c32a14c45f002654e42e3831b07fa121c0569501285254daa9cc7e31c5d54de00987630eba1f8c7178c210ab60f2415e97a507be0db2a97c0130f221d8cb5698790822104ca49875d211e38bc2028e2aaa134d749a555079a7606caa80c7e31769382ebd2875a86cb0c6c0d980131ab6359c9c787650eba38646b984f90f3615a4492892311c622d447099a1267e61bc6c5866707261c4432f836526dd356e18d877b0dc6382c38b992f326e35646a696e51ab5382e18d86e30e2e06cc3bd9501325e64e47058d4eaa031d7418d81b30fc204bc1b0883d124622d449387f10e2e1d6cb66814d32421784a80992f1ad12afe2bc883d124622b4a7089270fe2238449288e30dc64e7431398030f761d441fd82510a422afc0029668aa03174c6a784c90fbe35baa79c6770e060becb1754e78cce1054c9454b98eda2922a3cd5010e4d4c962b483fd27ee22bca9752e78cd6539a6dad3250731136ec5c947727ed0d960a699a2855319dcc5340138ec60aa400993d71b6a06cc3cb831b0ef64e3c973891d25b6610c3e887e31bca0d94aa997fd11b501a63f18b7c802706cc3cb831b00261c2ca5c40138f9e1a2418d938f03661e5c48e92db0fa21ac449387f112462384492885111c636d4154847906360d1c3bd80691b26004cab1406983661e5c3e8870d286236d43b28e1909b5017615180ed053d004e992801300d2015c02e857f157d4c9633e82513005004e371839910ce21ac436883910f2229c99287b33006189c2be803707fe002400987f704164eb69d685e701e203ac15053ad81ea03bc15053258cf61ec42f085e501e613626dac1b306361b8c15484790f2e0d1c3bd947930861f443858db5025e0d843e68d23124654342f088e101e61edc3d981750cf619f41cc953909b136d615481b30f2e51e43e8870b2a360c6ccbb876327ae06cc4708db506ce367a987c14f1aa75fbc413490388de4c9c9e843678ef61d943b1836691f71dec3b298128bc7502ca844367a7660e4c3db856312060d82154c2a90fc60d9a26dcdd7190231621b3c31b06ce666426d4599a5c2353226dc1b30f2e50c43e8870b0e1a365c6408c4c86cf0aa438f81b30f2e0c6c1a3877b025e0d8441e8d23124a248c48e950d11c622b445a88e125b61784a70939d0f6e1f44079867b0cfa05d43858e6306ce13e4cf396a928ad0d9e3cb87d10e1628f42cc42a98f9e0aa43f243618af204ba154c2a906c206cc2f1831a86c30d846b18de527de36621b0c1b306361e5ca8d938f123a4b6c3e8870b1b5d0aa62e581b30f2e0c6c3c886e30552130430098ab08224c94c2186ff0cee23ea154c791063606cc15486e30b9607bc2ee87970ef64e3c4928923123a238c47092db30861f4438593ad06c2354c31343618bba06cc3d8836724ee0d84947436783661ec418d867d0cf61e443b187610ebe1d7426d91cb06ce0d641ef90ff235e470401a81730c4a4c3c8ed96ad23c5136e0bb80f309b54eb68f692bf0f6e1ecc07981750cf6136a154c5cb0f2e158c2fe82a931561044992d38f256e24748ce8d52a60b6664a18519da5b64bfa8c9c70b0e1a30ba847c7630eba5a4a6dac1b30ad213e4bb645e3b332610a1b5c0f52e350d9637f870d18c10aa63cb98432b825b220dcc19711b506ce15481b303720c6c9c7891d25b650c43bd93010dc652341b28c548553398c3bd831b0dc606cc0dc948d271e247496d8c7128620aa21b2cc811b8d) (q (ReplayFast.packedGroup 6 0x334419b86871c6e554c63f9a15031e54540098ab3155e347ca548e5b32b6386a55fc3d707112a5e19e8a96955b1e7c9c94a97868e4f746078ba11be204dc54b95a3123a4b6c5598aaf155a65fcca793e31cb631fc70d879f1a552ab65568ccd1c352ab671b93dd181e37c4ad1891d281667f46dc4a97ad8616fc54b4a73867a058c3d69865286665ca453c78f026e0d5a447c09b005d1b96ab98df08cf71efcc6345bb9722227425f4599b2be386c3ef8e591b72117c38084c5096e105420d92d11ca914be1b08e5b0aca38c228ec1d30142075a26cc013007e00f41b9436d88ea11bcb2541b3802606ca18dc33500260e843ad8b9d2f5a5e941e4968332110bf612d983683674b34362969c822f14bca0d841f2c8e053a009c1b3002634ec08b40138366045c009836d025d004e26c81b3022e15e42ee801306360bf4371883d09fa249449388f10fe214742eb85e11b3e1324291c7df1c1d147696696cd0e263694cf28e2685fb0bf400943fb87f619ec31344d9822e0c6c3bd84870a46045c0d9831b068e1dec2bc84fb115a14741fd8521288e4e3ca2094c5123a05bc46b940b296e55cc07998f7021e04e440c88a709b219dc55f4523822e0c6c491883c85fb1764aad41178a46045c3bd831b05fa1b8c3b28e191b32550cb6e42fd8366166408b801306361dec3b287df1b3237942eb8e192d9a37646fe856f05f91666009836d022e1f7c6f745238fbe004a08bc1b30a460c6c33b86e3271e249447899d10ef65b640098117324e363a291c11706360db4009875d271e2474a05852329b6377a291d5650bb2364ccfe8dd289631d642cd411783660db418d8d390ef612c408b8d930ef60c6c0d98d3906da12c408b8cfd0ef60c6c0d98d3906da12c408b86770dc6004c2cc938f124a248c47188e911e22384b4588e70a461c942688c451ab6358444785ba8b3316643bd831b036634e41b684b1022e19dc37186130df216fc9c7892511c623c4b4583f70a461c9426084a308ba1ae413d8c4c8b331dec18d81b31a720db42588117189a53cc5ec45238e06313208bc6770dc6148c37186131bbe344408b8c5c896306cc18d867706da1b8c00986130dca16643808a7308de306c49288e311e25a2cce887270e4a0fdc62e82fb098209ec5f586b90df20f2425884a72cfe175c85f4a73863606cc1b6859914e619dc3718d5d0a47148cce84a738dc60aa43d7c8fd0fde4b822ccc1b3063619dc1b686e30f5e11e46c98c4d0b32134438196ce8f5f0db46c981b3063619dc37180130ef61ebc2e996d91b1d1ebe0d9831b0cee004c3bd938f124a248c47188e911c25a2c473888f2d9a31342dd8d968dcb06cc18d867706da1b8c69c8d110a46674467e4523987623f21b6c7e100250d960a6941a85fb1e6c20d870725cd045e387846528f9004e1b2801305fa148c1b28013063606cc08b938f124623843bd876511ce2c4217ec365002638145c0831b0dc629dc53981170c260d1c9c78925123a238c47488f12646600c1b68de91a722ab468d8c65032e09ec3d797e90d720ed4393846908d60bf4ca9436d80260d943728d6706361b8c08b877b271e2494471862707ee23c44748e05155a31943d797e917e61c9437c84c106da1f92556c365002606cc3ae8c81173a64b470047afafd2557a372c7af0fc6004c1b28df30dca130c6ce48e78f364d82372c31b0ef6004c1b28df325be249444c86e30dca4c646ce46e5822e1ebc23c86e50b8a239c39f87432589239e92a873d24c11b9605681b3022e0c6c3bd801306ca4b7c49288e30dca07fc17b829918be2fca3d7c31b00260d9437181b31c0a4e3c49288f11b3a0aa638082a88f231fbc96f475f889a10a22ddc7990e1219222d7c6f32af913f63cc99cc89cb07dc14844878dc664e2240c7992da50efe37199f90c4d0db623785b909450d9618d81170dc606cc1b2812f0f9a249447198030ef60d8449188e10f7622b43d987510a4205c431383fb04a24cfca7089270fe2004c1a38765073221ac9b38e19171e2a44a1084cb03be17a21b2c7e306361b8c1b28117002606cc3bd8e631c5e306c492892311c623c4470862903fe0db41b083bf18e62ab471586fd31290efe371870329e61c9c60082f7074207bc989436d802638bc08b81b30ef61d743dd87b307261e647158aad18e61c0c39382f705f61d6c600815d07920f94b33836c86cb06cc08b933f122222c43ae875b029a648208bc1b3063619dc009811709fa362c70295331c8e1b8c9fb892511323734cf18487025d045e009877b063606cc24084fd022e0d94272877b063606cc009848109fa045c1b295330c261b8c230938f124a16bc3b2818f077e346c0cb8b808b5f0c6c27e877b0366004c240811706ca54cc6ce45238fc637ca08bc67d0cd619ec1a38d8715c22b7470083fd09f61b8c9fb987f124a248cc4c88e3113222b43d791e52b3a148c28e811701de05cca57448189fa0c6c37181b30cd6004c2408d871c021f8c72b87cd124a2264cf18dc889031f8c3ae866709fa0d94473831b0dc6004c0d98791090237cc97089251132367426199d70c4a16bc3798737247a171490945af836613f41b2801325c224743c8875d0e22199c32f96ad11ce0c6c37186130b8a2e042d78bf3247a02d42dd90650c4a41122ddc7610ebe64522d7c7110792) (ReplayFast.packedGroup 6 0x26fc46487ad28d229cc1dd83d53182073c06f80831bea052cc8e4df58b2e3862539ce15033e26fcc8b9499047e1eb419e9469294e56e40b198671bea00bc70c828f2b2a29cc2cb86c929250a3e4df87ad067a51a4464949902c6063414781a3033e3862716c45528a53856a4c88c904be0f5c70a4e038dba4faa5c8d43127b22e42147c8c9030a06344df949904be1eb419e946902c6501c701991d051e386270dc12f0b3138663d6823f30ce5bc2701d59f051a090a6f8c02d047e10a24dfc4e325d60f5c46444e380365264464825f067a5004121964327ba138c4df89d313021bac9f589b49b1301e403b803d007e01f44bd89f3159e4bf453a4961825e298a2a5c5cf03de651a271ce5311924f7400d949904be090cb218d89031e0cf4a0084e3132a26944c289a30f2e555a271c2731ca6006ca4c88c904be090cb2193f31b12063c19e940112c22a9c4f992f9123a502c2a595b909c613dcc68454b9ca6058c3d6854a92c31c341398e53119252640b187ad09c6152e00d825f0486590c03b803f00820f843c9854b0cae18fcca386ef0b9e1f922a5c76300f201f42ae8df50b2d138e46483e107ae5264464825f27e656e400d82431b12063c03b807d067a50040b187ad25e61b1c36186d50a9661d4bff89610b7e170c27195ba92c300f401d8041310612ac7d1896112b2254c5ab98848a97197c2a599469b13232419e81632b3e0eec1ea8077002e36226e5c7970f020d842f196ea9b730d843db4d8981be073a6bcd5ad0f89356eafd9306913b1a6c44e890c9a8f13fca914d378dd21df433896cf25bd338e3be983099a34f9c3f7948f0e964b7a2c7c07500e2163a642c45f2d45307e385976898371c5c3d198f48b63600499385b090c75544431835695cb00fcc134687866e1a1a571c04f00a61582528ca51149a00ba559d4c301a52346234859e893f031c06686f30139116e029845a836706cc6a3849f1c8a2b94571997f265e4f8c7378c1f1c5a1e7c6e5870b0b210ec612a975c836706cc9d183b08367372c0d9818f093e39141d885dd11a238b42eb98512d9a1434734842f0b1a565cc2548d1b2ca1b24b6841b3893e39142eb8dcb036638b4b668e690f422344ac441b3893e39142838ab3190a09ec0d98c1a97670954a354ab38e36127cc9b8e4491a3106c49188b50762380cacb939a893f127c46789272b11127e4688ab31a8e356c0c78cd1093d2ace5598bb291a323445d98d371a8e2ace0cb8d5a91a32ecc69b8d47032e39bc46888cf10ee24d4a188ab31cd20f343d58c85048265ec5ce8c1f2a62338a46dd40b11b532861148ca09a770cf4a1681c92b292bd63aa8af499a3176471699fd1b9531363288558801f01b43fc8897101a003c20f43b18b320ec45d9493784ee0f341d9c70d0e8d0ec66688d79183e24dc7228d3b1a8e065c1d883cd190a65ec6e58e690e161e743f943b19a76351c6c488d1119e21dc49383b307621aac6264d89926e356c7224d79926e391469d8d47032e317c4678d5bae46372a69dc9371c8a1f8469bce6f1b964f749f68c1e926f24dc2dc8d890dd255343e2891d25b633442fe8dcb260265a47164cd18fc239ba666c14d04520e1a49bc5cb126d32463b58777286524de3f08e6f126e5ae4b778e2d1c0636246e58c7f99224c0249bd8010fc239bc5728ae3034e4c9c0d28d472bf624dc1e68c85047633342af8dcb1cd210bc95e8e2c926f60045718ae5034a4c9c0d38d472bf6063c49b8c7f190a333411d855f1cd210bc6e58e2d08364a6a666c23f0abe5fda63fc27b076524de3f08e6f10ee24dc9fd8e69047e157c71693011b95306e671832d0f12597c1da4ba18f1252f2559d3351b952a5e36f870305f662c4c4448c5889210aa450c7a1156516663728ba11c6e306c4508cd11af223142cc8c7e918b2a5c69b8ccd19a235e43e4891d0dca2e8471b827b326e36e438b871308be39544628e5899a31b9454b8d37174238dc69d87170e36395463f827b1be25614491891d26461e9c18d8cd1065a0ed4c4b818f341a386a69dcba11c6e64dc3724ccd8dca1b743ef8e588b6f1efcc8985b6990308fcaeb436d8a1a143c360836c97432e846f884fb152e34dc60d88cf326130ee27d950e981f0beca0148718c261b8c9f8938e891321c41da448389121aa424149158c3a186c34f474d8f7e2452372cba1152e34dc3a686e91af21b8c72786eb181e186c3448e591836233c61d8c7f269a38dc0cb86e498772a5c69b8e5b125637c23a6c6891cb2396c54b8d370e9a0f3463f8c3b1caa5afc3e287871be130eecbd991b0f561db41208c0f1c9e199c5ce938f19a22494588c8e32b151d3672d874d0e0a39543868c7f0d123964c8d8e4f0f0a2c423a6ce5b152e34dc3a3827b04ee31fc6078c81123a4b6c9fd997b1ca91d1e8b787470e9a4bc23a3c7d30e8e45ba60dcc1b181e30ec72c8927271e1514727821d19a13206ac28df098bf1bac13b8875124e065c3e2874d076931363a687c4987724d443a8a971a6e1f7c72d8c3b18fe0f34ad78753338d30ee60d8c0f0fbe396c49a997b2bcd306e49395a31be12fce0c799748687099c110428d86860a34a034beb813a03125ecc33d00260e841e1836e836b06d497c446d88da64f2588d391266a36e2570d2db281613fcc6893ce95671c1c9d34a97952e)))) (q (q (ReplayFast.packedGroup 6 0xc7424187690eea1874310838907b63eb41308ce504850c76308848301b21da43ba866d063a0a4c33e857d068e0f2c1c5932d2e7a1cf434d807d322d15f630887750ec215f4bd483728c973de47a782991d25189e12882551e7915f618e82930cda517424180d90ed21b14367877513e60f2c9e9838b071204849ea80a10afa0bc461593f304c239522bec61d0c421b9218ec61109060c7441e861d183a186c60c80d90ed21dd41c482290f0a1b8c3f1938f1846304449289230f32238c47488e10f661ed4313864d0c96239c2be81791b6a0f9c3838865111a107241ec0d90c3618743b0895b19b633843f18ce719a613f465a431d8c22120c18e834728ba03643b486cf0eea187431093d327ba0e2c1c48121134a4cb49ea973d01420984121878b863229ca372c3250632090a18ec7750ed20e241c583470cda1844a2e848301b21b14367861d0c42187c1e5932d06420c74b9e803b04c2090c178809902ba00ba34dc7690d8a1dd435e87452e862452336c7750ed2036433683e48c231da43ba861b23ca18443ba87612f520dc2308c7690eea186c1e4923d0711085e01f86cf0d7a0b0c10b81030115103624b840c8aff187430f8547085513a679d86251eb1120e308866701b21da436287750c361af42418e670efa1b943a2878b09d2158c22a86071ca215fc5678181071515fe27399d489d3199c35e80d90d8a1b943a2861b0906399c3be861d1cc218443ba857f09d213847288dc31b024b7c492889f0d3668722bfc78b01b21b9430d84831cce18443ba87e31ca215fc2b79a1c8aff036433386bd0d8a186c3a28f770afe20f4567457f8c36187473086750ce62b3456480d90e3e1da43ba816515de3cc407894cb059215fa577c7690eea5d0241ecf8b0c3a186c73086750ce62b3456480d90e3e0384083810309ce3cc47478d8102ea5d7405a94228f17036430d84831cce187473086110ed21dd43b78761011202143f18e510b2e37ec2bc93b31c4a52b47e2841b1b851b96308867d01b1120e30880d9090619f63b487750cdb0c9418c857fa7e60e22241c6110cce036436286bd0e8a1f8c24184550ed21dd49d994330b29120e06c86670d7a1b143a2861b0c3e120c227840d0926125c726861d1cda2bbc579866f0cda3e347498fdd1ef205e407693828907036433386bd0d8a1f8c3a284c10eea187430f848308f21384214857f25664e3c49387f10dca17849d9852e8aff130430e866b15ba395c33e938f124e1fc42f085e70f6215fc2bc8f671f0a3e1c07894ee8907036433386bd0d8a1d14260861d1a7e1b3c35e861d256620f449288e311320ff43c584831f0a3dc47dd81ff015a0a643d882c1184534fec8c8d8c8c230f7c30886bd0d9e186c30e8621074a0e841eb82231c2a0afca438c230cd63072308c3df0c3a186c7308e670f321af41c986cf0c2218841d283a107ae088c70a92f3057e34fc60c832d25f2248cb558dfaa56738043358e06a4275d8c78c516faf363c9218ec6cf0d7a0b04189831d27e541962db85c29ccb0d3cb344d41869e3d3206ccd4101b2186c30e86991cca1f947f08e650bfa3f9a6a0c61b0c3a45bc90992b320ca45bc06c861b0c3a188430f98632e92021c044814b04465cf46708d4119cd4ace83287750c3618843b092b32f4a5d241b98371011249561e48220a0cb45bc3ba876120ca0e8492a947b2f4a4ace1d0973ea4c31bf43808dc8a4ab41941d080d90c3618747308e671a831df43b48775273224944748d40a4271a6485f5065a2de41943b487750c365cac8f2c377071145be73280d8a0cb186c30e869920ca42fe1eb8faca0cb3f0483287690eea32d4b9e932d071541963b487750a323b74996973907153ed619683529edb5ddc7f34e6f84c24fca3afc61d0c3e1d7a734c6fd0f0a58ba732c61d1cca19dc3348e6c9ccb186c30e98491ccd396e30d8621055a3966131822099cb1b14367973f03820bc2576cf392f8a3c72573d23d07191ee67a786251f79081e366861b0d7a187c22781318952104206cc13101b2186c732861d1cd606cc3358fac8263186c30e869881b3187430d86990c3639945738aeb0c3a39ac3ba80d907260e8472c83d303665cac67287990efe19ac7a882071efe08240788c212b0e35245da832d0dc61f146bc8925124604c447188e1270a189c21e87b881b3396c06c80890896114430d8e6515da2ba430e8e6b0ed21b14367877527665cfc1c48e2f02ba4fcc9ea80dd05e20c446e6923d0836398e7a38fcd0c4a3eda72dce5b0c3639945738aeb0c3a39ac3ba81b30cd63e3c79c8fe107b205d47bf8255276638bc2b9856f2e6122de09097cc81b32bb4574861d1cd61da436287750c42187c2b18e632f5608a49f9838b029a0604045831701b200bc0b08dcd1c5e1e84450841b116e14da731c5630c36399430e8e6b0ed21dd41c48229046e321c38481b30f321dfc33594e90c95396e1ed81b30c36399430e8e6b0cd61a647d64e598c36399430e8e6b0d9e1af41d0869903665cac672866b1ea23ce410483d507ba0afc6104e559d7a3ed416a8f7e9c9f0d3c90548c991921662722d90312f538deac68e049c33115c48a4e1599ce336c3358ce09beb2ec45db8671176937ce075816f03620782539c715276d23260978df2851f5024a4c8e531c2a0a3c19e81632b2a) (q (ReplayFast.packedGroup 6 0x1874725532582324f527acc61b0c3a5e3a7a2d7b72675395e1eb8f94918b0d1c996485f8b7e3ef2413c73d0d31206e3b487752aed1d7e24c96448b0b013472b430b8c3a187c462430997ee02d46b5420b8b020d842c240d79f7e0c2c184820b01ae5de431c8fbc86173ef4112c5ed1f7d035e7d7875f1d1208941858f7101ae3e140b887690eea0e2c9a9857f038221947838ead1012039c16a97d28ebf035c184820b035e3c1c0d88f270aff1da43ba977286170c24105830b1d1206c442f430b87c60c24105830b2ef10c2606b8f85025a09541288f7126263d12105c0d704165cfa112c0d71f0a186c3108347069e3d147ca82b70449082e40d8fb901ae3e140b8812d006a1dd430e8761009e15fc413886b10321d7c9b08ead008a1fd441c83091e8a0dcc1a7979d02723c1c08580110416083c4478e8905323dc4598839b25fa4c92447c6210c3e00ec447430990363ee43af80350afe035c7c2817126c23ab402287f528c2209c40c804f025a1b14367861b0d7a188430f803f26263dc418483470272042c005810f005e3c1c04d8e89016e0a4c1a1923d1f821d147ac82ef0e460b4c58e430981ae04b49898f71008a3e140b880350c3618841bb974d044a3d647e0829306114d8640d8fb90ebe209c40c857f009e035c7c28171006a186c31093671ee24e9c7a2803f116e3c1c0878139068e0ddcba682251f2a3d647e08293056e4d847449461269d4e9e413881926ce3dc440d8fb90ebe15fc02780d71f0a05c401a834f2f3a04e47838005002222dc3fa803b10723a2414c820aa6cf035c7c2812d26263d14bce81c71e0d217e1f18f26904f206c413885ea67b097417193f290bf00d440d8fb90afe035c7c28171284201247ac800501ae3e1430d885f06ee3d141a789488aff10c422084350afe3eea42fc3472cd1206e42f8f07021e035c7c2881b068e2bbcb34481b90be3c1c08780d71f0a05c499e8139103621b45778398a69f024407680b6a67b217c78380d71f0a2bbc0b8812d006a186c30e86210c3e0d3c7a28f952626088cba68225056e3dc40448fc105263a2407697b3267a201242fc85f1e4e38661ed8f9490bf217c0728e1895df186c30e824504b209547e08f710e82115c34e485f81ae3e140b881e101ae3e14419885f1e8a4d3c1a38aeea69f035c7c2812d26263dc412a8171006a186c30e86210c3e5d341118fc101124cf6b1693f095df035c7c2812d10be3d149898f7104aa20cc43481710731217e4198869053b05c414e41e38c3618841a183c92e99035e30e80d710be3dc41f08f2702de078c9a7883315de4cf47e0534f81e2078270ccfbf03963ab2577c85f1ee2095c1f08f2701e205bc9a780351c321fe20f1c1e301ae06c4744952b1f790c2ed038f9483c72bbc79393a728c23c1c1858e89035e078c1ee8f7083c703b40f197b295df3c1c1858e89274e5184b8781e327c63e52185cf07021e4d3c06b93a7102e4d9c793977902de04e41a3972b1e8a3864185824f04a63dc45778fc086173e5418593e387a63dc2185cf2702de3c1c01a80f10ff220341858ead2fa60b547d7430b807604b43b987750c42187c0268099005e04ac0e68fbe81af00d47dc830b01ae3d64413885f1ee20f84793816f1f5e092402482d127c6532a9b3c3d51f29078e30d862105260a64af68f4481a7034c26181e290bf0f4c7ca48279f721d7e07a80e901de3dc47568e8925ce3e5206bc30b1f72097c9f980d701ea03a47b882e31d590c2e21893ec81af035c1be8eeb02ce4d3c01a9421104a5dba06bc25f27e60b2430d862126ce209c412885f101e0c2c7b882e31d5a682406b8e89096656f47db8f450ebe094c7e0430b84be4fcc164861b0c3a188412782571e8a3f04110869905261c7c18553a790424d9c9d34e198c3a187c21893ed1c323f0421c93f188523eda70cc26d1c314fb630d861d301e5e529f1c61b0c3a1c7c39186991f814e9e7ac93a11f7e3ebc42193a727c607c47a2972b06ba3e529f1d67d039a3ab29d3c249049a3dc497e8fc0a7431da43ba8390a6cf0df4bb78eeaa6c3012412687f4a69f01240238f5906fa3baa992c66b1f8115fe2bf8fb6a6271dd43b08e5b06e257ba983c86507314bf630d861d2f7d4bc615b96c0a5cf026406252bd81e2516c18252b38d8a1b3c1788e6ea42703940788ea4a3cb19ac33481b2a2d706aca1150bf8c3618743f186989e771b3435e96fb094e607c06243238646014436286cf28aa0c8e3ba83229cb313644f94e57807a188430f80a1023600ba72ac1ab1af139460d88e7c9c2b3b9477c86471dd936066c08f289b87370c22284431fa1370eae98fe09b6b186c30f97469b033c6c3238f38909b1b8c3c2884d271d34fe30e861f085133967db86251e8d0c8e608959e842f1af436797b90d8a022c19195ff042e0afa66dd74b1d85334e1af9738983b484c79c4c11833e068c9ea4aef8c36187422b94de8c9b1934566c1b1035a3b02241c26b12290c7630d86211cb1036618e848304da036430d861d07421a7c70c84592e560f5c7a18ac90c361f8c1f08f252f36394466982091821120e18e8483217d2b2636786bd274129ce7438f9508fe3e7241ed48913491b9673d8f1d05323c6234dc22106ba0b0a336c261048519368b58ec28c23116448a457d84ba4fca18ec0d90cfa) (ReplayFast.packedGroup 6 0x90c9ab810929f1395ebc394851e8e14b41be8ee2877f39f4bc38e828263035c30d861f0d7a0efc3668130881b09641298f892f0e3d2a1dfc1d901ae10341df80f31fa90efe77583bf1fcd2bb65b98b7b08362d82403c3210e890efe576861b01ae1dcc40396ad03b25ef42068eeb1b865d3c3b48fdd1db23f1c01a804b27c63c44090855d077e395a9f1c61b01ae201cb568fc700963b6401a8fdd081a3f5457681d92f7a5d3c9f196612c5a58141268f8d06fa3d8272bc61b0c3a2e2472b8b86a7c73bcc1df947295db035c4038eeb081a07647f38aed274f3c440d58ed89caf19bc335809295db3f5436286bd1f4a681c3a283d715d9201e403814b1cae0d7c7d25325809e4c9272bd3a71dd6035c20686c50eea186c35e86210ec24f8c3a295bd1cae0dba9f1c0d7081a3bac7ea8fe71f4a0f645764e57818a008c72b53a78296201e40380d6a74303c40758e809eb7012c0248f5aa6c30efc7e351df82ee3f7e0ba8f8a9f5f09149f994849f2b637cbe94f8581e65f1a7b6cded0cd637aa755cf171fb23be4c578cd59fc25f3c7e64aed9c9a3db40d941d995da07640e0881a84635e8c7d6861d19aa08c48f2867719b9076657681d907b63aaa737c7690d8a1b3c3ba82f11cde0e22775ceeb01ad2bb60ec80d70c36187c74f98631e0e3ce47c28f1904a600dc02680411e5a110c57696751e623ebc78e8f9501ea3f7c41d96351dc204649ea80990dca0df478d88c52b7d3f7e2c28efb100a3ccc30d861f2f1a104473d847901225e627d7caed1e5a013402086210c3e3ebc0778e7b013200bc08c8fbf87be5cfa7d7cf85267a2bb478d80491e723cb42218f1904a600dc7d787f710923c6c79c82530c365ab46c095d09f5f59d4798816d2f4a3b82576cf391e5a110c7618faf1cf603bc5768fbf02e205cc79094711e613efe7c28f19267a3c6c0248f3904a600dc020861b0c3e1fd4a308fbf1df63f24c344fbfa67a3c6c02686210c3e028445b802f1dc2042cb374aed9e5a3ebc73d80ef1d863ce42218f851e32094c01b804d00821b1436786bd1e3a2bb43a286e5058226847df88b71dc2059c9c24fc988f210427dfce7b0c9a2c1a7dcd33d27413ebec14849d1e653e567908f390f623e527c2cf391f0a3c8478396751e621ec47ca8e5b1e493e5636286bd15da1d140d94f85ae560d747924e4b84da4daa66fc6210c3e013404c802f0ee61dd40e081bd025508c630e8cdf19a9081e725859883b3035c0ec82070462035cba4844f0c3a194430f861b30c63dc432a8ba49ee33f642598fcc8e83023c42b42318c3a194479484b30e81081e0ec820701ae186c30f98631e4e3f3430d861d16d608c45b4420783b2035c30d861d040e1d047758f071fb22dac5b486690caa2db2768c61b0c3e10447ea8479093a04f47464cd3909220422abc61b0c3a155a3a0cf071e59155e3a0946c840f076410380d70c36187cc31861d16d6186c5b48f39046319ac5b74207882a076406b82070aae3f8c6698b630462201c0e185d130760efa118cb631fc61b343b982310386176c2fa83be99a71da43b981c32cea15722abc49d1dd62d3430284c116ce19542688b6c840f035c0ec8415040e59d40df87690ee6155c0dd972716c5081e06b8415019e255c02094a519a61da406787730ec2255c3ba80410ede52acba4967516c2081c0e1855716c63f7c2b2860516cd334e20a87690ee6186c30f9675023215745b19727077e17bc2088b6116ce11e42b296031d1d0efe7ee852d1de5076606b83bf03b2334c7998ead8c36187cbc64cd3808a186c30f8e7b0066193407196751e663c947988db51e4e334c8ef8f2d1e521044c318f21096611e479c81790f623ab20ecc3bf01ae186c30f8ed11f2a59d46da8f271f5e3ee4c3197a503b217742f797271f0a3dc20ecd7a5019e19540ec8fbd8fca3eee2eb85be9f73035c06780410ed21dcc3ba876f0ec23ee4a5580752e913ee60678041009e0574a524faf9e4e59d43b487730aae070c2ae4f278c365ab232ac6c50d7a1952768ced10386206a768c0d70c36187cbc68fe2881b186c30f844f08190efe7688f27077e035c4478fe2877f035c1df8f95840e5d221dfc0d70c3a36d432883bf1f0b3f5c2598fc8877f035cb3a861d0ca21dcc3b4855703765c9c30e8da50c36368c6d4877f0cd60efa7b8c6051b413c9e7688f36911f186c30f809b093a54fcc2c4121809e04844474f07889e5d22768c1bf1da13bae30d861f30c53b4679985a72afd3ab630d861d1b8e3704334866f28ad3a2608d8e57ae92021c0a24225ac0202da06bcfbd044a035a70cc7690ee6013c029855c9a7f0134ab34aef8e8658fa42fc6cd0d7a512a06bc0d71da21b1436686bd26c238647938d3f0b32217c7dc85df1f763ef4bd897e308b2171401187e5094e1d140628f9490bf34fc70c8f271f7e217c9b080d91dd6395c7c28aef1f7a169c78387e5035a1c7c3a18e891ee21264b0898291f5e02347568fb785aa215a775c61d175e50c449787ef0c364e3c5d44d3f9c323c9c69f8fb710be3efc2ea858d1f760d847de8fbf10be169c78380d71da25e94775852d16e6374c0d685df1d123ee47e0c4990b8934fe70c8f271f7e1b1435e8d3f129611342248fbb1f823ee42ef8e4b0f621d141ef8f84a6cf1154bd853619f7e175c42f4e4b8c36))) (q (ReplayFast.packedGroup 6 0x4e4baf8eba878307c403197ec858f0144134c2692e7d04e609c952b03963f8a0ccc09307ee339432384e88273013401d809927aa076499e840d0c42186cade805501c21dd416380df05920f0409c82f302ba042c04986cd0ee6187476f8ee31dca3bb470a961103e20f9cb31850b0b6a066442142f38c3a187c179413983b2026407080df05920b1c026803b27aa042c99e840d0c42186cade806100c63be47b28f171ea24c9476e81ab082204e440a87ff0ca51046310861b2b7a5cf41e98fac8333024c01c861b0c3a07c431287e9033238ea206c4570aad0b1e0ec8099009a00ec9ea86210c3656f40859611058d0efe1f3841c858f076499e806100c603847a78f6103e2037c1648211908e053a0ecc0f101e6484c9d08f75013258447bc4131848a095c12c82530b0a3d9a06bc61b0c3a209a05cc4392841024e06b967501ae186c30f986303b2186c30e86210172091416380931fc2084412b8253049a3ddc7af95bd0b5e1044121409381ae04c430d861f2f1a02e41df824d058e024c06b81311b6a076426e8f5d0bbe103226ec1d9058e02e41df82530126091412b85850b5e018c1be84dc8b5f5e2c72d8e511d891616367861b0d7a188479e869b2e55137630e862104860b2499e84111d8a39f47718ea134124c24bb744118c3618841108e5b0b5e2e92206c06700c6091430d86211d8e39fca42972b04420d1c14981b108190efe16380b90126035c0988db503b25e1476e83bf2e560d747d6440dac3660b21dfc06303b2035ca428faf1ea20b24127837d1efe3be499e976f1d7a2094a32880f1e2e68244478e96858f02e404980d7026236d40ec861b0c3e5e34bc381852d5a5214b0a837d04220b1cbc28e97102e3aaa163d787290a0df40318253081a39f472b8ee31dfa177c0d6947284233f841298f4c8173024c06b81311b6a370c0ec861b0c3e02e47e882c72f1a061474796151e1e0844bd28ef0858f02e49f68fc5058e076406b81311b6a3f440798fe10c36187cbde8ed7006a58b44198411093a22dc74742c781ae04c46da809303b20f5cbcd40b981ae04c46da81d90b0a076405c809301ae04c46da8dc327da350416381770c36187c1df80350fea518420880d7026236d40ec85df2efe05dc23c849d1d1a06c49f1813d03963aca1dfc1d90172177c04980d7026236d46e193ed1a8205dc1c9861b0c3e5df4bc6818508223b441df8e8d08f21fd4a308e3e8173035c30d861f1f92035c0988db503b2161409880d71b6a370c04982c727da02e46a081d902ee0e4c7448ead077e3a0c3fa806d28c222a471f84dd1da60f1c78444dd9b6a3b040c28ed12c2a137439183df1dfd3b0676a8ec109663a640e58eda9d0735040ec817707260efc03688a91d053ab675680d69d1304c406b8db51b86024c16393ed1a8207640bb861b0c3e00d403687f9115220cc45b978d1d07035c6da8e8d09ba1c8c1ef8e80916f07640d881e8817335040ec81770726035c6da80410c36187cba4841100ea021c24e9791077e1fd403694611152135c7e18e8d1c7e3b4478581b1017204f499c8eb30a5a22dc7774e3f835a60d21dfc035006e00cc1df8e749a833d6c1be975a92eb06ac390458581c23e14bc8809930b10b1e06b861b2d5a076406b81311b6a3f64079978502ee370c7e6804b058e3a5c019881728dd0b1e06b8ead0261024e06b81310c36187c2c282c701265e3474b4721821e5eea049c0d70262161416381d923be36d46e1861b0c3e1044b568479093a3a2c7478e8d1d06012c3d885df01e616642dc80932f4a39d401a872081273a2c0258e8f0ed21dcc2ae8e770a5a2a1404945858ed21dd42c2825704b2094c7b38f3f2f4e4c4a2c2cf8f04aa09447bf8f512f524c4a163cd4103b2477c06b81311b6a370c2c2881703b203ac01980d70c365ab41638fcc902f076406b81b1035a3b747448f168b0b076406b8585102e06c40d68ecb1d123c0240bc0d7026236d42c28d4103b203ac01991df1b863c9c1638f868b0b35040ec80eb0066477c06b81311b6a370c30d861f102e25d476b974908225ab404384791f8a5854b168f0f100a06b42c2497583b203ac01980d70c361ec44ba81ad2d5a16646da861b0c3e5d24208808708f216e4768872100965d6cbd28ed28e43186c30e806d28b222a446984dd09ae1c8471f86851c821e14c9c4e3f8cd21e1cc9c8e3e9da33b54b0a8f0a92eb1ec44ba81d8902f35040ec80eb0066477c06b81311b6a370c0d88f27102e1ec44bac97528dd205e40b8fc49a8307648ef80d7026236d46e1861b2f0a3c1cbbe8ed11f16205cb568fc4902f09640ec81b101d600cc06b804b2c5a201401987f5102e186c310861f2e921044044847901724b4c0058293027208846a04ed183b2035c0988db52f0a3c1cbbe81b101d600cc8ef80410bbe3e2412c93e327da3f0cb1688051da25d247598075116e5cfa9f6cf2701ad4f8e0ec81b101ae04c46da80eb2f964f8c7938fc2a7c70244019861b0c3e58b44028fc901713c1e0ec80eb0066477c06b81311b6a186c30f974908225ab404384792c2a5f2c04881ad01722014783962d1f8a177c7e14f07881a0964be4413181ae3c1c09840bd900602f29abc257049e09547a897871f1d3d1e13693e48b0b02e409e80911d6a16147874eeb8d8a1b3c30e862104be) (q (ReplayFast.packedGroup 6 0x452c14c89a1132e0ad43129163092a456a1eac0fb32dd0d76211915f06ba1bbc32e83d522c601248a282b908460d74377923d2286032480b847f131a289414c862522961cd48b343d58092451415c842306ba1bbc91e91430192405c8af84490e761cccce1914b22ce456c14c8625132d0d76022908522be0d748b180fd0c190d761ae9167056a0f521aec35d0572032480b8043084601148428049228a0984316862f22b6450c23f898d0532452c07d832887ab0ae40649017134228b405a897086bb0ae40649017009245148af923d0176450c8b382b5158628b431284473386456a15cc0c9202e108c024914522be1be437986f70176459c15c8449088e458c15a8a2c8573108c37b86f30df20114842915f3386456c15c916301fa13ba15cd15f0092451421186f30dee02ec8b386f90192405c15a847f1459032602180452cfe421205dc261089a195c34e4043808a4214021901701ee02ea021c04305264554022908500924514171914b08460024002805700b6016414c91432e1248f41a3835d06d2188c31b914f21aa456c9a9966910ce02d4a7840bb80860a4c02295e92109010e8aa8423008a4214021901701ee026415d869b0191010e8aa8045210a01248a282e322960b2421180070006015402b8059060a5abc42d885910d220eca3080bb008643540d8914107aa453c9a9967b068e450c15c97088087457c22384790092451411b8241047601148428043007a203c8b180fd011613b4214842d0b16009c64b480f888e11e423f95fd22b5111e224844722c611fc8ad469b80924514120988b0846012c37c89a71722267232ed15b088e670a211c045210a01248a2915f1dee3bd421180830cba0b9c174869b0dad19762118081009245148af881503f6203c32e8242902b455c0229085084603f48b180fb0102020c024914522be3bdc6f882430cb6195c9b496cd22ce1d141f782b51396109c57583cd051e283a407c045210a108c07d914b22ae03f48b180f7202e0204024914522be3bd436586d503f64b34121865722ce1d1415a89cb15d60f343ad8a0f26b22684b8482992285108e0229085009245148af8ef70846194a15ac2b50e46452a329c0df004e009405180a526d263bc2144423808a4214024914522be3bdc77a82e705c60ba48a586d72fea459c32984230e8a1db49b24423a2be0fbc22e8a4f0d36108cbfb92ce8b77067c1a2959e88470114024804b0846649c56a8aeb0e0e16ea34dd7f50eda5282329d15f0e3e1c8c8b1844909e618048b242b58092451402290851dea3bdc8af85f90e3e01248a28045210a0b8c12e80fb056a0ca2306c44909dd0ad615a91548bf30b8ccb8865b01a917c6b3d96072f3916be39184432995161604080852eb24cea2c0c32f002660722abc0850112052c0a28013308113a60b4976689bb386c5bb42a7854e547a21cd19d1239104695784b32555004609c801110363b82008d73f07c20042206cf7901ce3ada008c01102721dcc3ba861b0c4210e477d8113081a04e421c80110822004413481ce887304e400884dd08723cb226ec13901d203d474f8fb91e3910e6a958f328823008cb088f32881b3cb407480f51d3e3c7413496c12b7a04ac149840d02723c6499e8f1b00c20d1cadf965d106d1036b9c973e84d300ec310861f1a7d0046134801101da038c75281391e3a07147be4011ae7e09a4071813900224cf41ee8e9e80235cfc21c840d08220b1c185813900c20194031809309ba0f747988f1b1b023ca41f3852d084261ac44a80112fd91376b9f813907ba3b82163c7690ee60b1c2ae443984d203b407781391e5a07647ba441184d2104407781391e5a03b41f18f748823104413480ed01c6115421c84dd1d4a0bcc3b487732c6607142b044dd83b210e622a841104d203b409c80e11e3a1d0c279441184d204e420884390c1217ec799443981de04e43058f2c882309a407781390ed21dcc208855d0ab60bcc2fc8f2c882309a409c8411087213a42ab84dd1dc2180c77945579e62180c7ee44e981260fdc36686bd0c0212aa26ec5dd01da038c09c806100ca024c30d861d0c1a3a7c78e8f29081a4cf41f3852d1b0210846b68e1f111a0ff445d8580887309a407781391e5a3f542f78fd68823187430f842e858f1124baa4269827239ec74a8269038a39ca134c1391cf6039c1f18e8083b30f74b9f413980ca024c07580e503b204e4bc88e73081a4cf474b8e7f05e63a2c1f38647058e39dc21c8e79022609a420884212c8e5d82208c2f31d16149c2968e951d1e17c422a968084d304e407582c71cee0194bc880e51ce6076499e8e7f081a3a5c1798e8b0c8e104404983e7009a038473a841d0a5a3a3c22a82688873072c74a441da6c62402208c0930c36187401f8abb0c4a39f2163c13901d6039473981cd1d2904e60ec80f302723e149738f9c827318840ec861b2b7a0394049840d02723af4750862505e63abc1638eb5083a014421c837d1d4e10443d88dc10836058c71144399d6a3abc0ed80931d36593474c9725039d10760728139058e0bcc757809303b2103475e86210c3656f475086251d46191c1ef84119d6a3af430d861d1d4e1ec472f42c781ca04e41798eaf012607642068ebd0c42186cade8ea10c4a00ec070861d08aa10441638ea30c8e2af4134441181ca) (ReplayFast.packedGroup 6 0x6252334c0c9003226e440d80c913220ae40648a6704e61c34334807900ee01ec03e938f10e22494471883b016a11f4974894690774e3c49288510cd209cc37480c9054608244f0481b857219a437480c9107a216440d95d5019200ec01f883a90b320f4334801913521e2437986e9007600fc4778321135a0b041968271332d20f606488588cd3032441e82b9108e286c4c8866910b3006401d803f13720f3441dc8ef13f519a6334801910761b8c4f089b914ce1cec53593fb125e21cc41393dd13f520ee4f0878910b24e4441d485980321e744dc8a3714d650fc9f5861d0e2227eca9d8a5e908f032453643b384f60eca41ec2b9019220f400c89e125f2247496d89b9118227ec51b89bf2602297241ec77d0f1227ba40dc78913c10326064881a890f1e1cc9c40c985720064d09883d0f2e1e7c3ce89cf13de2a1c56d8487145e4fdc48e9323104e28449ee89a301922b1c41bc6ef0e75121e30e8019139e1e1c378873b14a62b1c3c984871542599441b483d9a5600644e78c1f136920ee00c95af0fa61c2c4da454b803201e403b807d02c665a42a58596906f24ac508481b90362474991801913920ae44f68827141a4f744cf86eb0032272438685150365209e1e690ec903700644e48787104e206c4cf48278032272401f88c125f228345ec89ec90374f744958a0c902f00f401f801307864c3239dc03f00826782334c6f10de6262a289c953026e2762064c3fd0191136601f80410dea190a064d2f928ee4ba200cc0c91036006441b8925123a238c96d9431102e29aa064c81b003219a441b9305123a4b6c60f80c90cce1db452340c9803219a43cb88371246238449288e310361df4982861301920a4cc6787b50f660e4c289890b0656604c26c873a87f70fec47082770f2e0cb4104949b0af663e402e8d149037006441b891d25b650c43348019106e247496d9843124623843be8797104e206c33387b31076646c53587e306c120ee3348019106e247496d8c1f148520de06486eb2d0e19a2413c0190cd2610c60f8a4c903700fc020876d15a62aec377863e819319a400c80c91322522453687358dfe1b7428a40c9803219a43be87970e6a64ec01d803f103609fca448311019228aa40dc0190cd21e5ca8d877d007601044c58995133e11bc37887e3094e25841b084c1336d1cd600c86690dd2145437f870b0e6919a601d803f14de1e1c40d89a304fe522418881b305821b7437c86f7145e2b1c558866932f62b6a40dc6eb14de1e1c00c803b00821f14492891d11c623c496d943115b61db412087ab0cce2e744f7958b158e646c0d986ff11ee50f4392874f04e21b0c36a84c111ea129c529845f145d205e3b682410f5665ec3338b9d1322562c4f04815937e29e2407c04729811eee60f93af25c11cee4cd89eb041267ea39aca4d2912263a399c70b27251a863388aba8cf7184ca334517a1f640ec0d79174875b1ba4a6742f58dba34b215ad0fd320e45da064c6f9058100661d68a7515e21e0401e801901920ad44f98517124e1fc431b82f51c8a447a31bc03d007625ec722860da00643cc0d690dc85eb076c3028ab506c21792064c637075a29d41eb82f5068e0324a4483ca8aa705d488b40c995e20f5c17a8347142a03241ec8ae9079600ec01f827f32f60b0456f86f70f3266445654517a5f24e6441e8ae885eb27cc19a8e5880330eb453a8af10f0218dc50a818f00321f8c57486dd2732249448e88e911e24c8c17a83d707b2145c1da80c98656032228bc03b007e09c43588277287a269456f82c131ca1aeca4542f5856a0bd44f99531134900661d68af114ea0d8403c807d0b2e18dc28b860d07ae00642a9867b1c89006600c80170b4e06a2306c03d007600fc15a920920b2447417a89f3134a0d3c14c926707be490a2a9c03d2261145e1d68af114ea0d8403c807d0b2e145c01e913304821eac5ce8e448a2f296403e801d15be10a495c841b0c1a2a3a1d6c637075a1c6c00c8017326e06a21d6c6a1075a1f7c0d987e1155e672c48e940b14a61b7469692ed150e657c550449588364e6a1d6c7df0c6e1a843c0807900ee00ec020807b00fa154c506988b0f4e1f842cb896106c20eb428b8a2b092a1bd4968987526921d94253942726bd145e00c801700360074a7a8a50875b1e0401e804100f601f43518ac10eda184c56987990cd64e7489a92b5234a4a944898517075a24222a9c6a11b7a1a842a989233395154e35088e10aa61e64338939c8aa701ec03e988b0af21e0436e87cd19ea249c3f885e109a21ccc47387bb0726291c3b692d104823974351838730ea154c37a8a1e8e6701ec03e86670cee1db455d849514511a8653787e10fbe298c53686dd277e249447886a10cce19c43b68a6a8d43674451b467b866a136231bc67b0c6d1a763d199828d371df4b6c467bb11650b4975833d0f4e0f5c32ec1c9071518de53a8af12aa64f744d2862d9c8a568c49188ad312626fc5474225811e038c1129a08892b00fc02086f5092918363d681630ab614243bb9594892b1a8431f44479c424cfa211c36130610d763d68013066a19ea17ac311311d0ae619a83a109b10ad6009833532c103261968e588177014402686d50d920bd2021c049008a457c8a290850846010c064901705720d7437886f5247a02ec8a1916707aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc16782d505b212e4581938c89733dcc1ec8f9a859f152c374807700fa11e42778637287e28341e292808597152c31b87890e1e01dc03e847909de005c00c80df007e3d2484f92df124a63f416c920c857b1b7c31b87890f86131436f870f08be01dc03e854b08f213bc01880170032037c00d807b124a247444f88f10e521c9433382bd09723ac420a8b0332520b2c12190a4857b131436f82d5059e3ec458140318c6e152c018807700fa2ba452c87890dba0af455a84f3099219e451992df124a23c433d99d08cf300c436e801913a61c0c01d803f00824e6449288f10e520bdc17d89a506031be418042bd8062152c5748a590cf224944788637123a4c8c15e867b8cf62bc215ec0310dba00644e987030076010439282bd098213142528a328cf700c400c89d3007e010433386771596136431f8a330dee500c17d89a4857b00c436e87890032274c381962f0e4a0af42628a1514660cb413d83b50b7225ec0cb8aa68cf300c42a58ae90a8a18da15ec0310032274c17b82fb134a00ec01f82bc8cd342cc16992228cbf199cc714637806227cc00c801b003a01ec03e89dd0c6e278c2ec9643048610a49d54637806227cc3f089e70a9627b436e8d2d13c118b63d394808a9700c43ef8a750a9618dc1e280310fbe26943168af08c6f152c0188019003601ec31b87df15961bbc41b987504861d943ae8abe8c6f1f7c31b86690a9600c450a83cb04f60cb401886e315e21e3401d803f0de60c844bd82c10daa1f14491891d26460ed40c78197154e4f44547879b14ea13e433d4637806200643ef89d28a9700c42a587df15e1152e018854b0fbe197c01d803f11e600c4020807b134a18dc97986c30c86362231bc03b007e23cc01889a5142a0cb4018801913a609cc03c803d00fa29d4ad1891d26460ed40c7863703de165c1b08e452239197e33487df0cbe00c450a803b007e23cc4d28031065a1bac3bd87650f2629d441b8e452b462b7c6bc8923312e0e4c9d98a8e8cbf00ec01f88f30cd21f7c01889a50032274c03c8077008201ec03e92f30d86197c33c8acf106e18fc53a8adf0cce1c24c4a95a28cf300ec01f88f300622694104803f0076410c01e910500620f848d581b112f5197e01d803f11e619a43ef8031134a4bcc36186c70032274c13986eb0ef61d943ae8017003601ec1c4838b048620dc56582092402481c3e2892511c62144ac5949b0cce1ec417b82d50e8a197c90497df213919a6018854b8fbe27ca2a4c961155d144e0d881ab2039138e1a986a08823104486043fb80265a721a9c6770cd62b4a1a4c4651ba904d6009930c81930cb4afa40318032032437f86dd0a9600c440b80310692152406486ff026a0becb17866706a65f9c1fd84d90a262a649bd881489b300fc02098d887f704d406486dd0dfe0bec1a4854900624e6449288f10e52130401d804107f50d4e06486dd0dfe04d417d83490a9200c49cc892511e21ca4260803b00820d4c4f283fb88de129c361990086a72784018801926f6138c4f1413581920d242a496c701920d24018847b026a65644c94135937e00c61a4854901921b74018813506a652344c34353826a0d2406486dd076627ec1a9846f1402121c4fc435381920d242a486ff2732249447883530dba04d41d98a070df200ec02084a709821c9433b8a1086a704d415c80c90dba0d4c1d989d686a704d406486dd076628444fd834909b203243cb86dd026a0ecc2a49399129e248c09b88ad11c2624c1b389fc826b00c41a480c9003200fc02089b913021be409a89c309b254d431f89cf1352199c3cb8545124623844234135803204d415c89a8826b0d24018801913021be406486dd0dfe00ec01f80410a8a2494478813533761c9c26082f7060363cc25341358032032433b89ce80630d242a480c90dba1bfc00c80310cd224e44dc89ad04ee568c492892311c62144478886111c20ae44d4832d107a0c04181885913860fec104958b0cf20d4c09a835690b300644dc8349007e010437a84d90c7e273c3338797108f0d9c99f89ba907b006401f80410e4e526c33398d9138519a61a4854901921b7437f803f0082230417d82b913ae1f14bf38925140e23c437a98110c7d15263bd87870f0a1364533451393c25f9c533447b807600fc14183c52df90d2606485490cd220f43c3871f003201dc01e803f00f6211c23d89d927ba26fc4c58329143e144c17d92f90f3e13e48868ec92206248c1eb890b0692442a423c8170a9111ee06485490cd220f49fb892511e2214436e86ff0e3e006403b804100f6211c9ee8329127e09cc17d8729054211ec23f8f6f0d71211e06485490cd220f49fb892510a2211c9ee999f1309211e06485490cd220f49fb892510a204dcccf80c90a9219a441e93f7124622b44df93dd1326624c4d1483d807e286c5ec93dd13c226444ac92f910775f84ccf481bad8e5c72334c0c9003226c44dc93f7123a4b6cc2189ce8a93032436e86ff003215242a5c515139d152606486dd07660ae433485491406275c2a589fd13f64fdc49188ad1422253c39dc1373125152e0f789fb3182063cc3f854b140119a606486dd13ee0ece1e683b2857b0f1415e45498bba032438f85488193211c0648019007e010440d82b90cd21bbc31f873b13c229bc4dc89910c86199c53592f90e1a) (ReplayFast.packedGroup 6 0x1d1a38ec9a315a226c44d189b50e3a2b7456886f9127600e404989a515361efc23785b92b8625824d2c6dd134926d64d18ad10fc226c63be9399124622b4534836129c1268e4d18a4515b226b63be93b1183d26a61d083e4934b4fac52249a38fbe2b724d0c0330072621a315c7850c55267e3c38a68933b05ac20795b126a5005e00b8eea9337005c9924997802e38b2191c0170645265600b8c109327005c66f445b802e116a4c8c0171ab516c600b85b08ccb005c3324409802e10224c7c0172de5263600b95fa9317005c9934987802e4cca4c2c01731a9260600b990e92f7005cb764961802e62a24adc017282d137e00b84de82fb005c0be4959802e589219dc0170675254e00b9330929f005cb96493f802e571a49cc017294d0c5e00b8316925b005ca55431f802e0c7a494c0172889246600b92d491eb005c49648ef802e4b5a468c01727bd230600b8918917f005c9a2402f802e00ba045c017011522ee385879f0fa24bec5a245578e361c5c1214413802e1154a21440f82d6053a10cc089092e601410c84128437155c0428089028a052c015821b081d22de2ee8dca89ab1b7c26a47cb80261f2a2fcd33d0bf113a608984e885531b6c15442fd80260bf2454d737012519f63c48fb487a70f4c33e488f8f02557243ac77d2d2d1dee3c7877a90e31e1c70b43bf88660efa1eac2e307a9216628188d0908f1e9c3ad446d8c3e11b241ec6ff2a2d20de0719a08880f1bc42034817802646ca40ac01312b50dbe009836e86eb004c1ba437180260dc23c9c0130f25010e0238042862b0c5411b82ea8f970cd4bd6478d86c267123bdc32d2b551c9e3c795aa8e431b04ca447098dde596a373c77f2d191b1e01c94ee8d57335c04946a38dbe634a350c01708b209aca2f467b84aa5cc233cc6330c6f195ca56463380265fca2e6c2af2bb1172623f8300875f1fbc439832d2ac21aac1d745878f1e56da2c0d6c72861152eb6399588a9305dc0ba87b68a4b0f841c3451fa9065bbc23796b729ee5124224844b26b6129430786f90b0d0dce009837289e700d4078916a841722fc10544ef802e57ec2af44e3802e4dfca0644d9802e341225cc0e51f290d66132877906b2587c31986a3301e1c4464044ad8f5a058c2ae447d8836578a23dc3872b020e2a208c77d0f0e379a1a9c77d0f124fe21a8c45515dd0c060758e3e859f061c2c042cb8e0223c444f84c52a050af607a87fa85731b8413982fb053d0a1613b832d04121e34373892512462474471885110c24c8c974829f00ba0a8c7da8357076a10fc12a81af02e21c82060c0170ee25114a07407d804e00ac0d4407b82da05ac93c40798df20a1406082c080ef05b40a8404189a21314681403f8a4a1d2c28f403d90ea21dc46789292826167a01dc28905d900c68e290950966470a00ec017009e51d200dc7872976611a00bc2b9002d006642889250f91005e00b80310c6e152c00c80770076010403e87e109e6006c01e89c914561c3c3c4801d007e2b0437a8a6d094e11742378a9d297e4b7201fc0410076005c2a58a2b0032272431b99fb0412267c23d86f9141a129c13d845d10e1007603e854b0062005c01e8a2b0366007433384d915820b2c1a9403d803601dc03e854b00621f8427980170c6e006401d803f00821c0403c89cf0b3228bc3c486dd099200f43e18667124a13644788ac70e525f9c17b8301134501e600d807700fa152c01887e109e6005c00c8079007e010403d86dd057a199c33b82cf1362288451184c90c7e165c50d86f706c20ca44c582fb24a50b3e01886dd057a199c03e854b003a136427182cbb252590c21342bd8c6e1e0c00d80310fc200f63e1892511e267442a4401b80ee01f42a580310fc213cc00b8637007601045268a171482294c3c486dd095a1f0c49188e10036239cc978a3a8037199c33b84d91485005e01886370a96006401f8041002e26d452687890dd21c0c3f08a4114a6134496f801b124a263c47887250cce19dcc718a428037006400b89b50a96293438186e90c6e1e2403b807d08f213bc01d804100f60a4c13982fb065241349268f7308fa1f2a00bc0170032152c4e487010c6e131400d89810dd2117c03b807d08f213bc01f92f9124a226447884850e520a5414c8f490d71006e00c854b002e272426287010dd2117c03b807d08f213bc0188637003600fc03d803d2ade249444f88f1096e1c9420a8667057a64a412189c70c8e47d201ec0410c6e00fc907803d22560d3c93883d7250d0af600c803f0082199c31298f0802f0af4018854b002e131426187e11555005e03b854b003201ec167832900fa11e4277801701be00ec1a882cb053210447fb43518dda09cc03b854b003201ec16783290e1e01f423c84ef0c6e00f401f910f23f63dcc1a89415124a1f1215ec2cf0a960af44cf44118076413416a905e859f00c431b854b057a1e2416784c3155612e433c84110b9a172454094bd1539104603b807d0a9611e42778031002e006406f803b003a0104b668429082211fc7fd46798062006400d801d00f601f425982db0ba25b341218429245512e615e854b059e130c5558031007601042e8906308fe4a62167c54b0c6e01dc03e847909de005c00c80df007a0b2c167907f069e42e41eb90b4859f0af42a586e90c6e1e2403b807d08f2)) (q (ReplayFast.packedGroup 6 0x47648f081710096146a605d49121ce06b48064bf99ee23af25efc6dd10992f6628990d8973f407c0d890da959b0224b204a07835606b4808464d8c9a39ec5668e75035639e237bc6f72dfd09ae1358a0696ab40540d890d2817b02f49ba4b4582ea4e02162c6bd0d9e0b1258cc6bd0d9e0b0a578c4f5018d2bbe3609544860f1aec1834a998cee19c46bd4a97952e2a624f9c71f13e627dc2648b4c95d3440482081af22f52b7e225842c95bb06bc81c4adb83623fe256cc33506e509be1c3970904dd2b5636d877f2d125b22569c6ff24c109be500826f01152b468fc9233069e4432567c6c131e52ae6c458ab895971b74b678544958f05d4a0f4ac38096012402290a2957f00d401c8033200d2aaec2f81f915552aee1bc87790d9e2aea540ca81157d2b0621a843b22b12a6654c90cf02d643c2557cab1155d2a060788a80957f2a0407a80ed20712af639191e88dcb307437289c295770bc49f94ab98f4e11ea4cec7a701ee02644ce4ab581e6110ca374a8781e22a1a535ca6b150d2a5e0b78a968b4305a42d081e094d703d45354ab184ae093c12a8aa924092abe5548aa6955718843bc4aa9848a5c5c5224aa784a209648ff4aa19072083a54ec05104ba022a54dc5df24b904fe01a813e92eb09644ba4553942e154a54cc17102de059c89d4a07809a281a540ca8101d603cc8264a81a06203bc8dd40e39502424c07190308173496405c924e952f05d40b490d0951f013407b808a950f577caed90aa8247113c0914a8181d603947f84a798dba1df49e341238206048a53ac6bf0da212a2537c71931e929b63be89a485df0a2ca5882ee94d7039c84b4a69886a4aea533c16f03c1298e96285df259127b614c89ec94bf039c0768fec933b559406f4123b03e048a433c6210d7a1dd4ab583728173012c05c439f80720e7c433886b10f257dca104975888a5e82443c2d105aa41d240cc11313390fa61f4802e87ff0f5c1c5400982de59444ba88190012221c1ff4a5d8896151c52cc1810b29294e3b88767071529462ee87bf0b7e3f92526c81f2edd146e21d851a869b149c1a648138d7a1b34253434d89660d3440983be948f291c91a824f2405291e128825523f929165228a4704ae09249134a47948a48641269238948b092c12c8255243d290e08d9942948361ec99d86f50139003e02284b3086a003a51dc18108b528de12897b510ca219c40f88392f82053a519cc8d19820f346124a2f82ce354cbb743bd877a00ba45bc4fb116d28ae0d984d109923552514c7a90ab9289e96897f729ee00b4c19460da06a1832006c2d3001926ee040847a918f15bc46399fc919b26ecab4474b8dd609cc232870f144e1ae4466892527161d2c97b4a278eaa1d24b6e4a258efa15bc67a489b89921c0423284b711364e62511c77d19e9164638586e904ee16443e4874f33722492510c1c7062e0baa50fc4ff29aa67f2240c6710901278e4f18c1e8f1f1e3cacd44d9802618743d596228313062408384d89437659c49f40c18eea03023a3c2770e8d24de3758936932f01344cb421f83ee087a50bc17302ee05e48784a1589660d34409841e9423040c227983c914b115cafc44d78876229426b445383ea0b9402884530c6a48f415288d1302d02160429992941f18543d0856509f2106c48488b32735283686f91710362408a505c1af035a43d2503c0fb0115280e28e81a885631bfc1584a01809e01441c349fd91324f224fdc05104c2022a4fcc16308f519ee0ba867a93ef13442618b6c93e72e7c5aa84c516cd27be82e91210362473a4f6c6251385010602095911a6901060208cf1099233a24f5c19709e127a6127938493cf607cc1081a893cb189421f95ce93c724d43f8931693c31e3c50549dda40e49941a7911a9387305c3be89dd18321f1c48e92db183e2f7a230c4610dbe13444e1859c93bb27743f08c0a93bb1f7c60b877d32da24944789575182a27745fc8bdf33a219c4b218c1293bb1f7c60b877d182a15bc67a8bde923f179c48f87c88a5324bc3f795a687771e6c9d488e12b06192429487b2868b08841b7419f868a067c1dd49d98f0236e2445c77f1116238431487b503fe0e4c1b749d78a7e16324e9c273152d273e133826d06e5272e37493892965272614c970e938f03ac0d684e8938b043c732440b892e102a4e1c5e7035a63b24dfc0f30f6e1ecc2a4952493771abc356946289231b043648491013a61324dcc33506dd16be01a816f01e21faa108c2570b5d0036124963d101a0344005800d042126d607198df106d26c6224921a934b1184b7092de842b08549fa49a384b6639a4d0c51d13191a4e11c86933299267e0b192d104821c64aca8425131a037458c40198dd20064977499983da07ac045496b85f661da4b0c0cb019a008cac748638f12218a49dc6dd274a656238ec7890e3918ae01b80390dc618aa486c6e913424f2c3e2482d921a4f64980471d806e00d4c5141b78e3a2664375896b006600dc4cf87c5124a21441518273138a09dc2858927105a00d4c7581b6909b1f249c399fc8e3b4f74285871d006e00e401a884d157256844f48789065a218a38eca4500661c7451386e912762aa498c8899124a4b8456c493b92761f8456e493b8e3a289c3748a45138a1c3c9f78a9b265e142c13d893a8e3b1c7456c493b879a) (q (ReplayFast.packedGroup 6 0x7340a7931511de46548e69153138e416cc14967f269a1f92477c307029e23bc77d84b9a65a35e488f91952522473485e928517462d0c0b983cd09713bee1d08dbb866a5e941b848ef839e053e0e58dbb060e053c47785da829f47349488177217a03940f3882f103e202494281c922a6053c00585db01a20b5492295d91df61f926ddc1cb060e072477e83a11b761f9277ec5db03424a448e69153217a05dc07281e7105e207cbb78149223d084e1d08213137132e61d08cb913713bee0e487bf0b5a069477d83a126a2620c26e4efb87ca0e1c77b83190e624d7436b4ef78e720f9270ec79b1c393bd63c4832d09113bb62b28b8c9dd72dfc2b78b729dc7040c7719644902353244084ed79dae432a771d51f09193b8607984e8860f0c1c94a4edf89ce3b12183c3070bb53b5e86385df213102f607580bc8937126c99d4ed3855e0f924fbc9f313ed3b1e3c38ede9b1365645c64307860e1f925abc08333e92c46120838694c7004cb114a4d94c647c24bac17912e926164c285790aca31c24c2cc630ade3162183c8ef060d23d6d01970691771c54ca8474187421f2a39bca4d105d0c1e758830709c2139c76943078e8213043df830706321c5439b873d2dee61144c28d892c8a1b5490d82ed089e325c1d083531d8e5c243b6863f16ad0c1e4f28741060e5e940a28023268e073a183c74109821efc6bc88f5060e3b1c58887871dbe2d745c688bb16dd23d6081872f093d0c1e379832115de0c1c47a47419dae4a5418c82c90e3e1efc2d681cb2ff2591439e87409daf4a544f29615031e1efc2d696f709823a54af9988307423b1c1a98ed71dbe2c7c9888b489dbf1e5c2bc99b69daf60ac5898b2701922cf276ac44f08920fd2769c7431da33b141f24ec98dae02742724ec78a5e4a42762c3a7074a022a760c29103f60e1a3a0d245252e416c85e82570e812d5e5ab87c3123a249c96d87f1286217845d7856f17113aee950929d0bbe474a75ac797276a1ed2759d6a52e8a1d12477c1a711dd13c637f84f08a5f14bc6ee856f0aca381a6adc6e327250a1e1438e3c80f7356c03d913e9d634a448e685df2519344668891ee9d5b139c270808a93cb021cced425384a62792688d2c30bbe4b1a62ec599025e2324b2c8c5d1a213aae07e99f09d2b1cbc74a49958d9e1dd44ca940696ab2d5489f4ab98bb264bc0b1871715712b6e56d909893ef27dc5ad4ea39d4643fc81f81af22f136d67558db505a20b547f74db59b6a3fd2755c887035e3a9675282d105aa4222752d08d05a645fa443c88722120b4c83d4ea39d4643a40d6900e9d4706c40d5902a9d370094c0680de9d2f12a439786d6919b13ec4664c5d8766317274ac7370dad3a3e22c84550e893a3621a843b25513a2e74591bf01da40f2745c0f101d6413a744c093087e10cc7e64e8382c622f611b838690ef21dc45e49a193420e2a740c6e90986247a719c7051c6539fe3c48cae9cfb1e74a7194309cf31c5406d957a9cef1ba41d94e75a7d24c0c3e34e73b2aa48f2732c2d50e81397ea5a958496232cf4589893715f90a164928285162139760b199f29b0b1b746c293be9cb34c2441b4e459c8a171220ec4350839395e2cc812f1ab939561f38433084139460d591149c8b5af42df4e3f906237ca71dc1132ec138b616083ca9c4326341c54d7f9afe0e1a2a9c16f0aa525ae370896a8a3f16e428f4e178dba674270ac2472ba135fe0518d7e954f059cb354a5f81fe297a368c255154d102e227840a89231b442484df1848e58aa1a8c60706a1155e12d85569bab175cc7441178eb2045a271ca0109c5034e07280d29b971e2472a4a9584fe2a52211c7810845084607a82109a6f1bf469b49858f7e2612332c7a90cc926ee1eb89ba9b87012c02290c297b3012c5ec4dbd8f921e1c7ed49bb87b626ea557d513307e15824ddc9bb280a1c7c6de49bb955e02840e381cb0d121e94ab296cd1376037a557c3db1b852aa65548aae9b87058c38f81d71b7b17643f243b7876e4eca6dcc16303ad36d616990469b13496c4c248df88861a12314c8df0c513606961906f08fe4ada6bfc2e726b9336615b93430102088254cca9919b135ee26c932c8d771aec36182ec957b47cc55e91c0827705bc09d4d79a23e47340d591949ab705d40b4914c9aa7469c89b81ab23dd34fe07280eb1fe534d6aec98829a5b05bc88c4d2babba60bc80c4d1582860e2a682c1ff0571336666c8d7e991b046c0d44a5faeca599a071ca5f01c52e7e5cf81ad0356400256ecadd21c632348b94add95ba32340d6900895bb2b7487c421f843e1b5a289c51322d1340e3b087750ee624b252fc0f114bd339637c82c2950f1be414082c094d72a1c535400d81ce003264bcc972399337e12a942285670accc3d4c0b84ce53fa28dd1c9237e095428d42b598160ad266bd19f225e06ac8f340b9a21e00d405c400d82d6003264bd05b035a4652640cc81237d2f66023915c940f281c64b90ea8a272f6428981ad1ffd325e0d8902c991b06ac0d8902495b72b6c8404c81a09e06c48894c258d7a1b342514c198d7a1b3425543bdae02067c1de4c179032491260ac33506e1304eb8494ff07110cee19d837098231f842c6433986720dca558c08300fe164a2abc1f50aad2abe5578ab123ee094c91c451ba1fa40f48e491e722ee) (ReplayFast.packedGroup 6 0x14443df87ab0eb62e741d084d92f4a08fc1208f1b0a1a26042d8898b03aa4efcb3f83d5124a144c478860115ba13143918c4b12d62f5a17fcd9d1b9a1eac19a875b173a0e84ce597a504823c6c492837318ae2f944288d0485631e7c15882ff1a2e06cc68387ab0eb613e42b49301029a4ffa17fc2ff073a4c0449793e70fde67f42089398873b33f49bd8d0085ff28340f785cb0a221eac19a875b173a0e84bd2823f04823c6c1b98981185e2f1c0ff8ce904e60062158c2b12a9a06cca88839d05fe36ba1cec79f26021c2c5ab892f27261fbc3759585043a2fba17fcd9912560aa2158c79f0dba1bfc1d993930a2a1e1c70e8c62855307bc2e585110f560cd43ad8b9d07425e9411f82411e360dcc4c08bbb03fe310c13b8018819303241548c931a3635245888d4a855303240a482a91c0a38dc0d99585115e624a154c6dd109a0aa4ae68ccb1c922b846f442a986a64e6449188e10e021b741548ce713e227d465a8569267e13e4c378dbd0cce1a0433f81330eda5fc461584cd05fe3612154c5cb06a64e6448e93231246238443088ad124a23c438086dd03de1914196871d0552188c15884f9026e1dec45398931b7a094457985670ad64e0c1ce84cd10d62b2c46e868485631c040f78e070f360ac4cbd943d11f61a363618a268563172c6329975031e074c0ea96ef2f4a59fc6b382b5098a180456e42a9a732248c430871d065a2384456892511e21c0436e82a909f204dc3c7877b114e624c6de825115e6399c2b3856b0c4a4e0c2668aca85531c047038dfb0f3619dc154990b0b72359a0a4cca91b3a37345888dce819303241a9814927624c020a4cc8b19fa341c5888d0881931e7c0f782b10f56032435b89eb129e5fdc3b6997b14de00ac03e868f0d1a0f2c0a4895b0bda35e2588c6dd09f22b8609b85691b7903262e5879f15c206cc58893010e1624bc28a87ef0dd656145f78cb132f603246304b118f3e32946cc8b1109f204dc2b492d132f636f428f8bd296af4c04385892f0a2a1fbc37195851bed2c4665280c918a52b863cf8353327527ae06483b30dba331a4a7cc790e6a31ea472c6ff0a291ade15886b711b75fdc3b6997b302a2c44013807d16ae0f2c996933b0c190ac63cf819713d6555c15846b78f3e1adc06483b30dc6331235bc79f18f2309c63b86ff0f12356a2cdd9ab11ca5a1a060c59b0fbe03022cec19709121aa42ce459b818216640978def1ba659643be9399124a23a446d8599025e37bc2eb96cd1bda66ac6c944898f8a2474a0581970b3a166c35b87590911140630b85011215236e6e98ddf109a364a060c0c109b923264a7934c81830304464478b87ee53f2236c6f305064cbc98a8321078a386c16143ada792226449293be86131e241d640c188da03041848c5d2aa65484b89818f0f164b64570891d11b638223c5cc03177e1c343f9446d98ba1a1c06043098f2e1662060cc5d18a203047048e751b41030662e8c0d18a23e145d083090de22f0c14485bb0e2a1e2c18c846d293a030417680dd005e5c24c4885990dd6351c7198514978731746288f8517422f0c97a4539829a14e25e1c79f25b61f443868c7509fe178a570d2f50f3e4b6c57095e50fa12e866018bf71f0e2f0a184cf8518ba303462885c117a20c2414487150f160c6417696c10bb65c2492f906f0532485a184cc5d18a23e145e885c1174238246b58c6906121bac96c870d04e62494ca099571d212e865e8941d0e1a31d46148ba118912f466018bf717862e845e84e1b8b825e24c7d814e98a34cbc6288bf71b421bac38585150b310c8e19182891c7931463cf81a7285a314449787ef2b4e16626dbc6772b15246648c93d2817711d423980bb005d30366db8c0d18ba24ec6f7937b0d0e38d2606cc0d1b6f386c6e94c0d8f3e3e1449d8c0d1cfe1bac6db93929f0f1e24a88498f834e5bd44c74f85a7ba3172165c6df059532162628c849efb0cb43c199ee9eef1e7c6ad4e1d8f5609045ce4c5d919216643be8e1d1c3631743f28f771bda596438293929eef1df4c8d8241335a3ddc48e92db1ba64c046c94f77a71e1f1437589c2883319c453c436b8f6609240bc832d08320daa7bac6dd0efa64aa15ec179086e0af2556c78915593dce3c4997c9ee31e1c27c954b2b0939fe3c38e7e9edf5e941b94f1b87921f2a510ca01162209040ad8a20973f2e7c78d409f819a4cec77184a1091e1bc404f84a285bf0b7c1c34f5f9afe073a70ec7971c39354e2ed8d529ebb061c74785949e9348f456c4f3da74e3cca794d7931e493c9e36e8aac8d4b1a943e44a0db31a4efa505ca0d141640dc0d590049e331dcc3b48f189e3743c481981af22d9268628889a09e331dd44a785b69e1f0b5416d921c9e17501c1e54f099b1e15e46d44f0794023882409c09307ee204a780c265070d3bfe6cd856f1b1d3bf612a825724d51a5e664856f196d12e625c8d590af235c20cec6970d2a022a002c003000a067277dc44f2a25323604a8fb68d934fd41bb46c18d821b243a24ba3809601148624b43a9ee4d7cbee42df83f60b7c14849c7804e537248dca51094123be36186cb0e8912e62b785651ac9053e7d2814f25290c1e04d8c8c829f0c1c0a788ef25c612e4b608c9709b912e68e69195039e12e41a3891b02ba056c0a2911e91df176c0a7931511de)))) (q (q (ReplayFast.packedGroup 6 0x8d611a83d50dba0eaa11ac2350366301472391271b5d08d636e97030469137e6d38bd327d513565368d7285ff06cc6028e471b5e1e6c3be86eb0e650af663e8db31aee0af460442798dba1e7c37f851527261e246644275803603040f793dd2f5e069cb9d85c321ed005620b83f9002a06d617f8e2e802b1b743e48925113200546d58d732792300200ac7c91246238449288f111321df437f8e750f2e32746a78a3d14722f6c4d280b50eaa14140da994109aa15240f3827504f20052266c6dd0f92249442884cd18e635ccccf8c00899b39d41548d4f333e2f6a20bcd9f17ea35a41d68e0e87ab11ac0d943ab909a105c2358789194d08d656982350f420eaa11acad3075608d41ea8db2846b3dd411a8c851ae911ae5e9877d082f13fc4269511134a355a1fcce311b524fbc6b843ab9c821454721439d85f6301a1abc8cf126a307a150c6e105f609cc15043318cee2b52166c6151cf90af626289d284fb262c460422b8efa1eca099d2d10a72565200dc0c10fc6006a064c7972b5d02c69ad842c803703043f080c90266006c7178d29151a2a446d58e2b15a638c430a86dd0efa19c43cc939914f2249449188e911e22384c7286490e4a636c3d98249082e133425781790fee1ae4424827b04fa08aa00dc1330192030405883ab073a0d5c3ce87050c2a1b741d983f91b5228f451c8d9f057a19c40cb84fb003629e443a82cd08d611a4124833106661fb21fcce7507f2384215ec6dd0f3a1c146d48a3d14721df4338939914f2338c43a89251246092447488f111c21924cdd82bd31b502c60588d250a160fe469340b18162389cd088dd881634ef405843f98efa1602058c6dd076636947148a7f18da1df49cc892512462264478886111c2375c0588d6d27ae26043bb876b047660341c48b9d03fe0e4c33e8cba81631e5c0db8a7d0dba117c2628d130d464f24a0199bb090a387c1fb83f917f61a0405894d32a6a15ec65d43ab9a4a33fc7018d1c873b383473a8da486d7233c49395a682670304064813306d606cc6e68e6b08361e8470284f92b0a15a4492892311d222d447088a10a6a61bc114814d07260e1a1b5c36b1a16142c6a585511a350dae1b5839d07560f5636e884d0b3639221d5c6dd109a390a1cec39d06d60eac26f83d51249137eac293990efa381a1eac89911d266ac6ca88a11cce08a410e8b9d18461dac9e493d71b190eae3d086150dba57243e2892511d266ac6738e0709f23dca1cec36b0dba39b43be87c5124a248c44c88ad11c238043cd8569267e223cc4996c90cce0fdc09b8e6119c2674cab693c91b0d0dae36e8ad31b92296c52b8dcf0f421df43388a790f8a249449188e911e223841dd98e50c921c941b598da859b1e1caa599ca846b1e7c7ba8db082670324099850b046a341c0d99301083624c445a89031a2d08d62858235105a19c41ea42358f3e3dd46844133846a06cc0998529260104ce3be879f1b8a18543828f771b7e366427c95850ad23dc44928923123a0d2c1958851115a238496d8ca53126223c99f986f27f6004c0968133087e19d41d598ff0db232945258a4f07420874bf88be106e607fc02e423595a6283436e879f1eea366c3c39392819303040648235059a38bc6948dab1c261b74380819708ca38c4ad38925123a23c4a05859f0eaa4f6c35c996b18e50b3616683579c1e0bfe73a8da6859b1b741668d1d27d633fa166c6dd07660aa437f87ab0eda090433382ff1cea0b3470842ff8dba0ecc154876d0cce09043d586ff1b520b363cb877d14f21f1417b892303de2e74cbd86bb11c2236c47d8a2685531b7462793eb18cd08d611a8e2f1a5236ac718877d1bba0aa41ce8cc085531eac36e87c51246218449288f111322a4c19681370ef60d5c1c981ff055235cc9eb89810eee59e2154c7010dba131468986a327921c9471283f70cbe300211ac2351a4a2a0c2e58dd90f0e06cc49595850f2e31bc491876d25a25fdc4708667089a009cc0987b5130e0e4c5104235846a349c3be8d0d2732247496d971d12462384430892511e21eac3cb89ff19fe1bfc36e85cb03de0aa467685b91302147cc85823f33290aa647888990dfe1b742628d130d464f24a0199bb1a420fdc5e48667043a65ecc718a33186607fc16688a70eae63f211ac7ab0b9607bc28882a927ae16e44c0851f0eee324411a823f0712137cc5986628553172c36e83b30ace672c48e932325b6248c470892511e222643c381ef0a220aa42b584c51a261a8c9e49403121a66ec1fc82570cce1db44de8bbd18e231ac17f821d0f2e5c742bd8a328ad71eac37f8c471ae24b44bfb943d047a1e5cc09802707de09c4c5f88c08553672c49188e1124a23c447186dd07661bfc6d48c4f1a9e0aa43cb98b911f665eca1e868d1b45159e36e8ddb18b2363c3be997b25a21f145f3851f124a27f46ac40c9819203021eac1b31a121b74980892f0fde1f3468c42ff8dba117c26294032792121405894d2856322b4c4940c981920ac417f8d1b1a1635243c386dd2dca0e7469842ff80260bfc70281b30f560cd43ad8b9d07425614bd282411e36248c1b98c87184222b447081ff247a09ecc7f80190dea362a17fc2ff0c8a1b7442687ab066a1d6c5ce83a1073a5e9478d8de9321a30241b999cb04f60bec0ff892510a255621cec1ef0b96) (q (ReplayFast.packedGroup 6 0x339c3be9a00817732a44ed89df192a329c3cf92e10efa15bc491950d0bc2179447084d3099e077447387b7007f0964bf84019802a02ecaa88925123a238c47892db2646031406c8019007e307ca188e29099a65ec3b68bff0cce562c70b8e23323606ca01fc01519fe36a4196879727461bc46d495511246238443088ad1e12363c1158137114e199c01f81ff07ee189431f8da28033554448e92db0032307ca188d271ae212fc714859132f62ffa00cc0152aa2247499192db124a23c467f8da91a9e209c3cb8c4f02ae369ca1887d11b4a1ac4cbd991b17b6368c104801882af5a6c2688d370cce1db46d240d9802a34a419680d927461bc471895511246238443088ad0f1217742978ddd026e229c290803f03fe1d441fb822b0cce189431f8e2481b30054aa8891d281636ac69499f71c261efc1968a9301b2249444c8d730986117c374942b090a300405693a30de60644639944f2ff266b454a80dd08e607fc0fa898b005e218c287812d02ba055a0c8c32d2aa2249c3f8891d26461774cba81ad0a5e17a2062c0152aa2249c3f8891d25b6248c43088ad124a21443c480c5032206543858e75183e1f447088a89150a1d443a9932f32022ffc13886eb275a376c09b88a70e4e148410281790aee4e0a0cad431147e36a46d289950f2e610c3e88da70e1a1bc46279935051216ec18c967311a1064600a80c52aa2247496d89251132064473a8c1f1c2235c4997942b17fd064600a80c52aa2247496d85dd2862249442888991b52353c9d18da50f2e1ba40c887d117b609d435886af016a0c64977848504121304b478da2818b36ac3c49551124a07c47178e311246238447185dd018a199c9ee8c012b1638943458e2b0a5e1e6411540c5832a35cc3c4955103e238bc37889270fe2248c45685dd0a5e37742f0813713c2130401f8e13067a50241fb846f32025b0c25380c511dd07c62ee852f19e90656aa889270fe2249444c86e9285666a46008309265e384a0c8c58d08d902ee00a878903e21e7c2a595112a1a5544491891d10c2238496d9323260250c43e887d50d621c3410080bb051a15bc47387b70bca17843338395072e077c2218323065a1c741da8501032206540d58863042201b43fa88d30fd2080c34143238a161db48c9428d94aa371c62a83190d261db4120997b0d220bac1e5899901b63b4205dc7892aa2248c4708201124a238c1d480bb0ade239c3db85e50bc2199c1ca8397079e077c221887b11221a0c31587f9042352e44db40bb94aa36c462a8995265e069c2dd832317c60a3405d8d5500320824c9a86ef1b8108060d98dc509e2314a0f8c0152aa2248c4568587124e1fc448e932311c222d4430892510aa10ac29a85030f121774703879b0ade239c3db85e50bc20e541cb81df1a360cb4280871d08861c7c2c68a770ff221ec0f8821118ca0f4418c924a83e31c743f5881f065a1e24387827b32ea06440ca81ab0fce103c43182010a6e07c49c2841b142a0b72281cdcf0a06569a29ac015085614e4aa88923123a22b4a05858733fa37a4aa88923115a161c49387f111c21e240d38e070ade239c2f086670982640429a92e28a731c7c3c48dcf14b6295c3cd856f2b4e248c49388e10fe2239c2f285e10cce13044df833d297a36ccc8096c30a6b0f644774529879a21dcce3451f8cce385a282c2fb1b09140e49188ad0b0e3672278c76d0cce239a26fc56f19c5135696d9842899b349c4138c70897f349c6b88e7718e111ae3be86dd091110ae9d18014882f13fc2f1891d0d4a1fca1fcc6db0c510f5603e8a010352057471042c38df2246c16143bf87e210ba1d6d42d18dd0eae041933a85ff46fc8c381ad209d0af68e4989f22310ab688c91c903624152154c02d085509e63be8789197d005606087e1002909d66278bdb191e36a211ac7070836227c47484bf194222820dac5cb131d0526c06823b055a4c7c1754015803634e4060801b0fc64f7400a9911046a052406087e3036a030400d9911277e2474a05827508ca39d496e8ddc84eb4efc48e92db1246238449288e90dba11e41d48c9d1b5636a451e8a3917b61e2437f971d0f2e363c27d94fd026e36f42bd843d067a09d415483cf302621ec6d2887f0ce20efc47c4275a77e249442882fb05420ae46c280af040a61c20a4c7e3029206ccad38d47123a3734a0599fc82931f8c36e93bf109a247496d9959029108d611a8cb71b3e384c7088e0f0f121b743808797272508d617f82351c92332c36e8de92b9a2b8211ac235260224bc3f786ff0dba151428a8cc8846b36c464f8545124622b439d8d90802b030400d93dd0fc60054a8a95532e261a1c138818f046a105c26684df1c5d08d611a83d50dba13c4426846b1b9d08d617f883d057a1b743cf894f046a4c049c9851512661d24c7e8d74846b1b746a88bdd10761f2200ac0c1003600540f793dd331e25ec3f1823504ea36ac7178cc11ae630049e6854484eb105c26f942d099908d60f7998f12f61f8c11a827504f237345e9884c84f31b7442687e3029109d613a8d47036509d63cf86ff0fe508d617f827904690056060801b002a4f74bd781ef04ea17b4cc4988284eb66244f742359b6635dc1d68c08802b006c0d3818f01824f743f183d704ea072411a8417002a0fe4281885909aa233c26f89353085) (ReplayFast.packedGroup 6 0xc7c1e284d0863f00642e7860f065e0e54c41415f8032173c1ab860f065e057c18f83d91af10c7e2e7860f0b12162caec8511063d057e00c98c1076e00642e783570c1e162c2c483e509e20a3c0af80f7151e0994c12827f2cfd13c6b60828f02bd0ede00c83d7076d134e07e934889a301f4233c1630f5a2682215c51102c61eb4215415f83ae07540af98b688bb119c22e92c1087e4ab2244d52d06510d5e2448356899f133c80581ad21c9133e0d881ab204d13362668ffd035a435a266c1b10356406a233c44108cd11b68c58e5123890fa62a98a1708d901e656786f900f22a1c1f484a68997285c234442b8a3a10aa1abc01902c60d5a25fc035006e44121abc28d0fca17f41ab80190ab2014c25f851d03a61eb421543cf8f5a0f3a25fc01902c600641ab8605097b07ac0f683e1054f1eb49d983cf0eee0a9a24ac163003111863d6846089130a3c00c446da38e11a60b8817521f5119e21d84432569118604d828f0855117621e8445256110aed05893f02be06a2211c047008a420a1e7c163075b57149d9439dae720f921cbcf051e490e5614783ca86cb0b5485043578032173c2df4353a4d2393c88f4323a65a35e2184c4410ff50c16b809a0a854f1584aa3845a851b006413cc7e10bb2058cc9387a5050a651c13c80810a0e661455c42858bb21f84b2181630f4a0f8455c80892a8e142213cc5d90a22058c28e81d32c860a3cc9387a5341601f41ea986109dd09d6b8290a884e3040415384a0844f06bc88f421fa3d6426416a89848423060ca664203844e099c37a821e8403177427591e723d615bc51541f186ae4bb205ac4b9016a58da0cac7a10929064e0c98d4f09a2369a0c9c4c92b510646275928e826f44c48f581b120d502ee2b28efe812f069c48c4019802a006404b80bb026e32720abc67127324f1470b4137826e32ec2ee87df197a32fc2118caa826f5b343ef85d704f232f409b889b27321054492992911e2147a05dc0970032005405d815703221f7c0d98cdd2b4e1e6c2b7841b124622d49cd8cb083230bd45128cb282af1c5c3d196cd0fbe175c09b846517be06cca728cb0826f332434b8a23198d045e94785df239d02ee04b801901761f7c65240c591ce1a6c48986a933d102ee00a80bb1946137c65340bbad9a1f7c2eb8ca7194a327c3cd877d0ade1b7427f93990d36248c33388b52a0a64a204bc0190176031400a8137012e1f7caa8891d28165c8c0c799f7022e0eb4692409788ca1e2438086dd0a8a132444d8cf52d42247c492891d159636143aa875903be077444f88f12816095c35c84bb2e46248404b80d11b9620343d88a852c5904de09b85230f12175c6ea87df2d9a34940d995511c4e0cb4491891d2b064c8c27b988b30a22fcc63741378f12177409b8e110f1a33d209bc70109922b2c3338545123a4c8c36e871f0bae3754b6681370ce247946938e23065a50e4c458c7132ea063cc28876309ee376c3c5863a826f37542eb8545123a4c8c49188ad0f1238a4285832d311631b4cba818f30a213dc6998dd6822f55443a5891d17fa502cb9199f7031e4c5469240c5802a03146cf81170fbe369a08bcda92b4e248c47087890dba045c6d2887531b608a41c9862d091233fa08bc6dd1b52569c49387f1123a502c49288f110a2226447187892d9a12242308cff1a9e4f7469d8bdb189e36dc15c896b1b4607fc33386f50c7e53dcc9440c59b52175c3ef96cd1b4e36947848ce28177005400c80bb022e055c09b9551123a502ccfe8923115a161c49387f126462494478889f0f121c0436e84c91c2e33d439499af123e199c2b6857104ae077c6978aa3153e03143fc87f71c82216c44199290d0a105414284bd060a0b548764157aaa2248c4568587124e1fc447088b5124a23a43c485d70fbe5b340ab81b30f3615bc3db8dfd0726106c4508ccd0a6d055e2eb96cd11e21c0436e84c91c2e33d439499af123e15b42b8825703be37fc062c2f711d2227c20d88a1018a12f40248229101a033c16987f905d6273208bc0152aa22474a0599fd124e1fc449287891baa045c09bc7df2aa22474a0599fd124622b42c38de4822f3754478889f002a1c0436e84c91c2e33d439499af123e199c222857104ae077c5528aa3153e26543f58809018a390438b87a3059664a46ba8415097a12dc22e846727860e7406840c591d2227c20d88a1096e12f423398068177006400a9551124622b42c380bb018a1f7c6cc40c5802a554449188ad0b0e2474a0588e1116a1e240628d910b3a34243cd856f0456578c67180d98cce1054c94850a818b175cb669551124622b42c38d9b0ade338c6cb40bb802a5544491891d281622d46ea80bb018a50ec0c787df03661e6c2b787a725c60cf41b283fe818b1f7c6d740bb9baa554449188ad0b0e2474a0588e1116a3644a1d819301761e6c6cd40bba81650dc23486b309fe1e243fe87891b363bfc11587b719c619fc1cb81168033006405d8c9d198226b465f40bb8032005405d80c501b24c0449787ef06a61f1a06cc015003202ec06289f513e2339c3cd877d0ade569c491892711c21fc447387b70bc21794221825909960774bf840c588f232a44ed89df0f3e24ec653877d0ade54342f085e5137e244ca8589108177005400c80bb018a4c0449787ef2b2626b464c40c59936))) (q (ReplayFast.packedGroup 6 0x1b5436586d30d860cd4531838506e60bac764433989ca0ce4148457784aa0c349bc83988aa705d42a9456d8a8615422b5cc8104aa038c186885b1046103c5aa45678792003a05dc0bb1e11157e3b5981c8ab3168c2df455382d605e489e45519d1e29622a5d78b1e4914e6b998f328a3f48541a791308a2f112425f45019d4a221c16882d503564242267c035110d1336219843d1f8912fe24c972e897b3edc646808f204d12562c6814e880f177c2034443888611045344407a30a44421eac255049e48021dec9bb18210e769ad8428872b16fc79e43658eea0ffa197d32d07fd068e1de81a3005d09d61b2827486471e5cb5387b6863f058c3d6828f32d2682c2304129825262da187d32d2e760cbc0a5808709290a9e3d68e2085070a0ca8f425f83da07ac1534211899e145a093cc0705f631ea073ca0715d1029e8438d2b05a6204200cc7b10b31003e053800f072a00641f183191cb9030e220844324f9029e05380c3003217541ca800f0e721cc41f183d9192e620c08d828f03523e9c7d292408187003c1f180a7001e0e541ec8319064259fcaec8323039d029e00c85cf00f317542df400f803201e43d6800f0a0e1754cb4939703ca6004571844b085211d42d8809f931a08fc2af400f80320e54007809f02c61f8c25e409f801e006414787ad02c601e404f851103a6075c28e807d341610ac9a884ef1272063412f856108962a3c29c409f801e006414787ad02c6074c03e89a080bf195c336400f801e0f6c00781c500be0f841ca871f00f214da02fc00f00321eb407f83e127661d940b18a530eea08441c38395038a06fc03c871f00be5c24a8f809f24d21cac368851f0999017e1ca86f3001e00643d685cf01fe0f849d9876502c6294c3ba8211067e0e1c50081c50a4606fc03c81eb00be53ac04e987d1e0e101c4fd8597148e039a02fc6c904b666944cc400f80320a3c3d6816300f20e541ce81cb3416003c02f83d707960ffc1c38a5307aa1bcca278765014e140436482c080bf0c7cc41400f873a072c1ca8019051e1eb40b18079316e026c09383d5001e5654b8c944d289e148c36986cf0daa613cbd780830252128cd078631301d003e00c828f0f5a0e7404d83d5074a058cc5b812707fe01f401084ef060e682c0e5839500f2090c32299a50e223b4407081032d1e088c06197af00be1bc43a29621097e4a1485e91cd22a64a34905928905aa05a4127800e81870064147839d34161eb404d83d5074a01f4c5b802109de090c1ca8163024e0ffccd28ed102065a3c11180e10e220c1c0e580790e3e149c14986f3018657fc75996211b86441c8e6924522a64a349058169049e0c3a1cec0190f5a058c03c839d056a325c1eb83ff14a61d943ba9372873b00640b181cf0f5a01e41ca98292d8259fc37887150a1e08ec13f839d07ae0ffc529973f0eca138a1cec39d1af114de29b92848a730f5c1f098828a6f49a492290bd20b6095473245358a6a05d46964535a39205c487e452f9cca42da292c72f1dc5148ea27951f2899147e85e9195250a291c6464509a27e40540d691388a0318743888508892b141c2ac855b0f52241a1e7d1c7231a06ac88b4079872a1f8c2e2801902c60e5403c81eb03da147c3788019092a06fc1e7872b04c227ec45f8e8f0ab10f3e03c83950fc6147c1f081eb079e12542bf81bf00a20f6c00c85010e5e3ab412d8e83072a23cc00c828f072a1bc400c8523034a5422291c7ad14a649041ea45018de21d1428087110a450d9616883648a4764fc62643cf80f20f6c1f081ed072a006424a81bf037a58342c1809b2a561bc4a27851f00a2148c13097d1079d148e47795ff121e477438898e68a3f01e424a81bb0a49143e17599ad2d8111ee3d6847a892b0e543f18e450031119e01a803920fa448c64690e080f30e543f1801900f2391208bc11725250a06b5e99d880f300642878079065e65a203cc3950fc61714233850f0b56068400c85d5072a1bc428f872b0e7a129c409934b092a0a04b0b851100f24e5a28fc3950de2006428784670b56125429183950de2006425384e70baa144428f44958a1e119c24a452389261d143888651272d125600c85d5131e0f2c2ea89ee88cf0e543f185c50a1e00641ca87e30a461254233850e8a470e5400c85d5131e0f2c28880c30a3f23240b1994689e30114278450f872a1f8c2df45098f5a0a3cc56430f861e4e1442d843508762b0441189012251140e38f91d7270a3c7c78e8e948a031bc436084a689e30b54a6544d1806a00cc00090051fd63edc7ff44cda28e2b448868a2f246512561f2977b272d0e561ab839488cf65a400c435780320d5c2ea81ef099a4ddcc00973b092a620c1eb8466892b07bc00c83570baa5adc24a982903ad13361ab8a0900310aee266902e85570aac15d86d681cf447c9229285217a4a4494b9195006a05cc02280e705aa5f4c222954888c31564029893e86af057c1ca42a782c60a9a146c75d0ec6156a113d05b044e46520afc1ef072a057c1ab80190b9e13446bc932d03a5057eb9d84f102be0d5c146801931061f942e786070a221182278c28d0fca134600c815f07ae181c2e783ce861316640978a6114ca0c221dbc5df226206ac8d0415f82be0e5614687e4863f4d441f2415f82be00642e783570c1e0cbc15a988307ae) (q (ReplayFast.packedGroup 6 0xe1c3d58214823f00044d4800e81cf0e844dc400187b60002066c073037e071449640ab81560484bd28f3c81871b1435e856c81575e9429c407b80ea01cc48a400180f6000405587e50392175c06140cb8ed20d92055c0010eea0f5c9d980010fbe003c2ed807b039207341e983d707921da436287750d7a02ac3a292b3071102aea1786cd0d9e035c3af80cb0156266a065c09307ee1b14310861f10ce0224039808109da262c24d864c81875e941ca407b80021da403d40b9866a4dbc0738386813b1eb4531854d26dd00061ed8000806300c42b78bcf1d022f6a018cbe31d022f52012c7a726dd00060128031000101ee3ad800e80631d9c007835b2f4a0ffa000c07b0002003c012836906b60d7c04e856700625e9400780130ab21de43ec87e5039e5b0472986f10fb2003c00985db08de4d2c71e8e950e221cac253821b070e090cb4a958f1d3500c61ec8001001e00941b4835f0ace0d1cbd281cf2d8200c2054c77d02ad01ee2e2807a80630bfcc4080310a1101ee1ec8001001e00941b4835f0ace2584007834705fe620401897a50a1100c60b5881922ee40a48be8299146d000600781c9108e0724012800f0786072c1af809d0ace00c41ec8a530c721f94378811b00020c1c0d480a91d2d00063f286f10e3e072400783470b5a17540d2934b1d2e3a54060933b0e5629ac9958ebb2b96293412b8ed700f60b547db8577000249d406184f0814f0c9475640318fca003c461802502360f0c0e5836906be02742b3871f07b200c43df81a9011a291c7d98eb91f6e3dea018c11b014e06a40548e950392003c7298030814f07242d685d51d2a00c6060871f11865ebc00783473046572c76b8ebb05aa161a012c3d9004a1ef40538567001e175c2ec83c3013a00c405c81f7004a1ef40538567001e175c2ec83c3013a00c405c96c1039e03041a3986d07ae1f6c2478ee305e229ac66b80cb023e3aea065c2bd04aa0ef452e84671b863a3429a9932817303042e080cd2c8a335c99587df076e08040c940318bae1ef400780130fb204a2012c3d90fca00940658e450196159c05396c1039e02741eb80250b8a003c06098dd0b7e0cd4b6081cf093a11e438f875f00260d1c3df85a326961de426c872b070a00c4217842d004e0eaa018c45d148a0fa45358ac301720004bf8846d079e515c2ef803081732b0c22e8a4507d229ac10880b9043e101c87791b9236e46f428c86c6843f14047db821f299600d483b40b9948a29ac236839910d602e42808576842329141f48ac314d608442218291080e46d2148c21f0cd2215c859421f8aee133cbf84211a24a47440d59196819718e4012c7e507b2159c04e80a7004a0f5c06596c1289a003c7298d53066a0dcc23785b526961dac3888e731739032e04e8567014e5b04a2683d7004a003c0e4858301020cd425583870eb60dcc9a5865931cd0096b6097af019a032cb2280250fca038403f80810106003c1eb944d057a1c7cc3683471ca60cd4060859506e6132c75d82210aee5a3c121850083ef1f6c250411f876e087a053c11f1f761f941eb800f095607dc08f809d07b216942d187bf0e3e003c2898e95150208440e68b9f04aa0d1c5318385057636d42bb817107d205d452e9073014d08463df8e951502144c5cf871f152e0d1c0fdc335070e1d6c3d5857706e6096c16498e683ef18e408fc2b5039607242b58847001d039e3d598e706e5038e37885c4813b003c1e1856700261b0c36986cb01c62facb608ee32a3e64540418081013a0d6c1b480e7093a156410886430ef2073c3ec8d7b0fca1a7c47740e7801e02742b380e32a3e01fc36996c100266074073855f039e15543ec85da81cf5f64a8f409d8ace038c007809d0c721b2c36986c32d822fac1e183d7039e0cd4b60857f0ed6139204ec56701c6547c03786cb0da61b0cc8a8ee32d82027436a800f0026128c08f80e70fca073c3ec8a63173a59dc1f681fb005d039e36986c30d96038c5f585671dc61b54c8a84a3013a039a08fc6c30d961b4c2b380e31dc664545f5809d001e0b7c3f286c30daa128c073c8ef07ae039c0fb863519b1039e56c800e81c70f6408f800f0786159c071835f0422039cbd281ce84231b2c36986c30b4e290a071c11f1f76003c72983d70ace003c1e1811f0c720cd407180e7839a35fa071c00f06e607dc2898b9f04aa03043f2871f14161b2c361834701c6073c26885510422039c17583850afd039e12a871f052202347db90870bbe2b7439e80e712ea1ec450989d1079a2bca255ce530bb5047e08f800f05be0ad43ec8e0a85bf0724423411f823e003c2c0835f0786159cbd28f5e823f003c2c0836906be1b2c36986c30786159c92081c905be1b4c36186cb0236650c0e592410daa003c1a387e50e3e167cc8f84e109561cf408f82912c2a0594297459b806625d2297c2c90a5e48d4368839910ca20242cd452f81c615dc297411f802600b408f459f8da61b0c365811b328617543f285ab0e3e003c06081c9039649041a3859f2b963b0416485868b571b2c3618f5c8b3f2794b0a459ba09e20dc856458781c6161c297d26d148e14bc82a45878aa615da2c0c2b5039607242b5c3d90fca1c7c2b583d7055915ae56d906119020b542b5825500163eda2afc6d50da6157c2da457f8da6004c2ac877889cb) (ReplayFast.packedGroup 6 0x8541db861d0c361a64333800716322b24b9281ff04ce123c236861b0c3a1a7c2268293076e0c1c34c871f012600e404c979f1e39033630e861b0d321c7c04980390eea1884007836f0686099c149869f089a3dac7cc804b270a09547c140c381ae001c138861b0c3a603c00b86cf01061af40049787057e06147a240178012001c36286bd002e030c74797b08187001c004801700021b1435e80c30e8a0bcc1d583d7042a03343af863907a608541d5809300720fdc36787750c363c2c1b484a70422508c37240cd87ae1af436287450e3e024c01c83f70d9a1b3c3b0829307924cb455480112eb6140c9c298191dcd030e003800901ae0f5c0618e6f2d8209c2061c7690eea0f2419740178002024c1fb861b0c3a1a645d28f7f1e724d5c1eb8f8f02ea005cbca82f31d11005e09c80930072606477c9423008a073475e40098256002400b80070d8a1af40ab8e8f018658cc0668745037e12fc27440cd8ed21b143b986cf0eea1dbc30d86bd0c3a1d8448a980f0102273c1338261019a5e8c0079825057e5dac1408af7161a2c943a58b2a82af001c7de412b87b6005e0ab83e5000e00240ab812b12963a2436286bd031a35040e88e8f0e8a030c00b8f5303c60f3cb958265042d078e008809300721dd41ba800f1e4a12aca1141d1af061dd41ba800f02bf2e947d641578ed21dd41eb865d000e002409583d712963a24000815702be030cb9f415f8fca2e9424f83bd1dba3dfc79c8f8f1e2e09144b8817109e5055e003800100121b1436787750d7a0dcc78582c102ae3f043a241578eea0dcc3f28ba5077a5cf4599412b8012116448a8261000e187430d86990186603c1c6400982ae04ac00480070d8a1dd435e863907c20dc400783950e8a3f04274415780120f94003812b0b8a1b1435e8fbd0e8a138476f412b8012001c0ab87750c3618741f08371001e5d3426e97a3164e2cd40958b2e82af035c00480070c723ca48b784dc825713f459840098012001c31c812b1f821da4367877507ae501c10f86cf0eea1af4251412b8002137436286bd0e8a2e941ed97851e71002600385bf0b4e17141ed84790002137406b830701260edc09583d703c6084415e97cb08ce10bc004834f0a323e2a095d77d1d85001e30085fd000d032e30d861d1a8604aa003c60502ae5e942f680cb000e152c85f8fe90fc62e920abc1e9000e032c0e8815f217e3efc362861b0d7a1d141e38ae702ad057e2f6881302bd07460e882c483d317b40658007217e3efc2a586c50d7a1d145d28fe882af204c04983f70c36187453984e51f5a2a646be40cb81965e947df800701965c942f681570d9e1af415f81d1af0e5cfa0abd6c103a1032e00387690ee61dd430d86210ec2032c0908f290bda16dc2e1847902ae0bdcade837507be5e8c3f184ce82af0484794830701260fdc36287750d7a1d841db815706e242fc3a28aa9174a3f8479c8edd08863c5a0abc37d02421b1436782ed2cfe0752065c7690eea032c1ef838a8197001c2f6801105be0c1c2ee809300720fdc3ba861b0ec242fc0658371155207a41bb81570ff25c2c79b41e98eea0dc435e86c50e8a08c2065c0070196026c1d087690d8a1dcc36787750ede1af43b0972b057e243cb60808115760e42095c61b0c3a3512065c7730eea04ac13485ed03a1001e00388130bda1d8478c85c2800f001cbd280ca82bf1dcc3b487750ec24192003c3d90bda17743b487730eea1d841eb80cb024216dc85f87e3000e4bc41b981e902be2e94b9e894883d34bc4108877506e60edc16f83070bba024c01c87f91066057c0f4400782421da43ba8007043f127c12d8388800f0edc367877506e60844785829305760114003821f1d4e3a6475085f11d390aee16f8307012600e43fc8833057607a60f482bc880f101c7b544e98ed21dbc27444f18d9e186c35e82c10c96270a274c1c50386340a272c0931e8618947d644d189a209641268f5489a33e3c1258f64899f186c30e8b2f16625cd47348b32899b17cc7f1413f84a204fa265c09300723ccc5a28f8c895705bc0b48ebe8333186c30e805112da06644b444a781260fdc30d804b1cc6259a251c3731c59126e0b7849a893f024c1fb87690ee61dbc30d86210ec24954555449b82ea3b2a1adc35b267a3d6a148c36f0521123ecfd8b9a88db11b479082551e3911b6be597a509d211b205fc24b04923d9a04cc307012600e4bed846d133605ec04c80bf117e0d6ca11446d9dde177c778446782725df466797ca8887146400442bd8eea0dcc15e9728885f3d342ef8f4a880f024c30d8e871e8627b47d643d382723c740768e7a879f024c1fb86bd0c420994ab543b782723cb407a8f1c8757133404943959f423eb44548ece84230844313824f1e7d0d9604983f70d9a5edc5784215842a3f7c798435b809601147574307812610ec21e8fd085bf5ef4be142bd81260fdc66d42bb9e6e3c4c76d4291a65a5cfa138c09307ee217a10fce9d1d3e06ac74c421582f205dc79042118c4e3d9a0abc049008e3b9208fc001042a087c08f815700020724bd282111af1087e0ab81c900025e9430642118e62084210dc599025e3db210ac7bf0b7e3e9a108c10104e2127a100d36f13720e1c3d5994a83ef191c53f41578002003c08f8321063204a665c83a10dde004c65c89b90eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7403d86cd0d7a187430f8ed9002e14640b9839d1f8e1d0c05589930819011604983f7000e030a008c0071fba002403d80930072021c7f380452ee25e941a380111de6011c4ba8098808b001c7f380931fba10f403d80391db2005c28c817301120114749847f1faa1d0c1f08f79026239340768a7116fe6024acc81af1632149c7888001061606ecb934045800e3f9c7ee80931db214640448173002e10f403d803931f660a4a178eb7008a02fc3a183e11ef2103472682571bce272cacc40bf80f656cc36286bd100d021e003800900f61da40438ed91c165dc2043c007010e3a4c04980bf08fe035c7ea40bf800e3f740498519010e3a4c03d87690ee635745a784b9035e3e9478880010376156a043c61d0c36021c34c409987c23e32043c00730523adc0228fdd00f6297c76c8173012656cc149843d0e3e00e47d282b3056e3de420689e91e9d01ee043807100ea00242cb807a810f001c79981390132002404983f70b1a606caa38527010e03340458455184a002430e861b000e551c3088fe704363f8c7ea8093019602fc7ac83fd09862da2066c093000e18447f3843f007205940c3818d03023b647c68ef3021a096440740cb800e032c05f8fe28197024c30d812116b902fe004812a810f001c04c80092a8e18447f38f330272024c1fb861d0c3e032c0438479184a3ab42708165031a10a47c68fc704b21b1a043c099010e002400395470c223f9c05f812b1fc5021e00380990012551c3088fe70c3a186c049843f30360fdc3b487730ede1d846ff8df90f7219bc555834714e2001c799813916fe033404340bf8c3618745bc40998126001c04c84790012187430d80bf04365d447998fdd027205dc7f182f31f8e02ac2b2851906c23b6409597a5058e2e32095c00700023e92055c0070126032c363874304ae3de204cc0bf01560262090c3fd175102ae00380090c3a186c05f821b2ea23f7417980930ed21dcc05585650a320d841fe8ed932c6388a055c093000e002430e861b017e086cba88f331fba0bcc7e383e7009605dc09c843f0072032c3a18f7904ae01b444b887d080602ac29395990cd61082055c0bf000e002430e861b04365d447ee82f32eae4d842b780ab16fd026600380090c3a186c10d97511e663f741798fc7009605dc09c8093087e00e43b487730132022454c84b90e8614641b0855d1ef23b641298257265a3d3c1a380cdaf0e132a05fc0bf000e3f9a05fc00701260fdc05f80c381ae309205fc0d70012001cba88e57060e187430d861f1e663f747ea813902ee030c1d1844d2832149c241980f1ec202fc18440c3800e00242cc812f1e663f740bb81390ed21dcc0618dd30aba02ac10540c38012166409780070126186c6f5847f1d261dfc9b08121285e52f46ef407b9c3201ec0298051009e001c30e8fe71ec23f1c9b081f68133187430d8a991afa47946c14009800e133400440898c361874ba940098fc60022043c0071e7a583429c4009801217dc0038fe28013005c003861d0c361a647f3809307ee309435597a50132187c21480090106021c04483d906ca127c2784099800e187430d86991fce1da43b9855d26c25dd200bc61d0c361a6400380931fba3f9c76c8519019500267d280078012001c1f0945c8013001c04c800900f6014c02787690ee6186c30e8ae30b1e5c9c5458a7b14fe19ac7f44009802e001c00f80092c22030a00bc0070c3618744bb896912da005c3be938f0f3219ac2b196d481870264003807100de01cc03a86cf0eea00041cb83b9027d005e70c807b00a6013c30d861d12be25dc4b4896d0cd63352004c099000e01ec03a86c50eea1af400497b1002e003c000837101861d140e84017809a014c03d861b0c3a25dc4b4896d002e255a004c099000e01ec038802100e61b1435e8e1900121d1409580cd028e1dd430d862106420f7c1a240cd800e026470c86bd0d8a01ec00487450256186c31081e3019904ae029807100e601d404983f70c3a000479d8e5b12be25b44b2895712aa066444e4009800e386404c807100de0134027807300ea1b3c004812b001e54540e7813f8b4e279a095c0070c3a257c4bb896d09be259204cc601000e013402985ed0ee61da4571807b009e186c30e85fd2e4e2a2c53d8a7f147e005e3358bf88013386403d8053009e186c30e8a83158a2b5c8f28cd4800f002400387611e3216fa004c009002e070c0ec4017825600240ab8099002e1d0c0af412b802e055c1798e8900120d6c095800726ce026404980390eea186c310800f068e04fc1b782152b7a0c741cb8f83062215f426881c900225fc20abc12b01320024003861b0c4204fc0ab81e3ab7a09c20abc775052104fe1ef8008825704ac004809901860bdc3ba874307be0dc498997a3099d04ae00380090132005c06683df2625033604983f72f2a030c3ba861b0c3a0dd41ef97a312922cb459a8b2f1662307433584fd0272126c76e8f51027e3e3a061c7750c361884007854b2b7a0dd204cc3d90011005e97e80098012005c1f081830ed2070c68a40178012001c36286bd002e1634bd885bf0ba63a3c3f24017802e0f9404c801700121b3c35e9787057e3c94061875f080d030e00386c50d7a1d147d6979b040d026600b80090eea186c31080d7060e0edc0618215019a02641a182908133) (ReplayFast.packedGroup 6 0x65c3cb8d70832f1bfc36e93930f0e35620abc7e3006102be02e860e80632d4400780311ad6353c0ab8bcf0792065c3ef85d7015d055e3758d4f25b224944788157032f35cc4d68d7082af00c46b587df0bae35bcb66815733a1064ec9b85d731161e9c0c8c717063502be0c9819080632d440078d690b82065c0578ced060a2f3c1e49295006235c42358d6e860b4cdc13b8c5f076a233c25840af8b822d4400797130786554c1829295039202ba0cbcb51001e063c0cb971319d9055e6b886711ad904a646787f1117250ec2f285e11dc2506a044c089019a5e94057409f813e5b145908b1f25b65b9a04fc91d2dd100f60948b15007a2c5c04f8b1b163e65a42b18ce32dc500f60948b15161e00f41968e531619027e0948b150b9e250c0f78163272e074c28e8425013e262a094d6df2d321e7c3f1993b163900f63f08b2103de173c58781631ca62c4c58681d309f62c7c0c787971efa611c01e98ba80630c3c01888bb0de6003c0e183212a3a02be1d0820080630c3c01880af07ba2802057c00f061e00c402881c3038a0bac094403180620e840074031861e07b40f5831d2b66070c0e281bf02ae1c7c1f183390baa00c48c490532162499491980911f6e3bf412483d5033a48f49104031ab661c7c0078347065e0d0c0189013204220648254031801e03040ed80310e3e108c1a38033015e25d409482c9062a32e42bb89990d2a49221a1d243250642ec12a84bc8673170429b4337937207d4100432f82f205ac8a8431d861e062c00781c303da0c740ce8cb8863b003c0ab831d1ca62b3218ec00f061e070c009899908a250d465c430f82ae047a185ccd3106d0c260768b8f0f362eda099c13317590c1e3be96d685e717ac02e42ef8836287a176c3cd336a1d3c9e042df8e061412167c76d17250b1e36f86ed160d0b16050934680bb180402e42c3971a2d745bf8c7f16dd084e1098338813b0a3c59d4007800e027208fc007023d080e00382028557001c15542c1800e149215fc00705850af6003891a850f001c14342bb800e38f215bc00711e90ace0038e948563001c53142a7800e2902152c00705dd0a8e0038452853b001c2484291800e138a140c007327909c600382a484d3001c1ac4267800e0d72129c007059d08c6003874c843f001c4c8421b800e681210bc00726e50856003934c8427001c9204211800e4d2a105c0072ff1081e003962681ab001c06a41f7800e205a0f9c0072af107a600383fa83c7001c25041d9800e56e20e8c007091906be00386d68347001c3bc41418dba66ea02ec05d025605043f085b917321f8c5cb81af172905063f081d1025601742dc81a30bda07640a081e883b31f8c0ec81a397022dfc3f181a283a31f8c09581d103c60a3c0f4c0ed2a35078e0e881d98f0e2ed49cc891d28164bb45b841d197022dfc0d1c73516f905de0b08460828310acc6041359a72003a095c1410243394c007405d8fc201742e1983f026a017409085c302560fdc3f180ed01861f44499892f11321fbc0bb81650f9905de5a78b7d0d462d82095d83f02562e3c09ac5c7026904ae5c0878716be0fdc0958bb682cb1b743748b5a82bf2e540d98d47171504862e185dd0241055e2ee85cf002904e6013802d08e6230209ac7ad2d9504b6231829c82571ba4a7d888e81675c040d1405d8fc604d402e8b5b01661f845da40b396fa06cc9fb891d25b6074202ec13500ba04b42e180b30fc22edc5c0812b32d2248c1588b8e8167001c09a805d0b86172c05997a5025a62743ad83a10f560e1c114812b124622b409c88751712624c5bd41398f9e059209ac0070b8617740ab8356824365a400a40cb898a6382059c35d061d0176003813908ba170c0af8177068e01744b781b312e22d6c5be954d0dd21f0c492892310a2238409a8b4706ba033419a83a102422e2c1e483e906e661bc58381ff04b25fc413b80b305450176003817700260d1c0af85c30fc204e422e86dd03b22edc5af897d12f22e0409584db124a248c5d5885111c254d43208b0b03fe04d45a5835d074209dc0658b8f07d2017434097f130dd07660af81770b861cd4003812b123a4b6c1ae8d8882ef057c3f0817703662ed45ad954d0f2e4b7c48e92db25fe2db20e8cc1f16d905de0af85c30fc217740bb8b372ff604ac49188e1170225e44be8bb701962e3c340879b09f215a42bd834b1f9e2ad479741778b86057c0bb81af8256066626a891c82ef04ac48e92db32d22e349808b6e82cb2d745db8b8d16de32145d7415f8b861774007800702af0d7400a413587860cdc09a837104ca561ca8a97010d8655aa0a3c42512b105062ee80148273170ccb485c312f6177400d87e1027104fe5a483cd163d04e633380cb01da199c9dd812082634f14c5e412ba7321e1c3be8b7e824306cc5ad8b7d088e2e2a076c79703e5035e3cb9394819b0e8460a40cb976e2e3c5af84471701030e37f870b16d902fe50082a681631c3429440aba59e02c204cc3131cf1024e0bc846881130f241094087957e146a03dcae3143501162268678802f34d46bc40118dd61d1a004c2511389001e003800900f6062c3b486c50b2e51442c68455324a19543f24007800e01ec04983f70d9a1af40088c192a82011400b96672ee205047a283c91f49005e0038fe701260fdc60c8c2508f2)) (q (ReplayFast.packedGroup 6 0x1c603891d480fb096c780407380e6472a018c21f1ace35943f0831504de00c403e8d4d0152590c6b0426f80fa149c13783151aca12e43be8cf51a9909be10f87e11acd087e6b287971eea01f66b187e31aca1df418a826f1ac21e646b187df1ace1c1410f8d59097201f4a1886670cd619cc33a8931125e24d46af88e10fde1fc43be8a19143a4c742f292f701e615245e694232aaa003a13dc7ef273d087e729821e84df087c6b18e530fbe359c13780130d0e33ac3d58709173a357c12086e307663112137c03d1ab235943be87df2a22359a10fc00f169d065e13b829e8197058caca403d9bce00f46f487df1bca065c18a80cb2c8636440548de2832f00f43f08de8807b065c01e8d0e832f04d45ba40cb8fbe379418a878d1446364203ec8e72b8250c2034c7a7173900f60348c5b007a0eca034c03d00fa01a43ce8de2807b1bac3718be9007a3782034c41100d24e4a03ec0690f5609042048b9d1ba22ab465640698e16364201ec21d001e2dd200fc28f032e007c065997b007a1f8c03481b316922dbc09f86dd287e0ddc13393eb172d01a603487870fc6032c0cb80c3003e65ec01e85630f2e087c2e781ef3182058c28e818f00fa02fc1c983230f6e0f3448988711681087e06581478b8e07bcc608163272e14740d08425028e0f720cbc01f019665ec01e87e30fc201a45a58bb504f61b7406b8267166e065c77a40d796e2121c5cc401f8fc201a400f80d716e22d7c58595a32d6e2474cbc8b98832f063c0f798c081af16242c580cb043e00f43f180d7168e24dc58340d781961f8c00f80690f0e035c2c4858b043e00f436e83b3090e065c59c421f862e4b4469e96710a7610943b287710516087a06bc0c316da035c5b7401f8fc6032c3f08069058e4fdc49288f104de2db45b88afb16761bfc49b801e84df01a49fb892511e21f8c16380cb0fc20bb45da8b0b317a303c13742ed88be01a49fb891d25b6249447887e3058e032c60f81b3169262f4176826f8cce1db404f40cf96be2ce449b8af881971f8c03480cf175e032cb5b8b9709f61f840d986dd0c2a2d245db879d1ee609bc1bb40cb819e2ebc5ae80cb04df01a43f08267176e2fb45cb40cb80d218545a48b3527ee249444f87e1176e1e741978b970b8e06cc37e81ef1b724e5c0658b6e819f01a42c585890ac61e040678bad168e1e643d687e1176a106c0b2830727fa1f0c33391e5079a248c5d3809f11c20c5c2e781ef1ca6058c6dc87b706ce2abc06d83930dee09ba20dc7e1176a5adca8d8b94832f5adc5a040cf80d2065c3f08bb10f2e033ca8d8b92819f1f845d886ff0b8e5adc5ac93f7124a227c0f7816303ae4e5c5b580cb819e105406541978ac6338a034c0690fc22e02034cb7f0836065c034441b96fe1f8c2f9860b16fa1df436e86ff0f2e1eb4147816331821d6c59e818f164e0f3477a8545013e1ad4492892308123dcc47488e116f613dc240401f803e027a20cc70d0fad104e2f686010c0a17f405741f3850607ca062c77d018910363f0812e82c309ec77a401f803e0582204c01f133d025e00f8096815f007c05742f3803e0bca02ec01f00b904e600f81388167007c05940a7803e029a0c4c01f0311101e00f849484fb007c13e43fd803e26620cec01f0339053e00f814e87f7007c75643e9803e3b1219dc01f06750f9e00f8f4687bb007c27743d5803e104a1e9c01f0d410f3e00f8e4a86db007c1b6421f803e087a1e3c01f0b610ef600f8408876f007ccce43b5803e1c821d5c01f12a50e8e00f93e486af007c49c4317803e0c5a17bc01f12510a0e00f88d084eb007c4604129803e4daa017c01f005d022e00f808a80eb2a6c92b407386ae49da038d2a30bbe4a7a037c2832cad014e2b7879b02510146007804dad9a1e9cc458847066a0e845ce89a31edd007e00f804d001d013eb679686809b0e8450040218dea647a00fc04d12fe007c4b986ff0dba14544bb401f803e0f84500401f8a2201440278963003e17544af401f803e076c026897f00422594a8c895c809f01344bf879d2a36257200fc01f0043173c2e5895f12ae258c027896d12ee106c23294d712b9007e4ab801f12be2594026897f009e25b4a188931116a1e7420d932912b9007e010801f0baa0a3c0d4998e80a325b4027c05300a21c44aeb404d809a1f7c4b9404d92ee306c4b686fd00a20134027894305d60bdc20c404f80e601d41d189510dba01c40378051009a013c4238a01128e0f7c1eb8275287d0e8e19e87a728d10e761d9809e872f52d43e443958e0266fa1c8ca0303a50e361b08eec844b1ba438592df124a247444c889f25b64c64a4b93350fa2089416c874f16050e2631981a2870322b425a4377801e2cd211ec49d14bd05863d6943d04824b4438c823d05161094332898d02c256521bac3632e110dce39b8a6686e305a4af0436f801e027a154c44d00be195c15443658226103a1aec38104a50d6e22b89fa86b3584c016961686af177c93d434584ce003a1a1d2c700024a42097c599025e0c5219cc4552c310bce2f782f2853f1bac97b97e1053d0cbe3748787065a30ec6d64315862a32bc19a83a12766030218ac34706290c762e7812f1ca60c560078b76861f039407984ba860b1bf420c40318fc200c20abc03102ae1f846b941978efa206a0abc1571ade) (q (ReplayFast.packedGroup 6 0xd3c55040e580ce3e7c21b804b00c2185c30a861300725f5c036886b112e21f421084030ad214641cd88c51d990116130837d1f020e141c180671f3e39c4031819904a209543b181251e823da40fa82a305ca3e4c0b78045021e3e5c48b8c13044205ec31780e501061a54194949f052206bc1b694a282df15347d4410f84e20ed41f940e58c2e184c1d5826b01163e6c7548105020212cc7918e850bbe11fc26b40678302019c0728f5706fa3e040cc82590a7a615c7d540e580ce39c41258247049a03947c08f411f561eb429e854706f6116413440e5849609347c098551f55019e0338ecd006a060403086190c2a05bc7ab8049045e1ffc0878f23059605c475480e50fd610c42c94171839a3ea2087c6190c2a05bc7ab822f108601240338ecd006a185c0dd8f03021e05c43f4416f84ba3c8c0b1816f0b19097612e8f9308a20b2c0c0859284bb060416180671d9a00d4165825d00965c447cb425d84ba0184c2b9423087e3eaa12ec0f301e23e6c7b4825d07a90b2e2a18fa88587019c1be8c15001d0666738824b04b209447ab8fab1e820e0c1c2838882e70f7c7b4416f8bfe3e8a0b3c249049a3da41e98faa80cf059c0338f811ce2092c0b74167a65a39c430c861502ce1ffc117816f9eae0e14129416780ce0d1c7c08061260d019e738835c80c3186430a806700c23c8c0b7817502d23b347c08ee906fa4cb47ab960902cd05c604a816d83823aa20b3c6190c26059a030c0670c32185430980611f3e05cc0b681791d9a3ba47c0837d1eae08bc4218839265a059e1a38363033101860b88ee902d63e040b38ecd1ce2018414acf5706fe094a030c0670c3218541178843108a20340308ea9038a3ea2030c83902d63e040b38ecd00ce18643098061012a023c7818e8526aa4d041a38199841e3d02030c06130163e420b8c06100ce186430a81bb03823c0c7c88ea9012a05c47ab822f19a6602a0b8ce7106fa0e147c0817104a63b320a3c22f1ead050615c968512d504c616581310dbe050406b8b8082830c4c0cc813127de2e5c0a3809f052a05043338671059d051e098819927de051c14ac8fd0fde4fdc01e4147a7de1b7c6078b0127ba0ecc5a041318332051c3dd81308447007ccb44131828e1c7c165819908be1c0418986df08f22dfc16193f71a2604c43f28925123a2ea43338899113e23c496d9183090a1ca41fb801f04462c2414a99b90e9e4bfa111c7012e2a088c847414785962e04165871f0fca1b7c0cc87010e3e0b2c18993f7124a23c4394892311c204c45db867f028e2472111c415096d051e2ee8df512fa25e45db81b503de2d2c0a38223171e027c2b4986f331619ecc508f2a85970b2c23c84130b8904c636f813127ed0b2e3f082cb03322dfc9fb891d2816166417a92ed172e1e545c642cb83320c4c16587810fc213741b094f485971df469b92df16f624943d18717059506665b78313062e2d9c97089270fe206645b8832f335e17645b1432f96de0c4c69b8b6b03325b345b8419996de0664970431796de1f845b883130dbe0c5c59d8367013e0cbc3d799ba86cf1b7c1d9432f8cce19c43b68b6a862f2dbc3f08b710f2e4f7457d833d16de1df41898b6127ee34dc4918b6b11c20b7cc09809e862713141898b7108f21f844f94313898a0c4c262819916dd0c4e9fb8b60860f2d344508b58819713643b692d101960fc445142238cce1db46fa41a7860e069c1114307970213e42b7879b060d069e0c78b8109f21df42b7879b0f86248c48e88ad116a502c290943b1732069c5a58313052e4ee2189c77d0f86248c1a586b51de90c1e5c0877d0d4e1bac3718b0b1756087471c8b3684472e0427c85dd0a4e16343be856f0f361f0c1838923123a22b447085210f6e096411196690222043c78687fc84472e0427c856f0efa1f0c491879b116a0d2c309861517562ec42b7879b0446199c3458bb50dba0c1a111c7ab044610542028bb516e20bd45c0422392062e02064c223171603243ef8b8e8447088c5c280c90fc22e3a111cb630bba2e343be821f19e90326189832f1716088c59f8b8d062e027c1e680c9125e1fbc1d78b29043a4e3c5c34317842a0d9a189caff171a1df497b891d25b6307c5b14223967e055c1c68b870c261e141118aff04ee4bdc49299b916c5088e1978b8b02ae0e7404f83130de61c541c699ad289e611411b823b30520f241118316873b2e3459f83cd071a2e1c3c280c90f2224ba1c6c6e9167e0e741ee838d17190f761978b8b0e0a646c5c4438d8dd214521b3c7971706546c5b940b3833e02ca197c367125e1fbc36e832e86cf03b447b432f8f9a2dca191c60300b90c5e189827f26d90c5633b8a7885db214449292f8858f4cac68841df9a720dda0eec09f062a0c5c61b8c3f0efa0dbc1a382c7186615bc3cd89af135617942f081dd03be0bb449188e10f6e239c12c9796862b0c5c61b8c3f0efa0dbc1638c3311b2235c47087ef11ce4e3c97b8667062a30e218bc3170fc630f218bc2c7186624ec18b42c7987e0b1c61e8c31064630dc2bc877d19ea30ba191cc31062e30fc3cb951b186a5adc61693f7123a4b6c97f8c2e862f1f846204315aaaa2ee2163c2c70fbe3102163c2c7125e1fbc176d58518610b1e61f8c1f185d09be27f82cc84b727643db8783164d087e097838d1dd5) (ReplayFast.packedGroup 6 0x185c309800b00c63a1402f8479080210cc7cb843f1f5600b47cd848b01d600347668045003a3ba408680611ce237cc64180bd10620d1c1a782932ca63d041018ea90e5a134a02fc0eb005a3e6c00e8ee9001a3b34086803900be10cc7cb89b11d52594c71f4063805a3e6c22a84be80bf011400e8ee9008e018466f83511ed100b630b8613001610ec2008fa308f200b479185ff0b8900b630b8613001610ec200847f1d0a00347668fa3007211e400e8ee9021a011c03086190c2e60a4754802d018e58340468f030fd206ac418880b01a500b62fe981a801b002c73886170c26061c0068fab087e100423c83391f3611fc742814504a6008c06387ad156100360c3800d06723e6a006c02d1f2e184c30b800b001a100423c818708fe3a14b0a8f0330523aa41a69856805b061c738961d04a5003622c81870c32184c0358065087610cc7cd8f9707563da40068f23025a041c421808b15ca20e47a0820f041a0d1c14982990b0a3a12006c45900c2003475480fd00da1ffc41781e70bba2292006c18707563da422c801d1dd200b41e789fb1f0200347ab402d8c3218540818e85005a3d5c169830b045900b60818e85003a3ba403086572c422b7c016852700be0b2472c81528017222444088491012002c218806b087a10ec21f84331f3e3e6c7d58f9700c63da40728ecd00da03f40818ea91d0a20dc16482d31eae5884016805e80db186430a818713f6051a031c00b087e3eac21d8f9b087a3e7c7d185fb2e41002e07c8f231102207c444883f003a3ba400580e100c6043a005c1051d9a00e443e800b1f3e0074774804700c239c403680d11ed2095412482951f01034600e8ee9008e018443e803900da09140058f9f020a3b340c380f91e46220440f83d51f3603447548fa90396043e1b88f0281a3002c7cf81051d9a061c07c8f23110a2014440888d007203447cb817302023a142e498231e05034630b861501a1041644080e5903e0074bb78ee881a312cc20f400b81f23c8c43e881d003a3ba42b1800b1d9a043428c813b008a3e6c7d180678bbe0174097400b8c2a00747748881111a03fc7cb803910fa03e479180671e06207c4048889110620fc023806101ca01fc0c28f81021e3eac031806d04a2092c12a8f411eae3da40fa805f05920b8c754840f0016034207fc52d1ca9018e30c861300c603c40758f691d0a160c2e68293041a3d0207cc11d01f23e7c28c81191d990396b0a80e51e0503e64448849025a2214402887d110200e400e8ee9008e018430c861702da3e6c0bd80e1020a03e407f806d1ed23aa4742816704aa093cbc0808f1eae3e047a082930fce0dd40868ecc82f705b47cd818b111221240968881111a00e430a81731f2e39547d485270bea16320b9c87d11120074774804700c21854225845b048a01b407a8f69153a098c7ab83c11e8105b60c584550c12165a096c615087a10ec21f84331f3e3e6c7d58f970316041c1ad8ae51eae38547a0411d90fa207400e8ee902323b3408e8aa702470d1c00741199102207c00e8ee900c257c4b3340e59102019e40f801d1dd20184af04045836206ac7428f032a563e8a00ec06100ce3e7c0228f57025a05fc7c880e51f260464766801d048a09341248fab1ed20e8c1d5810501f604047cd8f231d523a142ef81b105b626d200ec1191d9a00d40728f93025a01147ab804900ce3e7c03086190c2a08bc424812304ca05cc7b4801d1f3611040b687f6803b113c084801c82e704b409182650c3218540228f57045e1ffc41781191d9a00d40728f930092019c7cf80612c923e6c227817d003a3c8c0818df31d09048e30c8615008a3d5c1178843107203947c9812d02fe019c7cf86131e8237c41498173088211147cd8fab075609b47b4812305323a120b9c6190c2a01147ab822f108620e43098f411be204b408c884b11a62124766803501ca3e4c0bf804900c21fdc07083e71f561a0c1818172823304b40228f570c3218543098119265a593c1a38f41048e582a072c0e52f4a3b32072c0671f3e10f47c880451eae018430c86150a320394444887d1092207411982c905b63aa40e38f032c1e59fc742412d808a3d5c0338f9f0c3218547c0824b045e210c43c97a51d9a04b47c98171887a0392096cf81008a3d5c12586190c2a08bc42180671f3e212c469810f1f565e947668c15107204941ac8f40824b1864309834f041d043e30a86130f6209642228684808b0df47c080671f3e018430a8613008a3eac3d88259088a21ba072c6170c261464201404586fa3e041c283831ce218643098045024a0e141c18e710ec604b40b8810f1ed20114130837d1f02019c7cf8061009610dc0bd8f9b01ea03947c983ed2c2626e47a0932d006e3b341a7993282f7115c0be8f2301e203947c9988d02df124c7d1412d821e3da4022826106fa3e040338f9f00c2185c30a85270a9e3e5c025843708422254446886d26a60d1c9968ecd006a16bcb248f231f36115c0be410f82c601141be8f81070a0e0c73886190c26043c092c1a3056218cc9968f411d9a0d3c096820e821f0e141c18e710ec604940b7810f02e33e5c226863682df05bc7cd816d81e603a40b68f2282df03840ad835a821f019c7cf8437009601141be8f8100c239c430c861301ca3e4c15189b91e824cb401b8ecd0fea)))) (q (q (ReplayFast.packedGroup 6 0x3c26e82850122175404a85c100562d745af8b4d336200c2015c00f09ba00ac05f80cb16de02745b2879700f6447c0ac915281974c5c4f188d719a22e5a05fce8116e102f65a981311729025604881c5050a394c00783e1011a07bc1f181ed0fca1bc45298095013e22f438a852307fa0184b7c80be812b02341f081eb005602440e281bf1ca601b400783db07c60b2404a89dd15a20b54858909d2116002483c409587c26604046807d134666941fe409183de0f8412f408daf4a02540e083e305d6070c048808d013e003c1ed80cc812b0f6c0e181ef02c60e143a0800f0b1a087c94940918122003c1d08091001e0f6c6dd409187b607bc0b1821f0b1a4a0a047c5910449023678790a705a242ba03dc4fb0bc62444455878106c222dc9ce88cd0a42096419683332cd101de45588ad25b6248c972406d801e00fa030c28b054a081c178405d8f5a0eb2014c4130fc9005e3f1812f07c61f8c08f832100520f6400b874314a234440309823192d00a603b805d07c600a40364077864e0c84a8f987b07c600a43f18731057a04ba02ec05d07c600a4c4d405d87c6608c02e812f07c6608c01483d90e86045a036c3d913dd00a6179811e8047008c01487ad02ed01ae0b196b5001d014e029892680cf1e7c20b403f807e2cac5928067166e0ddc0f88b26807f2c940358b2900da5adc26e8067166e0ddc60f803f164d01b61bb8067166e2c943cb843916464fdc593406b964a01ac5938067166e0ddc60f8569126222d40ca9691166101ae5928b3300ce2cdc36e870b0a2a0dda033cb250fc21f7c26e8b3306ee1df4593836119e900fe49787ef0f9a1aa43c3893111c224cc44f85dd0e1625144a4879706c2348c763939d04b6152418784c7007d01962d1827480c7482c88f926900124652016c3c90059018639c82b680bf0cd4065404785e61562022c33f029100e61ab807a806f04041534035b39e2eda00ec01d2d82159c00e96c1006a076c016800e806b00d48bb81c5234d00d600e96c1006a003c1a380e707420abc1f281c524fe497c40c9164806b0074b60800f038200b607383a11da50076016803522ee00740078c9706be463c0ba836922fa094481480eb068e0e64434883303ce177400091a6806b07148d3802d803a5e9401640338bba0004837402d805a0f5c01683db00660f6417f988102462062016c01d192e5e94bb88347006e00b401a82e3066d00de1f08c96805b00b41f0802d03820e1a01ad269182e454a016c01d006e325c1af988106d200d412883472f4a00b40194037803a00dc64b932d07ae0e1a01bd771003900d68d681ad208900ce80a81ad227d00b6089816b261d00ae0a196b2803b089c1ed82b4801b61ccb84400b801600b400683231f45002e00e8ee900563b34086802d1f3e018c03b88210c2e186400e8ee900563b340868033008e1fa40058f93001a113c5088e85011e3e8c7548493243500b6016805f001900b6006802d1d52002c7c9816f1d5500b630b8619003a3ba40158ecd021a00cc023802d1d0a023c3f488212edd00b60058f93001a102c013800d001648fc7c9402b8056061c19c800c805700340058f93003a3ba47cf80631f46124c91d97d51f2e00ac21b802d2cce225c79188291c7600e4781403380163e4c00680351d9a00dc7a080331d0a01147cf8103092e18540db844f003a3ba49be82191df657ac7cb812914523eac2968f810f622a12022c103089e061c10c808a801b002c7c98e710c2a00347cf8451008a00d40db8ecd030e094c3d48592808b3ea40068f9f008a17ac7d14045808a00347cf98231d9a16340068f9f1f36007477485270a7e01847cb40459f3600747748f0302260114754809500c901167818045011a024474280f70016019c7c94045808a3c8c00e8ee90226011c30c86170fd220841b84067b0b23e8a030c6170c2a1072022c00b1f2600347cf818b08a23ea42fa8596801b0034791800b1f260074774804700c2186430b80451d9a3e8cb5d823d2cce3c0c742810b006602443f4882100c60542032c0e900163e4c00e8ee9008e018430c86170fd2019c41084b302a23e5c29394f6808b002c7c9801d1dd2011403240678c32185c55940659f520074774810d006a002c7c980470c32185c48088210fd202347d1985b1d0a023c0488ea903963c0a031c00b1f26007477480458a4e14b4a7b8f96801b3e6c0228563001900b630b86150a5a1082006c1db00ba3e8a005c6170c26002c0068f9f087a05c42008ecd08f23e8c0168f9b08fe3a1452f80671e4501162ef812e807301742de85a71f5100b6005800d1f3e00b430b8613087a100423c89e50c023e8a016c00d1f3e184c30b800b087a3e8c200847902e23b3400e8ee90c2a58547818113005a01147cb805d00710116b14964701fd00e6005800d1f3e05c476686170c2610f420084791f4600b4791801d1dd2585478181130072011c03086191362112428b8ea909da3a1469f8095021206b43f487e71ed2202c3fa8801269e0be441b402d8c061712006c00b0c2e184c0168f9b008a3c8c304800d080211e42e28fa2801b00b47cd8455008a3c8c0c58107011609140068ecd087e10cc0968fab1f2e210c0c48ae510723e040928f40808b00b47cd804500bf17ec7d14045805a3e6c22a80451f0206342cb40459f46) (q (ReplayFast.packedGroup 6 0x43b401f4063801609fc18880c50a4e018c26e80c30de61c5404c80cf007e0f241aa88bb0462176c15f997b00ee02ac0ed928b2a322bb2067c0c300c61374005804132f61e24a88827f0f3e033c5b58b650e0a0aec9c986e91699033e3c49511335a08a438a827f0f3e4c04047873312661aa44748235060e08545c940c380c603143f24063801601043f18063018607bccbd8077007e0cb43c48f27175a0b3413784f727ae2e5203bc27f06220f240168ce480c71f8c06180d302ca1452005c063001601dc57e8b7d0dd61bfc28a8b7e80ef002c0318077160e1cd458440778082002c3cf878709f224dcad1809f1246247445a92db32b20384a18832b0265018e3f18076801701dc0629501018a2c2c5db877d25ee248c47080cf013e149c184871f12fa25e4020800b1bea2ec411587b50dfa0c1443a85750ae6092c1dd8303065a5fc2005c0c516161df497b892311c2010413b86eb00ee38743b69813007e0f2c3338c0b06563bd4209800b04561ed40c7890b0a560e4c031932d22a501de07a8527018a0c2403b8b7f15fa1df4375873316c101de26e80f50a4e087c062830909f256143c395191cbe248c03b80f3116a14841b993b881eb0314077c0ff09b903463a4954e818b1f7c3f084dd018a2db436e8b6f0efa1e6c2b787c5124623843d9867116d62d8438b869c818b1f8426e8041018a03bc07a81b30efa15bc5be8a0f01a20cb45ca87a7007e536c18d40f5818a03bc3f084dd05ea05545bf40ef8fc213745d682f516f503163f084dd2d9a175c07781b3172a1e6c2b780c529ce287a077c7e109ba0bd401e87e109ba132417a88c716fd010659d811f168e2d243be9399123a4b6c02080c926022d2c49288e93356142c38b87a301dd010608f8b4701ea1374098804116761b74b5b8b41090e2cf207acb49167603d45a081191696036406498d702322d2c5a396430152142a07ac11d0192047c07a8b46823f04643ef8b4a823b1df408c8b4b0bba2cf41b08cf5168e1c4cb684119969226b459d4113843a2eaa07ac2f5167903be4919983167901762e78163003e0172027c6dd0f3219c437e87c5009e249449180f511d2218447098e5319a08acc6d8049049210d40bc94d30e3a2532011c0230721033e5c08b4b0efa4bdc370870305f62494478872910a20a84077892311c222d453c86810cfe065c4be89790232033c064811330de05ac1c788252fe20d940b040cf96960a4c3be92f7124a23c417d819703fe1c0c53c8667062a2eac370813116e2033c1ca86f509ba18f400f831d051904660a6816302276484064410f8b8a16ca085d3dd0021041e1d08847011a0f92008c00717e2001c5848bc1001e00440938687179624ac0898c2280231b743e6891d28164bb45f14007802204ac00340bb82420052003c0070d1100460088703000e02ec49b8b49051e0c240ef86e1112502ee0038bb68023001c00881dd277e247496d8c890dfe0a3c9e780f68023001c64486ff0752004409f8121127603da003c6e1000e02ec1bb85450fc2166462a891d2816318c17a92ed01ee31eccb484c90ac60e5a05dc7a701765b3418d40bb8f4e1f8404f80010e81001e139870305f61f842cc86e1020e19140038377001e02ec10482050a8a2494428885511e20a844b58729337a199c46f866111d608a4a30813d05b902ee3f08107000e0ddc17682b8800f5b342cc87bd0742001c07b87a70eb60534b6687bd0742001c26c80bb03fe042a05dc4f705f61b840a082b90cce213c4299929116a241420a8395017614c2083c7e10b32041c087837705f61b842a2892511e20e546cd410f8f4e0c6a083c7e104e60bec3d385990f0e0a7c16f81ff0992041c1d0875b02175e9456c4107801e2dba07bcb8d002a003c08385dd01ee4dc4000985d021503de638810b020e03dc6ea8bff1b521d2c70841079a4e041c48e940b1b5267dc708810f001e042c089c7a7032264da087c10b1b521c6c00781e9326e13dc70896db020d04363d39a18821738c400781351a4e041c48e940b25b606e4a1884191c2238a463887bf00bd041eac28dda820b4f9c13d41038b1a087c93c4101a5f2561457e40f7aa42003a01ac0351ca60c2201acbb50202027c3118035176e0f241a386e30f0a25f44bc8e1d102a0cd45d881ff11161bf407b41018c4600d45db83c9068e1b8c3c2897d12f21c0c40a833503fe222c07bc3310dce0fe447f8179088251e2020c04119f633e43cb877d02024e4c37186eb19e62f1410e80f68203010467d870b19d103de0078b3880832ce407b8cef068a04040ab8cf901ee33bc2eb8cf10ade657402084eb18224afa07bc10302ae33a407b85d119e233e406cc4ff2716232c45a80c52bc611f406c41038bb203decae80f68203177400d8b3881ef33e43be8cf70dba33a407b96e502ad03de3be992703ba03dc3f08cf081ff069c5db40f9837a007207bd399124a23c444f86dd09925b744908af481d72d340988b6c81d31e644ec40e584c607e2069c0d30365038696d953d0ff900c65be81310061034e0988b5c81a31e8417740cb8dba1f0c49387f1124a23c4264839533a233d42f38257088a15c4cd940bfa192177c866404f8dba013a04ec71b276d0256224842c81230f648e7407580ea470203dc9f709b900ae1f083db011a07bc0f581db1ca6) (ReplayFast.packedGroup 6 0x1e1c02a8057096a0164459853300960a5a02cc7ef01a2242202bc8ab115a1ff449180d080ab00a42b284f90f0e012c02a8057096a22ac45688b111b214cc9858169022a03ccbb340578aca0a5c08893b9190622d4079969e80ab15942f288d511b20a5c1c0404b801e00a42b284f90092561449188b50a6605344234049a74600a2018c79b0aca13e43c387c72a522494491889f115a22d41a5873b0a424ee435986ad061e0dca014c12f017607bc01480630b9e007c0b198c10a3a0c7a014c7e1176a06d4147815e800b649c2ec81633246074cca382c5010200141eb8ab8800b103408b800532461e943ee871b0fc2009ec0d9944800b074c0b181d5004e00a44ce80048053074cb66988b0f4e4cb45ce89a301cd009e3d394d8803300a43f0804b1baa16fc025819f01665c0400b80290fc200c41418027021258c400c877729a21222013c04b2e02067c01882830166009c01487a7077a015c1f681f7009e00fc024806f0772039402a404980fe5fac1ef804880af67fc27a4031809600a46ea8017017a4bac00b80eb0fc213ac03d8fd3253a059404f870f00620d2416c947e809700a41f180630bb2649c72e402987be005c014804b00c65c040278cc3007e4f84b2a8352809f067c00b9989028a4dc4a9080848097012c02e84dc8097177400b87e48093039c01f814b06a5005e3ef83e30fc60f6400b85c5080e0c6472e87430fbe0f8c3f183d9002e1714203812f06320c941ef873f1d62275c2a084050155005e1ec83e3002e5bdc1d380a6802f013c0b180490de20f6402584a92cae005c17b83b880970c841f196c12bb2073a00bc04f07c60c6419383210092651c2ea86f107b2005c53a9639094a12a406a847107d6073c0d49a0b0236012c01f965500ab0f7c1a94049809e1f8c18c83250b7e391403c8507034a058c024404f8fc60f6400b87df07c6018c20396b10b7d012e1ef833a80931eb4cc2847b0ac210947834043801e2e2a00cced52e3d003605c807d15b100260158062800b18340314003809e036c00c82e30592010c0e0805500ae012c1be815b02c608dc120800323c647048e58a3b117e02548f691f3157a0012001c0430032013c17181c106fa622c120823702c6056c06d80dd05d20b9c1648003001253dc51d88bf259e0254006801515e20af4063400d80aa015c02c81e1106a2174006923724ba033c931400d80aa0164186871f015e1f92004c00300860064027837d047605740ad80db01ba0ba417381c700963f2c8cd982903c607cc0e883bd018648f47a280088007010c00c804f05c60df416481c700aa015c02c804b0006466c833927324a206b40f092bd10660a4c14c8869001a4842001c043038e013c06d801906fa056c11b82e300b609040b18385059228ec45f8095077e01248c8800320ad012602a80590092000c78a91a923460ac43d8800f158d012602a805720da41a483890510e4600163d88bb28007000c02a80570092012c0d69375105e20c4415884128c200141e88301016e2e4437693eb1491016e021805500b2012c94d919920c649bc51d88bf035a2b1c95187b1254d013e02d967f0086071c00c80570096058c02797e5134665c48cd9067242249440d6937510062722027c04302c6056c00c837d00b659fc0e3805500ae01640258239009e4a6c8cc906324de53dc15481ad26ea2b1c94c92a710621ec4a3092a30b92265c94f404f8086058c02d967f038e012c027919b20ce06b4044404f80865b340b1801906fa59fc0e094f70552196c04883e500ee013c04180fd084e0fc404587e3082636042528a2d136628d45e98a310e061452045d6cd0fca010c1c283830e8a5a3c35f87930345013e02181c100325b3411c815b01be28ec0459409089202bc0278d1114a2194c07187e48123058cb66823902b60df40e081c705c203ec54e93d31476112405783d9009e053c52885f91dee0ca437c85c480b7010c0e08091008607048e080190096478c8ea967f207e3cd402a805700b601641be816307ca472ca7b82a92fca01dc8ed865b04725b3411f80c5019207744de89b713aa260c980879f0e160a6c49993930a2a661c3c48787073d03268e080c9134e0a6417d91af15d648f4377956a8193470416b83cd13120a6c28a8a12818b010c0e081c700324f4c36a80c88033010c0e080492362012400c967f2092010c02a8057038e46040d681e1106251840b18049003259fc824804b2456000ca7b9229307248b44e393468033012c024922b1ec6010c0e091b101ae031402f83a115be0254b1d9225245e48b405792310bbe0062062c04901ae010c0e091b1038e460400780898112031206bc1630085034e38f8028819f1ec45634009a33649cc8968009242103263e0804307860f140649709265a40fc8d78ea305322502064c2ab2d81031602a8057033650940f040c3835a5b0483340ab8f5a27e2044c3a900c501de1e2856700c7002c064404f956e27041e68a04806b2e7419a83a107161f2cbd283c91e91002e03180c500161f8c077400b818a018c00587e5006a018c0628bb5007e013c062806300821b740b0818f02622d7c5c098c301ad013e03180c5007e2edc3be800b0526027ccbd8bb1009e0c1201ac0350225018e031800b00ee0f2404440778f3e0104031809f079a1c343e9892f10e6))) (q (ReplayFast.packedGroup 6 0xc026868880070f6c00083d700d6001c00d85dd0b1a00346888015001e0d1c1ec800b0096019405580a71d1641bc1a1927f0006166c965400d87ae01ac003801b0bba16340008015001e0cd400983d907b6002c2df81930d120044b6084990032075453580750136086c0068385015d004602b85dd0b7e11bc1a383d907ae0f6c00f801d0592017c04c8061007a09f4037842d07ea124c540807300ea00442bb401d803e01dc02b800707ae0f6c005801d00a6008cca381d52f4a084a00ec3d907ae0f6c00e401f87b20f5c1ed805d00b60076540800d00e9000600383d700d6006c2ee8000802b001c1eb806b0036177400a800100a21a2200cc00103ad005600383d700d6006c2ee800f066a0f641ed8019000260a400e8015070e071c0ae810f02721b5423a802f03fa0da475140158bba007c0e3815d070a043c23a8014803f17741ed81d3003e4c6cca382c5058d007e2ee823b0b8a0f1a00ed829068e1704745801d0142071c0d4811b055a320429a81fa80330f6c000932103aa002c1eb806b025e00641eb806b0b190066bd796150b8a04dc05a8032802b1efc19a80130346143403c8034801b01cc008800b000a003c1a383350aee0124b6080150eb6074c00683870f560684b0a836905fa090c03f8e9a802b0014bd281c71d4500462a997a50125001e1e1800f000b004403193dd000a2bfc37580f70efa001c076873316c500160088063000a005c0038015279e50c498086fb0e1a027c01d824116d500560088063125e1fbc00a8d39007d0056008806327ba0402008c28f003d001e002804f004e2dc4008800709ba005407f8b8e802b004400385c508de2edc5c083610efa137400280170a0e00a49ee80851616027c37592f704e61c3c4928923124e23a447087f10bc2130419e87ad03b21e4c0408bb10f32632c07484af072659b43274011802200c426e8b7117021e1c5db8361002a53d45af4015802211bc0f24011812e018a003c2f3002900160038063000a0f0cb8980190742010c60a40079ca6001600293dd0dba00ac04f87030022001c28a8b08800f0044015809f0e061b7428a8006802300ac04f8703007e151449288f10dba00140088b0b05f61ca42608851054202b4bf38bab01a604c45b88b5f00421d2c5cc402b800a004401c80d316e2025c00280110dba00ac2438b808073001401f86ff0512151448e92db124a23c436e943d0e6a50c45d740318b8e0052015c6dd173223945cb4015802a099c4c780048047008c9a380a3012900a61338004804702949a3400b8792002a00fce530009002e1e2800480130a7457740058046003c00f806d0796001403185cf1375001603185cf07b217540208009000a0a4c005805902c61eb4014827f00b6022c03d8067039608ec06e8357005600bc1ff87650ee20de4038829107de11dc2e09829095a2f64745825311da2afc04385a122c245248a68ac1006100ae3d6834107fd00a6196809f0162009e5db8b711732023cad3401f801e018c01183cb0012058c0e9851d063e007c1ec89bb0052058c0e9851d063e007c013802a8053016401587ad02c6102406d804500b600e4044807107d2294a011c091001e018c00c800900521374111801f02c6008a048c00f00c6173c26e8019005300a4007800b00c6002492391cf01e216840b191548053003c020806d065a018c2ec85d500522dc45b280b1020a027c497840928622daa014c009008200a45cc9551011f2474a0592ed170100a63c4832d0bba39d4385808f01622d4c04f868907ca015c1c983a7074a2e5c0488eb50cce02a2008c71f0021005e00b8028815f143c01440ab858200a2054da0f0051029e5a18028813b06740144099850e00a204ac2b3005102461fd80288117026401440899d1e00a2042c2810051020ea1a802881035a3c014407bb35a00a203cc3b7005101de108802880e3082c014406fadf200a2033d44f0051019639e802880bb1cbc014405b8e2a00a202cc6f30051015e378802880ab1bbc014405389ce00a2027c7df0051012e270802880875aec1f240118fc21e9c3e08dd500221c6cc2e9553324e003c0368c110086027401d81cb28224c54acf83d70b7e5c243b28217043e147c0814011802234e41b7404387b20f7c00c800f009e330a008c0112d9a010a024c07105aa02fc84d4043859200a4021810b021a0bec3f0800f27ba04bc57d80a91609004601480430fc2347c2ec812f001e01b49ee80108087347c3f0812f1baa00a436e8703001e01b43c485452c5e2494478839516de2d94029867116c6590c5b5401185920bec008894115fe24f457d8783019500f62d48064805700ac6dc400380062e8a018c175076100a601885dd005100c602580310182010c03181b300921df401e836b0b39012601e8d2501b2341a021cd39009100c602180311bb2019c01e40438062381201ec04b006200f4024801503261f9200ac5dd002a010a024c00f00622df2021c1b500c500c602180310366012c6d3836b25d9010e0188049008609e47074043809200c42eb96cd00961e9cc45831b0085012e13c80488063012402a804b068e003c0188dd5001500c602b8347001e06cc0148053006236ba02bc347001e0154014856509f206cc3c380d10f860d2c35488cb286e2e5202ac79b0365012e014856509f2) (q (ReplayFast.packedGroup 2 0x1f4529868903ea08040038cb900e2019c00480f8800f060c02a809d010602a4c299666800704ac000800f0742039c1f2801700061a243de81e9004a01a43ed8047039207d464b95bd005a00da001c3a107ca005c0738689259a155c034400187ae001c035801b00022944000800707ae01ac00d85dd001e) (ReplayFast.packedGroup 0 0x50002003c00983a1019a039c00183e303de02340f68107070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39166 : (runProg 6 (evenMask 217) (s39166,get4 s39166 0) p39166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h78 h79 h91 h95 h96 h103 h106 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z6737,(R u1 Z4 1)⟩,⟨Z869,Z4390,(R Z7512 u30 30),Z869⟩,⟨Z1735,Z5164,Z1735,Z1735⟩,⟨(R u128 Z2494 128),(R Z5782 u106 106),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3632,(R Z6897 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4606,(R (R Z7735 u30 30) u95 95),(R u117 Z1056 117)⟩,⟨(R Z1945 u46 46),Z5299,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2684,Z5982,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z372 68),Z3829,Z7080,(R u68 Z372 68)⟩,⟨Z1195,(R Z4760 u78 78),Z1195,Z1195⟩,⟨(R u57 Z2097 57),(R Z5534 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2809 53),Z6250,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4122,(R Z7329 u47 47),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R (R Z4867 u78 78) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2264,Z5697,Z2264,Z2264⟩,⟨(R u57 Z2949 57),(R Z6493 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3424,(R Z6769 u30 30),(R u65 Z25 65)⟩,⟨Z913,Z4486,(R Z7578 u30 30),Z913⟩,⟨Z1789,Z5189,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5803,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3686,(R Z6961 u30 30),(R u65 Z212 65)⟩,⟨(R Z1100 u30 30),(R Z4638 u124 124),(R (R Z7787 u46 46) u95 95),(R Z1100 u30 30)⟩,⟨Z1970,(R Z5366 u103 103),Z1970,Z1970⟩,⟨(R Z2717 u124 124),Z6046,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R (R Z7134 u30 30) u47 47),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),(R Z4783 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2159 u46 46),Z5553,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2871,Z6306,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z638 79),Z4175,(R Z7388 u46 46),(R u79 Z638 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4886 u78 78) u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5718 u103 103),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u57 Z3013 57),(R Z6550 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,Z6791,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z961 91),(R Z4526 u103 103),(R Z7646 u30 30),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),Z5234,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,(R Z5829 u124 124),Z2610,Z2610⟩⟩,⟨⟨Z264,Z3729,(R Z7013 u47 47),Z264⟩,⟨Z1125,Z4678,Z7835,Z1125⟩,⟨Z2030,Z5389,Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6106,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z469,(R Z3979 u78 78),(R Z7199 u47 47),Z469⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4818 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2221,Z5577,Z2221,Z2221⟩,⟨Z2904,(R Z6361 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z736 79),Z4227,(R Z7431 u47 47),(R u79 Z736 79)⟩,⟨(R Z1499 u95 95),(R Z5070 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R Z5740 u103 103) u124 124),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6622,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,(R (R Z6852 u46 46) u95 95),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4561 u106 106),(R Z7683 u46 46),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R Z5273 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z5856,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3778,Z7060,Z334⟩,⟨Z1158,Z4707,Z1158,Z1158⟩,⟨Z2068,Z5411,Z2068,Z2068⟩,⟨(R u53 Z2757 53),Z6174,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4018 u78 78),(R Z7279 u46 46),(R u91 Z535 91)⟩,⟨Z1327,(R (R (R Z4849 u78 78) u103 103) u106 106),Z1327,Z1327⟩,⟨Z2241,(R Z5667 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2932 121),(R Z6434 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4274 u106 106),(R Z7470 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5144 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5762 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6682,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,Z6742,(R u1 Z11 1)⟩,⟨Z882,Z4401,(R Z7526 u30 30),Z882⟩,⟨Z1744,Z5171,Z1744,Z1744⟩,⟨Z2498,Z5789,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z173 68),Z3639,Z6919,(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z4611 u124 124),(R (R Z7750 u30 30) u46 46),(R u117 Z1064 117)⟩,⟨(R Z1950 u46 46),(R Z5311 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2692,Z5998,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R Z7098 u95 95),(R u68 Z379 68)⟩,⟨Z1205,(R (R Z4765 u78 78) u124 124),Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R (R Z5539 u103 103) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6266,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4135,(R Z7343 u30 30),(R u68 Z589 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4871 u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2273,(R Z5702 u124 124),Z2273,Z2273⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6510,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,(R Z6775 u46 46),(R u65 Z31 65)⟩,⟨Z917,Z4494,(R Z7609 u47 47),Z917⟩,⟨(R Z1814 u103 103),Z5201,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2582,(R Z5808 u124 124),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3696,(R Z6972 u30 30),(R u65 Z219 65)⟩,⟨Z1108,Z4653,(R Z7799 u46 46),Z1108⟩,⟨Z1974,(R Z5372 u103 103),Z1974,Z1974⟩,⟨(R u53 Z2724 53),(R Z6061 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,Z7145,(R u65 Z431 65)⟩,⟨Z1231,(R Z4790 u78 78),Z1231,Z1231⟩,⟨Z2191,Z5558,Z2191,Z2191⟩,⟨(R Z2883 u64 64),Z6322,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4190,(R Z7395 u47 47),(R Z650 u78 78)⟩,⟨Z1447,(R (R Z4891 u78 78) u124 124),Z1447,Z1447⟩,⟨Z2328,(R (R Z5722 u103 103) u124 124),Z2328,Z2328⟩,⟨(R u121 Z3039 121),(R (R Z6557 u30 30) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,(R Z6815 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R Z4535 u103 103),(R Z7650 u30 30),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5251,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R Z5836 u124 124),Z2634,Z2634⟩⟩,⟨⟨Z277,Z3735,(R Z7024 u47 47),Z277⟩,⟨Z1129,Z4689,(R Z7844 u46 46),Z1129⟩,⟨Z2038,(R Z5394 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2744 117),Z6121,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3987 u78 78),(R Z7234 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1290,(R (R Z4823 u78 78) u124 124),Z1290,Z1290⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨(R u57 Z2916 57),Z6377,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4238,(R Z7440 u46 46),(R u79 Z744 79)⟩,⟨(R u96 Z1537 96),Z5106,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2430,(R Z5746 u103 103),Z2430,Z2430⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6642 u47 47),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3583,(R Z6871 u47 47),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R Z4569 u106 106),(R (R Z7693 u30 30) u46 46),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z5278,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2667,(R Z5863 u124 124),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3789,(R Z7065 u47 47),(R u4 Z341 4)⟩,⟨Z1174,Z4718,Z1174,Z1174⟩,⟨Z2073,(R Z5521 u103 103),Z2073,Z2073⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6193 u30 30),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4028 u78 78),Z7294,(R u4 Z551 4)⟩,⟨Z1331,(R (R Z4853 u78 78) u103 103),Z1331,Z1331⟩,⟨Z2245,Z5672,Z2245,Z2245⟩,⟨(R u121 Z2936 121),(R Z6453 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4293,(R Z7476 u47 47),(R Z784 u32 32)⟩,⟨(R u65 Z1689 65),(R Z5149 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5767 u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3319,(R Z6702 u47 47),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,Z6746,(R u1 Z15 1)⟩,⟨Z890,(R Z4410 u124 124),(R Z7549 u47 47),Z890⟩,⟨(R Z1763 u106 106),Z5177,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,(R Z5793 u124 124),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z180 1),Z3645,Z6933,(R u1 Z180 1)⟩,⟨Z1070,Z4619,(R (R Z7759 u30 30) u46 46),Z1070⟩,⟨Z1959,Z5335,Z1959,Z1959⟩,⟨Z2698,(R Z6013 u46 46),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z395 1),Z3858,Z7113,(R u1 Z395 1)⟩,⟨(R u96 Z1210 96),(R (R Z4773 u78 78) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u106 106),(R Z5544 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2833 117),(R Z6278 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z605,(R Z4150 u106 106),(R Z7350 u47 47),Z605⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4876 u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5709 u103 103) u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2981 121),(R (R Z6533 u30 30) u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z35,Z3470,Z6781,Z35⟩,⟨(R Z942 u27 27),(R Z4503 u124 124),(R Z7630 u47 47),(R Z942 u27 27)⟩,⟨Z1818,(R Z5225 u106 106),Z1818,Z1818⟩,⟨Z2600,(R Z5815 u124 124),Z2600,Z2600⟩⟩,⟨⟨Z243,Z3716,(R Z6982 u30 30),Z243⟩,⟨Z1115,(R Z4663 u124 124),Z7806,Z1115⟩,⟨Z1981,(R Z5378 u106 106),Z1981,Z1981⟩,⟨(R u53 Z2729 53),Z6077,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z452,Z3883,(R Z7163 u46 46),Z452⟩,⟨(R u57 Z1253 57),(R Z4794 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2211 u47 47),Z5565,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u128 Z2894 128),Z6330,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z663,Z4206,(R Z7420 u47 47),Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4897 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,(R (R Z5729 u103 103) u124 124),Z2344,Z2344⟩,⟨Z3072,(R Z6577 u95 95),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3531,(R Z6826 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R Z4540 u103 103),(R Z7670 u47 47),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z5261 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,Z5842,Z2646,Z2646⟩⟩,⟨⟨(R Z302 u15 15),Z3741,Z7042,(R Z302 u15 15)⟩,⟨Z1134,Z4693,Z1134,Z1134⟩,⟨Z2044,(R Z5400 u124 124),Z2044,Z2044⟩,⟨(R u117 Z2749 117),Z6138,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3996 u78 78),(R Z7252 u30 30),(R Z515 u15 15)⟩,⟨Z1308,(R Z4840 u78 78),Z1308,Z1308⟩,⟨Z2232,(R Z5655 u103 103),Z2232,Z2232⟩,⟨(R u57 Z2921 57),Z6394,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4243 u124 124),(R Z7455 u95 95),(R u79 Z753 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5131,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u79 Z2437 79),(R Z5753 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6654,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,(R Z6881 u47 47),(R u68 Z161 68)⟩,⟨Z1023,(R (R Z4579 u106 106) u124 124),Z7706,Z1023⟩,⟨(R u117 Z1907 117),(R Z5282 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,(R Z5914 u30 30),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3799,Z7071,(R u4 Z351 4)⟩,⟨(R Z1179 u95 95),(R Z4726 u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2080 u103 103),Z5525,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2782 117),Z6214,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4035 u78 78),(R Z7298 u95 95),(R u4 Z560 4)⟩,⟨Z1337,(R (R Z4858 u78 78) u103 103),Z1337,Z1337⟩,⟨Z2249,(R Z5677 u124 124),Z2249,Z2249⟩,⟨(R u121 Z2941 121),Z6462,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4309,(R Z7484 u46 46),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5154 u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R (R Z5771 u106 106) u124 124),Z2485,Z2485⟩,⟨Z3337,Z6719,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z6764,(R u65 Z21 65)⟩,⟨Z903,(R Z4473 u106 106),Z7567,Z903⟩,⟨Z1773,Z5182,Z1773,Z1773⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5798,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R Z6942 u46 46),(R u65 Z202 65)⟩,⟨Z1088,Z4626,(R (R Z7773 u47 47) u95 95),Z1088⟩,⟨Z1965,(R Z5360 u124 124),Z1965,Z1965⟩,⟨(R Z2713 u124 124),Z6030,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R Z7124 u46 46),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),(R Z4777 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2151,(R (R Z5548 u106 106) u124 124),Z2151,Z2151⟩,⟨(R u117 Z2845 117),Z6294,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z619,Z4169,(R (R Z7367 u47 47) u95 95),Z619⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4882 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5713 u103 103) u106 106),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3001 57),(R Z6542 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,Z6787,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z952 91),(R Z4517 u103 103),Z7641,(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),Z5229,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,Z5822,Z2606,Z2606⟩⟩,⟨⟨Z250,Z3722,(R Z6995 u30 30),Z250⟩,⟨Z1120,Z4673,(R Z7824 u47 47),Z1120⟩,⟨Z2000,Z5383,Z2000,Z2000⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6088 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z461,Z3907,(R Z7184 u46 46),Z461⟩,⟨(R u121 Z1270 121),(R Z4814 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),Z5571,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 Z2900 128),Z6342,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4214 u106 106),Z7427,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1495 u95 95),Z5059,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2376,(R (R Z5735 u103 103) u124 124),Z2376,Z2376⟩,⟨Z3076,Z6606,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3546,(R Z6843 u30 30),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R Z4550 u103 103),Z7676,(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z5268 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2657,(R Z5847 u124 124),Z2657,Z2657⟩⟩,⟨⟨Z310,Z3760,Z7056,Z310⟩,⟨Z1143,(R Z4697 u124 124),Z1143,Z1143⟩,⟨Z2053,(R Z5405 u124 124),Z2053,Z2053⟩,⟨Z2753,(R Z6154 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z523,(R (R Z4010 u78 78) u106 106),Z7265,Z523⟩,⟨Z1316,(R Z4844 u78 78),Z1316,Z1316⟩,⟨Z2237,(R Z5663 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2928 57),Z6418,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4266,(R Z7464 u46 46),(R (R u79 Z757 79) u95 95)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5138 u103 103) u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u79 Z2446 79),(R Z5757 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u128 Z3243 128),Z6666,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3606,(R Z6891 u30 30),(R u68 Z165 68)⟩,⟨(R u53 Z1033 53),Z4598,(R Z7723 u46 46),(R u53 Z1033 53)⟩,⟨Z1924,Z5288,Z1924,Z1924⟩,⟨Z2678,Z5966,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z365 68),Z3823,Z7076,(R u68 Z365 68)⟩,⟨Z1183,(R Z4756 u78 78),Z1183,Z1183⟩,⟨(R u57 Z2086 57),(R Z5529 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2789 117),Z6226,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4045 u78 78),(R Z7304 u47 47),(R u4 Z566 4)⟩,⟨(R u91 Z1369 91),(R (R Z4862 u78 78) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2254,(R Z5690 u124 124),Z2254,Z2254⟩,⟨(R u121 Z2945 121),(R Z6478 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4378 u103 103),(R Z7502 u30 30),(R u65 Z845 65)⟩,⟨Z1723,Z5159,Z1723,Z1723⟩,⟨(R u128 Z2490 128),(R (R Z5776 u106 106) u124 124),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3353,(R Z6727 u46 46),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z6738 u30 30),(R u1 Z8 1)⟩,⟨Z873,Z4394,(R Z7518 u46 46),Z873⟩,⟨Z1736,Z5165,Z1736,Z1736⟩,⟨Z2495,(R (R Z5783 u106 106) u124 124),Z2495,Z2495⟩⟩,⟨⟨(R u68 Z170 68),Z3633,(R Z6907 u30 30),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4608,(R (R Z7736 u30 30) u95 95),(R u117 Z1058 117)⟩,⟨(R Z1946 u46 46),(R Z5304 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2689,Z5986,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z373 68),Z3830,Z7083,(R u68 Z373 68)⟩,⟨Z1198,(R Z4761 u78 78),Z1198,Z1198⟩,⟨(R u57 Z2100 57),(R Z5535 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),(R Z6253 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4123,(R Z7333 u30 30),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),(R Z4868 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2266,Z5698,Z2266,Z2266⟩,⟨(R u57 Z2950 57),(R Z6494 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,(R Z6770 u95 95),(R u65 Z28 65)⟩,⟨Z914,Z4490,(R Z7579 u95 95),Z914⟩,⟨Z1799,(R Z5191 u124 124),Z1799,Z1799⟩,⟨Z2560,(R Z5804 u124 124),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z213 65),Z3690,Z6964,(R u65 Z213 65)⟩,⟨(R Z1101 u30 30),(R Z4639 u124 124),(R (R Z7788 u47 47) u95 95),(R Z1101 u30 30)⟩,⟨Z1971,(R Z5368 u103 103),Z1971,Z1971⟩,⟨(R Z2718 u124 124),Z6050,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R Z7137 u95 95),(R u65 Z427 65)⟩,⟨Z1224,(R Z4787 u78 78),Z1224,Z1224⟩,⟨(R Z2161 u46 46),Z5554,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2878,(R Z6309 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z639 79),(R Z4178 u124 124),(R Z7389 u47 47),(R u79 Z639 79)⟩,⟨(R u91 Z1423 91),(R Z4888 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2322,(R Z5719 u103 103),Z2322,Z2322⟩,⟨(R u121 Z3036 121),(R (R Z6553 u30 30) u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R Z6796 u30 30),Z88⟩,⟨Z966,(R Z4530 u103 103),(R Z7647 u30 30),Z966⟩,⟨(R u4 Z1837 4),(R Z5247 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z5831,Z2611,Z2611⟩⟩,⟨⟨Z270,Z3730,(R Z7018 u46 46),Z270⟩,⟨Z1126,Z4679,(R (R Z7837 u46 46) u47 47),Z1126⟩,⟨Z2032,Z5390,Z2032,Z2032⟩,⟨(R u117 Z2741 117),Z6110,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3984 u78 78),(R Z7212 u47 47),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4819 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z5578 u124 124),Z2222,Z2222⟩,⟨(R u128 Z2905 128),(R Z6362 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u79 Z738 79),Z4230,Z7437,(R u79 Z738 79)⟩,⟨(R u96 Z1527 96),Z5081,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5742 u103 103),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6630,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3570,(R (R Z6853 u47 47) u95 95),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z4562 u106 106),(R Z7685 u47 47),(R u68 Z1008 68)⟩,⟨(R u53 Z1883 53),(R (R Z5274 u106 106) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2663,(R Z5857 u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3780,Z7062,(R u4 Z335 4)⟩,⟨Z1161,(R Z4710 u124 124),Z1161,Z1161⟩,⟨Z2070,(R Z5412 u124 124),Z2070,Z2070⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6178,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4020 u78 78),(R Z7280 u47 47),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1328,(R (R Z4850 u78 78) u103 103),Z1328,Z1328⟩,⟨Z2242,(R Z5668 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z6440 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4278,(R Z7471 u47 47),(R Z780 u15 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5145 u103 103) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5763 u106 106),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z6690 u46 46) u47 47),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,Z6743,(R u1 Z12 1)⟩,⟨Z885,Z4403,(R (R Z7527 u30 30) u46 46),Z885⟩,⟨(R Z1760 u106 106),Z5172,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2499 128),Z5790,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R Z6922 u30 30),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R Z4612 u124 124),(R (R Z7751 u30 30) u47 47),(R u117 Z1065 117)⟩,⟨Z1952,(R Z5329 u103 103),Z1952,Z1952⟩,⟨Z2693,Z6002,Z2693,Z2693⟩⟩,⟨⟨Z387,Z3837,Z7107,Z387⟩,⟨(R Z1206 u32 32),(R Z4767 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5541 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z6270,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,Z7347,(R u68 Z590 68)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4872 u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2275,Z5704,Z2275,Z2275⟩,⟨(R u57 Z2954 57),Z6514,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3441,(R Z6776 u47 47),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),Z4498,(R Z7615 u47 47),(R Z938 u27 27)⟩,⟨Z1815,Z5207,Z1815,Z1815⟩,⟨Z2585,Z5810,Z2585,Z2585⟩⟩,⟨⟨Z225,Z3707,Z6976,Z225⟩,⟨Z1110,Z4658,(R Z7800 u47 47),Z1110⟩,⟨Z1975,(R Z5373 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2725 53),(R Z6062 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3880,Z7146,Z436⟩,⟨Z1235,(R Z4791 u78 78),Z1235,Z1235⟩,⟨Z2193,Z5559,Z2193,Z2193⟩,⟨(R u128 Z2890 128),Z6325,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z653,Z4197,(R Z7401 u30 30),Z653⟩,⟨Z1458,(R Z4893 u78 78),Z1458,Z1458⟩,⟨Z2330,(R Z5724 u103 103),Z2330,Z2330⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6561 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3506,(R Z6819 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R Z4537 u103 103),(R Z7655 u95 95),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5257,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z5838,Z2635,Z2635⟩⟩,⟨⟨(R Z279 u78 78),Z3737,(R Z7027 u46 46),(R Z279 u78 78)⟩,⟨Z1130,Z4690,(R (R Z7849 u46 46) u47 47),Z1130⟩,⟨Z2039,Z5396,Z2039,Z2039⟩,⟨(R u117 Z2745 117),Z6126,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3988 u78 78),(R Z7235 u47 47),(R (R Z492 u78 78) u106 106)⟩,⟨Z1291,(R Z4825 u78 78),Z1291,Z1291⟩,⟨Z2226,(R Z5585 u124 124),Z2226,Z2226⟩,⟨(R u57 Z2917 57),Z6378,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4239,(R Z7441 u47 47),(R u79 Z746 79)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5112 u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u79 Z2431 79),(R (R Z5747 u103 103) u124 124),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6644 u47 47),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3585,(R Z6874 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z4570 u106 106),(R Z7695 u30 30),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),Z5279,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2668,Z5865,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z345 4),Z3794,Z7066,(R u4 Z345 4)⟩,⟨(R Z1176 u95 95),Z4719,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2077 u103 103),(R Z5522 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6202,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4029 u78 78),Z7295,(R u4 Z554 4)⟩,⟨Z1334,(R (R Z4854 u78 78) u103 103),Z1334,Z1334⟩,⟨Z2246,Z5673,Z2246,Z2246⟩,⟨(R u121 Z2937 121),(R Z6454 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4294,(R Z7479 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1692 65),(R Z5150 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,(R Z5768 u106 106),Z2481,Z2481⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R Z6754 u30 30),(R u1 Z17 1)⟩,⟨Z895,(R Z4411 u124 124),(R Z7553 u46 46),Z895⟩,⟨(R Z1764 u106 106),Z5178,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5795,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3647,Z6934,(R u1 Z182 1)⟩,⟨Z1076,Z4620,(R (R Z7760 u30 30) u47 47),Z1076⟩,⟨Z1961,Z5339,Z1961,Z1961⟩,⟨Z2699,(R Z6014 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R Z7114 u46 46),(R u1 Z398 1)⟩,⟨Z1212,(R (R Z4774 u78 78) u106 106),Z1212,Z1212⟩,⟨Z2138,(R Z5545 u106 106),Z2138,Z2138⟩,⟨(R u117 Z2834 117),(R Z6282 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z606,Z4154,(R Z7357 u30 30),Z606⟩,⟨Z1394,(R Z4878 u78 78),Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5710 u103 103) u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6537 u30 30),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3471,Z6782,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z943 u27 27),Z4510,(R Z7633 u30 30),(R Z943 u27 27)⟩,⟨(R u4 Z1822 4),Z5226,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z5818,Z2601,Z2601⟩⟩,⟨⟨Z244,Z3718,(R Z6983 u95 95),Z244⟩,⟨Z1116,(R Z4664 u124 124),(R Z7808 u46 46),Z1116⟩,⟨Z1984,(R (R Z5379 u106 106) u124 124),Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6078,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z453,Z3884,(R Z7164 u47 47),Z453⟩,⟨(R u57 Z1254 57),(R Z4795 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u47 47),Z5567,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2897,(R Z6334 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4207,(R Z7424 u30 30),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4898 u78 78) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,(R Z5731 u103 103),Z2345,Z2345⟩,⟨(R Z3073 u64 64),(R (R Z6588 u46 46) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3534,(R Z6829 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4542 u103 103) u124 124),Z7673,(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5264 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,Z5843,Z2647,Z2647⟩⟩,⟨⟨(R Z303 u15 15),Z3756,(R Z7049 u46 46),(R Z303 u15 15)⟩,⟨Z1135,Z4694,Z1135,Z1135⟩,⟨Z2045,Z5402,Z2045,Z2045⟩,⟨(R u117 Z2750 117),Z6142,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4002 u78 78),(R (R Z7253 u30 30) u46 46),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1310 u30 30),(R Z4841 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2233,(R Z5659 u103 103),Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4250,(R (R Z7457 u46 46) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u96 Z1643 96),Z5134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2439,(R Z5754 u106 106),Z2439,Z2439⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6657 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,Z6886,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4585 u106 106),(R Z7715 u47 47),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z5284,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z5954,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z352 4),Z3800,(R Z7072 u30 30),(R u4 Z352 4)⟩,⟨(R Z1180 u95 95),(R Z4727 u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2081 u103 103),Z5526,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2783 117),(R Z6218 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4036 u78 78),Z7301,(R u4 Z561 4)⟩,⟨Z1338,(R (R Z4859 u78 78) u106 106),Z1338,Z1338⟩,⟨Z2250,Z5679,Z2250,Z2250⟩,⟨(R u121 Z2942 121),Z6469,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4310,(R Z7486 u47 47),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5156 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2486 128),(R Z5773 u106 106),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3341,(R Z6721 u30 30),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z6766,(R u65 Z22 65)⟩,⟨Z905,(R Z4474 u106 106),(R Z7568 u30 30),Z905⟩,⟨Z1782,(R Z5184 u124 124),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5799 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3680,(R Z6943 u47 47),(R u65 Z206 65)⟩,⟨Z1092,Z4629,(R (R Z7779 u47 47) u95 95),Z1092⟩,⟨Z1966,Z5362,Z1966,Z1966⟩,⟨(R Z2714 u124 124),Z6034,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R (R Z7128 u30 30) u95 95),(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),(R Z4779 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2152,(R Z5550 u106 106),Z2152,Z2152⟩,⟨(R u117 Z2847 117),Z6298,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z620 u15 15),Z4170,(R Z7380 u47 47),(R Z620 u15 15)⟩,⟨(R Z1418 u27 27),(R Z4883 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z5714 u103 103) u106 106) u124 124),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3002 57),(R Z6545 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3491,Z6788,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z954 91),(R Z4518 u103 103),(R (R Z7643 u30 30) u95 95),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),Z5230,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z5823,Z2607,Z2607⟩⟩,⟨⟨Z251,Z3725,(R Z6996 u30 30),Z251⟩,⟨Z1122,Z4674,Z7825,Z1122⟩,⟨(R Z2001 u47 47),Z5385,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2737 117),(R Z6090 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z462,Z3954,Z7191,Z462⟩,⟨(R u121 Z1271 121),(R (R Z4815 u78 78) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z5572,Z2217,Z2217⟩,⟨Z2901,Z6350,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z732 79),Z4218,Z7428,(R u79 Z732 79)⟩,⟨(R Z1496 u95 95),(R Z5062 u103 103),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5737 u103 103),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3078 u64 64),Z6610,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3547,(R (R Z6844 u30 30) u46 46),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),(R Z4551 u103 103),(R Z7678 u46 46),(R u68 Z999 68)⟩,⟨Z1865,(R Z5269 u106 106),Z1865,Z1865⟩,⟨Z2658,(R Z5851 u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z315 79),Z3762,Z7057,(R u79 Z315 79)⟩,⟨Z1146,(R Z4698 u124 124),Z1146,Z1146⟩,⟨Z2055,Z5407,Z2055,Z2055⟩,⟨(R u53 Z2754 53),(R Z6158 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4011 u78 78) u106 106),(R Z7269 u47 47),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1320,(R Z4845 u78 78),Z1320,Z1320⟩,⟨Z2238,(R Z5664 u106 106),Z2238,Z2238⟩,⟨(R (R u57 Z2929 57) u61 61),Z6422,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z758,(R Z4269 u103 103),(R Z7465 u47 47),Z758⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5139 u103 103),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2448 u103 103),(R (R Z5758 u106 106) u124 124),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u128 Z3245 128),(R Z6673 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3609,(R Z6892 u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),Z4600,(R Z7724 u47 47),(R u53 Z1038 53)⟩,⟨Z1928,(R Z5289 u124 124),Z1928,Z1928⟩,⟨Z2680,Z5970,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z366 68),Z3826,Z7077,(R u68 Z366 68)⟩,⟨Z1186,(R (R Z4757 u78 78) u103 103),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z5531,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2806,Z6234,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R Z4046 u78 78),Z7305,(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),(R (R Z4863 u78 78) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2258,Z5693,Z2258,Z2258⟩,⟨Z2946,(R Z6480 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z849 65),(R Z4382 u106 106),Z7506,(R u65 Z849 65)⟩,⟨Z1726,Z5160,Z1726,Z1726⟩,⟨Z2491,(R Z5778 u106 106),Z2491,Z2491⟩,⟨Z3355,(R Z6728 u47 47),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z6739 u95 95),(R u1 Z9 1)⟩,⟨Z875,Z4395,Z7520,Z875⟩,⟨Z1738,Z5168,Z1738,Z1738⟩,⟨(R u128 Z2496 128),(R Z5785 u106 106),(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3635,(R Z6914 u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4609 u124 124),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u117 Z1059 117)⟩,⟨(R Z1948 u46 46),(R Z5307 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2690,(R Z5989 u30 30),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z377 68),Z3832,(R Z7085 u30 30),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R Z4763 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2102 57),(R Z5537 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2817 53),(R Z6254 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4126,Z7338,(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),(R Z4869 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2267,(R Z5699 u124 124),Z2267,Z2267⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6502,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,Z6773,(R u65 Z29 65)⟩,⟨Z915,Z4491,(R Z7585 u47 47),Z915⟩,⟨Z1805,Z5199,Z1805,Z1805⟩,⟨Z2576,Z5806,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z214 65),Z3691,Z6965,(R u65 Z214 65)⟩,⟨Z1103,(R Z4640 u124 124),(R Z7789 u95 95),Z1103⟩,⟨Z1972,(R Z5369 u103 103),Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z6054,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R Z7139 u95 95),(R u65 Z428 65)⟩,⟨(R u96 Z1226 96),(R (R Z4788 u78 78) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2162 u46 46),Z5555,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2880 u64 64),(R Z6310 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4186,Z7390,(R u79 Z640 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4889 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2323,(R Z5720 u103 103),Z2323,Z2323⟩,⟨(R u121 Z3037 121),(R (R Z6554 u30 30) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3501,(R Z6802 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R Z4533 u103 103),(R (R Z7648 u30 30) u46 46),Z970⟩,⟨(R u4 Z1838 4),(R Z5248 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,(R Z5832 u124 124),Z2613,Z2613⟩⟩,⟨⟨(R Z275 u78 78),Z3732,(R Z7019 u47 47),(R Z275 u78 78)⟩,⟨Z1127,Z4680,(R Z7838 u46 46),Z1127⟩,⟨Z2033,Z5391,Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z6114,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3985 u78 78),(R Z7224 u47 47),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R Z4821 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z5580,Z2223,Z2223⟩,⟨Z2908,Z6370,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z740 79),Z4233,Z7438,(R u79 Z740 79)⟩,⟨(R u96 Z1528 96),Z5103,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5743 u103 103),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6634,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3581,(R Z6859 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4563 u106 106),(R (R Z7688 u30 30) u95 95),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z5276 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2665,Z5859,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3784,Z7063,(R u4 Z339 4)⟩,⟨Z1162,(R Z4712 u124 124),Z1162,Z1162⟩,⟨Z2071,Z5414,Z2071,Z2071⟩,⟨(R u53 Z2759 53),Z6182,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,(R Z4024 u78 78),(R (R Z7287 u46 46) u47 47),Z546⟩,⟨Z1329,(R (R Z4851 u78 78) u103 103),Z1329,Z1329⟩,⟨Z2243,(R (R Z5669 u106 106) u124 124),Z2243,Z2243⟩,⟨(R u121 Z2934 121),Z6442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4282,Z7472,(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5147 u103 103),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5764 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z6692 u46 46) u47 47),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R Z6744 u46 46),(R u1 Z13 1)⟩,⟨Z887,Z4406,(R Z7533 u95 95),Z887⟩,⟨Z1761,Z5174,Z1761,Z1761⟩,⟨(R u128 Z2500 128),Z5791,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z175,Z3642,(R Z6923 u95 95),Z175⟩,⟨(R u117 Z1067 117),Z4617,(R (R Z7755 u30 30) u46 46),(R u117 Z1067 117)⟩,⟨Z1954,Z5331,Z1954,Z1954⟩,⟨Z2695,Z6006,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z389 1),Z3839,(R Z7108 u30 30),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z4768 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R Z5542 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6273,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4143,Z7348,(R u68 Z592 68)⟩,⟨(R u91 Z1391 91),(R (R Z4873 u78 78) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5706 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),(R Z6518 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,Z6777,(R u65 Z33 65)⟩,⟨Z940,Z4499,(R Z7620 u47 47),Z940⟩,⟨(R Z1816 u103 103),Z5223,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2598,(R Z5811 u124 124),Z2598,Z2598⟩⟩,⟨⟨Z228,Z3710,(R Z6978 u46 46),Z228⟩,⟨Z1113,(R Z4661 u124 124),Z7803,Z1113⟩,⟨Z1976,(R Z5374 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z6070,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z440,Z3881,(R Z7155 u47 47),Z440⟩,⟨(R u57 Z1242 57),(R Z4792 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z5561,Z2198,Z2198⟩,⟨Z2891,Z6326,Z2891,Z2891⟩⟩,⟨⟨Z654,Z4198,(R Z7407 u46 46),Z654⟩,⟨Z1459,(R Z4894 u78 78),Z1459,Z1459⟩,⟨Z2336,(R Z5726 u103 103),Z2336,Z2336⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6562 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3527,Z6823,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z4538 u103 103),Z7661,(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z5258 u103 103) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2637,Z5839,Z2637,Z2637⟩⟩,⟨⟨(R Z280 u78 78),Z3738,(R Z7028 u47 47),(R Z280 u78 78)⟩,⟨Z1131,Z4691,Z1131,Z1131⟩,⟨Z2040,Z5398,Z2040,Z2040⟩,⟨(R u117 Z2747 117),(R Z6129 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,(R Z3993 u78 78),(R Z7244 u46 46),Z493⟩,⟨Z1296,(R (R Z4838 u78 78) u103 103),Z1296,Z1296⟩,⟨Z2228,(R (R Z5653 u103 103) u106 106),Z2228,Z2228⟩,⟨(R u57 Z2918 57),Z6382,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4241 u124 124),(R (R Z7449 u30 30) u46 46),(R u79 Z749 79)⟩,⟨Z1568,(R Z5128 u106 106),Z1568,Z1568⟩,⟨Z2433,(R Z5749 u103 103),Z2433,Z2433⟩,⟨(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),Z6646,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3586,(R Z6875 u47 47),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4574 u106 106),(R (R Z7701 u46 46) u95 95),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5280,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2669,(R Z5867 u124 124),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z346 4),Z3795,Z7069,(R u4 Z346 4)⟩,⟨(R Z1177 u95 95),Z4720,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2078 u103 103),Z5523,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2763 53),Z6206,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4032 u78 78),Z7296,(R u4 Z555 4)⟩,⟨Z1335,(R (R Z4855 u78 78) u103 103),Z1335,Z1335⟩,⟨Z2247,Z5675,Z2247,Z2247⟩,⟨(R u121 Z2938 121),(R Z6456 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4298,(R Z7480 u47 47),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u65 Z1694 65),(R Z5151 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2483 128),(R Z5769 u106 106),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z6760 u46 46),(R u1 Z18 1)⟩,⟨Z899,Z4418,(R Z7557 u46 46),Z899⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5796,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3649,Z6935,(R u1 Z186 1)⟩,⟨Z1079,Z4621,(R (R (R Z7763 u30 30) u46 46) u47 47),Z1079⟩,⟨Z1962,(R Z5352 u103 103),Z1962,Z1962⟩,⟨Z2704,(R Z6018 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z401 1),Z3860,Z7122,(R u1 Z401 1)⟩,⟨(R u96 Z1213 96),(R Z4775 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2140,(R Z5546 u106 106),Z2140,Z2140⟩,⟨(R u117 Z2836 117),(R Z6284 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z607,Z4158,(R (R Z7358 u30 30) u46 46),Z607⟩,⟨Z1409,(R Z4879 u78 78),Z1409,Z1409⟩,⟨(R Z2293 u124 124),(R (R Z5711 u103 103) u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z2999,(R Z6538 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3472,(R Z6783 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z945 91),Z4511,(R Z7639 u46 46),(R u91 Z945 91)⟩,⟨(R u4 Z1825 4),Z5227,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z5819,Z2602,Z2602⟩⟩,⟨⟨Z248,Z3719,Z6986,Z248⟩,⟨Z1117,Z4670,Z7810,Z1117⟩,⟨Z1987,(R Z5381 u106 106),Z1987,Z1987⟩,⟨(R u53 Z2732 53),Z6082,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z456,Z3885,Z7165,Z456⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4796 u78 78) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2213,Z5568,Z2213,Z2213⟩,⟨Z2898,(R Z6337 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4210 u103 103),(R Z7425 u95 95),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4900 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R Z5733 u103 103),Z2346,Z2346⟩,⟨(R Z3074 u64 64),(R Z6594 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3540,(R Z6835 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R (R Z4544 u103 103) u124 124),(R Z7674 u46 46),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R (R Z5265 u103 103) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,(R Z5844 u124 124),Z2648,Z2648⟩⟩,⟨⟨Z304,Z3758,(R Z7050 u47 47),Z304⟩,⟨Z1137,Z4695,Z1137,Z1137⟩,⟨Z2046,Z5403,Z2046,Z2046⟩,⟨(R u117 Z2751 117),Z6146,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4004 u78 78),(R (R Z7254 u30 30) u47 47),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1311 u30 30),(R Z4842 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2234,(R (R Z5660 u103 103) u124 124),Z2234,Z2234⟩,⟨(R u57 Z2926 57),Z6406,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4251,(R (R Z7458 u47 47) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u96 Z1644 96),(R Z5135 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2440 79),(R Z5755 u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6658 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3595,Z6888,(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z4586 u106 106),(R Z7719 u46 46),(R u53 Z1030 53)⟩,⟨(R u117 Z1917 117),Z5285,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2675,Z5958,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z353 4),Z3801,(R Z7073 u95 95),(R u4 Z353 4)⟩,⟨(R Z1181 u95 95),(R Z4751 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2082,Z5527,Z2082,Z2082⟩,⟨(R u117 Z2785 117),(R Z6222 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4039 u78 78) u124 124),Z7302,(R u4 Z563 4)⟩,⟨Z1339,(R (R Z4860 u78 78) u106 106),Z1339,Z1339⟩,⟨Z2252,(R Z5684 u124 124),Z2252,Z2252⟩,⟨(R u121 Z2943 121),Z6470,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4311,Z7495,(R u65 Z840 65)⟩,⟨Z1706,Z5157,Z1706,Z1706⟩,⟨Z2487,(R Z5774 u106 106),Z2487,Z2487⟩,⟨Z3351,(R Z6722 u95 95),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z6767,(R u65 Z23 65)⟩,⟨Z908,(R Z4475 u106 106),(R Z7575 u47 47),Z908⟩,⟨Z1787,Z5186,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5801,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3683,(R Z6949 u30 30),(R u65 Z207 65)⟩,⟨Z1095,Z4634,(R (R Z7783 u46 46) u95 95),Z1095⟩,⟨Z1968,(R Z5364 u103 103),Z1968,Z1968⟩,⟨Z2715,Z6038,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R Z7132 u30 30),(R u65 Z421 65)⟩,⟨Z1221,(R Z4780 u78 78),Z1221,Z1221⟩,⟨(R Z2157 u46 46),Z5551,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2857 u103 103),Z6302,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z621 u15 15),Z4171,Z7383,(R Z621 u15 15)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4884 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5716 u103 103) u106 106),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3010 57),(R Z6546 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3493,(R Z6789 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R Z4519 u103 103),(R Z7644 u30 30),Z956⟩,⟨(R u4 Z1833 4),Z5231,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z5824,Z2608,Z2608⟩⟩,⟨⟨Z254,Z3726,(R (R Z6997 u30 30) u46 46),Z254⟩,⟨Z1123,Z4676,(R (R Z7827 u46 46) u47 47),Z1123⟩,⟨(R Z2002 u47 47),Z5386,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2738 117),Z6094,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z464,(R Z3977 u78 78),Z7197,Z464⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4816 u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z5573,Z2219,Z2219⟩,⟨(R u128 Z2902 128),Z6354,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4219,Z7429,(R u79 Z733 79)⟩,⟨(R Z1497 u95 95),Z5064,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5738 u103 103),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3548,(R (R Z6845 u30 30) u47 47),(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),(R Z4554 u106 106),(R Z7679 u47 47),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5270 u106 106),Z1871,Z1871⟩,⟨Z2659,Z5853,Z2659,Z2659⟩⟩,⟨⟨(R u79 Z321 79),Z3763,(R Z7058 u30 30),(R u79 Z321 79)⟩,⟨Z1152,Z4705,Z1152,Z1152⟩,⟨Z2056,Z5408,Z2056,Z2056⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6162,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4012 u78 78) u106 106),(R Z7274 u46 46),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1325,(R (R Z4846 u78 78) u124 124),Z1325,Z1325⟩,⟨Z2239,(R Z5665 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2930 121),Z6426,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z771,(R Z4270 u103 103),Z7466,Z771⟩,⟨(R u96 Z1649 96),(R Z5140 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,(R Z5760 u106 106),Z2454,Z2454⟩,⟨(R Z3263 u95 95),(R Z6674 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3613,Z6893,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),Z4603,Z7725,(R u53 Z1041 53)⟩,⟨Z1931,Z5291,Z1931,Z1931⟩,⟨Z2681,Z5974,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z367 68),Z3827,(R Z7078 u46 46),(R u68 Z367 68)⟩,⟨Z1189,(R (R Z4758 u78 78) u106 106),Z1189,Z1189⟩,⟨(R u57 Z2093 57),(R (R Z5532 u103 103) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2807 53),Z6238,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4047 u78 78),(R Z7316 u46 46),(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R (R Z4864 u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2259,Z5694,Z2259,Z2259⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6482 u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z859,Z4386,(R Z7508 u46 46),Z859⟩,⟨Z1729,Z5161,Z1729,Z1729⟩,⟨(R u128 Z2492 128),(R Z5779 u106 106),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3376,Z6740,(R u1 Z10 1)⟩,⟨Z879,Z4398,(R (R Z7522 u30 30) u95 95),Z879⟩,⟨Z1739,(R Z5169 u124 124),Z1739,Z1739⟩,⟨(R u128 Z2497 128),(R (R Z5787 u106 106) u124 124),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3637,Z6917,(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4610 u124 124),(R Z7742 u30 30),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),Z5309,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2691,(R Z5990 u30 30),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z378 68),Z3833,Z7087,(R u68 Z378 68)⟩,⟨(R Z1204 u32 32),(R Z4764 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2121 121),(R Z5538 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6262,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,(R Z7339 u46 46),(R u68 Z587 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4870 u78 78),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2268,Z5701,Z2268,Z2268⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6506,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,Z6774,(R u65 Z30 65)⟩,⟨Z916,Z4493,Z7586,Z916⟩,⟨(R Z1813 u103 103),Z5200,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2581,Z5807,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3692,(R Z6968 u47 47),(R u65 Z218 65)⟩,⟨Z1105,Z4646,(R (R Z7794 u47 47) u95 95),Z1105⟩,⟨Z1973,(R (R Z5370 u103 103) u124 124),Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6058,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R (R Z7141 u46 46) u95 95),(R u65 Z430 65)⟩,⟨(R u96 Z1228 96),(R (R Z4789 u78 78) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,(R Z5556 u124 124),Z2189,Z2189⟩,⟨(R Z2881 u64 64),Z6318,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4187,(R (R Z7392 u46 46) u47 47),(R u79 Z641 79)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4890 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2325,(R Z5721 u103 103),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6556 u30 30) u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3503,(R Z6809 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R Z4534 u103 103),(R (R Z7649 u30 30) u47 47),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5249,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z5834,Z2623,Z2623⟩⟩,⟨⟨(R Z276 u78 78),Z3733,(R Z7023 u46 46),(R Z276 u78 78)⟩,⟨Z1128,(R Z4682 u124 124),(R (R Z7843 u46 46) u47 47),Z1128⟩,⟨Z2035,Z5393,Z2035,Z2035⟩,⟨(R u117 Z2743 117),Z6118,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3986 u78 78),(R Z7228 u30 30),(R Z490 u106 106)⟩,⟨Z1288,(R Z4822 u78 78),Z1288,Z1288⟩,⟨Z2224,(R Z5581 u124 124),Z2224,Z2224⟩,⟨(R u57 Z2914 57),Z6374,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4234,Z7439,(R u79 Z742 79)⟩,⟨Z1531,(R Z5104 u103 103),Z1531,Z1531⟩,⟨Z2428,(R (R Z5744 u103 103) u124 124),Z2428,Z2428⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6638 u46 46),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3582,(R Z6866 u47 47),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4566 u106 106),(R Z7692 u30 30),(R u68 Z1012 68)⟩,⟨(R u53 Z1887 53),Z5277,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2666,(R Z5861 u124 124),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3787,(R Z7064 u46 46),(R u4 Z340 4)⟩,⟨Z1167,Z4717,Z1167,Z1167⟩,⟨Z2072,(R Z5416 u124 124),Z2072,Z2072⟩,⟨(R u53 Z2760 53),Z6186,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4027 u78 78),(R Z7290 u47 47),(R u4 Z548 4)⟩,⟨Z1330,(R (R Z4852 u78 78) u103 103),Z1330,Z1330⟩,⟨Z2244,(R Z5671 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2935 121),Z6450,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4286,(R Z7475 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5148 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5765 u106 106) u124 124),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3317,(R Z6694 u46 46),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,(R Z6745 u47 47),(R u1 Z14 1)⟩,⟨Z888,Z4407,Z7540,Z888⟩,⟨(R Z1762 u106 106),(R Z5175 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2502,Z5792,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z176 1),Z3644,Z6927,(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z4618,(R (R Z7756 u30 30) u47 47),(R u117 Z1069 117)⟩,⟨Z1957,Z5333,Z1957,Z1957⟩,⟨Z2696,Z6010,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z392 1),Z3854,Z7112,(R u1 Z392 1)⟩,⟨(R Z1208 u32 32),(R Z4770 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5543 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6274,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z599,(R Z4146 u103 103),(R Z7349 u46 46),Z599⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4875 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2290 u106 106),(R (R Z5708 u103 103) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),Z6526,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,Z6780,(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R Z4502 u124 124),(R Z7624 u47 47),(R Z941 u27 27)⟩,⟨(R Z1817 u103 103),(R Z5224 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2599,Z5813,Z2599,Z2599⟩⟩,⟨⟨Z242,Z3713,(R Z6979 u47 47),Z242⟩,⟨Z1114,(R Z4662 u124 124),(R Z7805 u47 47),Z1114⟩,⟨Z1978,(R Z5375 u106 106),Z1978,Z1978⟩,⟨(R u53 Z2728 53),Z6074,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z447,Z3882,(R Z7159 u46 46),Z447⟩,⟨(R u57 Z1244 57),(R Z4793 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u47 47),(R Z5563 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z2893 128),Z6329,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z657,Z4199,(R Z7408 u47 47),Z657⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4895 u78 78) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,(R Z5728 u103 103),Z2342,Z2342⟩,⟨Z3060,(R Z6570 u95 95),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3530,(R Z6825 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z4539 u103 103),Z7667,(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5259 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,(R Z5840 u124 124),Z2639,Z2639⟩⟩,⟨⟨Z281,Z3739,Z7038,Z281⟩,⟨Z1132,Z4692,Z1132,Z1132⟩,⟨Z2041,Z5399,Z2041,Z2041⟩,⟨(R u117 Z2748 117),(R Z6130 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z3994 u78 78),(R Z7245 u47 47),(R (R Z514 u15 15) u27 27)⟩,⟨Z1302,(R (R Z4839 u78 78) u106 106),Z1302,Z1302⟩,⟨Z2230,(R Z5654 u103 103),Z2230,Z2230⟩,⟨(R u57 Z2920 57),(R Z6386 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4242 u124 124),(R (R Z7450 u30 30) u47 47),(R (R u79 Z752 79) u95 95)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5129,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u79 Z2434 79),(R (R Z5751 u103 103) u124 124),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3211,Z6653,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3587,(R (R Z6878 u46 46) u47 47),(R u68 Z160 68)⟩,⟨Z1018,(R (R Z4578 u106 106) u124 124),(R (R Z7702 u47 47) u95 95),Z1018⟩,⟨(R u117 Z1905 117),Z5281,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2670,(R Z5870 u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z347 4),Z3797,Z7070,(R u4 Z347 4)⟩,⟨Z1178,(R Z4725 u124 124),Z1178,Z1178⟩,⟨(R Z2079 u103 103),Z5524,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2780 117),Z6210,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4033 u78 78),(R Z7297 u30 30),(R u4 Z557 4)⟩,⟨Z1336,(R (R (R Z4856 u78 78) u103 103) u124 124),Z1336,Z1336⟩,⟨Z2248,Z5676,Z2248,Z2248⟩,⟨(R u121 Z2939 121),Z6461,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4302 u124 124),(R (R Z7483 u46 46) u47 47),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u65 Z1698 65),(R Z5153 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,(R Z5770 u106 106),Z2484,Z2484⟩,⟨Z3331,Z6718,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z6761 u47 47),(R u65 Z20 65)⟩,⟨Z901,(R Z4470 u103 103),(R (R Z7561 u46 46) u47 47),Z901⟩,⟨Z1771,(R Z5180 u124 124),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5797,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z187 1),Z3651,Z6940,(R u1 Z187 1)⟩,⟨Z1082,Z4623,(R (R Z7764 u30 30) u46 46),Z1082⟩,⟨Z1963,Z5356,Z1963,Z1963⟩,⟨Z2705,Z6022,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z404 1),Z3861,Z7123,(R u1 Z404 1)⟩,⟨(R u96 Z1216 96),(R Z4776 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2145,(R Z5547 u106 106),Z2145,Z2145⟩,⟨(R u117 Z2843 117),Z6286,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z609,Z4167,(R Z7364 u95 95),Z609⟩,⟨Z1410,(R (R Z4880 u78 78) u124 124),Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5712 u103 103) u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),(R Z6541 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,(R Z6784 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),(R (R Z4514 u103 103) u106 106),(R Z7640 u47 47),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),Z5228,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2605,(R Z5820 u124 124),Z2605,Z2605⟩⟩,⟨⟨Z249,Z3721,(R Z6988 u46 46),Z249⟩,⟨Z1119,Z4671,(R (R Z7812 u46 46) u47 47),Z1119⟩,⟨(R Z1998 u47 47),Z5382,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2735 53),(R Z6086 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z459,Z3886,(R (R Z7167 u46 46) u47 47),Z459⟩,⟨(R u121 Z1268 121),(R Z4798 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2214 u47 47),(R Z5569 u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u128 Z2899 128),(R Z6338 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4211 u103 103),Z7426,(R (R Z677 u30 30) u46 46)⟩,⟨Z1479,(R (R Z4902 u78 78) u124 124),Z1479,Z1479⟩,⟨Z2347,(R Z5734 u103 103),Z2347,Z2347⟩,⟨(R Z3075 u64 64),Z6602,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3545,(R Z6836 u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z4549 u103 103),(R Z7675 u47 47),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z5267 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z5846,Z2649,Z2649⟩⟩,⟨⟨(R Z306 u15 15),Z3759,Z7055,(R Z306 u15 15)⟩,⟨Z1138,Z4696,Z1138,Z1138⟩,⟨Z2052,Z5404,Z2052,Z2052⟩,⟨(R u117 Z2752 117),Z6150,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4008 u78 78) u103 103),(R (R Z7262 u47 47) u95 95),(R u91 Z522 91)⟩,⟨(R Z1313 u30 30),(R Z4843 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2236,(R Z5662 u103 103),Z2236,Z2236⟩,⟨(R u57 Z2927 57),(R Z6409 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4258,Z7461,(R (R u79 Z756 79) u95 95)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5137,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u79 Z2443 79),(R Z5756 u106 106),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6662 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,Z6890,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4587 u106 106),(R Z7720 u47 47),(R u53 Z1032 53)⟩,⟨(R Z1919 u103 103),Z5286,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2677,Z5962,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z361 68),Z3806,Z7075,(R u68 Z361 68)⟩,⟨Z1182,(R Z4752 u78 78),Z1182,Z1182⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R u117 Z2786 117),(R Z6224 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4040 u78 78) u124 124),(R Z7303 u46 46),(R u4 Z564 4)⟩,⟨Z1340,(R (R Z4861 u78 78) u106 106),Z1340,Z1340⟩,⟨Z2253,Z5686,Z2253,Z2253⟩,⟨(R u121 Z2944 121),Z6474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4374,Z7501,(R u65 Z843 65)⟩,⟨Z1712,Z5158,Z1712,Z1712⟩,⟨(R u128 Z2488 128),(R Z5775 u106 106),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3352,Z6725,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z6768,(R u65 Z24 65)⟩,⟨Z911,Z4478,Z7576,Z911⟩,⟨Z1788,(R Z5187 u124 124),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5802,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3684,Z6953,(R u65 Z208 65)⟩,⟨(R Z1098 u30 30),(R Z4637 u124 124),(R (R Z7784 u47 47) u95 95),(R Z1098 u30 30)⟩,⟨Z1969,(R Z5365 u103 103),Z1969,Z1969⟩,⟨(R Z2716 u124 124),Z6042,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R (R Z7133 u30 30) u46 46),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R (R Z4781 u78 78) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2158 u46 46),Z5552,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2859,Z6304,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z637 79),Z4174,(R Z7384 u46 46),(R u79 Z637 79)⟩,⟨(R Z1420 u32 32),(R Z4885 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5717 u103 103),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3011 57),(R Z6549 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3495,(R Z6790 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z958 91),(R Z4520 u103 103),(R Z7645 u30 30),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),(R Z5232 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z5825 u124 124),Z2609,Z2609⟩⟩,⟨⟨Z257,Z3727,(R (R Z6998 u30 30) u47 47),Z257⟩,⟨Z1124,Z4677,(R Z7834 u47 47),Z1124⟩,⟨(R Z2003 u47 47),(R Z5387 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2739 117),Z6102,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z466,(R Z3978 u78 78),(R Z7198 u46 46),Z466⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4817 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,Z5576,Z2220,Z2220⟩,⟨(R u128 Z2903 128),Z6358,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4222,(R Z7430 u46 46),(R u79 Z735 79)⟩,⟨Z1498,Z5066,Z1498,Z1498⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5739 u103 103),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6618 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3550,(R Z6850 u95 95),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),(R Z4558 u106 106),(R (R Z7682 u46 46) u47 47),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5271 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,(R Z5854 u124 124),Z2660,Z2660⟩⟩,⟨⟨(R Z330 u103 103),Z3776,(R Z7059 u95 95),(R Z330 u103 103)⟩,⟨Z1156,Z4706,Z1156,Z1156⟩,⟨Z2067,(R Z5409 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2756 53),Z6170,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4016 u78 78),(R Z7275 u47 47),(R u79 Z532 79)⟩,⟨Z1326,(R Z4848 u78 78),Z1326,Z1326⟩,⟨Z2240,(R Z5666 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2931 121),Z6430,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z773,(R Z4271 u103 103),Z7468,Z773⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5142 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2472,(R Z5761 u106 106),Z2472,Z2472⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6678 u47 47),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,Z6895,(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),Z4604,(R (R Z7727 u46 46) u47 47),(R u117 Z1053 117)⟩,⟨Z1937,(R Z5295 u124 124),Z1937,Z1937⟩,⟨Z2683,Z5978,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z371 68),Z3828,(R Z7079 u47 47),(R u68 Z371 68)⟩,⟨Z1192,(R Z4759 u78 78),Z1192,Z1192⟩,⟨(R u57 Z2095 57),(R Z5533 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),Z6246,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4048 u78 78),(R Z7323 u95 95),(R u68 Z580 68)⟩,⟨(R u91 Z1376 91),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2261,(R Z5695 u124 124),Z2261,Z2261⟩,⟨(R u57 Z2948 57),Z6486,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z864,Z4388,Z7510,Z864⟩,⟨Z1734,(R Z5162 u124 124),Z1734,Z1734⟩,⟨Z2493,(R (R Z5780 u106 106) u124 124),Z2493,Z2493⟩,⟨Z3359,Z6736,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39166 ok39166)
