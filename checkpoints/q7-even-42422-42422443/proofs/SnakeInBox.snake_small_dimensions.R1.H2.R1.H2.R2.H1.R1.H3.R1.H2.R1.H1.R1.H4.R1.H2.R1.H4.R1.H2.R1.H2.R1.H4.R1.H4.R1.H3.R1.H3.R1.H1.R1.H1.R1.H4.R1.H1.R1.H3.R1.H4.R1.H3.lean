import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s22934 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144039658738401380) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 1022431474957811738) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301325) (lf 1153025970560024632) (lf 121510062301325) (lf 121510062301325)) (lf 16443547829)) (node (node (lf 10403045515) (lf 963883575726948380) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 124809066037336) (lf 131404458762415) (lf 131404458762415)) (lf 119311441649815) (lf 3293449)) (node (node (lf 12013756563) (lf 9298077842039919706156) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1153035863346249742) (lf 105015911276699) (lf 105015911276699)) (lf 123709622460577) (lf 3342685)) (node (node (lf 52228882915351) (lf 963883578008715342) (lf 52228882915351) (lf 52228882915351)) (node (lf 15369609413) (lf 828753601639153702) (lf 15369609413) (lf 15369609413)) (lf 7315497005) (lf 774706006252159006))) (node (node (node (lf 1335443) (lf 1035914782559158300) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1022408385884373028) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 140750776680518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139654554501334)) (node (node (lf 918813498284261508) (lf 1144039658134208540) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 855771899526365196) (lf 11879686313) (lf 11879686313)) (lf 1008925627905540248) (lf 3326229)) (node (node (lf 711652314142883974) (lf 9297996778346138517550) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1024045) (lf 7674674278363839266836) (lf 1024045) (lf 1024045)) (lf 57731139018789) (lf 3539303)) (node (node (lf 87421577519247) (lf 1022398488668962828) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466157489772093574) (lf 972878685319921720) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958119) (lf 1008900883457245228))) (node (node (node (lf 1171591) (lf 837765192095219740) (lf 1171591) (lf 1171591)) (node (lf 6862972516324592599178) (lf 140748629434406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53331750412365) (lf 1153060609204256988)) (node (node (lf 7600770206283894702214) (lf 810734802398773278) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 1153025967607234572) (lf 101716973740197) (lf 101716973740197)) (lf 2072797) (lf 3309863)) (node (node (lf 10805780629) (lf 963869284357554228) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 990879889018814486) (lf 4228341807) (lf 4228341807)) (lf 9076870068535266394310) (lf 3391869)) (node (node (lf 123156108083344) (lf 1022398488803180558) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 972891879459455056) (lf 15638012103) (lf 15638012103)) (lf 17248919729) (lf 963869285229969460))) (node (node (node (lf 1384581) (lf 1035926877187244060) (lf 1384581) (lf 1384581)) (node (lf 1062944631225090188) (lf 1022435875822960708) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16443449493) (lf 140754603065534)) (node (node (lf 11879456909) (lf 9371909846634584522782) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544570687510) (lf 936836692953399310) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1843297) (lf 3162439)) (node (node (lf 12550627475) (lf 9298167921729048674362) (lf 12550627475) (lf 12550627475)) (node (lf 466993) (lf 828750302701617178) (lf 466993) (lf 466993)) (lf 1958125) (lf 98964972404764)) (node (node (lf 99517413531813) (lf 124805308383252) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 891803991993270310) (lf 1663171) (lf 1663171)) (lf 2023669) (lf 1008919575154917454)))) (node (node (node (node (lf 548875) (lf 1144040758250029158) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 101165807984696) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 7969930289725995352120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147495)) (node (node (lf 13624369291) (lf 113257751363612) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 127558583386206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135254427492502) (lf 3260685)) (node (node (lf 10182728842672787832836) (lf 1008900882584829996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 104466155389082) (lf 720660612706942996) (lf 104466155389082) (lf 104466155389082)) (lf 1013430876934635680) (lf 3375457)) (node (node (lf 34636696838159) (lf 8486511197877514797142) (lf 34636696838159) (lf 34636696838159)) (node (lf 98530627489893313900199942) (lf 1044926383753330726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941677) (lf 927828393583034398))) (node (node (node (lf 106501) (lf 810742494416699420) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 140752723410980) (lf 15637815465) (lf 15637815465)) (lf 131405666967751) (lf 13872496543863466164312)) (node (node (lf 1171471) (lf 139646433427484) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 990879888347725836) (lf 434227) (lf 434227)) (lf 14765605018) (lf 3277079)) (node (node (lf 963857191810515078) (lf 963865985822670894) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8388976669) (lf 1153025968144105492) (lf 8388976669) (lf 8388976669)) (lf 130307766132933) (lf 3482023)) (node (node (lf 720663361889681550) (lf 1022407284762116108) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5436416071) (lf 140749837697080) (lf 5436416071) (lf 5436416071)) (lf 17114718439) (lf 1135001673023848492))) (node (node (node (lf 139271) (lf 1008901980485435420) (lf 139271) (lf 139271)) (node (lf 3288702989) (lf 1022425978875985968) (lf 3288702989) (lf 3288702989)) (lf 14027448521) (lf 2089087)) (node (node (lf 1187857) (lf 837756400163045406) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 720657313769357326) (lf 134702591025317) (lf 134702591025317)) (lf 16980353229) (lf 3424567)) (node (node (lf 14563942553) (lf 1135006070466347060) (lf 14563942553) (lf 14563942553)) (node (lf 105015911243935) (lf 1153018271696814102) (lf 105015911243935) (lf 105015911243935)) (lf 1908841) (lf 3506557)) (node (node (lf 11476983971) (lf 1022408384407977998) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 990910676015480920) (lf 14564335817) (lf 14564335817)) (lf 15638077617) (lf 1135006071070359604))) (node (node (node (lf 1646737) (lf 918836583665713180) (lf 1646737) (lf 1646737)) (node (lf 26941189349391) (lf 140752723673156) (lf 26941189349391) (lf 26941189349391)) (lf 120960776175764) (lf 17249067233)) (node (node (lf 14027202705) (lf 9298194927933650157598) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 140748226936846) (lf 8120639541) (lf 8120639541)) (lf 53332555800657) (lf 3342663)) (node (node (lf 1946378261) (lf 9298194943326812946490) (lf 1946378261) (lf 1946378261)) (node (lf 13624729795) (lf 990879889287249946) (lf 13624729795) (lf 13624729795)) (lf 1958115) (lf 113258757996572)) (node (node (lf 8412490009117514285188) (lf 124805308399638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 1153025970023153712) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 1135020364855738446)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852877934716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 124807724400708) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 990893079400251448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800663)) (node (node (lf 42334217805837) (lf 117655797940252) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 720657313635139596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 66526963769431) (lf 3244303)) (node (node (lf 12147925139) (lf 9371981911925203976236) (lf 12147925139) (lf 12147925139)) (node (lf 483373) (lf 855771900063236116) (lf 483373) (lf 483373)) (lf 9445746396616225063072) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 9298194958719975735382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118211393167559) (lf 936845490254381104) (lf 118211393167559) (lf 118211393167559)) (lf 16980484269) (lf 1026907585385365534))) (node (node (node (lf 1155205) (lf 963864884028997660) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1022424878693253158) (lf 11745468587) (lf 11745468587)) (lf 131405532684431) (lf 13872496543862660726840)) (node (node (lf 81604190059559036492267526) (lf 9297933719155262193694) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 7969732107153134878732) (lf 12148170899) (lf 12148170899)) (lf 53332555702301) (lf 3244315)) (node (node (lf 5972893719) (lf 9298194936729743179822) (lf 5972893719) (lf 5972893719)) (node (lf 4228341791) (lf 738678309885607958) (lf 4228341791) (lf 4228341791)) (lf 8707908163813707907236) (lf 3408249)) (node (node (lf 855771350710796430) (lf 1022421578413490188) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5973286981) (lf 104464342827070) (lf 5973286981) (lf 5973286981)) (lf 17114718383) (lf 963865986829303854))) (node (node (node (lf 598041) (lf 1135002771930857500) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 1022421581366280248) (lf 95119232770189) (lf 95119232770189)) (lf 14027432081) (lf 14093884496544365527102)) (node (node (lf 3288473613) (lf 7896134291938117009438) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 6789077437138304417806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 69825498701903) (lf 3440955)) (node (node (lf 10404098780955983101962) (lf 7896134307331279798330) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015844126878) (lf 7969822184643240591382) (lf 105015844126878) (lf 105015844126878)) (lf 128108608659625) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 1022424877082640398) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 140752253616220) (lf 5302231115) (lf 5302231115)) (lf 1071986469257216176) (lf 1135009369739460666))) (node (node (node (lf 7379454317793767374980) (lf 1026922976333217820) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 61026184060943) (lf 124807858077766) (lf 61026184060943) (lf 61026184060943)) (lf 1761367) (lf 3326211)) (node (node (lf 1812127763) (lf 9371729710346070769708) (lf 1812127763) (lf 1812127763)) (node (lf 12416614568) (lf 7010591488410552565774) (lf 12416614568) (lf 12416614568)) (lf 1585320401457315920) (lf 3178833)) (node (node (lf 6241361947) (lf 9298122895628379537484) (lf 6241361947) (lf 6241361947)) (node (lf 97926681079912863791333380) (lf 7010591495007622332442) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859755) (lf 125353251864604)) (node (node (lf 6912598055) (lf 1022424877619511318) (lf 6912598055) (lf 6912598055)) (node (lf 100344827939109294114947084) (lf 1153040263674527792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389599349) (lf 1135024762902249558)))) (node (node (node (node (lf 1204359) (lf 837756396002066460) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 124809335013468) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 990896377935134782) (lf 44535523106831) (lf 44535523106831)) (lf 974935)) (node (node (lf 81000834017453136196747268) (lf 1135030259721961500) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524526737) (lf 720660612170072076) (lf 97318524526737) (lf 97318524526737)) (lf 14564384969) (lf 3178773)) (node (node (lf 5838725143) (lf 7600896323561772761134) (lf 5838725143) (lf 5838725143)) (node (lf 434221) (lf 87970863104020) (lf 434221) (lf 434221)) (lf 1892579) (lf 3359079)) (node (node (lf 105014166282395) (lf 1144037459111116896) (lf 105014166282395) (lf 105014166282395)) (node (lf 127008023109831) (lf 1044931881311469616) (lf 127008023109831) (lf 127008023109831)) (lf 7449927727) (lf 810742499852582956))) (node (node (node (lf 122887) (lf 94566053412892) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 1022438072832983078) (lf 11745452195) (lf 11745452195)) (lf 1071971074416656526) (lf 1007675)) (node (node (lf 81605370723245044522893318) (lf 7895990176750040891422) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825639461) (lf 8117396131735627300876) (lf 3825639461) (lf 3825639461)) (lf 1843421) (lf 3260709)) (node (node (lf 10268893333) (lf 7896125296833490157620) (lf 10268893333) (lf 10268893333)) (node (lf 1040447) (lf 882793497961725974) (lf 1040447) (lf 1040447)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 1008894837821472912) (lf 1022435872064864268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047159881) (lf 140750643003460) (lf 7047159881) (lf 7047159881)) (lf 17248936113) (lf 1144009971924451374))) (node (node (node (lf 1384583) (lf 927840484519739420) (lf 1384583) (lf 1384583)) (node (lf 792728653582860428) (lf 1022431477373730878) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832836805) (lf 140204310388927)) (node (node (lf 10805715087) (lf 8265105202209998159902) (lf 10805715087) (lf 10805715087)) (node (lf 4228325399) (lf 792721504877281294) (lf 4228325399) (lf 4228325399)) (lf 52232641437727) (lf 3195205)) (node (node (lf 10671579283) (lf 8412679170193105797178) (lf 10671579283) (lf 10671579283)) (node (lf 139650795946142) (lf 855766398881218582) (lf 139650795946142) (lf 139650795946142)) (lf 1049465172316979368) (lf 86870478536732)) (node (node (lf 99517145063587) (lf 124804099981326) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980235) (lf 1153018272636338212) (lf 13758980235) (lf 13758980235)) (lf 974965) (lf 112159112495180))) (node (node (node (lf 9597722763) (lf 1144016568389681180) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 124808529166416) (lf 97318524510351) (lf 97318524510351)) (lf 48934106488855) (lf 3178761)) (node (node (lf 10403094675) (lf 8264979109117012951084) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 1153022669206519822) (lf 101716906541208) (lf 101716906541208)) (lf 141302345474257) (lf 3178841)) (node (node (lf 6241361933) (lf 9372081008709192351820) (lf 6241361933) (lf 6241361933)) (node (lf 125907840311491) (lf 855768597904474138) (lf 125907840311491) (lf 125907840311491)) (lf 7315693645) (lf 138547391594524)) (node (node (lf 127005338427555) (lf 124804636852246) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301381) (lf 7674701319752812838968) (lf 121510062301381) (lf 121510062301381)) (lf 7852564533) (lf 1135030260326170720))))) (node (node (node (node (node (lf 286727) (lf 1135033558861054054) (lf 286727) (lf 286727)) (node (lf 1035923583015338118) (lf 124805576917028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 7969885253729721565240) (lf 130306155323533) (lf 130306155323533)) (lf 2007221)) (node (node (lf 11476787339) (lf 1008919572671741980) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 1044959922616074328) (lf 105015105904783) (lf 105015105904783)) (lf 135804250415255) (lf 3178765)) (node (node (lf 801725406134829203) (lf 7896134299634698403884) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105015911211163) (lf 140747018584078) (lf 105015911211163) (lf 105015911211163)) (lf 141302345441441) (lf 3244383)) (node (node (lf 34636696870927) (lf 9298122896727891165262) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412634141899923931268) (lf 855775199403425830) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941733) (lf 810734803271188510))) (node (node (node (lf 1597587) (lf 86869471903772) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 1022418281489170468) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 140751447769168) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 66528440295513)) (node (node (lf 7527046280383705464964) (lf 1135033558256893980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 882793497290637324) (lf 11879686289) (lf 11879686289)) (lf 14832722075) (lf 3162391)) (node (node (lf 7895918115861830975622) (lf 9371783754641110941742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1024029) (lf 8117396136133673811988) (lf 1024029) (lf 1024029)) (lf 107598678076773038304280644) (lf 3391851)) (node (node (lf 105014032031895) (lf 1022399588180606988) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466157489704943750) (lf 990893083829436472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2089199) (lf 1026915281966759980))) (node (node (node (lf 1237127) (lf 918829986595848220) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1022418282294476848) (lf 1417261) (lf 1417261)) (lf 101553310987325458780586000) (lf 140754468897004)) (node (node (lf 7600842263877932630150) (lf 9297969747952281223198) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 7969876222341210996748) (lf 101716973740181) (lf 101716973740181)) (lf 16980353229) (lf 3522863)) (node (node (lf 12416393365) (lf 9298122882434240004148) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 87970997321750) (lf 8523341883) (lf 8523341883)) (lf 9076870068535266394278) (lf 3416479)) (node (node (lf 2617548835) (lf 1022399588314824718) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 990906277968969808) (lf 14027399365) (lf 14027399365)) (lf 15906513073) (lf 1008905281503756340))) (node (node (node (lf 1646725) (lf 98964099989532) (lf 1646725) (lf 1646725)) (node (lf 1062946280693858444) (lf 1022438074846249028) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14832672917) (lf 140204243271870)) (node (node (lf 14026940557) (lf 1008893186003435550) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544570589206) (lf 972865489972428814) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 53332690051161) (lf 3211591)) (node (node (lf 12550627467) (lf 9371954898024021098554) (lf 12550627467) (lf 12550627467)) (node (lf 175926021652528) (lf 855771900465889306) (lf 175926021652528) (lf 175926021652528)) (lf 1941731) (lf 98959536390151)) (node (node (lf 125905692598437) (lf 1022407285298987028) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663115) (lf 1153030367398641702) (lf 1663115) (lf 1663115)) (lf 2007267) (lf 1026933973664432206)))) (node (node (node (node (lf 286739) (lf 138547391594616) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 124806919094328) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1153035866164822072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147479)) (node (node (lf 7453250302387237781643) (lf 1135020364117164060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 17181728862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1108004270018969750) (lf 3326221)) (node (node (lf 10182836929063844724740) (lf 9298167914032467279916) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816283967642) (lf 6789095454835348815892) (lf 102816283967642) (lf 102816283967642)) (lf 1153045214430691488) (lf 3408225)) (node (node (lf 52228882882575) (lf 8486529212276024311894) (lf 52228882882575) (lf 52228882882575)) (node (lf 98531217785703672605851654) (lf 140748629737510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980484325) (lf 963857187447488517))) (node (node (node (lf 172037) (lf 837764092583575580) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1022413883576811558) (lf 15637881001) (lf 15637881001)) (lf 114912858267791) (lf 13872496543863466164280)) (node (node (lf 25840603766799) (lf 1144052852273938460) (lf 25840603766799) (lf 25840603766799)) (node (lf 483379) (lf 87970326233100) (lf 483379) (lf 483379)) (lf 1654938) (lf 3326231)) (node (node (lf 1253401) (lf 9298122879135705120814) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 720660612841160726) (lf 1564735) (lf 1564735)) (lf 128108474179749) (lf 3424627)) (node (node (lf 855771900802187414) (lf 1022408384273760268) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5973286983) (lf 936853186835775550) (lf 5973286983) (lf 5973286983)) (lf 16040911055) (lf 1135001673158066220))) (node (node (node (lf 204817) (lf 1026916379263352860) (lf 204817) (lf 204817)) (node (lf 3020201997) (lf 1022431476434206768) (lf 3020201997) (lf 3020201997)) (lf 15101206735) (lf 14093884496544902529118)) (node (node (lf 1140973581) (lf 9297996769550045495326) (lf 1140973581) (lf 1140973581)) (node (lf 828761849185206420) (lf 6789068429939049660430) (lf 828761849185206420) (lf 828761849185206420)) (lf 53332690001999) (lf 3473719)) (node (node (lf 14564139161) (lf 9372080995515052818484) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 7010591492808599076886) (lf 140200551866543) (lf 140200551866543)) (lf 66527500755045) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 1022413881966198798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 118757993988184) (lf 15638077641) (lf 15638077641)) (lf 17248690353) (lf 918836587491065914))) (node (node (node (lf 1384601) (lf 927843783054671900) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 1022431477910601798) (lf 34637904994343) (lf 34637904994343)) (lf 134155184308372) (lf 17249050849)) (node (node (lf 1204243) (lf 1134993975838441502) (lf 1204243) (lf 1204243)) (node (lf 991289) (lf 7305658328797149446158) (lf 991289) (lf 991289)) (lf 12986944728738600517712) (lf 3457357)) (node (node (lf 51129237069845) (lf 1135009369001230394) (lf 51129237069845) (lf 51129237069845)) (node (lf 1017924579749298371) (lf 87971265757210) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 1958091) (lf 117656804573212)) (node (node (lf 8412526037914533249156) (lf 1022408384944848918) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132727140365) (lf 1153029268558086192) (lf 51132727140365) (lf 51132727140365)) (lf 1859763) (lf 1026938371710943318)))) (node (node (node (node (lf 1138821) (lf 774706000279355420) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 124807858618438) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 140749837156408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1040503)) (node (node (lf 80999653353768227677749252) (lf 1135024762163740700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 6051198665889813790732) (lf 1450033) (lf 1450033)) (lf 12691792317210438467608) (lf 3260687)) (node (node (lf 12147957909) (lf 1144008871808794668) (lf 12147957909) (lf 12147957909)) (node (lf 483357) (lf 936836693356052500) (lf 483357) (lf 483357)) (lf 827491) (lf 3391845)) (node (node (lf 10551960982613777399822) (lf 1135024762164019286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118211393151171) (lf 972874287273410608) (lf 118211393151171) (lf 118211393151171)) (lf 15906480301) (lf 86870345056286))) (node (node (node (lf 1220741) (lf 1008900880973791260) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1022425978204897318) (lf 11611234467) (lf 11611234467)) (lf 1071971074416656582) (lf 13872496542763149099064)) (node (node (lf 81605370651179753903570950) (lf 9371720695450234617886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824099) (lf 1153011673955860492) (lf 12550824099) (lf 12550824099)) (lf 68725987057693) (lf 3277083)) (node (node (lf 3825410069) (lf 1144009971320422446) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 792721505414152214) (lf 8523341883) (lf 8523341883)) (lf 9003074083391570215076) (lf 3424633)) (node (node (lf 123705863954585) (lf 1022424876948422668) (lf 123705863954585) (lf 123705863954585)) (node (lf 7047028805) (lf 140750240350270) (lf 7047028805) (lf 7047028805)) (lf 16040714415) (lf 1135002772535476270))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971319816220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1022424879901212728) (lf 97318390243469) (lf 97318390243469)) (lf 15101206729) (lf 115457101795695841518534718)) (node (node (lf 5435957261) (lf 8265069173412979130398) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 7010438366023221690382) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332689936415) (lf 3350935)) (node (node (lf 10404224882845128286226) (lf 8265069188806141919290) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139650796044462) (lf 8117396137233185439766) (lf 139650796044462) (lf 139650796044462)) (lf 15638257833) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 1022431474152505358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 17181179998) (lf 13893214411) (lf 13893214411)) (lf 1153052362329948336) (lf 927853682350473292))) (node (node (node (lf 1006739467) (lf 1035930175722176540) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1044959921408114758) (lf 34637770711055) (lf 34637770711055)) (lf 48934106587159) (lf 3416479)) (node (node (lf 3422740499) (lf 9297969755648862617644) (lf 3422740499) (lf 3422740499)) (node (lf 12416614552) (lf 7969822180245194080270) (lf 12416614552) (lf 12416614552)) (lf 123709890961617) (lf 3244369)) (node (node (lf 1946329101) (lf 9298167931624653324364) (lf 1946329101) (lf 1946329101)) (node (lf 11953940561512800755716) (lf 7969822186842263846938) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1663147) (lf 126452897726492)) (node (node (lf 88859811084653856798556166) (lf 1022425977131155478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 1153042462697816112) (lf 121510062301387) (lf 121510062301387)) (lf 8121131109) (lf 1035951068523839584)))) (node (node (node (node (lf 1204363) (lf 927828389891653660) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 15235022942) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 140750239809598) (lf 52232238784527) (lf 52232238784527)) (lf 17114783975)) (node (node (lf 81000834017453136398098436) (lf 1144037459110920220) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879702701) (lf 6789095450437302304780) (lf 11879702701) (lf 11879702701)) (lf 123709622509721) (lf 3195157)) (node (node (lf 84023517438318590189256710) (lf 7896044228741662457902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434205) (lf 140748226986004) (lf 434205) (lf 434205)) (lf 1859779) (lf 3408231)) (node (node (lf 88521357582479) (lf 9372081019704308629600) (lf 88521357582479) (lf 88521357582479)) (node (lf 7896134315035445444742) (lf 140749300826160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735119) (lf 918828890909671468))) (node (node (node (lf 188423) (lf 1135001672419213340) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1044959919260631078) (lf 12550791339) (lf 12550791339)) (lf 1071971074416623758) (lf 2072701)) (node (node (lf 113810124955787) (lf 9371729702649489375262) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639445) (lf 828739303558807564) (lf 3825639445) (lf 3825639445)) (lf 15101305037) (lf 3309861)) (node (node (lf 10805780631) (lf 9298077846437966217268) (lf 10805780631) (lf 10805780631)) (node (lf 4228243487) (lf 891800697216483350) (lf 4228243487) (lf 4228243487)) (lf 108203214782563297027211302) (lf 3187075)) (node (node (lf 123156108132504) (lf 124803965763596) (lf 123156108132504) (lf 123156108132504)) (node (lf 13490512069) (lf 936857584882286662) (lf 13490512069) (lf 13490512069)) (lf 16040730801) (lf 837768495663366196))) (node (node (node (lf 1646727) (lf 963869282075574300) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907620) (lf 1044959920871243838) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16443482329) (lf 140754603131118)) (node (node (lf 11879456911) (lf 8486466131094915432478) (lf 11879456911) (lf 11879456911)) (node (lf 3825524759) (lf 828750301896310798) (lf 3825524759) (lf 3825524759)) (lf 69825364418591) (lf 3227973)) (node (node (lf 102815008776331) (lf 963872582892437562) (lf 102815008776331) (lf 102815008776331)) (node (lf 516153) (lf 1153025968278323222) (lf 516153) (lf 516153)) (lf 909421) (lf 94567060045852)) (node (node (lf 99517413499043) (lf 140747018625038) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893198019) (lf 7674674287159932289060) (lf 13893198019) (lf 13893198019)) (lf 958547) (lf 1135019265209892940))) (node (node (node (lf 10403029131) (lf 963882476215304220) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 1044959922079203408) (lf 105015240155303) (lf 105015240155303)) (lf 52232641372183) (lf 3211529)) (node (node (lf 12013707411) (lf 9297996777246626889772) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 855762000834707470) (lf 1531963) (lf 1531963)) (lf 123709890896033) (lf 3211609)) (node (node (lf 1302559) (lf 8265105228598277226574) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 828752502127525924) (lf 15369543875) (lf 15369543875)) (lf 7315693613) (lf 138547525812252)) (node (node (lf 783718705347707014) (lf 140752723296278) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323589) (lf 7969849224932702535736) (lf 130306155323589) (lf 130306155323589)) (lf 2072821) (lf 1135030260460388448))))) (node (node (node (node (node (lf 155659) (lf 1135033558995271782) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 124805711134758) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 891813887597920312) (lf 121509793800333) (lf 121509793800333)) (lf 2023543)) (node (node (lf 13624270987) (lf 1026933971449659420) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 124809334472796) (lf 105015105872015) (lf 105015105872015)) (lf 135254427492550) (lf 3195149)) (node (node (lf 1220629) (lf 8265105209906579554348) (lf 1220629) (lf 1220629)) (node (lf 104466155454634) (lf 720658413683654676) (lf 104466155454634) (lf 104466155454634)) (lf 141302345375905) (lf 3277151)) (node (node (lf 52228882915343) (lf 1008919574282502222) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 972868789715271718) (lf 1630279) (lf 1630279)) (lf 2072813) (lf 837756401035460638))) (node (node (node (lf 1597603) (lf 1134993975837704220) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1022424878559035428) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 140751984640088) (lf 114912858300615) (lf 114912858300615)) (lf 66528306077785)) (node (node (lf 918828891447050372) (lf 1144040757645852700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 797232803100295312) (lf 936836692819181580) (lf 797232803100295312) (lf 797232803100295312)) (lf 1802442) (lf 3211543)) (node (node (lf 963853893275631750) (lf 7896134300734210031662) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557138461) (lf 828743701605318676) (lf 3557138461) (lf 3557138461)) (lf 107598678076773038304280612) (lf 3441003)) (node (node (lf 105014032031887) (lf 1022401787203895308) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 101165807943736) (lf 1646665) (lf 1646665)) (lf 1958095) (lf 1035922481221517356))) (node (node (node (lf 1368199) (lf 927837185984806940) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 1022421580829409328) (lf 3288703013) (lf 3288703013)) (lf 123709085573325) (lf 140754468896988)) (node (node (lf 7600842271574581174406) (lf 7896044219945569435678) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 99517816152213) (lf 1153029266142167052) (lf 99517816152213) (lf 99517816152213)) (lf 15101305037) (lf 3309873)) (node (node (lf 14563877013) (lf 1008905280631341108) (lf 14563877013) (lf 14563877013)) (node (lf 8523341855) (lf 140748227002390) (lf 8523341855) (lf 8523341855)) (lf 8781695141208057757862) (lf 3441021)) (node (node (lf 11208532131) (lf 1022401787338113038) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 114359947477072) (lf 14564270277) (lf 14564270277)) (lf 17248886993) (lf 1035926879268028468))) (node (node (node (lf 1253521) (lf 1135006070465789980) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 124807723860036) (lf 1433647) (lf 1433647)) (lf 16443482261) (lf 17249067261)) (node (node (lf 11879587985) (lf 9298167906335885885470) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 990879888481943566) (lf 1515577) (lf 1515577)) (lf 53332690051153) (lf 3227975)) (node (node (lf 837756402512576650) (lf 9298185936127558189114) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 936836693758705690) (lf 4765294659) (lf 4765294659)) (lf 1941707) (lf 98965106622492)) (node (node (lf 125906229502117) (lf 1022418280415428628) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 140748629196838) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 113258624122958)))) (node (node (node (node (lf 548883) (lf 138547525812344) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 101165808181304) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 972878680890736696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 991351)) (node (node (lf 1155085) (lf 1144027563506122780) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 140753059471464) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135254360244374) (lf 3162383)) (node (node (lf 10182836931263069331460) (lf 9298185928430976794668) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 855786745484361882) (lf 792721505279934484) (lf 855786745484361882) (lf 855786745484361882)) (lf 1153045214430625952) (lf 3440993)) (node (node (lf 52231030431767) (lf 9298185951520720978006) (lf 52231030431767) (lf 52231030431767)) (node (lf 98531217821732469624815622) (lf 828759099197292592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676941) (lf 963857190602063902))) (node (node (node (lf 303109) (lf 918828887084204060) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 1022418281623388198) (lf 3154485291) (lf 3154485291)) (lf 131405666967695) (lf 13872496543863466033208)) (node (node (lf 43433863553039) (lf 7600833264370896437278) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550840499) (lf 140748226920460) (lf 12550840499) (lf 12550840499)) (lf 1810525) (lf 3162395)) (node (node (lf 1677910037) (lf 1008901982096457774) (lf 1677910037) (lf 1677910037)) (node (lf 516155) (lf 6789095455934860443670) (lf 516155) (lf 516155)) (lf 9003074085041039229124) (lf 3252619)) (node (node (lf 855771900802187406) (lf 1022413881831981068) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7047028807) (lf 972881983854805054) (lf 7047028807) (lf 7047028807)) (lf 16040911023) (lf 1144008872278605868))) (node (node (node (lf 335889) (lf 1035923578652311580) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 1022435874480783408) (lf 97318390292645) (lf 97318390292645)) (lf 14027448465) (lf 14093884496544902529086)) (node (node (lf 3288473615) (lf 9371783745845017919518) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319140) (lf 5682272792713718054926) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 69825498701911) (lf 3522871)) (node (node (lf 1269787) (lf 8265060181606887161914) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 7305739397988488773654) (lf 140200551866527) (lf 140200551866527)) (lf 57731273498697) (lf 3383707)) (node (node (lf 1351717) (lf 1022418280012775438) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 140751985180760) (lf 15638143177) (lf 15638143177)) (lf 1153052362330144976) (lf 927843786745823290))) (node (node (node (lf 1646745) (lf 963872580610506780) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 1022435875957178438) (lf 26941189316623) (lf 26941189316623)) (lf 134154915709076) (lf 141304291885280)) (node (node (lf 1543675923) (lf 9372080983420424912926) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 1153012773601722382) (lf 8120639541) (lf 8120639541)) (lf 1585320401457348696) (lf 3359055)) (node (node (lf 1946378253) (lf 9372080998813587701818) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 140748227035162) (lf 1613893) (lf 1613893)) (lf 1958059) (lf 123154228576284)) (node (node (lf 8412526040113556504708) (lf 1022418280549646358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132458639373) (lf 1153030368069730352) (lf 51132458639373) (lf 51132458639373)) (lf 135256306630834) (lf 1035945570965700694)))) (node (node (node (node (lf 1204357) (lf 783713199668314140) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 124808529707088) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 1153035866567475262) (lf 1695823) (lf 1695823)) (lf 7986798679)) (node (node (lf 81000833945388945089052676) (lf 1144031961552699420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 6789068428839538032652) (lf 3288719405) (lf 3288719405)) (lf 12691900407449987383320) (lf 3293455)) (node (node (lf 810731505810817156) (lf 6862999539014284247086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1024059) (lf 972865490375082004) (lf 1024059) (lf 1024059)) (lf 843875) (lf 3424613)) (node (node (lf 88521357615255) (lf 1035951067651424352) (lf 88521357615255) (lf 88521357615255)) (node (lf 127007486173379) (lf 990888685782925360) (lf 127007486173379) (lf 127007486173379)) (lf 8523735143) (lf 1134993976442454046))) (node (node (node (lf 1351813) (lf 1026915279751708700) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1022431475763118118) (lf 12550774955) (lf 12550774955)) (lf 936862535504150670) (lf 1024123)) (node (node (lf 81605370723237347941498886) (lf 6862972508620426952734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 1153018271025725452) (lf 12550824083) (lf 12550824083)) (lf 68725718491165) (lf 3490079)) (node (node (lf 5972893717) (lf 9297996781644673400884) (lf 5972893717) (lf 5972893717)) (node (lf 516143) (lf 828750302433181718) (lf 516143) (lf 516143)) (lf 57731273252903) (lf 3449251)) (node (node (lf 123705863954577) (lf 1022425976460066828) (lf 123705863954577) (lf 123705863954577)) (node (lf 5973352521) (lf 936856485370658884) (lf 5973352521) (lf 5973352521)) (lf 16040927441) (lf 1135002772669693998))) (node (node (node (lf 1187975) (lf 837768490630152220) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 1022431476971077688) (lf 130304007577765) (lf 130304007577765)) (lf 15101206673) (lf 141304358953151)) (node (node (lf 5436219409) (lf 8486430102297896402974) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296204436) (lf 720660612304289806) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 69825498701855) (lf 3522881)) (node (node (lf 10404224882845128286218) (lf 927843785873408058) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 139650796044446) (lf 828744801116946454) (lf 139650796044446) (lf 139650796044446)) (lf 15638241481) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 1022435872199081998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 140753058922600) (lf 13758980291) (lf 13758980291)) (lf 1153052362061512880) (lf 963882479369502796))) (node (node (node (lf 1812045835) (lf 102262634922012) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 140752723689542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232775721031) (lf 3514795)) (node (node (lf 5570224147) (lf 9371756731943835041836) (lf 5570224147) (lf 5570224147)) (node (lf 101716906541208) (lf 8117396132835138928654) (lf 101716906541208) (lf 101716906541208)) (lf 141302345474265) (lf 3260753)) (node (node (lf 51129237020685) (lf 9371954907919625748556) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495683) (lf 8117396139432208695322) (lf 13490495683) (lf 13490495683)) (lf 1071986468854513834) (lf 8926461980)) (node (node (lf 96218610196643) (lf 1022431474689376278) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082829) (lf 140749300285488) (lf 114912724082829) (lf 114912724082829)) (lf 8121131061) (lf 123154228772960)))) (node (node (node (node (lf 1335435) (lf 963857187447488540) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 127558583844968) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 1153035867104346182) (lf 52232104501263) (lf 52232104501263)) (lf 17114783959)) (node (node (lf 112711552835723) (lf 125352379449372) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 792721504743063564) (lf 11879702697) (lf 11879702697)) (lf 15101272265) (lf 3227925)) (node (node (lf 118208171548823) (lf 8264979110216524578862) (lf 118208171548823) (lf 118208171548823)) (node (lf 1024053) (lf 1153018271562596372) (lf 1024053) (lf 1024053)) (lf 1859747) (lf 3424615)) (node (node (lf 105014166282391) (lf 1144040757646000230) (lf 105014166282391) (lf 105014166282391)) (node (lf 8486430125394151096454) (lf 855785095008075832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735087) (lf 927836090164428844))) (node (node (node (lf 319495) (lf 1144008871808172060) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 140748629237798) (lf 12550758563) (lf 12550758563)) (lf 1071970524325265550) (lf 14020088513050675347548)) (node (node (lf 113811198828687) (lf 6862999530218191224862) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 1153022669072302092) (lf 31339638464533) (lf 31339638464533)) (lf 16980386013) (lf 3162407)) (node (node (lf 12416393367) (lf 927840487338524724) (lf 12416393367) (lf 12416393367)) (node (lf 8523341871) (lf 936836693490270230) (lf 8523341871) (lf 8523341871)) (lf 131407277777095) (lf 3219847)) (node (node (lf 123156108132496) (lf 1044959917515800588) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027399367) (lf 972886381901316166) (lf 14027399367) (lf 14027399367)) (lf 15906709713) (lf 918833288956182580))) (node (node (node (lf 1187973) (lf 1008905279020367900) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 1022425980218163268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14832836757) (lf 1153061708850118846)) (node (node (lf 14026940559) (lf 963857189729648670) (lf 14026940559) (lf 14026940559)) (node (lf 4228177943) (lf 855771899660582926) (lf 4228177943) (lf 4228177943)) (lf 69825364353055) (lf 3260741)) (node (node (lf 10671579275) (lf 9298122885732774887482) (lf 10671579275) (lf 10671579275)) (node (lf 516145) (lf 140747555454998) (lf 516145) (lf 516145)) (lf 909355) (lf 95666437472284)) (node (node (lf 125905692565667) (lf 140752723230734) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695947) (lf 1153018272770555942) (lf 1695947) (lf 1695947)) (lf 958515) (lf 1135019265344110668))) (node (node (node (lf 11476770955) (lf 1035940071326973980) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 140752723771472) (lf 97318524477583) (lf 97318524477583)) (lf 103367511432038939215151174) (lf 3227913)) (node (node (lf 10403111059) (lf 9371783753541599313964) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 1153025967741452302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 141302345474209) (lf 3277145)) (node (node (lf 17044242358287) (lf 8412679181188222074958) (lf 17044242358287) (lf 17044242358287)) (node (lf 13758963909) (lf 140748495519780) (lf 13758963909) (lf 13758963909)) (lf 8389501005) (lf 139646903238684)) (node (node (lf 8486285992611741450374) (lf 124805308432410) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 8117423177522647384120) (lf 114912724033677) (lf 114912724033677)) (lf 16980549813) (lf 1135032459349426276))))) (node (node (node (node (node (lf 286731) (lf 1144040758115811430) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 124806382223408) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1153030368606601272) (lf 130306960629901) (lf 130306960629901)) (lf 8523817079)) (node (node (lf 11476885643) (lf 1035941170838618140) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1044959922884509788) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 118761685827734) (lf 3244301)) (node (node (lf 83417800140907063963435012) (lf 9298122878036193493036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104466155454618) (lf 6789077440436839301140) (lf 104466155454618) (lf 104466155454618)) (lf 1153045214430691536) (lf 3318163)) (node (node (lf 52231030431771) (lf 9298167932724164952142) (lf 52231030431771) (lf 52231030431771)) (node (lf 56630687948871) (lf 91270203293734) (lf 56630687948871) (lf 56630687948871)) (lf 1941709) (lf 918821194328277022))) (node (node (node (lf 7158066364012550996100) (lf 783720896249823260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1044959919126413348) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300559) (lf 140753058463838) (lf 114912858300559) (lf 114912858300559)) (lf 66527500640313)) (node (node (lf 918828891648401540) (lf 138546787581980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 972865489838211084) (lf 1466419) (lf 1466419)) (lf 1802394) (lf 3227927)) (node (node (lf 963857191877664902) (lf 8265105211006091182126) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389042221) (lf 1153022669609173012) (lf 8389042221) (lf 8389042221)) (lf 107598678076771388835266596) (lf 3285391)) (node (node (lf 105014031999119) (lf 124805308317708) (lf 105014031999119) (lf 105014031999119)) (node (lf 4899528773) (lf 1044936279357980728) (lf 4899528773) (lf 4899528773)) (lf 1958063) (lf 94566926450732))) (node (node (node (lf 1630343) (lf 963865983540641820) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1022424879364341808) (lf 26941055082509) (lf 26941055082509)) (lf 14027448525) (lf 139104597410012)) (node (node (lf 7600842271574514024582) (lf 8264979101420431556638) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973625493) (lf 1153049057351761932) (lf 101716973625493) (lf 101716973625493)) (lf 16980386013) (lf 3359031)) (node (node (lf 12416458905) (lf 9298167918430513791028) (lf 12416458905) (lf 12416458905)) (node (lf 69823216607263) (lf 1153012774138593302) (lf 69823216607263) (lf 69823216607263)) (lf 9076870067985174806694) (lf 3473789)) (node (node (lf 11476967587) (lf 124805308334094) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 140751448309840) (lf 15638012101) (lf 15638012101)) (lf 17248886961) (lf 98964972961844))) (node (node (node (lf 1384593) (lf 1144013269854748700) (lf 1384593) (lf 1384593)) (node (lf 26941189349415) (lf 1044959921273897028) (lf 26941189349415) (lf 26941189349415)) (lf 134155184308420) (lf 141304359002337)) (node (node (lf 14027071633) (lf 9371954882630858309662) (lf 14027071633) (lf 14027071633)) (node (lf 466997) (lf 87970460450830) (lf 466997) (lf 466997)) (lf 53332690018385) (lf 3260743)) (node (node (lf 15944730714125) (lf 9371972912422530613306) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 972865490777735194) (lf 13356277955) (lf 13356277955)) (lf 1941675) (lf 102263641554972)) (node (node (lf 6641602578041397330052) (lf 1022424877485293588) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132727140421) (lf 1153022671488221232) (lf 51132727140421) (lf 51132727140421)) (lf 2023651) (lf 1135020364721520718)))) (node (node (node (node (lf 548899) (lf 1144052852743716988) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 124807321747518) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 1153040264211398712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800679)) (node (node (lf 42333143965709) (lf 1035945568885194780) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 720654015100207116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1777753) (lf 3211535)) (node (node (lf 10268876947) (lf 9371972904725949218860) (lf 10268876947) (lf 10268876947)) (node (lf 483381) (lf 828750302298963988) (lf 483381) (lf 483381)) (lf 1153045214162190496) (lf 3490145)) (node (node (lf 52231030431759) (lf 1035945570093285462) (lf 52231030431759) (lf 52231030431759)) (node (lf 98531217821735768226848774) (lf 855780696961564720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906676909) (lf 1008893186875850782))) (node (node (node (lf 565253) (lf 927836086473162780) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 1022421580158320678) (lf 3959808043) (lf 3959808043)) (lf 113813078204559) (lf 113643491687329514818043960)) (node (node (lf 43433863667727) (lf 7895981169550786134046) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170915) (lf 6789140486433576091660) (lf 12148170915) (lf 12148170915)) (lf 68725987057741) (lf 3195163)) (node (node (lf 3825410071) (lf 9298167915131978907694) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 7010456384819777716246) (lf 4228341807) (lf 4228341807)) (lf 9003074085041039229092) (lf 3375481)) (node (node (lf 855771900802154638) (lf 1022418279878557708) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5436416069) (lf 990896382364319806) (lf 5436416069) (lf 5436416069)) (lf 17114718415) (lf 837765197128482862))) (node (node (node (lf 598033) (lf 95665565057052) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 1044959919931719728) (lf 97318390292621) (lf 97318390292621)) (lf 15101206733) (lf 14093884496544902398014)) (node (node (lf 5435957263) (lf 9298077834343338311710) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319124) (lf 720658413281001486) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 53332690001951) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 9298077849736501100602) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551768223) (lf 7674674279463350894614) (lf 140200551768223) (lf 140200551768223)) (lf 15638257893) (lf 3408255)) (node (node (lf 55528894341157) (lf 1022421578547707918) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 120957017243740) (lf 1663051) (lf 1663051)) (lf 1153052362330144944) (lf 1135009369605242938))) (node (node (node (lf 1646761) (lf 1008908577555300380) (lf 1646761) (lf 1646761)) (node (lf 61026184060967) (lf 1022438074980466758) (lf 61026184060967) (lf 61026184060967)) (lf 134155184144532) (lf 3195139)) (node (node (lf 1812111379) (lf 7895990184446622285868) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 1153018271159943182) (lf 101716906541208) (lf 101716906541208)) (lf 1585320401457348688) (lf 3457359)) (node (node (lf 51129237069837) (lf 8486466156383682871372) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953832472922519257092) (lf 1153018271965249562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1859787) (lf 123154362794012)) (node (node (lf 1368103) (lf 1022421579084578838) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 1153035865627951152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007157) (lf 1035945571099918422)))) (node (node (node (node (lf 1138823) (lf 810734797835190300) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 124809066578008) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784583) (lf 1153040264614051902) (lf 52232238784583) (lf 52232238784583)) (lf 974951)) (node (node (lf 81000834017446539126980612) (lf 123153356161052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 720658413146783756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101272279) (lf 3326223)) (node (node (lf 1237015) (lf 7527109347266800336942) (lf 1237015) (lf 1237015)) (node (lf 8389091373) (lf 990879888884596756) (lf 8389091373) (lf 8389091373)) (lf 1876195) (lf 3457381)) (node (node (lf 88521357615247) (lf 9298194964217533874272) (lf 88521357615247) (lf 88521357615247)) (node (lf 127008023044291) (lf 96767761432624) (lf 127008023044291) (lf 127008023044291)) (lf 7449927759) (lf 1134993976576671774))) (node (node (node (lf 1613957) (lf 1035922479140667420) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 1022435873809694758) (lf 11611234443) (lf 11611234443)) (lf 8781587041621250719886) (lf 1040507)) (node (node (lf 81605370723245044590043142) (lf 7600842271570151194654) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1482805) (lf 7010591487311040937996) (lf 1482805) (lf 1482805)) (lf 1567305453124812828) (lf 3195173)) (node (node (lf 5973155865) (lf 9371783757939645825076) (lf 5973155865) (lf 5973155865)) (node (lf 516127) (lf 855771900197453846) (lf 516127) (lf 516127)) (lf 108203214782563847118798918) (lf 3473785)) (node (node (lf 88521290481808) (lf 1022431474018287628) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047094345) (lf 990899680899203140) (lf 7047094345) (lf 7047094345)) (lf 17248936145) (lf 1144009971790233646))) (node (node (node (lf 1253511) (lf 918833285130780700) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 1022424880303865918) (lf 130304007577741) (lf 130304007577741)) (lf 8265082710607389065360) (lf 141304358887615)) (node (node (lf 9731956877) (lf 9298086841542593069086) (lf 9731956877) (lf 9731956877)) (node (lf 4228325415) (lf 7010456380421731205134) (lf 4228325415) (lf 4228325415)) (lf 69825364418639) (lf 3547567)) (node (node (lf 102815008776339) (lf 9298086856935755857978) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196232862) (lf 1153022669743390742) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15638241449) (lf 86870344319004)) (node (node (lf 88255274414894044227608580) (lf 1022438071222370318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1679563) (lf 6789194542823244169252) (lf 1679563) (lf 1679563)) (lf 1153051262549885104) (lf 1026932874152804428))) (node (node (node (lf 1812062219) (lf 1135009369000722460) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 1022435876628267088) (lf 105015240155307) (lf 105015240155307)) (lf 52232775720983) (lf 3547567)) (node (node (lf 10134659219) (lf 7896044227642150830124) (lf 10134659219) (lf 10134659219)) (node (lf 12416516248) (lf 828740403070435342) (lf 12416516248) (lf 12416516248)) (lf 123709890961569) (lf 3473751)) (node (node (lf 6241361941) (lf 1135019264605880396) (lf 6241361941) (lf 6241361941)) (node (lf 13758931139) (lf 1153022670011826202) (lf 13758931139) (lf 13758931139)) (lf 8389501029) (lf 9060679708)) (node (node (lf 127005338443943) (lf 1022435872735952918) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793849485) (lf 1153049059767681072) (lf 121509793849485) (lf 121509793849485)) (lf 8389566565) (lf 123154362990688)))) (node (node (node (node (lf 1597579) (lf 1008893184392282140) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 17181728928) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 1153042464174211142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577781975)) (node (node (lf 774698310208405636) (lf 1135032458745249820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702673) (lf 828750301762093068) (lf 11879702673) (lf 11879702673)) (lf 15101272217) (lf 3277077)) (node (node (lf 118208171532435) (lf 837765196256067630) (lf 118208171532435) (lf 118208171532435)) (node (lf 368669) (lf 7010591491709087449108) (lf 368669) (lf 368669)) (lf 1876069) (lf 3457383)) (node (node (lf 105014166282383) (lf 1022395190134030348) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486466154191170060422) (lf 936849888300892216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449731119) (lf 963864887183458348))) (node (node (node (lf 581639) (lf 810743593928343580) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 140752723427366) (lf 12550758539) (lf 12550758539)) (lf 1712209) (lf 141304224719085)) (node (node (lf 6420178585566483398790) (lf 7896017198347805163550) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3557072917) (lf 855760901323079692) (lf 3557072917) (lf 3557072917)) (lf 1810637) (lf 3211559)) (node (node (lf 14563877015) (lf 9298086853637220974644) (lf 14563877015) (lf 14563877015)) (node (lf 8523341855) (lf 972865490509299734) (lf 8523341855) (lf 8523341855)) (lf 128108608413863) (lf 3375485)) (node (node (lf 1008894837821472912) (lf 140752723214348) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564270279) (lf 108862389338182) (lf 14564270279) (lf 14564270279)) (lf 17248919761) (lf 927840488210939956))) (node (node (node (lf 1253509) (lf 1026919677798285340) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 1022431477776384068) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14564237461) (lf 140754603131070)) (node (node (lf 10805715085) (lf 9298122870339612098590) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544570687526) (lf 891800696679612430) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 12913153249393488019486) (lf 3293509)) (node (node (lf 12550660251) (lf 1008908579166224442) (lf 12550660251) (lf 12550660251)) (node (lf 4228325425) (lf 792721505682587674) (lf 4228325425) (lf 4228325425)) (lf 109412288176133264657432618) (lf 95666571690012)) (node (node (lf 125906229436579) (lf 140747018821646) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893197963) (lf 1153022670817132582) (lf 13893197963) (lf 13893197963)) (lf 111830139851395718072385586) (lf 963883579015348302))) (node (node (node (lf 13624254603) (lf 112158239719452) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 1022438076188426328) (lf 105015240155279) (lf 105015240155279)) (lf 135804250415303) (lf 3260681)) (node (node (lf 12013723795) (lf 8265060173910305767468) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1153030365788028942) (lf 105015911276715) (lf 105015911276715)) (lf 141302345441489) (lf 3342681)) (node (node (lf 34636696870935) (lf 8486466157483194499150) (lf 34636696870935) (lf 34636696870935)) (node (lf 15369576645) (lf 792724804620124198) (lf 15369576645) (lf 15369576645)) (lf 8389500973) (lf 139647037456412)) (node (node (lf 1035920284480454790) (lf 1022424877887946778) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960662733) (lf 855785090578890808) (lf 130306960662733) (lf 130306960662733)) (lf 2007269) (lf 1144039658604183652))))))
set_option maxRecDepth 524288 in
private def p22934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194e31b86528a4b144c29245278a26149a626c04718991096023842491e7010c4794cfd808233f2694c5191a51350e2238d429a7b161c69e4d1184623442678c5b119e1323610c8c8c9917011c6454ccf8086333a652c59b1949320610c8c8098e300cc6384c75806631d20fdc04503f507fe02281fe84070114101439f808e0e7a1d1c04707450e76023839c8737011c1cd43a1808e0e82615c04718550806022820083d300d40f440a580620292050c0310141072e28e81ca86d7146c1b5411580660452061c0410185031e02080c68a8f14642a341238086048a092c043024904a60218128824f010c09340c58082031205fc041017d030602080c0814700c405140a78062029a090c043024114be28b852e8a8b14642a245438a32150a2a0c5190a81079e01a81e683d700d40f541ed806a07b21c1c037070514c628b85308a67145c2994d4d80823532699c5891a6532de0228cb69aaf09241228ab2897712ec2524d55817e020c6a9c0850ae935461cf851b0bd9353e2f68103011516562b885ec811715c42b7808b195514e62ca85389a9b03742138d4c884b10946264d4d810a03026a5c041008a0a2a6a4c047090d351e0a481c09a8b052c1774d438b4a35061e984389a7f2a845888175175d34f62d284470ba5341628a85990c2e34f23a0cd050e8134f60f885389a77059c4fe4d398b4a112c21d4d378d5a053a603c387180d34d658d8aad02ce2db2394c5a10b9d1bbe39486ee8f5f0cf419987ae9a631b2c6984d33806200d414d823104b934c615482e705bd34be2b685d29a5b081c51d4d2380a6348c04d4d2b8b4a112c2e64d298b42150a693c033006e11b4237848f095a13aa38bc7290e2d19f6396867d00a534660298d1903a11c5638a87350e8907f613d81fc9a4b1be4351c73b0d4534760a38d1c8df71bec34dc73d0d35348e342867a9a4303b408d48f3827e0482395c45500e11b2639a86c88def0c6c18f88f28bbf1cd439585de8d1b1cec346447d8c2a11f437b85368d0b1cf43424d1f8292347607280709a37039c0384d198d6e19ea68bc4950cff014c33f86fc90030adc17747ff8ffe20040384d1581ba01c2689c14b00e1344614d85a70519343e1b38466987318e41a18c38992313046484d0d81ca06fa685c0e900e11b2e365871f8e521c7a684c5650949341e65585749a0b1d0c3854c998a2a3262681c34519fd340630785950c9533fe31b8c3899fb036c0604cfb8ade12a22c0c3870a6d0fc6258858101220fc267cc447086d33d61e38070996733d418584a9056632ca356c73b0d5933de33f805299eb15cc2544cf3892e1222678c34b0cc133be2d1865a998316241ee8cc099db04645ae4ceb8c3a196a674c5730955339e1868ce585660ad41ecc3d90955335611a859119aa0c12671c3d7094919ce339874099c308ec2ba4cdf817a10e266ec5e90cc5336e1f184aa8ca318dc3284cd980d201b40dc4cd787ae30a266ac5e50c8d334e0dd8bd29897168c33046ed98961bb2387c5a518f119d633a870e99a30c8c4314ccf81fa04a2666c15f094d332e25186469993057c1854cc782da2afa662c34d0cc5330e30e834d0cc615ac3a54cc18b4a15d21efc3df07b6009a65fc6370c7a1b0c326c6370c1e1654326453b8a2a14ea65ec5190b560e6430f85469977125c2844cb987a6327a65bc5190a3a07f263ec58918fa096c14d81fc996b127c0384cb3856a0f661f183d8996302240b083d987c2009a1eac3d907aa009a657c15f195b12e42534cab8a3614740134ca9897612a2653c3d70955329630884d70c951bae39486ea9947184c3254ca182ae056c0134c9f8b2631e264ec6370c99323e28b858f18f11d2e0af84aa8d87323c3a546778cee1b0a64dc36105bd1c7639a871c845f08bc13a4c99870e14ea37bc71f0e521bda64bc22f05560bf2325c6370c95325625684a49927131c648c5fb0c81323e3a6873e991b01140fd85ad18bd19fe393867e99170d9c1ce42d5806a08640e281ea85970b2c2f282d4991303940e04155808a086c13d81fa82a70554002815281f703ec2f64c85855a0c125decc85177a0ea45e04c87990e2e3410b8b98990f084c10a8ba6990b0eac1da8bba990700cc0a18070990307140f44c7f8c060b3a1b4c04706d20f4c1cd4c7d8436086412d4c7b94260ea450a4c79846a15d2634c23118d131de022821d00e131d607c811498e70d442d8835498e303e40a1811498df08c42c98c6d87ae15d2635c147036d31a62d6828a98cf011c1e0807098cb03e4163811498c7027c050859304b5027e018809e8e47157c29c87230e861c6a35bc73d0d6d317e10c8c5e98c3051c0df4c5f808a07140ff4c5d808a086c10046e18e761b8262dc3cb00e1316625c8c3e98af13042534c558b6610f2629c2eb175131460ac815d004d313e17984ab189b0f841ce4c4b8e9a1c221f8c44107a20fc2624c3dd185113be22084ee988f079412e4c45855a0b4a621c1ab04fe06a2296c5170a591b5633b86d4988330b43844c3f87ba129261ec1e51877145c1c085329873184c32746cf8e861b3a61bc4c10c8d30d622084ea9867057c179c3dd09550bc6179806b05e130c6248860b0bea30be176862c985b1d343a541bd8bf6191a0ddc1bb00ca06f2615c369074530a626084a4883f132c1e88387083d) (q (ReplayFast.packedGroup 6 0x13040de4d5b8bf619ac6ad4e8d8ea21b64745c2eb0c55356e2c28d5a8a1f06cc24d850e9d13168c6754e879bfe327223ec38708f93a1633286408b1717bc7428851109e17cc425858b186d3a162f8884e9d0708ac17b4c3d8b2630f2740c3d71cff0f841c142e58ea61d4438b86d90a4a18ac0e682e49cfb17a41664e7b8bd20c2a73cc1e50b1e096a73bc6f50e6139d60a48c629b8b163c6e24e7381ce39c628081b89cdf05bc0be8e209cdb0af40e84e6b824a39a607f85ec9ccf01e406b809f0142386c05f8ddb87a616cc6ed46978d821a5a732c5ad0511398e06c8197036d104e076810a8817104c2b2840a880f101c1fb85748dbf0acc11e830a8d5f1abc36f4e618a6a07ca294c58f0a5d0fee29483fb070516d62de85b50ae9397e1e685590a6610ee2c18558886b10d421d4e5d89fa06ea35ec5a90cc50a5e02986bd052d39561008ba91caa2d1272dc47711b9396603284a09caf01bc03584a09cab0b6c5c54e53828e0702728c3c1074135062d78d409c9f17842354e4d82923914725c069038139262d8834f0cc1376e2c98dda9c8f13840e04e4582921282721c14b05ed39065e98bc709ca2f4271fc0fd11e538f606f8d469c77117458e4e398aca15cc12d43f587ea100c2ba4e378856030a71acbb103162cda719c1010bd938c607681089c5f04246f887009c5b08640fd4e2b820e00140494ded9bda0422714c0ef02ce0422713c4df01661a4c3824e2580f60282711c61f0911388603980b3012a1a143474e1f81e2054408d86a70d6138760a886ad0d05386e03c80d70181386611081ea9c2f088c0f44cf5806e33d247cc8f90642258247bc32111ed3856301846c9c2701dc0594e11850a0d62707c5a5087138360a182d29c1729b451b853515053826036806f05ed380e0338e029c0f17a42444e058206009a701c06505ed32fe2f88cbe9c0301b417b472d87761cb26ffc6d90ea137f60e181d09bf7094c0f44df9861e0c6418d882a9bef09fc06d82a49b230c2c6c883069beb08d41844df38276049a6f8c69b0d4937be06b80a69bdb1a2434f4deb8c0e18da6f4c0fd0245379e15482e09bcb180c2f64de18b56187c1cc85408bf3073c2fc8524868f0d1c6f04de38aee18d26f0c59d0ca1190e2fe86429bbf08c412f4ddd84620a326edc2310ae937662d8834b0cc5375e0f282d29bab0bac3164dd387be15d2613c601184d374631a86c30c6d373e28c861f0bd936162d58d849b9b18042964dcb80f2009a6e4c1390241371e156830a9b8b0794297427583e209d26e1c61f0a851b2e36582de9b830ab41834dbf847e0c2261ec5ff187936f636c862c9b7704a466780ff060d36e633e86909b6f17c468e4db58ae6097a6d9c13f024d36c610e82009b5f019c03581b89a0f058c0b083031a0d36b603483829b5719542f64da980d206fa6d3c46b08d236962ff83829b47051c17b4da1855a0b3a6cfc61d0cc5367609d81209b3707942c785329b3316cc2ba4d978c6e31042764d9588de05241e284a09b2708d418247418e8213b26c8c23b06b1363e2bb85f70c69363604180c69b1708d46424d8980fa027a6c3c1db04b512ee1eb84ba9b0b0e642194d83985215946484d818c3616a432d470b892213b2384c70b0e1219cc61686350ab6192a6bfc0af15f935f61b3839a989f12bc68e8441189e1d226bdc1210036031a6bcc21f03f535de25c85069aeb17cc2914d73898a10226b8c6e90e5d0b9617282cc9adf020405f4d6d8ce61cc26b5c22305ed35a607e8d67827a04826b2c1210911358e2f9854b0c553586146828f047207fa6afc23b0609357604080c6870316341c040fb81f60452613c1e505991cce3998c268d471a8c3374d5b897a190267ec08119f9356604080c09aab03f40b24d2387ae12fc2524d218b6233aa68ec4af192f15f431a4c7d8b1a17fc1c0c3810a59107e220841e98cb16bc6754c6381ce06e2627c67509d530962b5865a8e9b12e425247438046048239ec0fd02411cee24886288e6b036c06244358ad610d2399cc130c4e3092396c367073d1c9e2d7865a8e4b00a469147198082355223ec51508f91c4e0228c7c8e2300c463145818c2a1602383c047189d107e2cb841e8a73145429c4701807634820fec04503f91bfe1138d1c85df04f417743418682325a327c14318c9148e2898522820f00ac08345378a2a14da0e9c02d03a5075601681d483a300b40e84371805e0dc21b7c02f06dd025e0148096813300a404c40938052024a04ac0290129026e014809a823700ec08d410b8056042a058c039016102d601c80b4816700e405940b9807202e205bc039016d07ce01e81f2821b00ac0864373805e0dca0ebc02d03ad04260158108871700fc1c5438d807e0e321c4c03f07110e3e01f838e8c6f18dc32746f58e861c4a374c74d0e311b1e3a686c68dbb1c9c36e46b98e4e1ae2344c7270d111a4e39386928dcf1c9c37a46e58e4e1b9a36dc72d0db51a9e39686a68d3b1cb434e46d78e5a1b92366c6d70d991ad638886b48db31cd439946d38da61c02362c6d30dfd1b0636986e88d7b1c1c36246bb8e0e1b02357c7070d7518f639e863c8d031cf436c467b8e7a1aba33cc73b0d79157e392855e80a71a0402946718cf6014a337c67900a5004633880108c7b19bc00842fd8c720bf231ac6350c79) (ReplayFast.packedGroup 6 0x3c62737c3eb1cdd3d3606c8f2087370ef4215839a9e970f942214f4987fa0282775c0e31dd5098e0be815084b309642b382629e8f0adc0854f4582923c3a7a1c52b0ab13d060cb8e668dbb1b742494f3f87820e7a79ec40501413cee06f80a09e730ff422b4f378c3a3c3279ac22b00e137a60ca8de89e6701cc06580b29e630efc1cd4f2f81fa0492796c07901ae0282795c47b07113ca670d83491db51bc61128c668db7110c37986f10db61a341b7800901653c9e2d786609e4b0f2428084a09e4701ec3884f21802a006403842c98026005c03842c185920b042f64e2b8d0a38aa78fc3c901ce115a78ec22b0ab101f603e807f0ae93c6e29583829e3310640594f1782fa09b40584f1582fa384a77dc02b1df53c4e1b2853507153b060d28d6e812f01cc1f480968c8b162476044c7898e17ec3224f1181ae027a787c03101be01c2786c5af0cc510c61a781fa885f10bc21885749e1711e408d4f0981de0af40834f0781de05ac37dc13502121bec2494da9829236a472241d5840e070c0ea4f058456088c2974f03825a03b40c0816b1c5d09e622b85870821020e04182790185316e0748c5a9e0300bc1d88cf69dff096c13080e101413ba611382ee93cb020465542b98572288c15f89e49a5b3ba453383af14f528865108d2d144d3bf615f8dfc9df733dc34f81089df3035c03c80be9def00d401882609deb01d40494e198a2e147470c4e4b80da392a779c0d5019a274a778c4c907053bbe07281410381278e1a7866285730aec15c89e29ddb282c1b08a069c03146428b822b1c021562775c401014116462c88e8e9c1b0bc470682f6944308441068a209dd30edc1d98a5e9a33070c68c4dff9bfe1932773c67d0ce21a1c715c69b1c553b962f1846c9dc7005c02a80a09dc30b1c74f4edf82863b7611382f69db701e40614ed9942e286c2738a149daf1aa408d4ed580ce019417c4ed382763b460ce81b69d9f046c6928492986704e46194ecd8a2e1464115855900da0be274fc5170a3a3a7a765c52114213b262f384889d8f178c2354ec5879a1562761c5170a3a08940f54ec18546174a14bc26d052d34c630b83351a0a07c46984ebf814201ec25547618ec21d9403843f987f23af61e183829d770b6c51f4eb9854208ac2e74eb785b627a26f1c0331bc53ad60a58071044e088c12e4eaf81c6115a754c4d711a53a660ae8e989d4313744bd4e9f844607aa74cc15919553a5e5058a03057a2782540c29b06a527e65388a8108f227e2748c14d1d1b15bc2554de381f201ec6554dd18ade12926e2c067038136f63328cee9af318046e2467f8cfe124a662c5610ace0a32654c6e50df931f61e08558986703dc08a484d829a32b236ec6dd0df9212e1ee8438909308740ff484781ee04e4092484381c2027a413c2b3047a0c1240ac5471af215023afc533044a14b23aec59304c11ce60a28c748dab161c228c45101be103a2ddcae7168606245d8458b81b235ba2c0c5c30b7615d22adc043008206c2172c15f19ca3a72149c293108e0b9442986110b16205426d833f0c6e1d5433a855b10a2356c2c28849109e1c2c25681bc8ab70b94429858b102a0cfc14988470c22136c31b8321104e1d4c38f85810ab615dc2be884b1086145c1eb8c9f0b42169442688450a2a152463e458b85ca214c36a8d5b10a20ce42c587391085162e3ae875f0afa162c256815f1965162e14988470c22162c31a8dd10e7e30b46194ca399d20c2a39cc15f07ae32a236ac84f05ca214c4248e990526211c308858b09220d8a1c0c0e51a8d0d8e19c8cff05d636f43a842e58526168c1728363198a0d342f48c4b0cca21441908d93104d0d8e42781bb1092205442384cf09222f2c1758119174a3abc0a5812685cb0a4c423866918960d3442782eb102a046475484d91d410a4e17288491d420a4c4298c3710a20e04426860f05ca212474f83630ea21b642c5884f1d2e18ac6b18549109631f4421857d0b010e06149885305ca212461b88511d3e0d8c3a786731d22162c6f18635109615f42ff854f0702210a172c2e5107e30dc18e885086c7166c65142e5909e0ab414988531d3230dc428858b0c0e0b942a48e8d0526214c74c82ad06c50b9636a86731b6e210c303858b1d62180c63e884d10960b9468046d58e9e0d8e6808eb6852730dc428858b0b463a2430e8cc50cd206ec427860d05d60c74190883f104e0ab411a830b1d6a18b43988c3710a23a2418e883f0642209c30e85a30cc619a4662884f05d6162411a832b0c1a162c0dd82ad06163ad431687390daa0d8c149825b03ca212c2bb81cd0dea14942a58eb79d62213275ac48f1bca12246b48a0a9d670ab46f24c378b0a3a3a2fec5fd0b0a30da172c5770a960b92758c5190c3e379274dc46d080a11aa321c6930d65175e2c286428bab175c2b085d48b031d3c339858b1d35145628a85809d5f06ec5a14ead8b5e3312755c11916853aa65ae8c131d4f04f409346e98dd21cfa752c06502413a8e1cc861f09093a8662c88449d3f137465788149867329426d8c329d3b1d2c0af857306193a6e31a8e91863a3a4441f4e9989a21354619c8451866205261dc5ff18753a5e175884e9d2b0ce464e4e9384420a92748c2ad0ebe1d742568cb302be19241908827046a0d641824d718c5214de6b885369d1f))) (q (ReplayFast.packedGroup 6 0x3292821c5832085412e30f83991d4638fc2465049843e0802823c07b1e7541167b78164a087153c2e750418ada097a81fc5830a5940f62c4825c9f573ea47d584a4a077166c26e864a8a73152c29c50398b12097a81bc5e30a2e3204166496384623fe232ec61d0cba258a819d025206621ba81ac4a50ad633aa819c3151131408e2b983e107c63bdc0134fcd86e63f342e94e858c3a17b24b1d02318e633aa473c5851d09231e47388c712c509d62d18662845b08b414a8274a017402c255484b86e6212a818c03500660b4a091c139024540ae19e8ea8921740ac485502f8b0a191a485c90b064620ca816c54f1bc14096191831312c123e681288f89f8308c42c4829b1f814086810894706362262815c321063e2262814c1f10a753aa62ce8c9c9d433a8426d8ea89d433a8446c4c6f8b4e31ba463c8e7067e231a813c1af0356020406148e786660cc44734ce18b4e3382387c5a70e1d409618a83111215408e30e865ea0430c8c80fc31d10b93a761a68e9c881b111c1e9840c9adb35b46ea46a38d46046a80ece030381406e1bc8d9aa0330d3c786501782e62a627e4ce031ca520567e48814a02b05240df4d5f8696357a809c61d13c5404639b862893c716c44f14dd58c1a3752807c5a706b1403618e832310cd1bce34e86f2a0170f64804c56f0bd90f6615783d8a00f3db42f643718a420dc2802c045008e151a801c57304b9400639684329fff16c46cf4ffd9af221c27fdc3dd19bd3fe62d983dd0ae93fde0cc81b69feb0d3c35e4fa1855e3e827f9c5a90c36150a7d0c2331f413fc6189831110753fbe00f802302c9375e22283d3081d18063008dd698db161c6364d298c3e34a27f6c06b00ca0a92683cfcf03b632c46834feb9c060a927f4c22705492b8e59f818b15c53f9e5728b4103162f3a7f2cba5166a062c56d4fe396c22e940c08b349fc32aac547818b152d3f7e18d88c29fbb05a45b04fdb846a371a56ccb971666062c56c4fd998d6019c6d14fd7863e22c27eac23b06113f4e6748fd299bb0c24183856d19b93f4e672830a9fa301f405046c78d8e1cba7e7ceff00f609827e6c0e1014d2dd62b0856b081123d65ba831f063623d27e5c3491f6d2d7e5af816d15392dd6433831910792c8e034806d036d2ae65918b7502ce2ae27e4c047072e009a7e3c5e90cc63f162b584aa981b038c7ae45378a6e18aa601c0e5036d2d466068b5108f6300a7e1c08900f6103a7e0c25f1e5a37727dfc043008206ba7dec56b0949339e479848c8ebf33a467341e78a661d7c0f34cdf8b66337a7ddc07b01493ee62c485d29cfb178473e4d878466361a7dbc23b19093ed60af8ca2824703dc0914fb39d4e049c09c82ce9f630f5c2c38d069f5f15dc2fb852487b30ac41ec4fad87ba341a7d5c3e3004d3ea61f084a49d1718347454fa787ae327a7d2c03500c200cc02f82f705953e8e70682cc9f43076c0e54f9f8b123e7611a825a9f3707c43658f998a963412387c2310b1215d2329c58907ba1c3a0c9c59d09ba02bc0c986529f2f00741198efe8e57114c3954f9585d21834315436f87620dba1b1c60706c535460238d509f0f0ee47c34e6f819e39ba78bc0771e2d372607b8dc89cbf08ac72f4f938b523e4a24ac3b909293dee0998f7a8dbb010c36e4f0982663c2267dc40119f53c660678f189e270ecc7894f0b82623c2a04bc0cf012d3bf61038efc9d73162475c4e2181963882739c1411ce539861068e609cdb083c7364d0389aa340a6b1c6091ac51abe09f86ae9e8708947a1453f878214fa1fdc3cb07f510a61e084289e4b05247924e1582223852794c0d71e513c6e1e38f1a9e3f140478f4dfd8c3a37626fdc2071bf914562cb8514908308846fd45398c1e14e2380c12d0e0107f610d81fc868318e41a0464f8066193a149c29310813c4603c8f109db7035c76d46bd8c361af26cdc6011b3535f61dd8d7c884b0ef42124c8d838a3232645c3bb1915320601a8c809f27186c40a4f6d85623db27c8c29b1bbd344e1138d129f1f0e0c00f80a29f1b087417b46af890604921b9c0e3014d074e1d985210142027c1f2824306e61abc0e94f43878e3d0a654cca90925373601d81310cf9354e0f38dcd03d1074e10685210386074a041c0db0186020c6a9453f8a7e0e727c5c56508713e26077813502d604227c3c2171f0b04dc33e4f838b12174224ac1370c4e12527c0c0e11eb93dfe06d8d6e9efb15b42b9843c9ef70af40864f7981ce07027bbc0e3080238927bac5610ada096a7b9c0e71a8d3dc606e80c298b708a462d4f6f8112021c2ba453d8bfe14ba214c53d08520e727a4c0e31e913db61578026804b00940f44e2d838a38b27b5c0dd08ad3da62d283d30b0e15d268dc4ab02c2009a36ec13b1a350dbe36e836e8cbb16c41a7865c9ecf0abc15883de87df0f441f74f658a3614642f384851ec70ef41ce4e59828206da147c0691cb10a1e147856d050d33ee201807b19f601f22c9c5930811064e35a81929ec303646ac46b58d6a1d527afc0df1ebb01ec04f45938b26027c2054f2b875e0d9420b8f2a9c6304b4718452f8b0614ba7adc5e108d93d661f581751eaf01cc7ab4c3b8a0a07022c6c58d187537160358dc49eaf032c04a4f55801e074a26fc4e509bd3d4e0358067036d3d461fa80a09e9f0efc0384f1980ee) (q (ReplayFast.packedGroup 6 0x11b2291cecb140511ce2398522a18f035c03850c5843e32da861c5e70bd6178c0ce81991a9d430611081e8a17f178c85ec3c508d542ee20a80c493cb03f44f250b98a962a32452c3cb112d228645488a10a962292828c5670ada173a815cb6d02de2ab2805c0e51fd134561e48d149f1715847c543258ef20c943e44329864e0ca43b0477d8efa0ca44074c1d82ca00747d54b019602107460e4c239846308420c8b02a00b015c02d84a099330f7464c4fc780ae016c2508cf98c3a3d3a1e9c5a5008e01041e98cf892d3166c4b445a98b52186c80246f1806a1bc27cbc58f03ba3e5a7a7c043008e123274eccab1bc92eae2738baa9937057c7e38e9c814f0284053858900f9167e0238f4e845f167c155832d0c3207c430a87210cee1b3464d822ea013068c71f455d87ba157482850079916121a7d8c2f1180132ee25c8cba9a0f02fc6b78dbe993316bc21e4999877a0e7a3fbc6651b05185630a87f6932b180c2b783e3200d261680484aa92bf180c30e900a928b1d4481548978a32145c2ac41938326257c1898896925b180c71681fb043a0b32484c22503d1064e44b8193063e2422471c60305a60b3c1118da28fef165c64c47f587c20daa0c9c193128a0c6c44b460f80f6009a0c9c58903263ec43fb87f51a0d064e2d189990b42265430785a5130a169c4968d8b06563f6c0a6815f0326238a7d8cd8b1fb61fdc3fa8fb0a16f18e443c832312d942d6301803500660b42818c603206142ce30182ad2062341a639c3d318e542c62d183511b3d35c630583870b2e35c27c8c30319d1341e6838fda8e77182c39d4f618b123e426b9c3d71ae5341e6838d8a8b57065c7b0455d8b560e642ae81a1087914e63a387450e3e1b6429c82d71ac535c62a58d709bff0ce46ff8e8aa15f12d46c750ada15a13fc2808bd2a15b308c2818bc49c1f0f7470750ab862a21d2854c0e11c49429e3348cee868f1d4c1a350a58b123dd42e94ce78bc2339c24250a38e9219d427750a182be3f6a683c3031a0d427e1c9848c9a6f34dc34c4d9789aa0cfc6cb509d86a23cda84dc5af086542660408d54a12f0efc1cf44ef89a613ba3a0cdb709221d0284ac08102c921ce61b88729e6b0f2c79a509385da17d4315509187ba24c24b4c6070c9521ce4b4832310e5423e11c8ff898ab02f41ee8c5107263152846c43907b63cfa845c33f10f134661038d18a11301cc0585087878a00dc02080db1a2542160a08c74a1070ad4186507d8b0e17442e7844f0cd941ee18d88aa814b02947dd823f061541a61ac8c849b3308ec6cc47159f5e1c546c7506385c218e42c882e1205940de2d382310536418c12f502d86260c4441e4f058b0e3c12811c0ed1df53fc62488dd4876717ac81b437187660dc278bc3151fe1383e2258e0e9cef033478b440d8b0e10322fcc57b0bf1199e2818380897b199c25e45258a9614946b14c258af6152c2fc8e771ac519065e78b1902ea2aaa25ec4bd1a12190425285e118493e661e484569e0b113c2e94cdb9e221cb42064c73888e10ca32fc65b18e6197a634c1c9040530e62a785309853019422b49979f76336c0524931817a3152497c44107dd23a603b907c8da3363c3748f988d8f19a4744463986260c54455455d8c3e41a21a1c6c705bd0bf6614856503790b8661b83151fe218e425c831505d60b8461c83430c1a32742ae902b0c9a0aac4cb83dd0956053417e86d10d921b6416f81ef0b1224bc26a84cd11d231a478285f32106145c816870f12613c1618a834305c21934745854920f518e618a82e10686183464e859b187e18e2292ce770a49265e18a83430c1a0b8464e859b0c730c4c44544738e2a18d21bfc29b1f050b861bf84c105c10dfe170902f0bf60b8618a8ff108e617cc84187510d920d0c155860d05d6420430182e1022e1b646bc8d9b0b1e0dfc2a480370c62123c189877b0c72224c81184911c063c1444c8c830972265a31ccd9b006e163c0f286030ef6408c7828e071c1911ce3a890810db23a2c2a48d7908e5144e7d48c51094d11ce3a886d91baa3a2c2a486c906860aac30682eb05be07bc17086392106144c6b185df20f611cc1898892a0f70c4c83d50838626227a811c1e51b36163c61e837b184e3e5c16582b11eda118c81182371f9e12a2840c313061e219283fc367070541f60be8e1ea0f734a4451504b8b12096a767c4d109dd374e2d28dd2996b04c476749978bfe11bc235837f1969261e301846708d60df4825496382322b4a497cc9d0c9a40ac2cd8997125e261c28c8962a0f3123c2854f958bea3e5283bc1db1f2d30be2488c2ea0eb0db42478466975f2ebc0bc8aa0a0e70d4c0d6505780860474395504b822601c2292c5f30af21492474c8df209623a2634c60d1256264417580bd0536415c634507185d60b82837c2310b4e0a6c144506d8912187c645506b892e121c24485e10c3e322c2364c3589a230d2834c3990919419e118828aa0cb15942b585cea0c73cb414545ad8c3e16b42a14255849a09542ba506182da2ab21cbc61f1b9e0e5c2424de785d2379a82fc235054915062d0861f0a9e150282ec30b0bd63da282dc0ff025141662c485cea08716848214341829a0d0282bc1ef05bd41561c9836a872f0abc1ec839718a1414e0108164a0a3412c179504f9cd204a2826cc970d86) (ReplayFast.packedGroup 6 0x32240bd819d09ee42244f88a611b9a1a42400c14702ce3fdc4ff4291942203940a3864713a20bbc4d98073001e1adc4048a3107661a142b485710ac60a448058243012605d40e08a6309fa24942e642ef8a3a145c4208a25044e2024518800f0d6e1a6c08285eb0bc60b4c15f8efd0486210c03d89ff01de05a4083812d05de27c2323c00f0d6e202451883b31002191c50848018082089c00786850a2e147401a8e9f03d2210415b8243136605cc7158ef5025a27fc4f289f08c8f089c00786b7101228c44008df714ae22ec0cd86469177051c60148019462289410381c3028e089c121880103a10ece52f85170a3a035406780d3148e27444d98841117628941218efc81570e94649400f90121a940158a31007a0ecc4f8812d14463804338800f1c32297a007c00f14620ecc4f8812d144600ac01e86a51c0219c406480ed14b6099406486a50dc60f241de83cb14c229745338f0b08f214d40bd80ab071e42ec4e8400f94620ecc4f8812d144600ac01e86a51c0219c40648e19001e297a70cc0d5148e2844686c2271b45003e35283b31c0227c451886bf0dc6296c1e483bd0796298452e8a6708f2398429a800f0719296e1d989f10d4a03b42f385eb0a32178c6868a611d92354452e8f0b02f6296a686c3b313e21a94686814b0e0205ec7388a109c0327c428c851b074a324c4528a67075a29741ce839f085611c453289d103161c023dbc3a50bce17ac28c85e314c20eac76487b69927145c28c8c929a1b29d453243b39a1a0ecc52b813d1da22842686c13d00ce0bda649cf1d1a590ece19583b2924b299452b85e70ad229a4518856f0ae2145c28c85c51e3a171c52f83c1079a291c1448a5d08661214530826b08ea105c4924a23841208345238a2314cd29d623885190a3611dc23d8a61212e297252dcc6b1421293e01e820d0ce129164ce8a31147728ec5084a3f8902297251dc2d714ae0b6c4f880e51da528be2f585e3059e3862511c5c714d127b61d289131a59259e066835f01aa28444e88a5714be29a449bc19f0a0a06ea47ec19f1a1922ee03c88428f6f354452e464785ba27c21d9c5e70ad2198c19c829985321edc32383b3065a24dc18e896c8f6f0a6419585710bd60c12323c299066a191c14c832b0f6e22ea323c299065615a42b885190c8e317c144829b21c1191e32385eb0bc60b32466c337065a2332403c2dd13d90ece2c88a2305320cac32385710bd6145c28e830512ce23f419a8923076607b44038936876715a42b885eb0bc60ecc16690e10511288e196829893df378c746499d8a32147410d81fe9267036472c48f58ad2158c2e748498066147428d808101f2009a3dcc5190a3a18e610f81fe85330a6431c859111e918e6806907b12950a662f186470bd60b3428b851d053201640f4859121d90a662f587b90ae20a6418586390c7642da31cc5eb0ae21ee414c830b0a32178c32382cd18be15a431c892312da16448708eed05160a240cf83548533212414c8639a05a164431c42998c8e17ac85a85710532248c18290ef06b10a6632385eb216a178c16780f91956020428c82cd18be15a42b8828b0522438414c859112da0d246e48e59121f282c75b8a049093191c2f585e3059e378c191832110a63d8441e47b98a32147413282030f720d4c517864714a20bac424480785ce073c51147b99d1a146428e826504061ee45178359033228123dcc90f04ca191c28c87b903e2201c877835914a20b6c50789ef0276300a487c2650a32243c3dc81f1100e3a348778359141e29142c5826d139d243e28c851d04ca080c515864706c228b2424c99d03e224ca323c2f1121e21247008647006e145c28d8e03147641f417b806d00ae0e0c26289869223158c64948499092243e32385170a36382466b838291e323c450948498c8e3804336907d10910fe628b851b07f123c65028535143922864888a8c9093439c17b48098a32147442446479c0215a42b186470b9e439c76e464791e2191c3368591121e145c28c831f1141191e3238e010ad2158c2f1880908da119c0a184f9147d20263238e010ad2158c2f185cf10123b7251fcedd0ba1191e70086471477052c2b485631dba173c27f85d08c8f052c70085690ac6191c76e85ce922328fc29a8a748c8f052c2f585630bc60bc417b866d0446191a478ce010ad217ac2b185e3151a23c40a582f105ee3b7411185d109fe19b4323c2d308ba191a478d0f11c0215a42b885630a32019c1118227043a289c5278a3b04b60914488835d03e2287452d88f1219a328414550eda1da2042878c5e305ee20260a1846c8f7320240f887b8a1df055c0ad8caaa1db0c8c3bf50eb85160d62874c197130932860cf8c6091770cdc45d47b78ae217ac28e851b0f6e1ee4196892319420c32873c147143d4396164809ea1c70f3448948a584562292489c229112d243e28b85191226243a870c5170a3a430286fc9b307d6297a86ec56f0a2e158c28d8ef1081e0e0a83ec5690a2e146c037822720fa0e0a86cc5170a3208ac86c50db9d360e0a86cc3c70ab11eb669987aca1af269c5038247140534ee69d89e0a1ab086c65b50d380c2017415250d180d2019c44b50cf8dc20e22866c5690ac6173c28285d0a1970ff41c144818a32146c240839ea19304ec0db49139226152c4884ecb891e)))) (q (q (ReplayFast.packedGroup 6 0x3c8408a47638a2e146c1e190ca8bef1d8c40085f7000215bc3ef84a48bef00042b785170ac6146c2f185f7217e0e0c235840f116f14047b945f7815200042b4856f0a320fe421c8c8b0bee0aee15d8a79083229c22fbc00108b2146464585e7090a210c424851712fa25fc45b85f71177152c4c045f7800211642f385191916121428b897d07f212b428d88bb078e3bc44c184738bee11ca45dca8914f6139c54144738aee11ca45bc97b09fa244445b4849909227e245bc32313052126424847508ee27ca424ca6d08f627da421c13b1bd120063b1800113c237443ef8173134d1f7e28b851b00f610146d68f3c8513010c07e82888f73145c28d83c307f20e0c50c83fd02ea269a3dbc5170a36178c1e390da8ec70004307c4631ba107fe2b78463015215a428c843919160aec22f85e70a32322c24280f9006e145c2b1851d0a3629fc537847512fe1f7c6558fc3070601bc1e38a870a6a07fc51c43b38ade3252167c19503710aee20d841d14d500062b780010949075e32181508003075c00042978bce010c023848a852301046e54247828a083e1e484a0841321cc4ad838712a9000e2008372800315bc252800113ce000c50880ab82823de2049c0411091003e28c851b1331000e508800314be299400089e70bce15a42b785190a3605040dd81c102f601a406c8e9113a210e44ff841b073a003c52e848d13e211ec4bd400394be299400089e709ce000a007ca5f14ca00044f380330ad215bc02189e5032a274421c841b11a5000e22e8a6080032844007820f1366037c00180010ade158c055829114c61024104400f8126291c0078a53048e083c4d980df0126291c0078a530266146428e81bb02f606640ce819f13fe27c44e88a6501de29d408d86a903821a4c03581ff1cee28c2107c0030002059c4ff8a11041e0a5c0cc81ba852f003c0498a4714a6091e1af8a56841f000c000817514c6075e0558a108127003c5228a528007003c52981050426083c5238a2f144900060018a5f001e294c099800113e203b440081070d3e024c35c83b2812700ec0078a53026600ac34f8cf71a5a0b6c3dc8a308003000c52f800f14a604cc015804303ae0b3c34f87630002274401c86710d6e024c51282bd1e12041c4ff80eb0016074414489b3048e291452342898a3a146c018860e8127000c52f87630056075c0078a53026600044e880390ce21a14167869f008604142b485170ac6147428d8035145e0a2415b810701d60014077802713fe01ec4d98093048624242e84289801e04145178a470072294c099802b0a2e147416a81ed1462090c14b4001859e1a7c021800f14a604cc0008a25006a27944ff80ef0576041a000c2cf0d3e0a24523800314be1d8c0eb8043001e294c099802b057a3c2408389ff0002002c4f2867100621adc4d9824703a10a26021800f14a604cc0828a2f144a0af4784810713fe03ac14489e48ec7003c52980c901aa033c0698a4713a226cc5088a3b00f2066c518827d017d0b3e0018a5f0d720b3c1d9c0d5019e0ecc52389d11462191e10d854d84fa32da167c02b0006297c0eb800f14a604cc67b803d1462003c5298517059e0b5451282bd0ec50b3e08285eb0a32178c62f82d083af0e941da83a9147e2982001c00f14a604cc082802b0bd6178c32382cf13fe03bc00182b705a2041c517869f148e075c4e88039019a33dc5088a6901ce14140e0814902761eda0ebc00f020a17ac2f1800305a228bc5238a5306be2844534893714ad000e508800f14a6291445b8a25059e27fc077800f14a604cc40081070d3e1a2452380031366091c421400381ce15a4001837319f6027a001ca47116e289416789ff01de003c52981331002041c34f86b90d36191c28c824303ae37ec7368a31000621842a687b914cd15360078a53026600ac2a689670ce122de0078a53020a28bc1b08a46908701d406880929003003c15d8a52859f003c52981050a2e147450880e7059e0adc15e8a25145e07ac761806b187623d2167c00f020a17ac2f182cf05a220045298a45144a26cc2b88563148e09741238828859f284440089b31086003c5298647026600ac28b85190a3a0b3c76181ed05aa299c1218a311c5600f433888610a9a217a167c00f0bd604142f182ce9087003c52980d10196291c4e88a3b032e28c413e858a900304142f18f7708dd191e10b821314ce1724523400f801e2842177c0730125003e00780e7028e0704148c50514d10a2602f81a1024109ae13f8ec0801f284400781470ade070405584a4841305ac0ba89ff1c4a26ca055c4fd14d1003e1488a47101228c40558a5704d615a42b88289001e1adc1d9868500ba015406f80d91366274417780730126059c4ff8e9913a2297c2b4856f14ca10e40c7841b116d02ae32380ab01be05cc4d940ab828e20245188291148e082400786b7076600f4055802b1fee06dc4ff819d033e27c44e8812d1b7239da323c1470522291c00786b7101228c41d986850c8e26cc06f8a471462297c2b4856f0ae206dc0cf89d10516299421c826d08362112323c2ef01263bd403989ff13a2066406c8c6a85df145c28e8243048e385c5124291801e1adc4048a31076602ac342802b0c8e274417789b300e628440a380e5052220047ab809321be090c53190e12016289413282071176) (q (ReplayFast.packedGroup 6 0x39b48438a0a8d1b278402085710ac614647188f7b13d2282c240813f1d6a31dc47888368d0f08ac641410d8ec60f0c2e48683134e281c06885170a360e0c1f2845f114a278450587b90266026c343869d021a0adc7618e968d07145c28e82431212435a29ac38308a315bc2b18450859f147428d804100f214d205bc001016e052416780e70a0207022fbc42b19150b3e22c845f12f600dc2b4856f0ac6146428e851b081e0b3c24b872d0866277402080791c3614d60ff8026859f037c0a4851d0a3627740208079004e06e40ffc5eb0336065c08140b7800202dc28d85170bc60b3c1fc846b078e07fa167c3c7059d02de15d8001016e145c2b185190a36178c1e183f90ec60e0c23585351bae322c7b289dd0bee21244be897f2172260229ac535000117de0cd81228a6b178c1fc80ab08d502de05b83f91ba102de20a80370ade17ac2b1851d0a3602dc22f845912f6103c4ee80411c3601e40cd81971c0902de05b82bb059f15a42b189130ba50aee2b485630b9902de72585690ac602dc1e385cc816f145c28d8383098a141a045c001011602dc00082cf0a32105464582ba88e7179c2f585e300aa037c6a7443785c221521d9c76705c21dda167c001059e0fe42f1846b01ce14042f18d4708d50e3e4da841d13750b3e00085170a360f0c0ffc383089e02aa05cc8a10fdd02de28c84151916284c20e8a1a811717dc000808b016e284c49285170a36284c1dd838307ca178c1fc8763134e286c710818b02f627a42408dc908d502de00085170a3602dc1e183f901ce1d8c1c183e5017226d4710817b136502e628b851b07860e0c28c8447191502de05480010ad215bc28c88d3015215a42b78517086e22142b78569015210dc28b851b000202dc1e38383017207fc25f880083ff00041e385170ed2146c1c185490ade33d478786d521ba12b423940b9815215a42b88229043e2924519828b04da211205bc0a90ad215bc47a843714e6145c28c80b8811717dc05480010ad215bc28b8519070a07fc1c780b7011610dc53d80b9910e22142a588888117145c28d85e307860fe4073838307ca022c710817b01721f7c23540b98282022c28b851b07860e0c1f28e2102f602d607381b681171d8c1fc8385007202a42f389bd075a02e44d680cd042a022c05a8843059e268422f8484859f04ec07385e3020a11ac28082ce816b1d8c4d180b5134204b481140b58ec6268c1c285690ade117c4dc8ec908f210f4440408b819a0f0c3b18037134a022c4d1817d1e2a1a4434e86a70d05022e4d28077042a03341d680e7007202a402186dd0276022c07580f713423bec09989af18ee088c4d589a904da070c05a8e610d761a5205cc763137a0f0c05480370766269403b868d0172012c05986910d3a1a9c34189a30086022c37f80f7135e04cc4d040b98ec6269434683f90786145c28d838301ce158c28c80b904ca43544d5853504e626c449b813b033a06fc6eb88d4926f26943468077134626ec23d8e1e87671d8c1c285e70ad215bc1d981951346123421e89bb08f6220205cc763015200dc4d2868d00ee02e4348869d0d4e1a0c4d18043011603ac07b810913411a360c289ba8767145c28d83c307061d8c1fc85630766375c280896687670fe407389d0816f0e1405b80cb019a1a343b185c9135902de28b851b078e0e0c1f2838507661a1c3488f570d1a0fe407387630b92113c4d68937016e05ec40449d18bc606fc72c8999829211aa49bc26504da43144d5468d8a2e146c1e38383015215a42b7868c8767145c28d83c707060f941c280a90ad215bc1d9817b1c4224dc346c437136e101440087691e1e08a410f868d149609b451a49378ec617144df46839c6203c44d08f0b126d0ece28d8517078e0e0c1c280a907661a0c4cc80730d1a0fe407389b3889e20224ccc0a9070a1a0c1d985170a360f1c1c183e50a3202d43478685012a1a34073844f037e01ac2ac493788be26e2404c80103711a3628b851b078e0e0c2b4856f0ae210dc4db84050ed2200442289371e1d1a0e1e3891287670f1c13290c5076628d4136891314950ece13290c50ec617241d98029135609b44d643b38d06039c13290c50a36145c1e38383007228ac3468a2d04260ecc51b87df8a024052346c0e70ad2051c2e28f05037d1a0e07385170a360f1c1c1803904da113c2e4868318c2290a341c20b0766405452643b387563e121c7c5170a3628541e183f90ec60e0c4d383e5005201cc06580951c421a1c341817b0d1a02d4132838f218a281413685c9140d0e3e34e86d7007228741d683b3142e117c4f08e3113d20e3c5058133042e19f21c7c809143a0eb41c288f1071e11c475343b3875a00e42f1848f1f0e11ac5058ee1140608446e68dc913d107fe1c285f7015215a42b7843f086e0ecc0ff800114320e1428b851b110a1f7c2a483c71de211ce239888a8fbf146444385690ac623c44ce85d083ff00040ff8dd10ade1f7c25541ff800217dc1d9856f070a15a4054843f086e3a340ff845912cf179c242884312cd07fe2b78563081e25ec0ff8a8492f7145c28d85e3217a0e0a4b3c849110124de10f828a924b02a447a491180ae070247ac5690ade1464469c4391915200601b85170a3601b4035805700ca052440083828bef17dc7464801930e178c1be846b0282) (ReplayFast.packedGroup 6 0x198c01387af05310b3e2f385690ade17ac28c851b0bc6003c1d18d510872337c037819f196e26c416e89aa850b269c0a080c9038106e60a081b8837f02dc4da89a70192179c0df9015091106fe2f385eb0a32178c66c8d50816f268c0008365037e268407689bb08f60b3c16b8e8d050a267c0c5841d016d0a1623d800106ca269c064858b1ab2105405b818d13620a144d582db18c226ba16bc47b00020d941c289a70bce17ac2f1817b016e0e3c874899e859f269c2b7828d09ee1292146c00106da3b920dfc9a3037e00041b289a3051a26dc067899f0126269407889bb082e060405b428d851a267c06689ad137617244de899f070a179c2b4856f0a2e146420e848d087a25f445d897e851b179c2f585e30427024c4c241bf88f626ea045c2290062179c28c851b04fe022c79f8c67028a122205bc04b009e02da07bc42b01ed043e7bb8dd0821b3bac25440f78a32146c7b140b7816e046a06bc365071102de35486e50711026e06d826a8133189c10b8d16811b081465b8a20811715a42b784331db5014e516880714a100060008dd0800f0b844364001800e014c04c80010bce13f42b485170a36392c778866d0376067c33140538002022c04c800700a6023427e83f908b2183c01b85170a36178c72583831d36026c4e780b70276051c4e182d9139902de2b48563038203942e8408d8c1e023405b81c10bc6140c23540b78bc62662046c5170a3601a429a4053800e026404580010a2e146c1e3838300a6023405b846308a2035c0a089d5038206dc270850502f606740cc89d311ea270c4e283b5109203ae0788cb481af171c4e590d9139a0d7c4e740b78002022c04c800700a602342e390d9139a00dc2b485710bc61edc235809b139e0a3486282d71391026e27e8e5d033a06648618473122102361e390d90a36145c1c1851908be11642818e45138211444eb855908e2087c404808d033a06644e189c51e062762046c9c9139a0b5c4e74053813200041e385170a360e0c00380370ade158c06c8053011a026c22c81490a06103c16781be8137000404c800700a602341e385170a360e0c2f184bf08d5023606c8041078e171c28b851b070615bc2b885630282118c67a840f1e22089412d40538b8a0262003c099011600042f189c7000e014c2e390d9011a0fe4086846a811b000404c808b138e014c00383c7112e282c5038213142a03544f081330056146c28b83c70706010401b856f0ac6147410f8225140a280c74b803d011a285c22c840f00f2009c075810b0d3e33dc63d82db090227a2046c03d140e03544f0802b091e0ed43db86831a31014e28b851b000e0f1c1c18041006e15bc2b1851d08c6014c20780d700f2009c07b810f13d233d4115821f14160b6c50240538b8a001e02985cb078603743b183f90136280c2f190d7011a278423587b9000d02361fc856f012612a2029c3ad016e117c50b8a15143a118c50c84e900a6282c31385090325014e05b80410a36147401b8a1500a6034c4d38079004e03dc4f4845f142e118c50c84e90c8e036c2f38519044e320c1dd8a1311e2122c23c85091311014e04d8647140a036c05b8093008200dc28e851b00a6269c03c802701ee27a416d8edf1415014e502803d08be285c50e8a15076e280c108802d06fa33dc37e80531416118c24a84e91431014e50e83b714060844502803d005a0df402986bb011a070c2b8822719060eec50988f11cc21014132875d05490df622f8a17026e282c1138c83077623c41be840593fa14642318a1907d605bc43e40b7943a28541db89e1016e269c06983ad080a04cc09a8a0b210e285a202c09b1406191c502803d143a084401680370ce21a6c2028e2913f910163238a0501b601044f289e905ba09ac50740b793c215a42b180b7026604d45058a17210e174205bc0410a36147401b8079004e03ac06b89e1142a287404d8a030422178c05b80d5140e191c50281c3080a099413f868d13ca27f434a86d5020e1a6434f86790d7239840e88a1304860eec2408e9b1bdd1b5615b8ee91d2d1a560b58f3d14311a365078647140a0b744f444058c8e2814020851b0a3a00dc03c802701ae17ac76d80bf080a27a40818ec10a9b0b7450744058ad215bc28c811f200102de7968a1d0136280c108802d142a0edc05b86710d36010428d851d006e01e401380eb13c21014763810b1d2e421c1d640b78a2e146c2f1803f0076284c4f483bb0902436a04dca1d0ad2158c04d80b70a9a28bc2e8454d8a9a286405b8a0b143a026c50a856f0a2e158c28e845f142e189c1d68841134e103c0bc83eb10fd153650e80b701360eb42318a2e875b15a42b185d0816f287404d8a150a2e14741118e9f1dc207a415b89e1016e285c09a8ec7075a101479643ad8056090c1db85710ac6269c12f80d302e638ac527854d140902de02080370ade145c2b1851b078a11640a58383218e103a04dc041006e145c28d83c307f203741c1809b04463a7c038814b130d026e3b189a70136090c8708249140d026e50582170a3217dc50983ad007e145c28d83c307060f943b189a70136117c4f08a2f0f7204cc50380d10e49026e28b851b07860e0c1fc85e308d6024c6534099811602dc50f400788be278428b851b07060f944d380370d1a1a7c34486b9013602640688007140e))) (q (q (ReplayFast.packedGroup 6 0xb5e009864906fa19b41358d330f4e1f64018803506e20b5c5594371802609ac00a819306fa34cc3d3880b0fb212bc6c787490cea147c02f8033006200dc0308063039e1f1c30183710a4211b469387750942135426880910f261f945639091073215621b8c031006e2b1416bc0910ee9005600a82d686bf181c01980370be236dc3a286d91d9618a216bcd330f460c7c3b8427989a225a2135c031006e103402e8031006e018c25f83d704f2102a0f9c033006e11ba00ac035006e17fc2c185328027004c1be880f00261eb431d877c8027004c0f9826b05ae40643c98033006e0d7c23484ad04d6004c0f982d720321e3c23685ef0c0617fc2fd87830f221e542bb86350e8a1b6400a8c310f19005680c805f002a35921afc1f304d60b5c80c801300be018c2508dfd0f0a0c546de879485af017c019803700c6178416b426b98b207ce009835f04d607cc3c284bd062a1e52135c033006e39244f185e104d613d4236435f86fa0dc40098033006e0e34234835f08da12b425f87890f1e17bc3ab8787192e1d1c37583f11a661e021c6c05f00c612848098fff06960c543c2437d806600dc2fd84c108dd0dc6009805f00c61e5480984a106bf00cc01b8f5b13c50b5e30e82cf894211b2009c17b00be01740db8fa500250b260c2817d16850afe5738181159d004e0f98013057e1eec18a84c10f910afe164805f00c20be40198035161e0afc5bd42c985d60b9c3e3401382f607cc00a801302ca129a148c033006e180c2374285862a42020f9c1f31bb209ae01980370427178423741f380be00cc01b806319e237642f0861d08da13d425041d3899e3aaa0e1c61d091106fe3e482e91015043e0e78091155d04361ce848c81ef1ffc26b87e2817700cc01b849708d102de2908f5506e102b61dd907e813b0cfc1988922811711842f64053849e3622008c5fb002221da024c5e109723ef432d40118c060c7442a400f8022003c4f480530192022c4fa80cf13863cb478881c102820122045c011001e27a4029800106da178c6e88f77080202b40454011801e27a4029800106da15bc2b1801113ea033c4e18f2d081213f44fd40118ade02da007c56f001e004404e80b789f6129204ecdd10022003c0298f7708020274056c2f31e3d027600885e3001e00041b6808b815611b2026c4f70381004602980c90ade3afc000836d0ac635cc00780c90382014c008800f019201247ae8e8c8093015c2f58031013a32ac081815903750046029800f0022012407c8e8c809305042f585170a3a178c05b811501162104166401180a60324000836d0ade158c0088e25097e1022008c00f0282014c06485e70ad215bc28c851b002202dc024808b044e394c05d843909120e8c424804d015a033c53b40bb80020db42b7856308ba127420482c9014102b64ea866713b9022e77989cb019e292a026c04f019206dc0bd8e4701d501264e280cf1401004600780530192006c05084bb1ca5003e02980c9000217ac28b851d01ee022c07b89fd01e2014c2b780bb13fa014c01880c90a2e147405b89c7019a01dc50388410b92280c4ce8011008e003c1de8ec91a26243a008c00114260d9450e8049009a00bc50288f10386004431e86c10d7e3c4c05681f281ef014c07b810f142903de06480cf01aa271c503826b0d1902ee00d810c8117285406780d5138e281c03c8647016e210450281031406074c50e808b0a9902de018851d0a360a42029c0b701ee014c06880cb1396179c2f585e304260a32029c1bf01ee3b2400780b701960324000836d0a2e14642e48053133a34344f489c7142e287450288f114260b7423c8a0f131609fc2918ec11dc234ec4474053837e03dc05d80b701962674487828500a6172c75d89fa80a726744e688fd00a50a160a0828c837f02ec05b80d10196034c0648a1513ea274c5258647146a06fc16d8a54837f191c51a89f519420b7452c40f7816e034c07b8a7d01a628540688667149503de06480bb1a8e02dc06880cb138e281c07b85c90c8e23c450e8a13008227a41e480c900020db42f385170a32286c246847b13161fb42918d13044228bc0a28d14817702dc06880cb01a600041b6856f0ac6146405d8285037e140400784f313d2271c5038a131432286c2e4864708f60fb4478841112dd06fe06981be850b06fc2f38501138e03dc24641bf942a140c53e40bb8bce122405b80d1019600041b685e3037e02ec16b835f059e0a144f4435f8002146450b89d5149a13ec2e48647109229fc70583ed12dd0b5e000836d0ade158c20884fb09f2287a167c4e101a2032c025804f00020b3c4e38a0714261724323836508f223c4654838c859f00041b685e3050b13ec23340bb837e138405b80cb01a615a42b78a1513ea274c53b80bb14f210cc02780c903fe356450041bf89c202dc06580d3009e00041b685e3001e27d44e98a7714f207fc1428a00817715bc0cb84aa816f269c05b89b5017606fc4db80cf059e267a0dfc501037d0b3e05d84e1134e013c1678503137d0b3e000836d1376268c2f189b903fe2694142c09308d907fe23b80f1030232d20dfcec9001d02ee0df80b7136a268c4d385e70a32146c1678489050a0efc1ce80bb133e03344d68667137d02ee02389a70bce15a42b885eb0a3a146c0cf819703fe02ec05e89b1061a) (ReplayFast.packedGroup 6 0x3b9a012c52b004a3c6a1c5c0e307863ce204bc3a706ca106404b838b0d821a2a3c2cbb507da2a923c1c13316091e060b38b108efb156c0d881ab01b201c210fc045043e01c23bcc17316311dde550817316211dd612585210e751dc605e8cc48edb3a8426a84d1099a23423b1c2831a9a15d239dcc370e751d863aa86751d9d1d7e30390928ebb0abc0f4475783762e7239dc90d064620d2395c603205d18f61f0863c860f19ac2eb4157856a055c18345998b3240a2394c173153d1c96112822b05a11bfe113822304b1094607182510dfb01f47a846dd81963bd21fbc5650ad60fdc03e8f3a84c703c413146d584420b32215c3bd08563daa051c07d01451b0e1bd8111004d1afe0ef8e808d770d346254695836606d4038406180ca0182346c6651921163e2c782351fb6079461e8fce8027004c68a4683802643ba33cc01312bd191e0098e9c8c7b004c4ca459f8026167a315c0130ebd183e0098c1c8a27004c28945f9802631522d9c0131ba5163600990568b17004c40a439780260e5a2bdc0131fa515de0098c508abb004c7d542e580260b921ecc01307b115360098fac8a8f004c395453980261b7229ac0131ecd14ce0098f6c8a63004c68d45238026344a274c01318b513160098e98897b004c67244a98026347a245c01319650f7e00983de8903004c65843d580260f52239c01318ed11460098c66804f004c0134071802601c2222c5a3201d10fe00983c91a1510465748189168900de1da8036816f084405b440f8be635c2206c60d20e1102e2c49036880b0ce44664107825a041a135c0dd04d5035e1d380d687f3032c84443f18c063682166c60305990b4e30182d2876f065c2c543ad8c2e3e6a1ccc6031f650e3e00983cd0452347a1c6c1951b91041e076810686fb062c09680ed08f6002476b403789ce00da14ac32305290dc65548bc307d22eda194c04700820c9e5e28ae708322efa17ac4e917890bb614d8f1085d303f47528d6e85a3180c16842d78aa61ca2167c0131e690a5618e83211051002634986e5016600241c442919e923bac234426b885603020f9c13109c619fa0e7c4250b0106fe1568eb0823f004c2d9861f0732151c49881f907be047c246410f8a0e03de0738e588177037471b4063834635a2030c4bb1c49017e098811a806f04d423b818b0926349438040139f4a004a01ac34d1935005643985491fe5004e00980150f760df418a87c8802b004c1be87c906421e642c480ba80270c741be8013006a00dc3d9805f0ffa160c00a853110061524698405f86fa202c176806100be0be400987b300c61ea42c4837d061e1f3c05dc2351ded018e009803504860a540e790d317ad017655a824b17b100ce0b38b6e8063180c62240158b0600d401b8c38802700cc00a805d071a17fc1be87fd039e180c00987790122017c018803500c20bd40df8aae80bb0054301803300ba017c03080630651005605d801480670df400a8d330f5202ec301831d0f31004e0098d230fb1004e00a8013021e00cc3eb85ff017712e40f940338c92017c02e8033006200d401b806100c616342628469081602ec21f84450fd603dc856410f802a348c2f9810f092e09ac39f8d331ab61e6c3ed857b0c6a0c9c25682910f7909ae3ea8013185a329462c87d2821f00cc01b84b908d10056135801505ae004c17087cb07e21ef41be87db064e34cc3cd401586fa005416b82e90a9615241b8810f059e004c1f882e110e50b3e301805f006600dc0318de1059d043e1748549002a0b5c2a58371076e017c02e8031006a00dc0308063021e34cc1c787990f8a37843b084a10f8202442488ac30a422ac21c7c2d7076e005417480130c0e152c2a4838f1bc20c9c3d2438f9b6e1d1436c85f3064e30bc3cf410f802a017c018803500c21f2469987a90ef20bd40df810e86e3005416b83b704d601740318457071e34cc1b8438f85ae0edc009860303e612b41c78db70e7e30b413c83f105c21f321c7c033006e1f9c2688ecb07590dc6009805f006a01841c783710f521f9c0e7844105ea06fc5ed4371802636dc39f8c2d04f20c9c1b8438f8f7e1f241afc2790d8636da174c3b700260b5c30380151a660e3c17482790f3a0df43f384af06be1c5430181cf0f7d0fc6156903085d3017c019803700c60df461f84ad07e20ba4301846d09420c962ae82f285d30df461f84ad07e20edc00a82d70be60ba419287a885d3004c3038db706be1d1422d86d91d461cec31582e90f810fc600a82d70026181c1db838f0be610141f883f90c991016009860306be37fc40143f987e214e46db87a9037e30943e443f190061e943e281cf0e290e3e1f8837d071e1ea21dbc01505ae17cc0098607006600dc1be87f907f230fc2568c970e8a1b641db8629091e11b43018f950f850ede00a82d707f21db402f8033006200d401b806100c60edc2508d3308da1e8430180910f860bd40e782e9155d0fe61be87f90fc210143a7867307f11016009859b0c0e3a521fcd0af0ed90fc62f98033006e1d443a786d90ce618a46c7848f095a11a21dbc5490a9637843f943ad986a31044b4438f8ea61d4438b86d90be600cc01b85f90c52123c236838d8c0617ec3e443719a661e7216bc26b0fb2004c0c982d708821f9421f801506fa202c2578d8f0e7e30b47fd8d030f25)) (q (ReplayFast.packedGroup 6 0x4bc59f4133843a04ca47ac94f05c225da3f3c87711ea229a323c5670515122e47e88ea85eb0bd449b403185fa00c20edc92517a100c64af890b0fce122c0b0816312be3ea401390210566191c0ed8fa11cfa00c40a18f8c92f70c8c43747e792be40ca0e4c7e7039124de5e48bcf09ce2f0a2a8c551172d0bd649b82f492df01b4614495f92be19b45e849698466009a4b3c0f920890d6e4b3835d06b62e324b3cb9d06c22e3a4afc66d12490bd617a8bca924b24945e9493789c613945e049318222044c01388bb1b0d24962718bcc921f0c54189889891ab23544b048d38b6e234a486c5650ad6174a47ec2e11195212e788884a8a830b542a08c5e91eb0b8445548d585c2266a44dc89b05c221ba469c5bf0ae907d614385a703f207d46b048cd879a0f242ea429f8ade1314255429d853a0a7c03848bb85420a8c038433d86660cf445a43f387e6174a452c01d20a5228619788788a870214255410d8a860432140c41b082e2b7a13bc277050215d2444c18515b900ce0198b1c818712ac17983e30185221e0bd81ba80ff3894050807f0955220e40d888d09aa220a201cdb10805104e0968412804b089401246798b4a31ca174c1a105d1162e67c867887b70f6c82a4301860236aa0f9c03b03e50e5e30f858a8677180c1cb409d86760272442c3312115069e30e8f0d034e123243fc225039521f65f48b4905b22f9a400ca9702ea2c123c2ca8f02ea2b22131c07704c51cb66568c590b550ece1d9877e8aa30d845d24529815a1544396437186e220043c241e383c614a2201ce2d04060abc166407d880601f2422cb6d168a06045e9483581ba35ba3ecd02b17a1183e3ec860e905706643d646578cae2c04611481582ee2c6a06ac0cf01aa2bba407cb4517a6062c57447638ec61c62405c0d101a62fba404c809029631fa404cc7f1ad60b4a403c1a51ab9200e1138d4490030fac1f38aa28fff14cc16947fd8566009a0e4cf1710560c8443b4133839207ea04fc12d02662d5a03ec07d013d1fe61ad8be88feb16c4062473584fe1cd23d6c7ad173503ee75980fa8fe72a740bc8b948fdb2a740b98b0c8fd705c40bc8a988fcf0c4c191875d863e23ea18bc86510aa0c5c41443d58eba31fa18cc29510760c64432437787aa0ddc3e24795904e055c3ca475d8eba0b2a3f2c2af05a100fe01f803b16750b26164901716111f8e18983231195002e34d800a83a30c7443b400b8d6e042c00580ed03a22cc23f0caa902da2da2130c5630ae209823efcaa502da2d92127c24f04ae15d23edc5630ae2097a3ecc01702c91f5e2c980a08fab15946da47d38ac241023e6c7cd152205e458b47cfa156229a3e6c17702e62aa23e5c34d035d18ce1df83a08c630f141c140fb828a03ea04bc00111e2271c50a8a13012e269a2ecc6310bb218ca294c5ff0a511f262d8828a8f8f159480147c586d6009a3e1c13f1e5d1ef65e28ae1083a2eea39dc03f007a00e4575420d841a2c140978b0e873f0e7c84d402d8f7a03540688aa4805700ac0168029152514865c78b97031a2cca21cc2d905ba2e0221ac439086a0f6c1cf42458a42091439d47c180761f0210dc045043601c2208c41117651f0601c8ace872b0e547c9420d826604b459a420b841a082a3dfc04500e11ef654e80d317211eee3dd80d3019e2a3a3ddcaa501962b823dccb6d15d205f45a247b7869e06ba3d9c3cd09411e0e09787828f5f2d5c5bb817d15f11eb61b08ba88777011c1dd80708f53088c16947a78c3e317a177c24905dd1e9609a812d167d1e8e0c2807702a11e860d18cce8f3f1c046f88e308f3b03640e0469788323c6434b80d68f37068c6e44799954e05b45b342c5833a372210bc603058a17b2106c20d042e2e02105cb8904162e9a3cacdbf004d1e4e6fc8855062220a2164c16902da2a4215fc79305920afa3c9cad51656062c5b5437d8752105c1be46579846106c20b8afe80bb355c02e403380662ad200ac2ad002a0b7e61b8876802b0ab416f886f002a21e430987670f26195c39f8c2d1d5233fc64e864d0526166c439886b0a6a112c6c28cdf10da136c40c4657855a0b7c43784bb055a21a443a82ad0afa1d9c15782b10be21e7431a437786ee009a16fc2ad055e1e4c00a887905be1d3c33987510db20ac43cf83211b1e20ac4388d790a9221d41bcc5f11d150b7e3098ea919fe340c14984cd10321e5443640158f360b7c1a78293055a0ac4157879910de1e8c3cf86570ece1e4c2f582a710ea17c400a83210e8a20ac68e8d8f0b1221a443883d51b3615d41bc87a085bf0ab43cd879910de0b7c43585eb0bd220641a881bb09a621d41758321174a20ac160829b0462412a3d1c5e919dd0b7e15682b1055e1e7c2d787670a6a1e4c2f582a710ea17c4190882b0e1e16241498575046e009c00a8745192e363c434901b10e10056175860d0d921b6416f8e8b03de07c400a47a1846e14ca3cfc7670f3b12b42ae4799855a1d9c15782b10f311e6e2f482748f3312e42ae4795a02621e43b384d110d617e62fc82f28f270ab419687930bd20cd419c829313c621e223ec59708f91e4e19682ad066e20623c8c7f5004d1e3e1618c708f1b3f840bc8fe68f132f440bc8aac8f0f0f5464f468b8a16141c167c14701ce0b3a295c49908d9004e020801281d70ed407543a78056) (ReplayFast.packedGroup 6 0x7c2bc80531d1226c4317815f05d90a4600f8eef05220aa6666862e852315e4029801f08ba1cdc24385e70c3e18bc37b9021046a073c49b401f8cce007c0ca819d0d2d06d60cc8e070609007e4a187070cce06d40d9857900a6007c2538f5f208e3c1422785a11eea2dd47a185d4803f0aa427b84fb090e175414f82910de211441e087110aa6007a154cf111e5a0aa469e8eda8e0f1c1c0af862e8e0f1bdc38386668ec3037c03f47078af218bc4a182351bea38f4185819d1c0d1a5e3178df50ded199e02987ac8b733ddc4d8454182d22db2295c3bd078612142f0852a87a70f4c5f7453f998a1f82217c06500fd0f4e5f68aef17d61a5c5b7429f8ace34ba148c5a51f16174a029c2f1052215e402983d30cce0654842893b07a61d8427e829e87a70f4c02987610af214fc1e98053052203846718e2487a712e43b0829f898219b2029c4a70af20a4402980e509fa0e046e286151c9601c408e8706810726e473d848880a7020c164876105220bb402185c10b720a7c070805285db310c0d582ed0351020e2bc8761052230cc62181ab0352117424385c10b720d4c1e9866b19e6179c041842f046a1bda1e9c2911866310c0d5876103520bb422e85cb0fbe1e640c982eb0a810bb61768f111e5a0f4c1a942ed85da3b6a47dca9702da2caa029c0531fa114fe17e88fa852314fc17e853f0ec215e461f84a5094e0a4447d9085032a41ac33648fb91f61f32148c3e319c6411c49e82910cd9250e31786f7128308d481c48fb98661ce4243890f0cda343c284844b11f50a4624b82910a1124f663a873900ca19b4712844f0a1124ee487846a8dfb038c37e484b853e423c2fc453f89821d8429f84a30e9a19b229fc4c10a7d1c1e2438707091114fe2bc853f0ec2212c619866d09fa0b22425c4ab0cda13d427c8487091224f44be47078c3e1c1a2a0c943153d14fe4a08ee30ec215e44b28201127612ac14f82f307c238e41fb884b081614fc2a0496589560f8c775897c92973f74587494382da2d824a0c4bb0ec2335c336493f82be0d4a49ec61f07821c1a49dcca7132d24d684f80268cff139c33f490f8bc212221cec0cf0836384a00fc01f07391fae55c87eb02de05ac54a47eb953605d458547e18462243c12e47bd8fd61f8223fc47f0bd9101e173840685030a043de47998f32262c273816d15550b6e5a18ba505b62e1a488c4e717251e963d2899d02622c12487cddd191a0a1a313cb930c4e2e6247dccf30c3e41ac1ce806d18e9212e76d90728def0a5437b47298e522c3a3b0c57919861994317c31b0c5d1cde619845d091119fe1da867e8e430664179467789fa129a2bcc31b0af200d433b471b85d62502203c2eb1279014e0708053080d1bd605581411912174a0b3cb2716ee059c55e46cd92de3de22bccc370af20c6c191894a8d07169c7e04579986e08b46918683063615e419189428af3057c1798323127615e449f4683863619de61b862f86260c8c49a4579896215e230ac055122115e63b08ca485c718cc17143958b5216bc1ee8575046612ac1ca857687a70f4c2d2823519721a0c82e40bd817a34422abcb25157605d4608453b96c22e8c0b58b0e897b16947888d4310950b8e68783a285530a6c2d38f04845b07e465786b48403057c25e8fb483f31ad46ad81f918b21ad20fcc6b503f219a48538e49189636042f0860506560c8c189895d12ae24844b588730b2e0e1c0f882eb0a76185438d87210e3e177415486f50cee1b3439b8935045a0b8c47d820112ca12ec2bc894e8403366c6bc8d7d0a92155c317820108ee2f822bcc54b0af218bc6ba84b920e907e635a890f097632b425c874d039215bc2b9856502ba169c14d8d4b0a2607e40d2828b038a3bfa487c32306a60c4c4b6895d12ae0ce426b896b05d62ffc701807f09722afc0bc8c1883f341bc0fc87c68d6b1ad401a89bb0d6a21bc3fb890e8f8f0a6c688906f0e1e3cb462f87c68d9717fc81f46158c3207c419a86cb0c29040e08881028d6b30dc35a49b3855a3ed235ac6b502be26ca35ac9bb0d69156e2ad8c9c93830d24172455b86560b960af855b05c919e62c38d4319b619e2448c4b51121239e26088e6937726ec62b89b3204926ee0af89b6937308ec82f49b7986e4092204c9a1081126d61a98bb2936740847ed890a9123348c44849b1963605cc55649af8b4e0a6c7dc49ad8bd239aa4d5c1f71cc91e065b18781154113162f384c493532c3c54f816716c12696252857303951de63bc8aaa934708f415981ca80ff348c03f44c58bd613144c249a18aca15ac2e6417f82fe2ec24cfc47708ea2cea321c64316c60634595499d8f4a2c5245ac603209d1f6e19a832d1169085e3ed821704b1078e05681e30775266e2f590e105a526667ea8d06926f24dc5e64995838e43024c5cb6b09ce2d924c3c6df05fe08fc081802692fb15942b585d082fb2bec5bc817d16b125de23483c31b4d0f1e1e3821e92eb09ac00f839a92bf1f4c7c1494d8ace15b42e8493797a6139c5e346438302061c59b424f84c6190c78a40a381c2093c051489b81da32d2448c94d05c225d235ac89b0325064635a819086e704c4448407d81c601f41b94891826e2cd2226cba1167e0b6c5c2417f96d605fc5a14449889211346414815902a2f42003c007112124960718e2491fb))))) (q (q (q (ReplayFast.packedGroup 6 0x33e11b89688013033c20c80088f0f04c40768e2e88f311e423b8c048f0705fc6bd80b88e271c4c4224775919a1e123b6c3391142214a21ac5a508691d8e3018fa2866716241994743865a248a39bc84718fd1c6e2428f630e861222306c60d1bcd1c6604283168877168c21d8fcc8b7316e4200471590a20c5414947139ade203a387cfef05111bf64dc851688a303746ac440d822e1032000c00108a11b4600086fc87e700041f9443b800210ea333c0010ccd1a56000869488ff000423f40538002014a1cac00107291a0600087c6814700040514653800222d2321c001211d01f6000807c8bdb000446945eb800233022f3c001208909de00082768bcb00047e845e380021d8a2dac0010f0d0946000825087ef00041fb41cf8002073a2c8c0011e8116060008d9884ab000412a457f80023a12045c0010115029e00080a68aeb00046704571800231ba2b7c0011edd15a60008dda8ac700047fc4541800231b2298c0010e1d14ae00086528a4700047d3451d80023da228dc0011d6514660008e328583000416045178002160226bc0011bc913160008e688867000473343f5800216d21ccc00107e90dfe00087188667000463c4317800215d2180c0010bd90aee0f88b8a8573159c2b685cc803704a4093801b00ca030214cc18d16690a5e0008300851b169c1bf428987c212aa0a5c14b0eed09862bf857d1059056e413815a84bf16246c58445216509361918fd684470c5442a41fd866e10320f9c5e50bd21cdc23641ed952e2cf41f48b3883672b8c5e5414b82961de20c1c817063a20920bfc64302fd052e0c787de826f22bc26b88ac817302e409b8187031e2b5209bc0b916d6060c57340b9976222245b140b7910a0ccc40c409989ba136c440409786463f7a049cad906c23f92046c2e70e3501fe82d8398809b0f2429540398a0239d2017c24d1329003e23b81f2800315bc252800100ae00bc02a804d001e00bc30a8000801f00bc00084fd001d00be00084b9005d003e14b8799008e01140218519001d00be3cc8047008a010c2f385191e9e401442488f10fdd003e42480b8800300bc00784b91dde130450f802f0b9601fc25c8ed91216287c25c802f00fe3b640078edf0cda00041b689ed011a15bc28b851d0536025c42084ab01261eec01c40978bce15a4331800f097215c42f582611bc61ad41858350811b01fc017800f097215a42b785e30b8e172448983c10866023476c84c5036502362f384850ad2196c14c86b50ed901fe22e800e805f1304017807f011a003c44b8680811b01fc00784b90ade15c42b1825f143e171422e84ab1db2146c47c407f93de003e007802f897214c2007c099001e04dc2a0807f0b2243844cd802f0572145c28c885f10c2218c414854b0a4500be2c8899b005d01fe0078541013204dc25685eb0a2e146403f8a2f18fe0ae4130885f10c2218c41488650a96088c38a407f89720264007808d026e179c2b785190a3a089c2e5866d04ea0a3425581fd0136052c6a2899b048601fc45d408d826e0aec14681ed145e1dd203fc3bf012d00be401828c801f026428b851d108217ac169800f1f021f842b885eb06161e4a007c0990a2e147442085eb05a612b42c882f105721b4404c85170a3a21042f582d300fe04dc14d82f1011a14642b8871300020db44f68243005e1f8450590a905121e0c1f2800f0fca287450180b70ce104de871828c813315c42b18137062e097c04c8680862f04dc2b485630ba201fe071807e826f15c42b1883f04be04dc2f5851d0a2e2424169854100020db42b785190bc60a342558e5f0a360ae418b483f8a2e146441f82250ab20f34146483fa1a2179c2b885eb0bc63c8c4c246d18a2e1464432886310be2184368829b107d148e5138223849626f20f6c0e90792148a04cc5eb0a2e147404c81ec826f164477685eb0a2e147448482d31d9902661118c7e807304dc000802f142e282c4e38a1d00720262460c7e3104a0c5440c45318bc614c23bac2610002145c54689bf0eea28a2340c2610002145c3404871913e0c54438422380020db42b1851d0446354a09bc137142d225e7708eec8edb1db454546b7844a0b32340ca03134e1dd450e4531898a06ea09bc1371415146e2b7851d0a36058c29840b78d6e1a0405b47e5807a00ec4f547e193fa05a44f0425384a63a4a17bc2f70f591f7e5648173151d1e6602d8059112d1e5671687e503f51e162d183728e2336542354707908e34d2209cdf108250fce2c383f30ae91a5e2c18c808d2b180c4d646678ada159c4b345b38296395c17b443988722e720f5c7d304b21f5464781ea8af30b9c17588c083cf160c0f3443988722cd22a0c9a702e62782230c78515c9114600e8017003608dc2d9443b8b12168c7e880e30c8910062a08b1a8723100475743738baa10ec2e942ed91ea25e2154c5d30baa16842ac422986e623f45d041b381ca06e20adc79502b6009a07dc6071d0e18b2029c46101f5007e17880531b06007a061d06116d9007e00f8043040218ba041c4bb208d007e154801f05da039404181b30af2014c27b84fb090e011c22883910d2a0a741148d2b1f16065c06144518af2020c83582ed0106421465642ed810615e40298291892e06d625c850a81070a4400f83811b8a03942bc862f137206d404142918522) (q (ReplayFast.packedGroup 6 0x524041817b00be01c47a288b701922ad45f7841b1c2639bc3488bf30d4e1c0471d405f806e003c5a48b6f01e205ec004804700aa2fb420e805f0d52046c7298be680bf1a4c3728f331e32035c55a8bef01662faa01bc00317e2002401b8bef00be2c7422e8bf309ca1ad202fc19715de00dc5f7841b01aa06645f4800317e205240078b49010605ec09680ed06fa2fb402383bf0b3e3d1455a8f330d221a7416c8be71e8e3b5201bc19917d2000c5f88149001e2d2404180e707921efc16e8bdc8007003c5a4817b001211dc0018b6f032e0664577805f0282051c58e8701006e1a943548bef0d0a1a4c03c8105156901e65f48b49010605ec004807301963ccc1fc82dd082a09945ee896f07ca02543ca801e80bf0024725861500062dbc0078b4908ee04c401d808300f204d40e08f0f0156032455a8bef005219fa001c00f169211dc0bd80eb17de003c5a480f100be1a9434d814d0012392c05580031c622c72075c47709ce03aa09ac199001e21f403c80090c9e2f64108820717ee2f7402282cf17de139c35a407983322fa40cb8aef001e2d2423b848f01062c74076803717de039c03c80710f7e1f1c5ee828704e61ec2097c2d70741046e0078b49025e05ec08d847b17e9042e0bd84df17da105c5fa408381062e6a059c009071616941c8408380123712001cb6f163a00240b5803300062fca03ccb1d074a0f241e183bd17e22fac5f6813506ca107423a83890dc61a6c084810b00eb0adc00f404b90ba1354433400f801204ec01e81c1001e2c740ca8b6f01de2fd406f80e70066012c5f7403d801206ea007c00f17ce0b143fc400f82764074004c4b9094e00f409580091692003c5cd403d807a2e6a028c043024a0084289403d897200245a4803d032a129a01ec03d17e200245a4884d1c7e2dba025c17b03362bbc06a80770836075c059403d809612e40048b49007a2c741c684a6809f0f2c10f403d891e12e4285803d09722fcc24780091692010c270868b17ee0ee402784711e0e2dbc07e81951acd013e25c8bf300122d244218b6f02d63e2407786990d5a3a9c0bd819b02a201dc577403d89722fcc01e8f8916de012c004800d1691012e25c9078807b123c25c850b17ce014455a84e10d421b1424a8bf70d3e1ae40048b490276037c027804b079614e410f8205044a2f745ec803d057a07547808dfb0a3e2fac12183fd1f1d013e5f38051156a00245a484b917e6138435086c50da61a64356804f092611c44218b6f02d603bc25c8bf309c22fd425b83e51e5a1e8c577405189c21a8436284950d3e1a240048b490096014402780cb09262e6c5778471033625d45fa847517d901465fb83cb09722fcc0ba800916922e6c29c800d044a2dbc5ec824b1de9012e2478d76801f065439e400d81fa06546ce4009973613840068bef001e2dbc078800909ee2fd45f8818108ee0ed465a4009801a141c0418b1d02822fcc0078b6f01e200345f784e117ea060403a8ab501be00245f683bf0b3e0144025847102de01e4796416f96de2bbc06a824f045a06da03cc3bf06d201e422f87d680a3037c5f7841508362bbc03c8f2d08663c4476d819f046226ac6458c4d0b25012e0c080f109be1c0c38286a70dce1a4c08d805100963c542218aef07ca3cb2004c18101e20ea420b847b09be1c0c38286a70dce002408d8aef00963d2c796408397e60034283812d001e2dbc078816b02121a8436986990d5a00345f784e102922fd40c08f03096e01d4131847108f60f941f38ab515de2fb46f78beb01be0eec29481e2801f00345f7872d15de07fc5f9800f163a04b4076816f01062ad2007c1ff001e2fac006845f0a0d07fe3968aef001e2fac0068bef09c213dc2318bf517e22c740c58477076a226a0b8c3eb02ea110c379810882df05d46f68f58801f2fd40068bef001e0ebc270872d15de03540c5841b0db5003e1f283e902e1003627080e70a0213ec5fa8bf117e604c423b800f17d60ec40b781ff163a2dbc2c88cb5001a0dbc1f283ed02e3411c55a400f97ea14045f8847709f62fcc27086f906ce003c58e8f0302de2dbc1dc86fb17ee2ad41fd842902ea15bc3c3817b031609ac577400f8df20d9c08b800f0bee0e6c30f8cf2801f2fd42808bf108ee04c427d8bf315de003c5b7817111d1003e37c80e702820eec1028367008e13ec5f9850117e22fd407c90850df62ad401480cb001e0ee45fb83fb0de20f1c214856f004e14cc4d246fb87fa411a37ccbf50a022fc423b813109f62fcc07384e117da0eac0b78b1d0b221cb45778cb50926107400690cf0df116460bd8e5882df11dc0768f0711361bec5b7818b02ea2bbc2c88ab480eb202c0b7807507d6387404a44e388ee1e1a1c8c0e307fa029a082c06d000604145f940039dd6000c1c880018b120002082c887027604142568b49091e2fd4271847712761ad446c447988f22d422e9c5a70a8e0a742e9464588aa1912129c359088a0a2a070c0e104a5183608c860c8fbf1314479441388261c023e3c0431a911eee2628128884317ec2bf434788421bbc1a34799897214223c9c87b063624e43c98323098225c23c9c72b064625c23a1c1991fb51c666c68719018d0a4e149871510a60b8442747158e86360c38a47438cca1c5220cc335083104de09b84db09ba240a20cc3390e85) (ReplayFast.packedGroup 6 0x36cc094812708d611a4011806d1b490d8e2658c4e85fb021c653409d85fa246c48f83d3123a182c1cd8923099a0d8c48a8c310e5e30b431b800901390d8e1e9891d05fa246c1cd8923099a247c24885fd124217c41b1439b85260c8c3fb892085fb0bf449183bd12420eec210839b003e0abc26082c487370ef449082fd124617ec30e84c107350eee17e871512450bf61e383bd12420f4c48e82fd095a247c13c87550cea3b3c1dd42fd877a0bf449043d3877a356c49043c792320ef46248920877f125c25d8c59195a12e404a81e302721cf21dec32305250eee2648916867b11840c7864082d32d8c0b48b10813b027419e43b397422e7c2738ba4876303742f142cf853e0b3c82843af999e074a050c5a71f6e0ab4301823b0b120ccc14d8f611f3a361c0508f2907530c043d3828a874f362c7d843a58ada159c06e837e830730dc0c1439b9f52129c25283010112005a0c1c8250642060c460881303ab348c12f410f821e3a2440e410f8fee209441185a308e23604410831505d620641908813066608d42a0852b04be206c61582f1180d012625c80490a16043c2354017802e075203cc01700f104b600b812c8067005c0194391802e174a12fc01704bd056e00b815a859f005c167438f802e212a1c6c0171269080600b82008717005c4c34389802e11221bec017126100c600b8030853b005c14e4377802e22ea1b7c0170ffd0da600b87c486cb005c1bb4347802e16d21a2c0170f210cee00b86c28653005c21f411f802e047a183c017071d0b9e00b868685c3005c31e42d9802e18aa162c0170a250af600b90b28513005c2fc4287802e0cea13bc0170af509ce00b857684cb005c2ae4263802e0f62127c0170a99088e00b85468423005c29a4207802e14ca0dec0171e1d06ce00b84e88297005c25440a1802e0f7a038c0170901009e00b802680b3005c03840579f22150202acba505b22d0a023c6030afd01161f1831680872e5c4888b90808316e440a4019937600da00bc0170646081a00bc0410086016400b861500321e5c0228fc719f2088c0d940458032010c00b86150082016412787968033005c02c80191022010430a804303523efc49f834904c9006602c80170c2a011402080430b521edc7e387c70422088c5c24017808e015c02c8019002e0104021805502ca0afc3cb405580ae138402c820703f21b1c139404780b2011c020805480af016402380410142015669c87e900aa081c02b81b709c2011c0208043045a121c45b85030cad028602c804102961e5c70787e90142016426e84d910221b1c3f840a180b2081c02a801700820ca4573844f015e02843ee87b51556098c04887aa8297057c02c80410086052c0d487968297010402182be80b3006402c80170296059462b414b8982081c395801e80b7168c18b4059840e01040218059003e0c1c30a815f035101662fe805700aa016402d81bd02963b8c87284c319a9052e0de80570032045402a81b7008a010c02c82f9029615e421c414b840e01040a541bd80b2015c17c8019040e045402a81b70082010c22281bd057e15e44a541bd8b0a0c0c18b84a3037909ce40882658fa20b84406426384620a6c2d38d4a84b709dc1ac42238ff61fc4248880c84231ed40f88804840f081c61b877a840f081c108863b0082010c30a82230eb2093e336880e8447084430a80410086093c0d44211840e0ecc108831d0eca057c7ed8222849f0c540af87668423011c0208d390ed2081c3bf80450eb21374108834517620d6425d840b04470c843ad421180ae01540db420780aa015c10881b70eb2081c33480410086203a108c2070cd2312c1a68210840f081c02b80550382010402187cb04230c543b3420799f21dac02b805503821dbc2d48773008e01043ac84cf19321da41c38bbe83ff066472e41e79baa0c5446441e39c9e11ac23484850bfe02b20ebc6170b31075608087fd02c902f609a834f017905d63fb803502de1fdc01a85af0cb617a4632813502ea08b427080d50b12075463f86f518a505d63fb80351c9216bc330865b0bd204d469182eb06560a4c06a840302ea0aac0ea8c2710e20eb418a88a283ab162475c8e090ec6079478e85cf07ba09520bac86910e607c45ef8eb90ec607340f2852510e105be3e78323062625aa0b5c2eb05ce02a209ac7f7026905463328c64826312440984135806a0722098cd6d1a3901e603c8d9a825b180c29983008237005426b410b887a01043e2410589f213f427a879881e30a241d140d5850a0352075c5a30a810356067862f10ed033e317831d0445032e26e859b015e0d1a064c2331ec2169c70d80b38b120a6c83381c504b502a66688c3712910256243890f20da119a041c4cf19d901e61bd80ce80bf1874262403d8fbe120c6d94037806e30dc47240378646207a019c5ff004e0dec0f340138d6a207a007c24902e60e9a001cb9b007a2e6c0018bf48013007c1494003801e2d24041817b00062fc40a4800915de010406c80130b3e01c45f78bed078a11ec5f58f2b0dae1b0438186ab02161c0471d8bf2801300dc5b7800317e205240078b490106002402f847b17da011c1df859f1e8a032407386b517de13942658bf3049e1174019405f815200dc0018bf102f6017c1e483c5077e0f4a02fc00f169200dc5b7800317e2))) (q (ReplayFast.packedGroup 6 0xf7e11180ab07bd0f9e0748e92879b072418c83f1055a060c07b8dc907ce0f346428fb7074a10421f3c30b0f7208ec1d243cd83920c641f88dc901ee060c3d6809b101d037e06f85e4878f0c6c1918946878b0af477787888723348c41d84af10590a761268182843f19a42b9856507220a7403390650182087c3e4439f8972125c04a8dc903c50e1628d870f02590b8e00f804a80eb104c03a879e852f0fa400f8b231ea606f46018942852b0f1c0c6818f030e2b3213cc1bb16463ea425d8da6849f158432341eb904e07aa0fec7611281075e4078182837324dc15e40699ade357441a8069073d058e72182ca82c3161c1e283cd0811033e41388a481972eb45d58bb0819306e45a540a98972144202bc4b90a19012e0648c3f01960af405480cf0be2015c4338607095a012c42d8491099a054638484ec80970324192886101960af406780a907ba015c43384bf10ae36dc39f8c2d1a02012c0c1874b086d033e4328c490191032e62c80c98152033c065885710b2015c43382bd09a209e43aa86750882032442d849109e10326064886510b2032c42b805710ce033c15e84c104f21d5433a844109a207f424784f0819f03246ad88648197032466b88648193348c05488570192216c02b886710b2166c30385f106be0af4065873f185a40ec0c1855b086d032e42b857d0c6a125c25681fc8193216406482bd1a46215c1b180a88193348c02b886710b2215c2be80a9194a1d3c33985f1192e1d4c38b84b9019e0a542538ccd02c6162411a8eff039a0b8c0c1885910ae0f4402b886701923e5c149885f01960f9c29340578152054433482bd0cca219402b885b03ae216426585f10922313c0b041d782a2199443282950a56075c0a841758e4e186c0ba415182a2015c42d86bb1c92360442a829310c205d4117885882a302a40c1805710b6046417582f102a2216426c8c1282a3015c1798ccf16ad015e74480570cd20af202bc15110b2093c0c1866510ca02a402b8857095e428c6db40578b46367c02b80d4849f00d40ebc855062a1994432415182a20586691885682a305440b080cf10c905861928861187e0bcc6328f370b5e1874756824f1bfa0a5c0b0863f052604142f78ce710ca0af41c28d1d0dd2075a1f5c6691e090fa600f8d5b037505f6463817c832f065c0dd4395818a16941bf40b38b4e02ca08bc11708f102de32480b687170e5409a40cf8c76033a04bc01f012d0df60d09098860f16241be425186060e2a03ec25100f906ce18381b30a0d017e090805f024d025624b8094824b19b413a861d0249087e1e6821e833703640cd90c887cb138411643df8b921eb21ecc53d1d790f4e0a0805884fb09f47bf41b997fe062c578417d806e06e40be81bb017105f601b817d057a10cc3c08daf19b204ec7a68d9c837306ec0bf417d9b9205fc0dc80d902fa0f1e1e3818503022b4a1e3cad703162cba1ddc0650f05031e60d8b03100e150c06342bd877621bc15e83211066407c009817b03a90eee18a82bc8677180c81f81df06750e6e26e84d911290b8e3a6807119590af661b8898800f001c449831510d908264f1834f1a46186c34040078b0a001c346889482b7148c15e415782ae056a0fec0951866078a0f3c589093e127427f83770ba1074e14d8231207904a63dd8db31b92393a087c2b5060103c67f68c02810704a41cd83c712ba0eec0f3810f01060b8c24880f112ae02f446581bb03a636cc5e540f1810608241cd8129078e25740f382e309220eec22080f103fa21cc7fa88ca84130e6c0f38129041107f617584910c320464278870d0d921b640fe85dd0c590f1e1dd81290736043c04185b120260b8c17583e5037621dc5d28e0305e2029c2c580470f1e1de21ddc39b03ce04a41dd895d2026232c269895707ba14c43ae88768777133c26588cb017a255a1cdc66501050b8e332896a841312c443b411b823621520f3c10f025230dc4b04129821e25ec31d812907ba14c40e44129895e079c6db87490cea04a427782e283cf18ec0b741298252404c4648db70e8a1b2436c9013119217c430e82750656375418e848f117a135c24482a7081904a6094820903ce2312104c12912b636dc3a48675095e13bc4a883dd0a6223da0f3c12912b636dc3a286d90be23a2c2a482eb0e8e1bac257857d069e02f435e895110e611041f78d6306da1b2c4ac4129864604a425781e710d602f40c184cf0e8221d20f3c12906c621d2094c97b021f19a4041ce49010503c6220841f0dda13aa041c08301e204a46c182eb11960464238810f1be608247ec81e716a90826175847112c236bc6d484911b46303a087c8cb023211c40878961036a36cc08c8b4303cf136462c8956821f11c42488bcd1b662d12078c10f010704a4041895508e216c4724865b1192186c08c84d904122d746108ccf01e1020e23880bd05e631644648ccf0106064a087c10f03ce3164171c32310d5079e09484711c92079c4a9803705e6046466781bb1689079e72485f1025212442578db70e8a1d2436c867509da133c0f3410f8252043c20a84710b62196c30d8873070e30841d086331ca23824399410f82520d8c20a84d91c92360432f803710e617841c3812908e212e408782e3096a307a1b1c5f109220d8a094c65d0252360c4ae41299a420c8c43640238246) (q (ReplayFast.packedGroup 6 0x8e6e481e30045022e1aa868280df12b425884b319c60bb2031c1931122235202eccc716f1014e34a873680770a243b886428073087c1a840259632139c58a4013859a08ac3b1400f800a0ab400785d5002600e4035805302260b4c01d84691a46009201dc005002600e400782ad02260b4c2ea8603007616847a1846c807700e40098005001e0a7c156811300d6014c18583f31f7600ea029c2ad000a0a7c18585d5121a163c2c48fb9214a1f4c6c385a11e8601ec2ac8e1507820da201cc2ad000a003c2ea82f700de019c01c872480270ab4002800f0baa233400981450072019c721800f0f5900e602c82e70d6d004e1568005001e17543928038801f004c007845d0026003c0a285d7000a01740298e4109320ddc485405380ba014c009800f028a001414784a102c2389472083c480bb00142864053801e004c156800506161b7c2b9823f057214340a286030f6611fc10c400f800a02a40098053135e362c7ed82a31d821e6c0af8937001d014e00280a90bae24dc4854013855a31fc11380131fb60c2c11d8fea80270ab463f82270026362c7db8fea807702a44d881b88027001401d80a9055a31fc031809b126e003c01d8005126e02a415682d302f63f2c00980e1136100ee1568227055a00e67218c7e801f203c01b4005855a00e405a80050142003c074822701761bf4185808b0972024a007c0a10162001405a805300720ab430187ad00ba4144642830b001e0b1c7cf852f0076000c5ea8b7d048a2ee201dc143078600ec225845508a211cc129403b88c600c2007c7ad1d4e0adc16987a5018200c40018f7717aa2f3458d8b45155a08541dc803b01a2003a060d0510896114422283590b9e416434b828a80bb001405087ad016202d402980390b7a037402e82c7036a1eb415682b70062000c0208b1b15d23a9c5a281070d3e1a240608aad1eee3642060c0cd05dd017605885bd01ba001405087ad04560f2c05a8053055a0b4c7cf812305ce0e24071880f17a6017409b811c81430284058c005055a0fb405d9051079602c407382cf11c6030416640b187da02ec0029051079608f411a80b500a60ab430187ad1c060b9c11582d303d2410c31083008127142c0184005826616fc2e285cb016a014c01c813907e2080409180dd0aa2024c0ab81bf04521f046438ba1166a282456d8a0d174e0ee423b80cd0f16237447086a30cfa1894311800501ea03cc34885df128a02c20dfc03900a6172c2e28133027208041f881230b7e03742a88093171a055e1b08b931666189c72d40dd9a9a03742ba8394827300e409c84f9089e17143018fa908d6119c16383d8827316fc05a821c82670ab4097c50501ce02ac7298c7e823b017445940c1844a0f4a05ac2ad1abe348c30188e700a6146c01a825f00fe030408e8655016a20d4407829c823b0304691803504be0ab46af8053190a02ec1d2807f0c06239c14e852106ba38d456e40c1806a028615680a0816b0ab465140a181ee238a029c2ad0c0615fc06089b3014200e415680b50616014c39e8eb1025d028605a8517055a0c2c6428053007211141ac873d062e075c12781f701421d8a060c2ad016a0c2c64280390bda03040d18487037e1092060c0b50b7e172c2db82ad0616321402983b10182088c0fb90ea818316fc2f68603199619b205ac9b304760d642b9874d00a626cc05a8dc10e7a08ec1d282350ace3a3c14e866d082102ee15680e9044e26e2029c2ad0c0601ac03280c1026608fc11d85950c3e014c08e80bb06061d8c4dc90511e8604e40a1814704a20f6c7b881a8827308d41ef40bb823a0ab430185950c3e08ec11a806502ae04e41f882cd02820f9c05d4139823a187c032806b0c06051c7068fe9017741447a183db204d014e09980c10176050c0a3813d04760e9402940bb826608ec156823501820fc41668141017504ce156830b02be41a4156830b018201ac01c85a71f961d8c0508133048e04e40e742478266169c63f813d039f075c14581cf090d075e040826b090d04ce2d38cbd0b5a11442e4828a81430ab41858c850c0609ec0e28c5f2086187c0f48519014103060328039055a180c2db85cb0b8a16fc0eb8143027a0b4c1238133061617b42b783291f9603041d443299c5a370c0974133827a01ac11a823d047604cc6a98dc3200d091e2df844b043b3a3c33641d782260fc2097c425090d022e251803080730ab401c880880a701040eb403981160f241568603028a0ca402980590446038c123845f022211fc2bf8941025e00e4185412f8ae608fc11e836880a70ab40a283290c06014c2b38573047e08f409782198222117c1b4412f879211fc250844b09fe04ba029c053055a051422e808b0792180c642830b1ce6402441a82191a4615fc49284a109fe1e240eb4219811641a4029c2ad03ee0514194808b0b4e08ec6af828b1b2235340298531007107de10e8219059900e601c845d0c06125c606902f0cda1e2448583cd17a20b1c02e839080a7169c22e814507921284029844b1f521884798855303ee1512194c2270651022e0af808a81770f9c3d6408b916e3f2c156830b0dbe15cc11f88090116044422f86af06d202ec0d44227844e1b521f6c2ad19910fa60da89370d690f7e15682cd06920f9c415830b055a0b341f383f120a208941ef81410f59) (ReplayFast.packedGroup 6 0x33443a84910c0e0b7c2f884af02a1034608f888503050336691810c818b3ffc14940b586a20152054c6030079029e01b8dd8812b0ac4157820706ce0d9202bc6ff03d500de04686590032015c2278455014e0d341a58669006e06d4279861d1b6603f43e681450fb2003c63a4057803219a402b8037811a0d341a58659003219a401b861b0c3a17a46f98f53164603146d18095076e02d41b9843501ca0e8472c86570152238c20340b5811a186c00c86690cb20d347a98b23012a368c30e8df3006e112c05a83a102d602a2062c08d069a0d2c32c80190cd2186c2f480c509f6129a062cf5316460dcc078823506150256280814b06e5023600c80558cd2312a00cc055032600dc30e82bd0d6a006408c81bb05d60cdc1198ea7168a195459b405580aa0c8c01b861d006a06ec0c1808d099e0b6432a8bd28123211c3e1846a811b06ec1d7818280ab00dc30d861d00aa133c26580350376060c0ca81b905d6124429580cd0cf212f408b8091153e16cc5534055806e18740468655006a06ec5d8809509222f2c2d98db300a9025619b8194811b312c1a68cd2806f0314046861d0342241435a80370326025417583370caa362c1788756812b031404681930c3a0bac0d089050c36262401b8337074e19641a5892703e20ccc0e18bdf05e2380c630800e811b19a4678861d01a21874334808d069a025432c861b0342041c2c48719066630ac0e181c9079e048c15081be83932bb45f18be50392107446882eb03162f7c7538b46837f06fc0f8898f11b60bac0578af905e2368c00741bf83e225fa091c6690c361874302800307d641643c98549037e09bc136826713be276c11181f10245088e2be855f0e3a1b646828379131d06fe5208aed17c62f9451e826904e210740df897f0afa1c8a0e1d04918ba419204ac61d0c3619a40468659069a068408385890c8a0dfc04a4107820e0c8c418408d8cd2068430e85e9047e091411181c3011a23bc4578d7f12050236334861d1b160bc40468c00848b19a435d423f8cd23c9a111c337066a22e20e4c8dd125202bc4c041c38446357418641a18c3a0c7c190816081a30ef40e140c589c2186c30e80d10342048c175823f006a072419b81bb0466382412281070b1e362c0628f1d0caa152c5ea42458c3a034418f8160847f1874068823f003e058211fc2f10c3a03440d082eb09c208fc0e440d18c3a0344122831d05c622fa122c4e102f60344178861d011a08fe19b81bb04672ea432a8b9c81a3138430d861d0bd2357c20183230466362c06886550526223c0dd82ba84670c8c190861d106104de69181cb026e22a48318879195e0c74025825f064220f2115c5a70b1208ac18e81368457056c02541038562040a07dc48f01f50846334865a834f187409a80010bd60bcc79b823302b2068c1c6410d821a0c8c434412d8c3a135c09682110726069c21e42278e86362a112c18b15b9088e11d8d8c80df01bc15e419186460c4c0c840a38ace15b4051894c844330dc1c8421f986e0c6210ecc370539086e61b8942824b30dc0924219986e0f1a10acc370509035661b80d483ef30dc3f3416f986e05ba0facc370499025e61b809683d330dc46041e3986e1bda0eccc370915074661b890a839f30dc3f141cb986e19b20e4cc3711bd070e61b892a837f30dc4c141b9986e235a0d9cc37114d068661b8992832b30dc4754191986e25720becc371075058661b889282af30dc4514143986e222a09ccc3711d904de61b88aa826730dc4b94123986e264208ecc371185045e61b88ce821b30dc4a74109986e2402083cc37120d033661b88b0818b30dc4c6407f986e227a02fc0b902fe05ec06680c50c0601fc02f861d1e6e01943fa8662818b02e40bd8433018a03346e0817f1b920b244428bb0818b0bcc06280b902f610cc0bf8dc9059209dc04c802300de05f204cc09907362232062c0b902f610cc0bf8dc9059203141848fd51b763cdc6c640c5817205ec08481070b620eec06241078cc2198c334861d020d04267938f370cd2041e00384cf0579033605c817b086605fc6e482c9186e012c14283191bea0742037c17b0199018e61b806f00c503f6389818280e701cc12c40f5857e02e432a865281e7064432840e9986e0722071cc37003e012c14281d081c303bc69b810881a30d346c940cd89a6220a060c04f0bce12aa04ac44b1a56423469c40898a1a141c48689a1029206ca039c2270ec5013e28c84aa804701cc1df84b9058a008c253804f032a0a42027c45308aa12942b585730aca3ea461f80cd0936088c02780890bd20b5c7b1848c809f15ac2b9808920ca013c43f40898b92086c110810d0bd2072a011c07309f213fc2828c3f1f52030404484bb0045022603984f9094e13fc2828c3f1f5203040d181a1199a03f4132874d011219ac2e5858d03ea03542b98207050e076420181ca80e701cc0828c3f092e1e64070809480e732ec26383bf195a06642878e630976411c0af80e301a205ec2708471216e0ce460d8c1515fa2b04069841b00e6389a071c3bf032a32b2070c00d0ced03460e184f7206903367d48c3f1c46121c7b185068183388c2438f630f3102ee0068e3f03690276041809c8163140c13c40a9822e2d445aa84751699028656d8185174901866e4873d00c21f32049c3991249)))) (q (q (ReplayFast.packedGroup 6 0x960128b12807f00fc0d585a31b3e198c42385e900ba04f470182f11c121ea402c405d8b46198c2f4803f0356367c4238cdd18fe038a01fc05f0c92005400c40298c3a395a002cdc9086624cc0028029000605fc06d8999039d00a6002802901b609fc2a180be805310cc002827701d21f542554005807e10cc04080f902ca128c014883504d6118c11d836b002e0c1404d8005043500a604080f902ca00fc22e8933005210cc032809d019602bc4a081f5043606347db805c815f117449b808101f2128c0b28cfd1efe17042c0409d8972020407c8165013a3dfc7db8218813b020407c84b9015e0592032c08101f2059404e80bf00ca31d428d803706b102d65558aa509ce2a9a04ec9330866026c04080f902ca250401f845d0972029c0e8807f126d023e1b083b2807f24cc21987bd1f52020407c802702ca033c04d8941007e023c22f8d2306e20c7c00a8108811f142417a81d0807f24cc21987bd010203e47d4802702ca08f43c48d4d0bd900a64998dc908662a5c2198dc911f6020407c8165168605e45a0845d094612e459f802918e2193c3c783851662348c2318037049600fc59e81ed09ce23fc6c9808b8136250201fc08102ca20d4228826b085a3edc0858e11134500a66e4843311f605e45a0845d167e020407c84a3005205945a18229011620d4228826b08c6075c11d8563082a00fc59d899f16720ffc1d5879301ae0fd404786e1013a19ba045c1791682117459f84b916862cf42738d2308c607b404540af9282074204ec43311f6321c13e820a80bb3be402e8d0701b6000a02ecef9013a017c3ed805d0305027677c8f7f000502365fd83b517f10046008855912bd022e00a813280af00540be4003800600041ad82f10116015c4138fb7055a24b41ae8b3305ba2dfa00cc0190271022e001835b027a022c17c86ff043d022e1ad813d000200146428e831299000e02b835b06ba000c5af87f30fda1e3c327810508ca09640e5808b0601015e5c78aa10492023400a835b013a05f402b8000813b2e3c5508249011a00540be8d8b000102365d98aa106b61ddc5d7816d08ca2d8c3c7864f0602096403f808b811a03a2024c6690091006604581e90032146c08e831b0305022e02781e880ff04140e5405389c2008c116404f806e429a018c13b00a500560278031063a0c8c02590a1062a00546c98589088a056a018c323063a013c025832100fe022c0e880af199a060c0dd80311062088404e403183a20c84191883d0c2200c424782211b2d02be04581d106420c8c027831d009601fc41e84ad0a36181404e8323064220c426688390be21c24385409d86460c846918261009e0c740258315002a01fc41e86031b9e0ce441b8cbf1071022e25c832306420c74027804b00fe20f46668183067e008c418883d199a060c26d84a7029a3164417859b023203ca03fc0370a35013e1918000807707e400040119af2366c0f28e790aaa0dec11b830706dd001e2c480e8800302740278669007600040a180110046001c6c08157070e01fc724822f052501fe00381830e1e13641d18c20809f004410a80e9007602740d98011009e001c045861d0c060c042c582a702020abc17082eb0b12168c02d85310ade01e4149839700fe0eb40ab404f857a03a401d8001028602740d980110922182c265804f02ae02bc03f85f3016a15247f981ef05560cb417583431fe102d601d81b3057a02bc03f85f30922182c31480e9000202740a184cb009e055c30d80110e621b3c170853105260d0425540af807606cc000814301d21244265804f02ae153c6bc404f8c16103c03f8d790a92145423e871f0bb64042000c03b00220004188817c8003027401d81b3002202bc0c18175017a162419682eb052600041c585eb009e055c634865503e22e0a027c2ab042a180c05e82930b120e2c1ee85eb02ae013c1d6807900fd000601d81b300220274057818302ea19a415e82eb065a00042d78fc9061e012c09680071c9a12443908bfa815f02bc11885ea815f0044198817b013a00ec0d980b5057a06ec1a882eb1e6e2e7400385b309222eb204ec03b03ed022e195832f0189020e334813680770c54008c0110076316415e401181d2022c43c808310d20b7c4358875002217c401d82bd0b1202740118007209a12b483b82c4813b0c74025408b80220b7c43a85f100760af43348d8102ea21cc07480e310d6165c30482eb1d12001c1c385370a92152c7fe4083807612ec15e401180760af462c818310ea020c43c860710d640ec3a786730ea61bbc26e859b05be17c401d82bd002212ec43483d1192e12b41cf8007016e03a42c4808b05260d5c0578423070e21cc2d087190252258a041c86b030600ec15e80550cd21b1c691832b000e21a426c809d010602bc063403b90ea00ec06882df1a4604c4434403b807621e40668007034e00ec43c80cd213a3cdc041810d088e14741418d4081a30b7c2f88874819b21d4435803b10f2004416f85f11a4621a42be8db7095e0d8c3a38745000e1bac36c861d125e0db46ea811b091e15fc15b81f308cd00ee16f8875007621ac691835f10d100ee43a82df0c92348c4348db70e7e30b406684d5099a060c003832510e61934195876d07ba337c1c785c30075033643a86070c9237ac3258d010b3a21cc14980d1000e) (q (ReplayFast.packedGroup 6 0x11b425f84ab02c6380c71286ff01d1002e17084ab0b460b8400583170b12146c074400b8c060c0401e80ad0016013c301830105620abc043802706ea159c01e82e10a36168c10885e704ea12944f181a50d6a06640d1846308b2080c2448001004a3ddc05140259efa009422b8e03089a0b6c4cf8190804b00940b980b48017180c180803d015a013c15882af010e009c1ba856705c2146c15b85a3042218e40268241048633bc2e385c51e863c742ac806700d608140e085e50bce09d42528217005a069435a81a308b20834015873b004a2ef40058670809b180c18082b10a36168c026404f8ace180c18082b1055e146c2d18f93009b278c2f3403d812a0bf4075401b817e006c25582e507c60f8406a8103004e01340368147028200f2026c01b03621e7405f40478012017a010ccad003712ac02381bb00420f7400c804d04ee006c06a80b901ea0d52026c1bb07ba15ac2b28019017e0afc21987350e3209dc6ef80e8808f011c253858b037601fc010c021009a09dc05480d4809b211400c4021803221140108937057a3724200402187ba3534010404784ee035201ec3e30c06081c16886bf08d900861eb801912de318c15f812107ae25bc00c8c63057e01640938dc9009a115c03384a7004203fc01e804f0b8a01fc30e80470e36035469480a703f501662b285730ad61b441eb896f18c63724164404f80320f5c4b78c63057e15ac0938ceb00de2f4a025c09701362cda01ac34f0a7d002601a800905c900d600480cb05e205ac05782350032012c027843300b200d40dd80d909c201540db812b029201845a58b1f156e06040768589018a2dc406e807f0b562fe40468bfd082a0172030c16b05e2006401a81bb0866061c0c68b2d076e16ac2b48b570a0a074c8378681051a153c16a4059846a02bc065816b05e200240278019033601640c38b61199e0ba4053802300ed016611a80af019605ac1788009009e066c5ce404f8032013c02c8b9d031e2b6a02cc00d21063672027c0c9031e0634568404b803230cc01a908512660a5201ac2991739002606582f102d6013c6198009003200d4499808b1fc500d600480190196013c61982f102d602bc7f281bb210a050414b804b0142020c3d740098196013c11a80090332050408a82b50615002602c8349001200d4065801f009e30cc19582f102d606a403b873900fa06d202cc3490012032c00f803505c60cac178816b033e01dc5d480830c263aa4049875106661b64038879903ce15243af80d6809f0cac02c804f069201840cf8009006a032c178816b00ea01de0e58ba880eb01f45d44071810a109c7b84061809e0d240048059015e01c4065832b05e205ac17d806100ee02045b080cb05e205ac5d480af02f6032c02582f102d608d417d82430b12024c0a986b30d261a2403a86dd173e1b4454f408181960bc40b58ada80ef05ec0ce808100ee2b2c57c8ad10a06138c5794081965a2c2c5bb850309c62dca03bc0770a06141404080750d1e19ec0a9408198122c842718b4e80ef01dc5938b5701de053c35886b30d4e1a4c380807508e211dc6058f25181d018601a817b05f6072c5bb8b2715f201dc5d4819d013e0382027c07101960bc40b58019009e06ec0408060809f00640658059009602bc02783590456028626d802301a5020606582f102d608d40dd8ba9039611142c4805b014e0f7438c407180e20694045407180b20804038407d806a032c025816b01061674049807d0b960202049c0830b3a16dc040c0d70f3217d407d40718126013c1ac8081088a01c2049c01901960bc40b58235057a06ec7f28e3f0766024c4a085cb1751016606582f102d6007c00c8059037602840458729019e3f92050c019135210cc030c0a116c10166065801f00320bc40b58061020a02ec5d4816700b210cc3d740bb8032032c178816b015e022c05d8af903162d5a030c0cb003e0064178816b015e0344066818b017a0164030853a81a3032c00f82f102d610cc04587ea819b2bd40bb8aca817b2d4c0bb8b06815f036c06580af003e00640b582f1019a06ec14b814102762c945aa80d115ee06245ff817702e6304455d810507ee095c05e825a81a303440dd40db83fa0332068c4330aae041460940cf885e1cf2057c0cb02d60bc460980d1019e013c05740d1819e008c065804b0032033c068808301ae0ce430986370ea21b2430680d281af0c740d940d3863a0582067c0cf01a200d40e540d181960bc40b58c12819f06ec066c0cb05e205ac5d24015802a050a045c433011502be03f8ccc80fb08d481c80cd00fa0c24057904706b501f611a90391f3e162403e8f830a9207340e5807103ba07140fe8799091e033c2198252819f0cac065801f069200240b581370c263aa43a987510e2e1b642ec81b31f5e2272038c27700e20cca066c2f1019742840ea40c78b120aa2062c589072a03744d740bf82fe06ac00c40bd806e33ba05bcd3f0c8202dc0c6837d10022d0205bc33d1a7d024e0498f771f79025e04d818f159d016609d8296803300546918019012e060a00cc01900b20872059c5a30a620ccc858400993660022057c8271b260ad41a3409d867614f204dc18d0449020611c80b28033076400c4075830a0e72032c17b00e9017e0f1821e80bb034c0b84059a142097a01ec45b0079) (ReplayFast.packedGroup 5 0x159421d80271c9637143668c890f09009e1f480710e0e06a2009c00300161954008861d000e1ad4009803701aa05d41a78d230c361e84251815d033205641f48027005a100c015402d8bc2172476e85170b8614b40178e7c8057168c01583cb20b203a2015c0d507420d147d080e8804f0f0c22b80671c063952009c4a70332076a008c00b000600dc2f085a30022004c25384a508d6159407c85e680270d4401084a30a6203a2008c0070016000c32a861d006e17a42d98013028a0042009c7b3041e2684252845d002331fc06a40078016000c32a80370b4632b425c8d0918b21d342b7808908a6001c24f80390016187401b83e50001001e25c8cad0a16066402440038006002c30e80270bd2008402a803f1c9637147e488e30062044c3be4003801600dc30d85a3002612fc251800301d21624340856f0059000e625802700aa002c30e85e902b2000c0928847027a31fa001c00b0bd200dc30d8027002612fc251802b0022056402a815d035e3cb401e82d3000e016c0178002807b3cb430d80370bd2168c231800700b600f40398134807b00bc0e38369085603a42e881e118f9004602a8c4b1c96411c6e2812f11c63bbc00880e8805b00dc30e80550c3600646aa8fef037601a4019402b8026128c0058037004e17a42c1805b0056199c0164033809616ea016c60101d100ae00984a30b06016c013815900f204d2009c02700aa002c30e80370bd217842d18fa90056160c691802d04e6077c009852e805b000400c85e701f211ac388828f0bca02da015cfa91a46009c00585e1005611ac088846700aa00dc1c18ebd1c960bd435a860e8057002c2f0861d012230fc01b802700aa168c726828f1a4612947d485650c62084c08885e7204e08240744027801600dc06a400b8b46198c00585ff0602160c2d1802701aa0b8415782b100b601e4015824113c60302015c00b0b06168c01380d505c2016c2ff8301010e098a013c5ff0602160c28d8009021e0acc17f80450065002e0058025808e0352005c2e109560b8400585a30cc612940ff8cee8017180c18082b10a36168c0058d23004a009c00385e6804f180c18082af0b46198c0aa851b086203a40338e25042d009628d800b0b460b8430183010562009433184a50422117467780270d6a03a401585cb07660bac0b7402b842e3ddc0478042804f168c2f390950cce0d442e087c880170094005860305c2146c2d1821108de11b425f8001004e0a3c72b8e2507aa0b2c394825506c21fb2013c5a30a360b84301800b08da198c804802501d211c4059816f05d62c3c0328b34804b002c301830105c2146c16082c308de))) (q (q (ReplayFast.packedGroup 4 0x72c486401388ee0192008c419136900260de80078b120a7c62380c68003001400180010012072c0dd800680030804000400980120002005c0050375001e012800f01d1001600284b9094a348c6568fa90016001c04480b1210a008c25c84a505c200146918fa9000632b4005800701120f8c0588b230c06140c2338383013a153c31040078a0203dc4bb40058046000c0088c59000e12e470d8013000a1f32009c00718b2008467e8d5900ce11443cc80190132390c2a84011801632b2003c0110026006400380328027004400581a8800f004415f80070972113c49280130a16172c56c8fe10f1a0924000800900ad004e0088013000f004415f817b18b21e6400e81051f523cc400b878d000e005200bc00300f6005c1aa80091a46029200ec011101d004e27f880e802313840088013138200ea009c4b900261e6409f80510021004e25c801118b20b1400e8f710026002c0d640138022068c6564011999e0082005c05302be0002003c281064d000e2d1800b006e187430d80030caa348c0038011069e05d406a86b5002600a41478e4d1f321dd472082a508b216246cd8ec50b99004e0058011000e1ad401b80d5000619540ba8d230bd2004c4b7811311c624da009c00b006e18740088001000619540ba834f000e348c30d80130956) (ReplayFast.packedGroup 3 0x3e0078005003210140e58bb280330d54007c00f002f00140e5400f801e009200ac005194e007401081bb003e089c00a800306a6005c64483810276006a00bc01d004233a42f586cd002d005600e8571004206ec00f860319d2169c00e829b1c9614c42c4801901be09740f28e7f002a351c2364015803a0a6c01081bb0a620364073803500290086010801d19d240e400e858919d23f1418b800300421b4400a4021803a008400f8fdb0536000c00e8019150210640b4401d99d200746e380e8803b007c0104019800a0084253845d0032000c0e583e909560f8c2538eeb018500660a08c890156005e00184ab002b)) (q (ReplayFast.packedGroup 2 0x322471e800701d1002600680050022050406a8e4b1b8a072c0558c89001203a2006c017000a0054008800d032e06ec07481991a22106460d8b29182e004c5ad4011802a000c00281cb136e03a4008801903b5004600180050396018c008845d17a1004600180050396010407489af0021006625185310021) (ReplayFast.packedGroup 1 0x8005002a057c0038003001d001e00a800502be002a002c003002203540048149116e00147258dc50396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22934 : (runProg 6 (evenMask 217) (s22934,get4 s22934 0) p22934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h91 h96 h106 h109 h111 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s22934 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),Z6270,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1965,(R Z7704 u64 64),Z1965,Z1965⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z212 65),(R Z4850 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R Z6678 u111 111),Z1164,Z1164⟩,Z2224,Z3357⟩,⟨⟨(R u65 Z430 65),Z5136,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z7026 u64 64),Z1485,Z1485⟩,Z2498,Z3749⟩,⟨⟨Z718,(R Z5722 u124 124),Z718,Z718⟩,⟨(R u106 Z1755 106),(R Z7412 u16 16),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2763 53),Z4050⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4746 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z6350,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,(R (R Z7831 u64 64) u111 111),Z2001,Z2001⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R Z276 u78 78),(R Z4893 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u120 Z1221 120),(R Z6784 u16 16),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R Z2293 u124 124),Z3420⟩,⟨⟨(R Z540 u91 91),Z5233,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z7122,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,Z2576,Z3792⟩,⟨⟨Z742,Z5958,Z742,Z742⟩,⟨Z1816,(R Z7439 u16 16),Z1816,Z1816⟩,(R u120 (R u117 Z2833 117) 120),Z4162⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4770 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R Z6447 u64 64),Z1070,Z1070⟩,Z2032,(R Z3205 u125 125)⟩,⟨⟨Z329,(R Z4949 u124 124),Z329,Z329⟩,⟨Z1316,(R Z6855 u64 64),Z1316,Z1316⟩,(R u109 (R u106 Z2380 106) 109),Z3505⟩,⟨⟨(R u68 Z583 68),(R Z5387 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1564 27),(R Z7198 u16 16),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2660,Z3874⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6030,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1854 68),(R Z7474 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2900 120),Z4278⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4794 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),Z6610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u106 Z2178 106),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u68 Z372 68),Z5028,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1364 27),(R Z6940 u16 16),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2454,Z3642⟩,⟨⟨(R u109 Z644 109),Z5570,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7296 u16 16),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R u117 Z2737 117),(R Z3986 u78 78)⟩,⟨⟨Z901,(R Z6110 u16 16),Z901,Z901⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7615 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u121 Z2930 121),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z6305 u16 16),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,Z7718,Z1971,Z1971⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z219 65),(R (R Z4856 u78 78) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R Z6702 u111 111),Z1177,Z1177⟩,(R (R Z2238 u105 105) u111 111),Z3376⟩,⟨⟨(R Z462 u42 42),(R Z5175 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7053 u16 16),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2502 u111 111),Z3758⟩,⟨⟨Z722,Z5797,Z722,Z722⟩,⟨Z1787,(R Z7421 u16 16),Z1787,Z1787⟩,(R u120 (R u117 Z2783 117) 120),Z4078⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4752 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z6398 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2009,(R Z3073 u64 64)⟩,⟨⟨Z281,(R (R Z4902 u78 78) u124 124),Z281,Z281⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6789 u16 16),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3427⟩,⟨⟨(R Z545 u91 91),(R Z5282 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u30 Z1520 30),(R Z7144 u64 64),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2598,Z3830⟩,⟨⟨(R Z753 u111 111),Z5974,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1825 4),(R (R Z7443 u16 16) u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2843 117),Z4182⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4777 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u30 Z1090 30),Z6466,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u120 Z2062 120),Z3211⟩,⟨⟨Z334,(R Z4976 u124 124),Z334,Z334⟩,⟨Z1329,(R Z6886 u16 16),Z1329,Z1329⟩,(R u106 Z2391 106),Z3575⟩,⟨⟨(R u68 Z590 68),(R Z5415 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1593,(R Z7237 u64 64),Z1593,Z1593⟩,Z2666,Z3878⟩,⟨⟨(R u65 Z849 65),Z6050,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),(R Z7479 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2904 120),Z4306⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4814 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1132,(R Z6626 u64 64),Z1132,Z1132⟩,(R u106 (R Z2184 u105 105) 106),(R u120 Z3298 120)⟩,⟨⟨(R u68 Z379 68),Z5049,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1398 27),(R (R Z6945 u16 16) u64 64),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2465,Z3651⟩,⟨⟨(R u30 Z658 30),Z5579,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1698 65),(R Z7303 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2742 117),(R Z4008 u78 78)⟩,⟨⟨Z913,(R Z6174 u16 16),Z913,Z913⟩,⟨Z1937,(R Z7659 u64 64),Z1937,Z1937⟩,(R u121 Z2938 121),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z6318 u16 16),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,(R Z7727 u111 111),Z1975,Z1975⟩,(R u57 Z3011 57)⟩,⟨⟨Z248,(R (R Z4873 u78 78) u124 124),Z248,Z248⟩,⟨Z1181,(R Z6733 u16 16),Z1181,Z1181⟩,Z2248,Z3385⟩,⟨⟨(R u106 Z476 106),Z5186,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7073 u16 16),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2506,Z3763⟩,⟨⟨(R Z728 u16 16),Z5809,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1796,(R Z7428 u16 16),Z1796,Z1796⟩,(R u117 Z2788 117),Z4098⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4759 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z6418,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2022,(R Z3077 u64 64)⟩,⟨⟨Z302,Z4919,Z302,Z302⟩,⟨(R u121 Z1271 121),Z6801,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2363,Z3445⟩,⟨⟨(R u4 Z555 4),Z5305,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1556 32),(R Z7188 u16 16),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2609,Z3859⟩,⟨⟨(R Z757 u111 111),Z5994,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1833 4),(R (R Z7458 u16 16) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2847 117),Z4220⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4782 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,Z6498,Z1108,Z1108⟩,(R u120 Z2072 120),(R Z3235 u64 64)⟩,⟨⟨(R u4 Z346 4),Z5003,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,Z6906,Z1338,Z1338⟩,Z2409,Z3593⟩,⟨⟨(R Z621 u45 45),Z5533,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7243,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2696,Z3883⟩,⟨⟨Z885,Z6070,Z885,Z885⟩,⟨(R u53 Z1874 53),(R (R Z7485 u16 16) u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2908 120),Z4416⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4820 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1139,(R Z6642 u111 111),Z1139,Z1139⟩,Z2189,Z3327⟩,⟨⟨(R u1 Z398 1),Z5072,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6983,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R (R Z2479 u16 16) u64 64),Z3689⟩,⟨⟨(R u30 Z662 30),Z5678,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨Z1735,Z7344,Z1735,Z1735⟩,(R u117 Z2748 117),(R Z4026 u78 78)⟩,⟨⟨(R u27 Z935 27),Z6202,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1948,(R Z7681 u64 64),Z1948,Z1948⟩,(R u57 Z2947 57),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4737 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z6334 u16 16),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,(R Z7791 u111 111),Z1984,Z1984⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z253,(R Z4887 u78 78),Z253,Z253⟩,⟨Z1211,(R Z6764 u16 16),Z1211,Z1211⟩,(R u106 Z2270 106),Z3412⟩,⟨⟨(R u27 Z512 27),Z5224,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z7079 u16 16) u111 111),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3784⟩,⟨⟨Z734,(R Z5851 u124 124),Z734,Z734⟩,⟨Z1808,(R Z7432 u16 16),Z1808,Z1808⟩,(R u53 Z2819 53),Z4126⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4765 u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z6434,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2027 u111 111),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z307,Z4928,Z307,Z307⟩,⟨(R u30 Z1299 30),Z6835,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u109 (R u106 Z2375 106) 109),Z3493⟩,⟨⟨(R u68 Z574 68),Z5354,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z7194 u16 16),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,Z2635,Z3864⟩,⟨⟨(R Z806 u78 78),Z6010,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1838 4),(R (R Z7467 u16 16) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2894 120),Z4252⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4788 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),Z6578,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u106 Z2173 106),Z3255⟩,⟨⟨(R u68 Z365 68),Z5022,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1347 27),(R Z6934 u16 16),(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2419,Z3633⟩,⟨⟨(R u109 Z638 109),Z5553,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7262 u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R Z2716 u124 124),(R Z3976 u78 78)⟩,⟨⟨Z892,(R Z6090 u111 111),Z892,Z892⟩,⟨(R u117 Z1907 117),(R Z7511 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2914 57),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4825 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R Z6662 u111 111),Z1158,Z1158⟩,Z2198,Z3351⟩,⟨⟨(R u65 Z418 65),Z5108,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6991 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2494,Z3725⟩,⟨⟨(R u30 Z672 30),Z5707,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1744,(R Z7367 u111 111),Z1744,Z1744⟩,(R u53 Z2759 53),(R Z4042 u78 78)⟩,⟨⟨Z956,(R Z6222 u111 111),Z956,Z956⟩,⟨Z1961,Z7699,Z1961,Z1961⟩,(R u57 Z2955 57),Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4702,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z969 u91 91),(R Z6294 u16 16),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1966,Z7713,Z1966,Z1966⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z213 65),(R Z4852 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,Z6682,Z1169,Z1169⟩,Z2225,Z3372⟩,⟨⟨(R Z436 u105 105),Z5139,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1487,(R (R Z7035 u64 64) u111 111),Z1487,Z1487⟩,Z2499,Z3753⟩,⟨⟨Z719,Z5723,Z719,Z719⟩,⟨Z1761,(R Z7414 u16 16),Z1761,Z1761⟩,(R u120 (R u117 Z2780 117) 120),Z4058⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4748 u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z6358,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2003,(R (R Z7841 u64 64) u111 111),Z2003,Z2003⟩,Z3060⟩,⟨⟨Z277,(R Z4896 u78 78),Z277,Z277⟩,⟨(R u120 Z1224 120),(R Z6785 u16 16),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u109 Z2330 109),Z3422⟩,⟨⟨Z541,Z5234,Z541,Z541⟩,⟨(R u32 (R u30 Z1516 30) 32),Z7124,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,Z2581,Z3803⟩,⟨⟨Z743,Z5962,Z743,Z743⟩,⟨Z1817,(R Z7440 u16 16),Z1817,Z1817⟩,(R u120 (R u117 Z2834 117) 120),Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4772 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,Z6450,Z1076,Z1076⟩,Z2052,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨Z330,Z4950,Z330,Z330⟩,⟨Z1317,Z6858,Z1317,Z1317⟩,(R u109 Z2382 109),Z3543⟩,⟨⟨(R u68 Z586 68),Z5388,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1566 27),(R (R Z7199 u16 16) u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2661,Z3875⟩,⟨⟨(R u1 Z814 1),Z6034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R Z7475 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2901 120),Z4286⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4796 u78 78) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),Z6614,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u106 Z2180 106),(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u68 Z373 68),(R Z5039 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1366 27),(R Z6941 u16 16),(R u27 Z1366 27),(R u27 Z1366 27)⟩,Z2455,Z3644⟩,⟨⟨(R u109 Z645 109),Z5571,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z7298 u16 16),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u117 Z2738 117),(R Z3987 u78 78)⟩,⟨⟨Z903,Z6114,Z903,Z903⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z7617 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u121 Z2932 121),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4722 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z6306 u16 16),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z7722 u64 64),Z1972,Z1972⟩,(R u57 Z3002 57)⟩,⟨⟨Z225,(R Z4857 u78 78),Z225,Z225⟩,⟨Z1178,(R (R Z6706 u64 64) u111 111),Z1178,Z1178⟩,(R Z2239 u105 105),Z3380⟩,⟨⟨(R Z464 u42 42),Z5176,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7057,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2503 u111 111),Z3759⟩,⟨⟨Z723,Z5802,Z723,Z723⟩,⟨Z1788,(R (R Z7422 u16 16) u64 64),Z1788,Z1788⟩,(R u117 Z2784 117),Z4085⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4754 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z6402,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2010,(R Z3074 u64 64)⟩,⟨⟨Z289,(R Z4903 u78 78),Z289,Z289⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z6790 u16 16) u111 111),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z3430⟩,⟨⟨Z546,Z5283,Z546,Z546⟩,⟨Z1553,(R Z7173 u16 16),Z1553,Z1553⟩,Z2602,Z3837⟩,⟨⟨(R Z754 u111 111),Z5978,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1827 4),(R Z7455 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2844 117),Z4184⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4778 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1093 30),Z6470,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u120 Z2064 120),(R Z3232 u64 64)⟩,⟨⟨(R u4 Z335 4),Z4977,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1335 u94 94),Z6890,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2406,Z3577⟩,⟨⟨(R u68 Z592 68),Z5417,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z7239,Z1594,Z1594⟩,Z2668,Z3880⟩,⟨⟨Z859,Z6054,Z859,Z859⟩,⟨(R u68 Z1863 68),(R (R Z7480 u16 16) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2905 120),Z4374⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4815 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,Z6630,Z1134,Z1134⟩,(R u106 (R Z2185 u105 105) 106),(R u120 Z3304 120)⟩,⟨⟨Z387,(R Z5054 u124 124),Z387,Z387⟩,⟨(R u32 (R u27 Z1401 27) 32),Z6964,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,(R Z2475 u64 64),Z3675⟩,⟨⟨Z659,(R Z5584 u124 124),Z659,Z659⟩,⟨(R Z1706 u105 105),(R (R Z7304 u16 16) u111 111),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u117 Z2744 117),(R Z4016 u78 78)⟩,⟨⟨Z914,Z6182,Z914,Z914⟩,⟨Z1939,(R Z7666 u64 64),Z1939,Z1939⟩,(R u121 Z2943 121),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4733 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z6322 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,(R (R Z7731 u64 64) u111 111),Z1976,Z1976⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z249,(R Z4874 u78 78),Z249,Z249⟩,⟨Z1182,Z6734,Z1182,Z1182⟩,(R Z2264 u42 42),Z3386⟩,⟨⟨(R u106 Z482 106),(R Z5191 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z7076 u16 16),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3776⟩,⟨⟨(R Z729 u16 16),(R Z5814 u124 124),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1802,(R Z7429 u16 16),Z1802,Z1802⟩,(R u117 Z2789 117),(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4761 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z6422,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2024 u111 111),(R Z3078 u64 64)⟩,⟨⟨Z303,Z4920,Z303,Z303⟩,⟨(R u121 Z1279 121),(R Z6805 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2364,Z3446⟩,⟨⟨(R u4 Z560 4),(R Z5311 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1557 32),(R Z7190 u16 16),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2611,Z3860⟩,⟨⟨Z791,Z5998,Z791,Z791⟩,⟨(R u4 Z1834 4),(R (R Z7460 u16 16) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2848 117),Z4246⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4783 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,Z6502,Z1114,Z1114⟩,(R u120 Z2073 120),Z3237⟩,⟨⟨(R u4 Z347 4),Z5005,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1339 u94 94),Z6908,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2410,Z3613⟩,⟨⟨(R Z622 u45 45),Z5535,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7244,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u120 Z2699 120),Z3884⟩,⟨⟨Z887,Z6078,Z887,Z887⟩,⟨(R u117 Z1900 117),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2909 120),Z4470⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4821 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,Z6646,Z1146,Z1146⟩,Z2193,Z3331⟩,⟨⟨(R u1 Z401 1),Z5086,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6987,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2491,Z3691⟩,⟨⟨(R u30 Z669 30),Z5691,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1738 u42 42),Z7348,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u117 Z2751 117),(R Z4032 u78 78)⟩,⟨⟨Z940,Z6206,Z940,Z940⟩,⟨Z1952,(R Z7684 u64 64),Z1952,Z1952⟩,(R u57 Z2948 57),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4740 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z6338 u16 16) u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R (R Z7795 u64 64) u111 111),Z1986,Z1986⟩,(R u121 Z3036 121)⟩,⟨⟨Z254,(R Z4888 u78 78),Z254,Z254⟩,⟨(R u120 Z1212 120),Z6768,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2275,Z3413⟩,⟨⟨Z515,Z5226,Z515,Z515⟩,⟨(R u32 (R u30 Z1512 30) 32),(R (R Z7081 u16 16) u64 64),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3786⟩,⟨⟨Z736,Z5852,Z736,Z736⟩,⟨Z1813,(R (R Z7433 u16 16) u64 64),Z1813,Z1813⟩,(R u53 Z2820 53),Z4142⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4766 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z6442,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2028 u111 111),Z3158⟩,⟨⟨Z322,Z4936,Z322,Z322⟩,⟨(R u30 Z1300 30),(R Z6836 u111 111),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u109 Z2376 109),Z3495⟩,⟨⟨(R u68 Z577 68),Z5361,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1561 32),(R Z7195 u16 16),(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2639,Z3866⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z6018 u111 111),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u68 Z1848 68),(R Z7468 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2895 120),Z4258⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4790 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),Z6594,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u106 Z2174 106),(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u68 Z366 68),Z5024,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1349 27),(R Z6935 u16 16),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2420,Z3635⟩,⟨⟨Z639,(R Z5556 u124 124),Z639,Z639⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z7264 u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u53 Z2721 53),(R Z3980 u78 78)⟩,⟨⟨Z895,(R Z6097 u64 64),Z895,Z895⟩,⟨(R u117 Z1909 117),Z7516,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2917 57),Z4506⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4840 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z6666,Z1160,Z1160⟩,Z2207,Z3352⟩,⟨⟨(R u65 Z421 65),Z5113,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z7006 u111 111),Z1447,Z1447⟩,Z2495,Z3726⟩,⟨⟨Z705,Z5718,Z705,Z705⟩,⟨(R u106 Z1746 106),(R Z7400 u16 16),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2760 53),(R Z4044 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z6230 u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1962,Z7700,Z1962,Z1962⟩,(R u121 (R u106 Z2978 106) 121),Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z6298 u16 16),Z970,Z970⟩,⟨Z1968,(R Z7715 u111 111),Z1968,Z1968⟩,Z2999⟩,⟨⟨(R u65 Z214 65),(R Z4853 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,(R Z6690 u111 111),Z1172,Z1172⟩,(R (R Z2236 u105 105) u111 111),Z3373⟩,⟨⟨Z440,Z5158,Z440,Z440⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7038 u16 16),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2500,Z3754⟩,⟨⟨Z720,(R Z5735 u124 124),Z720,Z720⟩,⟨Z1765,(R Z7418 u16 16),Z1765,Z1765⟩,(R u120 (R u117 Z2781 117) 120),Z4066⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4749 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z6370,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2004,(R (R Z7847 u64 64) u111 111),Z2004,Z2004⟩,Z3066⟩,⟨⟨(R Z279 u78 78),(R Z4897 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1229 u96 96),(R Z6787 u16 16),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z3424⟩,⟨⟨(R Z543 u91 91),Z5259,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u30 Z1517 30),(R Z7125 u111 111),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2582,Z3805⟩,⟨⟨Z745,Z5966,Z745,Z745⟩,⟨Z1818,(R (R Z7441 u16 16) u111 111),Z1818,Z1818⟩,(R u120 (R u117 Z2835 117) 120),Z4170⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4773 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1087 30),Z6458,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2058,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨Z332,Z4970,Z332,Z332⟩,⟨Z1322,(R Z6862 u64 64),Z1322,Z1322⟩,(R u106 Z2385 106),Z3550⟩,⟨⟨(R u68 Z587 68),(R Z5400 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1572 27),(R (R Z7201 u16 16) u64 64),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2662,Z3876⟩,⟨⟨(R u65 Z840 65),Z6038,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R (R Z7476 u16 16) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2902 120),Z4294⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4797 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R Z6618 u111 111),Z1129,Z1129⟩,(R u106 Z2181 106),(R u120 Z3292 120)⟩,⟨⟨(R u68 Z377 68),Z5040,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z6942 u16 16),Z1394,Z1394⟩,Z2456,Z3645⟩,⟨⟨(R Z646 u78 78),Z5575,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R Z7301 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2740 117),(R Z3988 u78 78)⟩,⟨⟨Z908,Z6126,Z908,Z908⟩,⟨Z1924,(R (R Z7631 u64 64) u111 111),Z1924,Z1924⟩,(R u121 Z2934 121),(R Z4542 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4724 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z6307 u16 16),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R Z7724 u111 111),Z1973,Z1973⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z228,(R Z4858 u78 78),Z228,Z228⟩,⟨Z1179,(R Z6710 u64 64),Z1179,Z1179⟩,(R (R Z2241 u105 105) u111 111),Z3382⟩,⟨⟨(R Z466 u42 42),Z5181,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1499 u125 125),(R Z7070 u16 16),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2504 u111 111),Z3760⟩,⟨⟨Z724,Z5805,Z724,Z724⟩,⟨Z1789,(R Z7423 u16 16),Z1789,Z1789⟩,(R u117 Z2785 117),Z4086⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4756 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z6406,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2013,(R Z3075 u64 64)⟩,⟨⟨Z291,Z4910,Z291,Z291⟩,⟨(R u121 Z1268 121),(R (R Z6792 u16 16) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2348,Z3441⟩,⟨⟨(R u4 Z548 4),(R Z5295 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z7177,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,Z2607,Z3854⟩,⟨⟨(R Z755 u111 111),Z5982,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1828 4),(R Z7456 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2845 117),Z4186⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4779 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z6474,Z1103,Z1103⟩,(R u120 Z2066 120),(R Z3233 u64 64)⟩,⟨⟨(R u4 Z340 4),Z4978,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u94 94),Z6901,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2407,Z3579⟩,⟨⟨Z599,Z5525,Z599,Z599⟩,⟨Z1595,Z7241,Z1595,Z1595⟩,Z2669,Z3881⟩,⟨⟨Z864,Z6058,Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z7482 u16 16) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2906 120),Z4378⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4817 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,Z6634,Z1135,Z1135⟩,(R u106 (R Z2186 u105 105) 106),(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u1 Z389 1),Z5056,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1407 32),(R Z6970 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R Z2477 u16 16) u64 64),Z3680⟩,⟨⟨(R u30 Z660 30),Z5586,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1712,(R (R Z7306 u16 16) u64 64),Z1712,Z1712⟩,(R u117 Z2745 117),(R Z4022 u78 78)⟩,⟨⟨Z915,Z6190,Z915,Z915⟩,⟨Z1942,(R Z7672 u64 64),Z1942,Z1942⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4734 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z6326 u16 16),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,(R Z7786 u64 64),Z1977,Z1977⟩,(R u57 Z3013 57)⟩,⟨⟨Z250,(R Z4875 u78 78),Z250,Z250⟩,⟨(R u32 Z1184 32),Z6737,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R Z2268 u42 42),Z3388⟩,⟨⟨(R Z487 u78 78),Z5194,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7077 u16 16),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3778⟩,⟨⟨Z732,(R Z5844 u124 124),Z732,Z732⟩,⟨Z1803,(R Z7430 u16 16),Z1803,Z1803⟩,(R u53 Z2817 53),Z4114⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4762 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z6426,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2025 u111 111),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z304,Z4923,Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z6828 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2368,Z3465⟩,⟨⟨(R u4 Z561 4),Z5338,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z7191 u16 16),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,Z2623,Z3861⟩,⟨⟨Z793,Z6002,Z793,Z793⟩,⟨(R u4 Z1836 4),(R Z7462 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2891 120),Z4248⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4785 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z6510,Z1115,Z1115⟩,(R u120 Z2076 120),Z3244⟩,⟨⟨(R u4 Z353 4),Z5007,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1340 u94 94),(R Z6917 u16 16),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2411,Z3619⟩,⟨⟨(R Z623 u45 45),(R Z5539 u124 124),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7245 u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u120 Z2704 120),Z3885⟩,⟨⟨Z888,Z6082,Z888,Z888⟩,⟨(R u117 Z1903 117),(R (R Z7488 u16 16) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2910 120),Z4478⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4823 u78 78) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R Z6650 u64 64),Z1151,Z1151⟩,Z2194,Z3337⟩,⟨⟨(R u1 Z402 1),Z5087,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6988,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2492,Z3692⟩,⟨⟨Z670,Z5692,Z670,Z670⟩,⟨(R u106 Z1740 106),Z7349,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R u117 Z2752 117) u125 125),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z944,Z6210,Z944,Z944⟩,⟨Z1954,(R (R Z7686 u64 64) u111 111),Z1954,Z1954⟩,(R u57 Z2950 57),(R Z4662 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4742 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z6342 u16 16),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,(R Z7822 u64 64),Z1995,Z1995⟩,(R u121 Z3037 121)⟩,⟨⟨Z264,(R (R Z4891 u78 78) u124 124),Z264,Z264⟩,⟨(R u120 Z1215 120),(R Z6781 u16 16),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u106 Z2279 106),Z3415⟩,⟨⟨Z526,Z5228,Z526,Z526⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z7117 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3787⟩,⟨⟨Z737,(R Z5867 u124 124),Z737,Z737⟩,⟨Z1814,(R Z7435 u16 16),Z1814,Z1814⟩,(R u53 Z2821 53),Z4146⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4767 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z6445 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2029 u111 111),(R Z3179 u64 64)⟩,⟨⟨Z327,Z4938,Z327,Z327⟩,⟨Z1302,(R Z6838 u64 64),Z1302,Z1302⟩,(R u109 Z2377 109),Z3498⟩,⟨⟨(R u68 Z580 68),(R Z5370 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1562 32),(R Z7196 u16 16),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2645,Z3868⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z6022,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u68 Z1851 68),(R Z7469 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2897 120),Z4266⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4792 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,Z6602,Z1125,Z1125⟩,(R u106 Z2175 106),(R Z3259 u125 125)⟩,⟨⟨(R u68 Z367 68),(R Z5026 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1358 27),(R Z6937 u16 16),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2421,Z3637⟩,⟨⟨(R u109 Z640 109),Z5557,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z7291 u64 64) u111 111),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u53 Z2729 53),(R Z3982 u78 78)⟩,⟨⟨Z897,(R Z6098 u64 64),Z897,Z897⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z7577 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u57 Z2918 57),Z4508⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4844 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z6670 u64 64),Z1161,Z1161⟩,Z2210,Z3353⟩,⟨⟨(R u65 Z424 65),Z5114,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,(R Z7008 u64 64),Z1473,Z1473⟩,Z2496,Z3729⟩,⟨⟨Z716,Z5719,Z716,Z716⟩,⟨(R u106 Z1749 106),(R (R Z7410 u16 16) u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2761 53),(R Z4046 u78 78)⟩,⟨⟨Z966,(R Z6234 u16 16),Z966,Z966⟩,⟨Z1963,Z7701,Z1963,Z1963⟩,(R u121 Z2979 121),Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4706,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z6302 u16 16),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R Z7717 u64 64),Z1970,Z1970⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z218 65),(R Z4854 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z6694,Z1176,Z1176⟩,(R (R Z2237 u105 105) u111 111),Z3375⟩,⟨⟨Z461,Z5163,Z461,Z461⟩,⟨(R (R Z1496 u94 94) u125 125),Z7042,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2501 u111 111),Z3756⟩,⟨⟨Z721,Z5736,Z721,Z721⟩,⟨Z1782,(R (R Z7420 u16 16) u111 111),Z1782,Z1782⟩,(R u120 (R u117 Z2782 117) 120),Z4074⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4751 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z6394,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2007,(R (R Z7852 u64 64) u111 111),Z2007,Z2007⟩,Z3072⟩,⟨⟨(R Z280 u78 78),(R (R Z4901 u78 78) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1235,(R Z6788 u16 16),Z1235,Z1235⟩,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z3425⟩,⟨⟨(R Z544 u91 91),Z5278,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u30 Z1518 30),(R Z7127 u64 64),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2585,Z3823⟩,⟨⟨Z748,(R Z5970 u16 16),Z748,Z748⟩,⟨(R u4 Z1822 4),(R Z7442 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2836 117) 120),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4775 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z6462,Z1088,Z1088⟩,(R u120 Z2059 120),(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z333,Z4972,Z333,Z333⟩,⟨Z1328,(R Z6883 u64 64),Z1328,Z1328⟩,(R u106 Z2386 106),Z3572⟩,⟨⟨(R u68 Z589 68),Z5401,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1573,(R Z7226 u64 64),Z1573,Z1573⟩,Z2665,Z3877⟩,⟨⟨(R u65 Z843 65),(R Z6042 u16 16),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R (R Z7478 u16 16) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2903 120),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4798 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1130,Z6622,Z1130,Z1130⟩,(R u106 (R Z2183 u105 105) 106),Z3293⟩,⟨⟨(R u68 Z378 68),Z5041,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z6943 u16 16) u111 111),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,Z2459,Z3647⟩,⟨⟨Z657,Z5576,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z7302 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2741 117),(R Z3996 u78 78)⟩,⟨⟨Z911,Z6138,Z911,Z911⟩,⟨Z1935,(R Z7642 u64 64),Z1935,Z1935⟩,(R u121 Z2936 121),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z6314 u16 16),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,(R Z7726 u64 64),Z1974,Z1974⟩,(R u57 Z3010 57)⟩,⟨⟨Z243,(R Z4871 u78 78),Z243,Z243⟩,⟨Z1180,(R Z6716 u16 16),Z1180,Z1180⟩,Z2242,Z3384⟩,⟨⟨(R u106 Z470 106),Z5182,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z7071 u16 16),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,(R Z2505 u111 111),Z3762⟩,⟨⟨Z725,(R Z5808 u124 124),Z725,Z725⟩,⟨Z1790,(R Z7425 u16 16),Z1790,Z1790⟩,(R u117 Z2786 117),Z4094⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4757 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z6414,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2016,Z3076⟩,⟨⟨Z301,Z4912,Z301,Z301⟩,⟨(R u121 Z1270 121),Z6795,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2362,Z3443⟩,⟨⟨(R u4 Z554 4),Z5296,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1555 32),Z7179,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2608,Z3858⟩,⟨⟨(R Z756 u111 111),Z5986,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1831 4),(R Z7457 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2846 117),Z4198⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4781 u78 78) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,Z6486,Z1105,Z1105⟩,(R u120 Z2070 120),(R Z3234 u64 64)⟩,⟨⟨(R u4 Z341 4),Z5000,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u94 94),(R Z6902 u16 16),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2408,Z3591⟩,⟨⟨Z620,Z5530,Z620,Z620⟩,⟨Z1599,Z7242,Z1599,Z1599⟩,(R u120 Z2693 120),Z3882⟩,⟨⟨Z882,Z6066,Z882,Z882⟩,⟨Z1871,(R (R Z7483 u16 16) u111 111),Z1871,Z1871⟩,(R u120 Z2907 120),Z4414⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4819 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1136,Z6638,Z1136,Z1136⟩,(R u106 (R Z2187 u105 105) 106),Z3319⟩,⟨⟨(R u1 Z392 1),Z5064,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6981 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R Z2478 u16 16) u64 64),Z3684⟩,⟨⟨Z661,Z5675,Z661,Z661⟩,⟨(R Z1734 u42 42),(R Z7342 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2747 117),(R Z4024 u78 78)⟩,⟨⟨Z917,Z6198,Z917,Z917⟩,⟨Z1945,(R Z7677 u64 64),Z1945,Z1945⟩,Z2946,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4735 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z6330 u16 16),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1982,(R Z7790 u64 64),Z1982,Z1982⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z251,(R (R Z4886 u78 78) u124 124),Z251,Z251⟩,⟨(R Z1205 u56 56),(R Z6749 u16 16),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u106 Z2269 106),Z3390⟩,⟨⟨Z493,Z5223,Z493,Z493⟩,⟨(R u30 Z1509 30),(R Z7078 u16 16),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u121 (R u117 Z2538 117) 121),Z3780⟩,⟨⟨Z733,Z5845,Z733,Z733⟩,⟨Z1805,(R (R Z7431 u16 16) u111 111),Z1805,Z1805⟩,(R u53 Z2818 53),Z4116⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4763 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z6430,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2026,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z306,Z4926,Z306,Z306⟩,⟨Z1288,Z6830,Z1288,Z1288⟩,(R (R Z2370 u42 42) u45 45),Z3489⟩,⟨⟨(R u4 Z566 4),Z5339,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z7193 u16 16),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,Z2634,Z3862⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6006,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1837 4),(R Z7464 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2893 120),Z4250⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4787 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,Z6570,Z1118,Z1118⟩,Z2078,Z3246⟩,⟨⟨(R u68 Z361 68),Z5010,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1346 27),Z6923,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2418,Z3620⟩,⟨⟨Z637,Z5540,Z637,Z637⟩,⟨(R Z1603 u96 96),(R Z7247 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u120 Z2705 120),(R Z3974 u78 78)⟩,⟨⟨Z890,Z6086,Z890,Z890⟩,⟨(R u117 (R u109 Z1905 109) 117),Z7501,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u120 Z2911 120),Z4490⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4824 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,Z6654,Z1157,Z1157⟩,Z2196,Z3339⟩,⟨⟨(R u65 Z415 65),Z5106,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6989 u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2493,Z3721⟩,⟨⟨(R u30 Z671 30),(R Z5705 u124 124),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u106 Z1743 106),(R Z7352 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2758 53),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z950,Z6214,Z950,Z950⟩,⟨Z1959,(R Z7687 u64 64),Z1959,Z1959⟩,(R u57 Z2951 57),(R Z4664 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4744 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z6346 u16 16) u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1998,(R Z7829 u64 64),Z1998,Z1998⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z275 u78 78),(R Z4892 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u120 Z1218 120),(R Z6782 u16 16),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u106 Z2281 106),Z3417⟩,⟨⟨Z532,(R Z5232 u124 124),Z532,Z532⟩,⟨(R u32 (R u30 Z1514 30) 32),Z7119,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,Z2560,Z3789⟩,⟨⟨Z739,Z5954,Z739,Z739⟩,⟨Z1815,(R Z7438 u16 16),Z1815,Z1815⟩,(R u53 Z2822 53),Z4154⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4768 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z6446 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2030,Z3195⟩,⟨⟨Z328,Z4943,Z328,Z328⟩,⟨(R u30 Z1305 30),(R Z6853 u111 111),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u109 (R u106 Z2379 106) 109),Z3500⟩,⟨⟨(R u68 Z581 68),Z5371,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1563 32),(R Z7197 u16 16),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2649,Z3873⟩,⟨⟨(R Z809 u96 96),(R Z6026 u64 64),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u68 Z1853 68),(R (R Z7471 u16 16) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2899 120),Z4270⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4793 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),Z6606,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u106 Z2177 106),(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u68 Z371 68),Z5027,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u27 Z1363 27),(R Z6939 u16 16),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2423 u45 45),Z3639⟩,⟨⟨(R u109 Z641 109),(R Z5569 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1611 32),(R Z7295 u16 16),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2736 53),(R Z3984 u78 78)⟩,⟨⟨Z899,(R Z6099 u64 64),Z899,Z899⟩,⟨(R u117 Z1913 117),(R Z7587 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2929 57),Z4520⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4846 u78 78) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,Z6674,Z1163,Z1163⟩,Z2223,Z3355⟩,⟨⟨(R u65 Z427 65),Z5131,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R Z7021 u64 64),Z1484,Z1484⟩,Z2497,Z3732⟩,⟨⟨Z717,Z5720,Z717,Z717⟩,⟨(R u106 Z1752 106),(R Z7411 u16 16),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2762 53),(R Z4048 u78 78)⟩,⟨⟨(R Z967 u91 91),Z6262,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1964,(R Z7702 u111 111),Z1964,Z1964⟩,(R u121 (R u106 Z2980 106) 121),Z4690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22934 ok22934)
