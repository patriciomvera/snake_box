import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s36881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326245) (lf 7305703374689027883040) (lf 90117)) (node (lf 3020251171) (lf 1035940071326973980) (lf 3020251171) (lf 3020251171)) (node (lf 5436416071) (lf 1117012562409111606) (lf 5436416071) (lf 5436416071)) (node (lf 15101321425) (lf 1022431477373730878) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3490139) (lf 8191291208715307974694) (lf 13624270987)) (node (lf 131403519221903) (lf 123157382692916) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730767) (lf 9371954912317672259668) (lf 16040730767) (lf 16040730767)) (node (lf 2056429) (lf 990879888347234316) (lf 2056429) (lf 2056429))) (node (node (lf 14295441555) (lf 136348502523932) (lf 990910679236673616) (lf 14295441555)) (node (lf 34638307680279) (lf 17046683748) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007239381) (lf 1130506869958737932) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056437) (lf 6936714440123032567822) (lf 2056437) (lf 2056437))) (node (node (lf 15100813457) (lf 139646433263621) (lf 15100813457) (lf 15100813457)) (node (lf 1432179320012849198) (lf 9371783754641110941742) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9150593986187843240088) (lf 1022425977802244128) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 25502318700) (lf 7305757412386998288406) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1597579) (lf 3424565) (lf 990895282852429856) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1080983764853276700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 954865382295502906) (lf 1663051) (lf 1663051)) (node (lf 811075) (lf 1022435876628267088) (lf 811075) (lf 811075))) (node (node (lf 112159850864778) (lf 3359083) (lf 8191210149419573297200) (lf 112159850864778)) (node (lf 11216124826914660876304) (lf 17046683702) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192721) (lf 8486511197877514797142) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194637) (lf 6936768482219049484300) (lf 7584194637) (lf 7584194637))) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 9150395803058917769260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232641470487) (lf 1022424877082640398) (lf 52232641470487) (lf 52232641470487)) (node (lf 991349) (lf 7010609502809062080526) (lf 991349) (lf 991349))) (node (node (lf 55528357437477) (lf 15033171996) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685090977) (lf 8486511175887282241582) (lf 12685090977) (lf 12685090977)) (node (lf 121510733373595) (lf 1022425978070679588) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114800369) (lf 999920073622405142) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1630343) (lf 3211583) (lf 990888686051000356) (lf 1630343)) (node (lf 103915728511141) (lf 1144050653250650140) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 1035930175722520634) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584145509) (lf 6051171644292049518604) (lf 7584145509) (lf 7584145509))) (node (node (lf 5435957263) (lf 3449251) (lf 8191291218610912624696) (lf 5435957263)) (node (lf 3959857203) (lf 131955086458956) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 9371954915616207143002) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 7969840193544191967244) (lf 7449927727) (lf 7449927727))) (node (node (lf 1515673) (lf 17046683653) (lf 1515673) (lf 1515673)) (node (lf 103916399648939) (lf 9150548925446248644652) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571270) (lf 1022425977131155478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 7969687076654419230742) (lf 8121147495) (lf 8121147495))) (node (node (lf 30239724199971) (lf 810743593928343580) (lf 30239724199971) (lf 30239724199971)) (node (lf 8338874188302428700867) (lf 8855274923874838855732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160135106764) (lf 1022418282294476848) (lf 123160135106764) (lf 123160135106764)) (node (lf 3383707) (lf 990888685379911706) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646745) (lf 3211601) (lf 990888686185218086) (lf 1646745)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1080976068271964236) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282196221107966115880) (lf 7969669056758351577100) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 14027202705) (lf 1105925) (lf 990910677894496316) (lf 14027202705)) (node (lf 12416622771) (lf 136353804124246) (lf 12416622771) (lf 12416622771)) (node (lf 14698602707) (lf 1144040757645852772) (lf 14698602707) (lf 14698602707)) (node (lf 16175177937) (lf 6051207674188580175886) (lf 16175177937) (lf 16175177937))) (node (node (lf 119859250946194) (lf 112159246549068) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094124061) (lf 8264952088618760306734) (lf 4094124061) (lf 4094124061)) (node (lf 103972048137830297449857048) (lf 1022424877887946778) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 7305658333195195957270) (lf 2039929) (lf 2039929))) (node (node (lf 335911) (lf 1080962874132037660) (lf 335911) (lf 335911)) (node (lf 1630279) (lf 1008908577555300406) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 124809335210040) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 6125057710773940551712) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 8191147090228696973344) (lf 286727)) (node (lf 3959808043) (lf 1035944469373550620) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 126450683117622) (lf 5973286981) (lf 5973286981)) (node (lf 15101305049) (lf 124809335259198) (lf 15101305049) (lf 15101305049))) (node (node (lf 1155085) (lf 3408225) (lf 6936804530807277813808) (lf 1155085)) (node (lf 105015105872015) (lf 136351522422836) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845511) (lf 1144030862041186388) (lf 16040845511) (lf 16040845511)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431))) (node (node (lf 14228324498) (lf 11678048302) (lf 14228324498) (lf 14228324498)) (node (lf 93696104730988573316399126) (lf 136355548954736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 1022435872064864268) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056439) (lf 6789194530728616263694) (lf 2056439) (lf 2056439))) (node (node (lf 3422871587) (lf 1144040758250029158) (lf 3422871587) (lf 3422871587)) (node (lf 17114325179) (lf 954858785225736238) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 1130522264463933472) (lf 1794139) (lf 1794139)) (node (lf 208914994790460) (lf 8191201127926667378710) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 873787397950750854) (lf 3211577) (lf 990896382364074016) (lf 873787397950750854)) (node (lf 33538393350157) (lf 1080987063388209180) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679563) (lf 8043744288718243676218) (lf 1679563) (lf 1679563)) (node (lf 6778560549) (lf 138003474939984) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3375473) (lf 8191327243009885143088) (lf 1171471)) (node (lf 11879702697) (lf 119859250413626) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461164236816) (lf 1080981565830103126) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693613) (lf 7969786150348663422988) (lf 7315693613) (lf 7315693613))) (node (node (lf 117657878806662) (lf 15033491552) (lf 117657878806662) (lf 117657878806662)) (node (lf 16711622825) (lf 8264979109117012951084) (lf 16711622825) (lf 16711622825)) (node (lf 103367511405016791359471638) (lf 124809334865934) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 8191201123528620867598) (lf 958565) (lf 958565))) (node (node (lf 88255274414891845003001860) (lf 16643981340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548449) (lf 1080959575597547566) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 138003474579492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089185) (lf 990879889286758426) (lf 2089185) (lf 2089185)))) (node (node (node (lf 335889) (lf 3178821) (lf 7010609514903689986084) (lf 335889)) (node (lf 130304812916909) (lf 102266124582956) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531337228) (lf 9372062984415078187066) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121098343) (lf 7010402336126691033100) (lf 8121098343) (lf 8121098343))) (node (node (lf 3288604689) (lf 3391869) (lf 7231979464182001549372) (lf 3288604689)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 9371981937213971415130) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 990896381021896716) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 94564711235591) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 9371954890327439704108) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061472918) (lf 124809334931478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 6789122477532624715798) (lf 8523800663) (lf 8523800663))) (node (node (lf 88859811120685952419553286) (lf 981880382318559260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 9150539922645040398388) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701911) (lf 1022424879364341808) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 7969822186842263846938) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006739467) (lf 3195219) (lf 7674674288259443916838) (lf 1006739467)) (node (lf 34637904994319) (lf 123156980039726) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 9371981929517390020684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 6789095450437302304780) (lf 893027) (lf 893027))) (node (node (lf 3422773267) (lf 3624108037) (lf 7969876249829001691198) (lf 3422773267)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 9372026979807314968678) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 7305586271203111387150) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888236557) (lf 117656804687958) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 1008901980485500974) (lf 4094009373) (lf 4094009373)) (node (lf 119311441764505) (lf 124809334964250) (lf 119311441764505) (lf 119311441764505)) (node (lf 13872496543863466033208) (lf 8191102048734865047574) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825606697) (lf 123151745204252) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 1117004865827602486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287299617) (lf 1022424880169648188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 7231862355198526914592) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3408175) (lf 7674674284960909033504) (lf 286739)) (node (lf 11611234467) (lf 981902372551442460) (lf 11611234467) (lf 11611234467)) (node (lf 729161) (lf 1144040757645852726) (lf 729161) (lf 729161)) (node (lf 15101304993) (lf 1022431477776384068) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 7010609521500759752752) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 14227767350) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159878) (lf 9150666041026793046100) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859755) (lf 990882087370522636) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 442375) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 7527055302971760164908) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 1022399588314824718) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056419) (lf 7969786151448175050766) (lf 2056419) (lf 2056419))) (node (node (lf 11476983971) (lf 11677319196) (lf 11476983971) (lf 11476983971)) (node (lf 12819341473) (lf 8265105211006091182126) (lf 12819341473) (lf 12819341473)) (node (lf 1558297154224275530) (lf 1022439171941974048) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640382) (lf 8191237156723686408214) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1105927) (lf 3326265) (lf 990906277968871456) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 131948912345116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 9371909862027747311674) (lf 1663171) (lf 1663171)) (node (lf 108203214782563297027211302) (lf 124809335472216) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96216999387275) (lf 3359091) (lf 7969840217733447778360) (lf 96216999387275)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432081) (lf 9371981935014948159574) (lf 14027432081) (lf 14027432081)) (node (lf 16175177933) (lf 7010591487311040937996) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893719) (lf 15435874311) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 8265060173910305767468) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881991) (lf 1022405086409916438) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 7305793436785970806798) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413499043) (lf 837764092583575580) (lf 99517413499043) (lf 99517413499043)) (node (lf 1450145) (lf 9150620984139798331438) (lf 1450145) (lf 1450145)) (node (lf 9224371956382669815962) (lf 1022420480646676518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1974497) (lf 7010510430214329516058) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1187975) (lf 3342661) (lf 7674701308757696561188) (lf 1187975)) (node (lf 130303739076749) (lf 11543543852) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 9150539935839179931724) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121016361) (lf 5682272791614206427148) (lf 8121016361) (lf 8121016361))) (node (node (lf 10805715087) (lf 3506557) (lf 7674728343549600366652) (lf 10805715087)) (node (lf 837768498751226002) (lf 131955623329876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 1080987063388242016) (lf 6107619411) (lf 6107619411)) (node (lf 2089199) (lf 990899679556829196) (lf 2089199) (lf 2089199))) (node (node (lf 50029725442059) (lf 95666572132398) (lf 50029725442059) (lf 50029725442059)) (node (lf 9224218816401005428890) (lf 9150620983040286703660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882133) (lf 1022405086678351898) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7969714098252183502870) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486285992611741450374) (lf 1080959575597105180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943860034904068) (lf 8486511179185817124916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321435) (lf 124809335144496) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 990895282449776666) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1812062219) (lf 3424599) (lf 7674692302657953431590) (lf 1812062219)) (node (lf 91277957880799342247591950) (lf 136351119769646) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027415751) (lf 8486466160781729382484) (lf 14027415751) (lf 14027415751)) (node (lf 909387) (lf 6125039685380314759180) (lf 909387) (lf 909387))) (node (node (lf 1466515) (lf 123151744991239) (lf 8191327250706466537534) (lf 1466515)) (node (lf 12685058213) (lf 15033204832) (lf 12685058213) (lf 12685058213)) (node (lf 1531272257522516036) (lf 1022401787203895308) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 958515) (lf 6125039686479826386958) (lf 958515) (lf 958515))) (node (node (lf 1279055281669775386) (lf 123154362826848) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 103916399665325) (lf 7527109347266800336942) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762043081) (lf 1022408385615937568) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114393) (lf 7969786155846221561878) (lf 16712114393) (lf 16712114393))) (node (node (lf 11879653543) (lf 102261292744732) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 1144030862041055286) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401054597152) (lf 1022435875286089788) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 6936723457217891975200) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 7010609512704666730528) (lf 1204359)) (node (lf 12550791339) (lf 1117010363385823260) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 15101206689) (lf 1022431477910601798) (lf 15101206689) (lf 15101206689))) (node (node (lf 112709673787531) (lf 3457383) (lf 7969840213335401267248) (lf 112709673787531)) (node (lf 1450033) (lf 819254) (lf 1450033) (lf 1450033)) (node (lf 1071978771065127054) (lf 8855419057754612645974) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023323630321834) (lf 7969741114352389636108) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119897) (lf 6862999537914772619308) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7010591488410552565774) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 13690830876) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 981880382990008366) (lf 1564857) (lf 1564857)) (node (lf 122610379350227) (lf 1022418281489170468) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783967) (lf 990906277297782806) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 581639) (lf 3506491) (lf 6789194542823244169252) (lf 581639)) (node (lf 97318390292621) (lf 1117019159478976540) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1008908577824047162) (lf 14698504331) (lf 14698504331)) (node (lf 1108016365720846502) (lf 124809469722718) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 3252619) (lf 990896383974686776) (lf 1187857)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (node (lf 15101206673) (lf 1008926170010091610) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 990893082486964236) (lf 1957999) (lf 1957999))) (node (node (lf 1253527) (lf 16107233392) (lf 1253527) (lf 1253527)) (node (lf 11584834534455803985946) (lf 9371900847131911159852) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119311441649815) (lf 1022418280549646358) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443416757) (lf 999920073085534222) (lf 16443416757) (lf 16443416757))) (node (node (lf 98967322140834) (lf 1035922479140667420) (lf 98967322140834) (lf 98967322140834)) (node (lf 5570601027) (lf 837768490630168628) (lf 5570601027) (lf 5570601027)) (node (lf 123709890928845) (lf 1022431475763118118) (lf 123709890928845) (lf 123709890928845)) (node (lf 3260675) (lf 6936768489915630878746) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253521) (lf 3260743) (lf 7969876235535350530084) (lf 1253521)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 9150566957436944203852) (lf 130306960662733) (lf 130306960662733)) (node (lf 8121000009) (lf 6493929530858903093260) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879456909) (lf 3408255) (lf 8191246184813662093372) (lf 11879456909)) (node (lf 11363716799950966136882) (lf 123159664394326) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430150867) (lf 9150666047623862812768) (lf 14430150867) (lf 14430150867)) (node (lf 7583965233) (lf 990910674673270796) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073868947) (lf 139647037456438) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504349) (lf 810743594062610478) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526963769417) (lf 1022418280818081818) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783975) (lf 8191093041535610290198) (lf 17114783975) (lf 17114783975))) (node (node (lf 1384489) (lf 918833285130780700) (lf 1384489) (lf 1384489)) (node (lf 112163609419970) (lf 1080962874132430900) (lf 112163609419970) (lf 112163609419970)) (node (lf 140202699612375) (lf 1022424879901212728) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244303) (lf 990900780007997466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11476770955) (lf 3293529) (lf 7674701309857208188966) (lf 11476770955)) (node (lf 97318524510351) (lf 112162266251316) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730823) (lf 9371927890719907987540) (lf 16040730823) (lf 16040730823)) (node (lf 614443) (lf 7010483400919983849484) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 9060515868) (lf 8191327254005001420868) (lf 14161207443)) (node (lf 34638441930791) (lf 139653010145376) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368595) (lf 1022413881831981068) (lf 14564368595) (lf 14564368595)) (node (lf 811059) (lf 7674566188674247294990) (lf 811059) (lf 811059))) (node (node (lf 1297054836503805968) (lf 126452897726564) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 34638576148527) (lf 8264979110216524578862) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930377) (lf 1022420480244023328) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 7969822184643240591382) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416589993) (lf 954875276826345500) (lf 12416589993) (lf 12416589993)) (node (lf 15503909063) (lf 1117010363385823286) (lf 15503909063) (lf 15503909063)) (node (lf 123710025212065) (lf 138003474776124) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178789) (lf 8191102054232423186464) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 7674638256163890004000) (lf 155653)) (node (lf 3959791659) (lf 1080976068271767580) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 1035951066443415606) (lf 5973286983) (lf 5973286983)) (node (lf 123710025113761) (lf 972881979761164350) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11476885643) (lf 3277151) (lf 990910676418101286) (lf 11476885643)) (node (lf 105015105904807) (lf 12080414772) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966939847) (lf 1035944469373681748) (lf 14966939847) (lf 14966939847)) (node (lf 1941707) (lf 8191075021639542636556) (lf 1941707) (lf 1941707))) (node (node (lf 14295670931) (lf 11543830572) (lf 999920077514719312) (lf 14295670931)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836821) (lf 1022424876948422668) (lf 14832836821) (lf 14832836821)) (node (lf 2007267) (lf 6936723447322287325198) (lf 2007267) (lf 2007267))) (node (node (lf 123156108083344) (lf 139646433263623) (lf 123156108083344) (lf 123156108083344)) (node (lf 1432213954964701238) (lf 8265060175009817395246) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9150562459341049888920) (lf 1022431475360464928) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 208914994790460) (lf 7674692293861860409366) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1335443) (lf 3522869) (lf 8191201133424225517600) (lf 1335443)) (node (lf 1417261) (lf 1144034160575987740) (lf 1417261) (lf 1417261)) (node (lf 5167996995) (lf 8855392020763685584954) (lf 5167996995) (lf 5167996995)) (node (lf 1892579) (lf 1130522267685158992) (lf 1892579) (lf 1892579))) (node (node (lf 918828891648401546) (lf 3391851) (lf 7305793455477668479024) (lf 918828891648401546)) (node (lf 97318524526761) (lf 112162668904506) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396644407632368042000) (lf 8855446079352376918102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584194605) (lf 7010555458514021908492) (lf 7584194605) (lf 7584194605))) (node (node (lf 83573018345606) (lf 14630838362) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416622761) (lf 9371756731943835041836) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 1022425976594284558) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 7674692289463813898254) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894341157) (lf 819228) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548473) (lf 8855446057362144362542) (lf 1548473) (lf 1548473)) (node (lf 122610245066955) (lf 1022431475628900388) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114800353) (lf 6493974574551758274586) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 139271) (lf 3309887) (lf 6936804524210208047140) (lf 139271)) (node (lf 97318390243469) (lf 95669054717996) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 1080966172667314234) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121016421) (lf 6124958620587021942796) (lf 8121016421) (lf 8121016421))) (node (node (lf 2214731789) (lf 3187075) (lf 990910677626060856) (lf 2214731789)) (node (lf 3557187619) (lf 136353133035596) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353737) (lf 1080983764853358682) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735087) (lf 990895281510252556) (lf 8523735087) (lf 8523735087))) (node (node (lf 1777817) (lf 17046683655) (lf 1777817) (lf 1777817)) (node (lf 103916399648923) (lf 8265123224305089069100) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191327264458147414166) (lf 1022431474689376278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 990876590483390486) (lf 8121147479) (lf 8121147479))) (node (node (lf 56628540203047) (lf 837765192095219740) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 9371783757939645825076) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1022420481317765168) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 6936804518712649908250) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646761) (lf 3244369) (lf 8191147093527231856678) (lf 1646761)) (node (lf 34637904994347) (lf 116559910174766) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306960629901) (lf 1117004865827799116) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196226605658472488) (lf 990874390789013516) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1204243) (lf 229381) (lf 8191327249606954909756) (lf 1204243)) (node (lf 103915996995749) (lf 139652339056726) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1144046255204073572) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 6124994650483552600078) (lf 16175177905) (lf 16175177905))) (node (node (lf 119859250946186) (lf 1080976068271767559) (lf 119859250946186) (lf 119859250946186)) (node (lf 33538661785629) (lf 810743597149618222) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709622509781) (lf 1022425977399590938) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147481) (lf 7674593214670058078230) (lf 8121147481) (lf 8121147481))) (node (node (lf 3288670245) (lf 1144013269854748700) (lf 3288670245) (lf 3288670245)) (node (lf 56630687883331) (lf 102261292744758) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018385) (lf 138003474743352) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 6789140497428692369440) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 6936804522011184791584) (lf 548871)) (node (lf 3154468875) (lf 1080980466318344220) (lf 3154468875) (lf 3154468875)) (node (lf 598085) (lf 131948912345142) (lf 598085) (lf 598085)) (node (lf 123709890961569) (lf 138003474792510) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 24740957888523) (lf 3490145) (lf 7010591507102250238000) (lf 24740957888523)) (node (lf 131403384938639) (lf 139650057355316) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 8855473099850629562452) (lf 14966907023) (lf 14966907023)) (node (lf 1958091) (lf 7305649320498383061004) (lf 1958091) (lf 1958091))) (node (node (lf 116560313385106) (lf 12080021511) (lf 116560313385106) (lf 116560313385106)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 124809334849548) (lf 14832804037) (lf 14832804037)) (node (lf 2023651) (lf 6936768483318561112078) (lf 2023651) (lf 2023651))) (node (node (lf 11208532131) (lf 1144050653250650117) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 8855392014166615818286) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 120957017284640) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089087) (lf 7674701301061115166742) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3227961) (lf 7305793446681575456800) (lf 106501)) (node (lf 33538124849165) (lf 1117015860944044060) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 8265105217603160948794) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076771388835266596) (lf 1022439175163199568) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1215980696489771014) (lf 3408241) (lf 999920075367235632) (lf 1215980696489771014)) (node (lf 11879702673) (lf 123157785346106) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1117010363385938006) (lf 14027432137) (lf 14027432137)) (node (lf 893005) (lf 990888684440387596) (lf 893005) (lf 893005))) (node (node (lf 1253401) (lf 819205) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8855274919476792344620) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038389123694614) (lf 138003474399246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958549) (lf 7969849201842958352398) (lf 958549) (lf 958549))) (node (node (lf 88255274414894044227608580) (lf 17046683676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12416589985) (lf 1116988373153382446) (lf 12416589985) (lf 12416589985)) (node (lf 9224371956933029675162) (lf 1022439172210409508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712081633) (lf 990882088310046746) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 598033) (lf 3195205) (lf 7674692301558441803812) (lf 598033)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 7896161338824648720460) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584145481) (lf 7674485122781442850828) (lf 7584145481) (lf 7584145481))) (node (node (lf 5436088337) (lf 3416479) (lf 7674701321951836094524) (lf 5436088337)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 9150666044325327929434) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 8191210129628363997196) (lf 17114718439) (lf 17114718439))) (node (node (lf 32437539397651) (lf 1080958476085460997) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 1080958476085919788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798001593970114710) (lf 138003474464790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 6936696430122569564182) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005338443943) (lf 1008901980485435420) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 8265105214304626065460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451415) (lf 1022425978875985968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 990893083426488346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812045835) (lf 3375445) (lf 990893084231794726) (lf 1812045835)) (node (lf 61027123601455) (lf 11677761582) (lf 61027123601455) (lf 61027123601455)) (node (lf 8707854109071898132620) (lf 9150666036628746534988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 7969687071156861091852) (lf 893003) (lf 893003))) (node (node (lf 5570256915) (lf 112155286536199) (lf 8191246185913173721150) (lf 5570256915)) (node (lf 12685090997) (lf 131956025983066) (lf 12685090997) (lf 12685090997)) (node (lf 8043744303020015894674) (lf 9372063008604333998182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974965) (lf 7969669057857863204878) (lf 974965) (lf 974965))) (node (node (lf 33537319477275) (lf 1035945571099918422) (lf 33537319477275) (lf 33537319477275)) (node (lf 11658617006051033448476) (lf 1080959575597170734) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709622509769) (lf 138003474497562) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130777) (lf 6936768487716607623190) (lf 16712130777) (lf 16712130777))) (node (node (lf 401449) (lf 6711328796) (lf 401449) (lf 401449)) (node (lf 12027736550504451858438) (lf 1144026463994478646) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1585320401457315920) (lf 1022425979681292348) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195163) (lf 990882088712699936) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 7969822190140798730272) (lf 548883)) (node (lf 12550774955) (lf 1008923970718318620) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1117024657037197366) (lf 13490512069) (lf 13490512069)) (node (lf 15101272273) (lf 1022435875822960708) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 7231970450385677025328) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 14362001462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480043151502) (lf 9372026969911710318676) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056395) (lf 6789149493632830849036) (lf 2056395) (lf 2056395))) (node (node (lf 47832447000599) (lf 1105974) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136297) (lf 8043564137036567134252) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 990888684574605326) (lf 2056403) (lf 2056403))) (node (node (lf 12013854883) (lf 12080021532) (lf 12013854883) (lf 12013854883)) (node (lf 1564861) (lf 8855401021365870575662) (lf 1564861) (lf 1564861)) (node (lf 1558297154224275482) (lf 1130525562998865952) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563509310) (lf 7969885235038023893014) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 122887) (lf 3359035) (lf 8191291205416773091360) (lf 122887)) (node (lf 90673421238057828838834188) (lf 136347495727132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1794251) (lf 8265123232001670463546) (lf 1794251) (lf 1794251)) (node (lf 131407143297191) (lf 138003475005528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745239183) (lf 3391859) (lf 990895284463042616) (lf 11745239183)) (node (lf 11879686289) (lf 136351925076026) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 9150666042126304673878) (lf 15101206729) (lf 15101206729)) (node (lf 16175177901) (lf 7231952416195958210572) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825475609) (lf 15436144742) (lf 3825475609) (lf 3825475609)) (node (lf 33539064487963) (lf 7896161321232462676012) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653084887) (lf 1022407285433204758) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852433461) (lf 990906276760911886) (lf 7852433461) (lf 7852433461))) (node (node (lf 99517413531813) (lf 954857684640038940) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295642878112) (lf 9371981913024715604014) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890978005) (lf 1022421580158320678) (lf 123709890978005) (lf 123709890978005)) (node (lf 139654621692128) (lf 7969741122048971030554) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1253511) (lf 3162439) (lf 7969849213937586257956) (lf 1253511)) (node (lf 130304812884109) (lf 126455380754476) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 8486466156383682871372) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121098341) (lf 5903633720499123699724) (lf 8121098341) (lf 8121098341))) (node (node (lf 11879456911) (lf 3539325) (lf 7969876248729490063420) (lf 11879456911)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1144037459110953056) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 990900779068473356) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738724379) (lf 1144009971924451374) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 9371981911925203976236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348809) (lf 1022407285701640218) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114800375) (lf 990879889018322966) (lf 17114800375) (lf 17114800375))) (node (node (lf 1035920284480454790) (lf 1116988373152940060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747289283) (lf 8855446060660679245876) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321431) (lf 138003474677808) (lf 15101321431) (lf 15101321431)) (node (lf 3326221) (lf 7969849208440028119066) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033287691) (lf 3178841) (lf 7969840207837843128358) (lf 5033287691)) (node (lf 91277957943850287122137102) (lf 139649654702126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966989003) (lf 9150548947436481200212) (lf 14966989003) (lf 14966989003)) (node (lf 909355) (lf 6493974566855176880140) (lf 909355) (lf 909355))) (node (node (lf 1728659) (lf 123154362794012) (lf 999920076306759742) (lf 1728659)) (node (lf 9002857885867424759972) (lf 126458870415456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287650886656082) (lf 1022405085738827788) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 974947) (lf 6493974567954688507918) (lf 974947) (lf 974947))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 7822257252446690033710) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043033) (lf 1022413883174158368) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114361) (lf 8191147084731138834454) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416524455) (lf 1080966172666970140) (lf 12416524455) (lf 12416524455)) (node (lf 14430036163) (lf 1008923970718318646) (lf 14430036163) (lf 14430036163)) (node (lf 123710025212121) (lf 1130522266342981692) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 7010510433512864399392) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597575) (lf 3260721) (lf 7231970441589584003104) (lf 1597575)) (node (lf 11745452171) (lf 1144031961552699420) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 918836585276473402) (lf 14564270277) (lf 14564270277)) (node (lf 8302034753247350751392) (lf 1022435875957178438) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112711552835723) (lf 3178857) (lf 990895283926171696) (lf 112711552835723)) (node (lf 62125695688749) (lf 15435874358) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 9150566962934502342742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 990883186882166796) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 13691314252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 7896017206044386557996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65427317923927) (lf 1022413881966198798) (lf 65427317923927) (lf 65427317923927)) (node (lf 1728691) (lf 7969822180245194080270) (lf 1728691) (lf 1728691))) (node (node (lf 29140078338083) (lf 14227767324) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564849) (lf 8855419035764380090414) (lf 1564849) (lf 1564849)) (node (lf 122610379350219) (lf 1022420480512458788) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114718431) (lf 8191291199919214952470) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1171591) (lf 3522875) (lf 6936768495413189017636) (lf 1171591)) (node (lf 103915460059301) (lf 1144040757645852700) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 8486511182484352008250) (lf 1679437) (lf 1679437)) (node (lf 1071983720075411622) (lf 138003609256030) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140973581) (lf 3375481) (lf 990899682509619256) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 119860458373196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 8486511200076538052698) (lf 16174948497) (lf 16174948497)) (node (lf 8523751535) (lf 8191183108030599725068) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 16643981317) (lf 10805780631) (lf 10805780631)) (node (lf 11584825526706189451290) (lf 8265105209906579554348) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122609976631495) (lf 1022420479572934678) (lf 122609976631495) (lf 122609976631495)) (node (lf 136355885252788) (lf 5903651740395191353366) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 98967590576290) (lf 1080958476085461020) (lf 98967590576290) (lf 98967590576290)) (node (lf 13356277955) (lf 1008905279020384308) (lf 13356277955) (lf 13356277955)) (node (lf 123160135155924) (lf 1022435873809694758) (lf 123160135155924) (lf 123160135155924)) (node (lf 3326211) (lf 7231916395095520575514) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384593) (lf 3293511) (lf 990899681167441956) (lf 1384593)) (node (lf 8707709976289488486540) (lf 98967723868206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 1008918473428697164) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121098313) (lf 7010438364923710062604) (lf 8121098313) (lf 8121098313))) (node (node (lf 14026940557) (lf 3441023) (lf 7969930291925018607676) (lf 14026940557)) (node (lf 11363716799950764785700) (lf 14362116182) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14698586323) (lf 9372026976508780085344) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510795824) (lf 999920072951316492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073868939) (lf 102261292744709) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124085) (lf 6862999539014284247086) (lf 4094124085) (lf 4094124085)) (node (lf 103971162662587912732344344) (lf 1022420479841370138) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 6494001593950499291158) (lf 17114783959) (lf 17114783959))) (node (node (lf 2751782949) (lf 981883680853491740) (lf 2751782949) (lf 2751782949)) (node (lf 116561655931074) (lf 1144013269855141940) (lf 116561655931074) (lf 116561655931074)) (node (lf 17114587355) (lf 1022425979412856888) (lf 17114587355) (lf 17114587355)) (node (lf 3260687) (lf 990906277566218266) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 990896382766727206) (lf 13624254603)) (node (lf 105015240155303) (lf 116560312827956) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027382927) (lf 1008922871475208276) (lf 14027382927) (lf 14027382927)) (node (lf 13355938164704931299370) (lf 7305631306099873546252) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12013756563) (lf 126452897726492) (lf 990906280519008326) (lf 12013756563)) (node (lf 34638441930775) (lf 15435874404) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832804051) (lf 828739303894351884) (lf 14832804051) (lf 14832804051)) (node (lf 679987) (lf 7969714093854136991758) (lf 679987) (lf 679987))) (node (node (lf 10625756950164750401552) (lf 131948912345095) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705591) (lf 837765194913890350) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930329) (lf 1130506871300915232) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 990893083158052886) (lf 2089211) (lf 2089211))) (node (node (lf 828759099802173604) (lf 963882476215304220) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466154191170060422) (lf 1144031961552699446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 1022439173821022268) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 6789194540624220913696) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 7969786161343779700768) (lf 548869)) (node (lf 3020251147) (lf 1117004865827602460) (lf 3020251147) (lf 3020251147)) (node (lf 598087) (lf 1080987063388209206) (lf 598087) (lf 598087)) (node (lf 15101321377) (lf 1022435875420307518) (lf 15101321377) (lf 15101321377))) (node (node (lf 13624369291) (lf 3318163) (lf 8191327237512327004198) (lf 13624369291)) (node (lf 96218744414351) (lf 126455917625396) (lf 96218744414351) (lf 96218744414351)) (node (lf 13624729743) (lf 1080980466318475348) (lf 13624729743) (lf 13624729743)) (node (lf 1941675) (lf 6493992581253686394892) (lf 1941675) (lf 1941675))) (node (node (lf 14295670937) (lf 11677319173) (lf 999920078051590232) (lf 14295670937)) (node (lf 93696104730989123407855654) (lf 136354877866086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368581) (lf 1022425976460066828) (lf 14564368581) (lf 14564368581)) (node (lf 2007251) (lf 990883187016384526) (lf 2007251) (lf 2007251))) (node (node (lf 1335331) (lf 1144040757645852677) (lf 1335331) (lf 1335331)) (node (lf 1432213954964701230) (lf 918829988206706734) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9150593986187843141784) (lf 1130517866417356832) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 25502318652) (lf 7969840199041750106134) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1597587) (lf 3424567) (lf 7231979448788838760480) (lf 1597587)) (node (lf 33538393350181) (lf 123152013983772) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 9150539925943575281722) (lf 6107537483) (lf 6107537483)) (node (lf 1859779) (lf 120960238510160) (lf 1859779) (lf 1859779))) (node (node (lf 112161729912970) (lf 3457387) (lf 990906279042613296) (lf 112161729912970)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226405969936) (lf 9371954913417183887446) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 893029) (lf 7231916387398939181068) (lf 893029) (lf 893029))) (node (node (lf 963853893275631750) (lf 15033171973) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 954857684640120876) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151174) (lf 1022431474152505358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131093) (lf 7969840194643703595022) (lf 8121131093) (lf 8121131093))) (node (node (lf 88253503491431971867082756) (lf 15435874332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685025441) (lf 9371954891426951331886) (lf 12685025441) (lf 12685025441)) (node (lf 122610245066907) (lf 1022435873675477028) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089209) (lf 6789122479731647971354) (lf 2089209) (lf 2089209)))) (node (node (node (lf 335879) (lf 3350935) (lf 7010591500505180471332) (lf 335879)) (node (lf 130304007577765) (lf 98967589650476) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386380) (lf 1144016568390025274) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 6913040457) (lf 6493893502061884063756) (lf 6913040457) (lf 6913040457))) (node (node (lf 3288473613) (lf 3219847) (lf 8191327247407931654200) (lf 3288473613)) (node (lf 3959873587) (lf 139651667968076) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 8855473103149164445786) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 7674701295563557027852) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 17046757502) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 8855419034664868462636) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 1022435872735952918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 6125039690877872898070) (lf 8121147447) (lf 8121147447))) (node (node (lf 88858040197222780681601030) (lf 918829986595848220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412128323) (lf 8265060178308352278580) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690034775) (lf 1130506872374657072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 7010591495007622332442) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812294652559494) (lf 3260753) (lf 6936804525309719674918) (lf 900812294652559494)) (node (lf 34637904994343) (lf 117659421818926) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 8855473095452583051340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605524254760) (lf 8191029985643268849676) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1812127763) (lf 1105948) (lf 999920076172542012) (lf 1812127763)) (node (lf 12685058227) (lf 123159932829786) (lf 12685058227) (lf 12685058227)) (node (lf 14430134419) (lf 1144050653250650212) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 6493929531958414721038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983751221386) (lf 1117009263874179079) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 1022431474957811738) (lf 119311441764553) (lf 119311441764553)) (node (lf 66528305946681) (lf 7969741119849947774998) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825541157) (lf 102258474139676) (lf 3825541157) (lf 3825541157)) (node (lf 12027664485213765386246) (lf 1116994970222805046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690018337) (lf 1022439173552586808) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 6936714450018637217824) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 7010591498306157215776) (lf 155659)) (node (lf 3959775267) (lf 1117009263874179100) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 139646433263670) (lf 5973352521) (lf 5973352521)) (node (lf 15101305041) (lf 1022439173955239998) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217805837) (lf 3514795) (lf 990893084902883376) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 12482723894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 9150621005030519259220) (lf 16040648847) (lf 16040648847)) (node (lf 1958059) (lf 7674584201973245181964) (lf 1958059) (lf 1958059))) (node (node (lf 14228553874) (lf 12080701492) (lf 14228553874) (lf 14228553874)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443482325) (lf 138003474382860) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 7010555459613533536270) (lf 2023635) (lf 2023635))) (node (node (lf 11476967587) (lf 1144050653250650119) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 9150539919346505515054) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909905947) (lf 124809335013408) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 990896381692985366) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 303109) (lf 3277113) (lf 990899680899006496) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144037459110920220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 963872581550260282) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 7010609525898806263864) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 12483067962) (lf 16174686383) (lf 16174686383)) (node (lf 15101206733) (lf 8855473100950141190230) (lf 15101206733) (lf 15101206733)) (node (lf 892973) (lf 8191147079233580695564) (lf 892973) (lf 892973))) (node (node (lf 2214797335) (lf 1106020) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 9150422824656682041388) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610110882003) (lf 1022439170734014478) (lf 122610110882003) (lf 122610110882003)) (node (lf 958517) (lf 990896381156114446) (lf 958517) (lf 958517))) (node (node (lf 95119098552483) (lf 783720896249823260) (lf 95119098552483) (lf 95119098552483)) (node (lf 1515697) (lf 1144009971320258606) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 1022413883576811558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2040049) (lf 6789149501329412243482) (lf 2040049) (lf 2040049)))) (node (node (node (lf 598041) (lf 3227973) (lf 7969840206738331500580) (lf 598041)) (node (lf 103915460010125) (lf 117659287601196) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 954875277900152908) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584145449) (lf 7969633027961332547596) (lf 7584145449) (lf 7584145449))) (node (node (lf 5436219409) (lf 3441021) (lf 7969849227131725791292) (lf 5436219409)) (node (lf 12550824099) (lf 14227898452) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 9372026973210245202010) (lf 6107603027) (lf 6107603027)) (node (lf 1958119) (lf 7674728317161321299980) (lf 1958119) (lf 1958119))) (node (node (lf 50029725442067) (lf 1080958476085460999) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029082) (lf 1144008871808630828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1022439171270885398) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7010483406417541988374) (lf 7986798679) (lf 7986798679))) (node (node (lf 127005338427555) (lf 95664222879772) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 8265123228703135580212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1576312652513886294) (lf 1022431476434206768) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326217) (lf 7674692296060883664922) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 8191183122324250886182) (lf 2885787659)) (node (lf 34637770711055) (lf 126455514972206) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 9372026965513663807564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 990876589812301836) (lf 892971) (lf 892971))) (node (node (lf 1237139) (lf 112159246352412) (lf 990906279982137406) (lf 1237139)) (node (lf 12416622757) (lf 136354072559706) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 1022395190134030348) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 8191029986742780477454) (lf 958563) (lf 958563))) (node (node (lf 33537051025421) (lf 1117010363385823237) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 1116988373153005614) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930391) (lf 1022439171539320858) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130745) (lf 7231916392896497319958) (lf 16712130745) (lf 16712130745))) (node (node (lf 466985) (lf 139646432886812) (lf 466985) (lf 466985)) (node (lf 14430052551) (lf 1080980466318344246) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457315872) (lf 1022431477239513148) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391773) (lf 6494001599448057430048) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 990893083829141536) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 117654455762972) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1144046255204073526) (lf 14027399367) (lf 14027399367)) (node (lf 123709622460577) (lf 124809335308356) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017453136398098436) (lf 3359079) (lf 7305757426680649449520) (lf 81000834017453136398098436)) (node (lf 8781505959783715618958) (lf 14630469686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074081079438) (lf 9372062998708729348180) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056363) (lf 6936723446222775697420) (lf 2056363) (lf 2056363))) (node (node (lf 47832446984211) (lf 12482723845) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136281) (lf 783720899873718316) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232775721043) (lf 1022405085873045518) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056371) (lf 8191147080333092323342) (lf 2056371) (lf 2056371))) (node (node (lf 12013887651) (lf 442396) (lf 12013887651) (lf 12013887651)) (node (lf 12819308721) (lf 9150548926545760272430) (lf 12819308721) (lf 12819308721)) (node (lf 1558297154224209946) (lf 1022408385884373028) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884026638398) (lf 990900779739562006) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 188423) (lf 3391803) (lf 990910676015448096) (lf 188423)) (node (lf 97318390292645) (lf 139646433263644) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 8855419042361449857082) (lf 1663115) (lf 1663115)) (node (lf 135805189808295) (lf 1022439175700070488) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11745222795) (lf 3424627) (lf 8191201146618365050936) (lf 11745222795)) (node (lf 16174686381) (lf 139650460008506) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 9372026971011221946454) (lf 16174948553) (lf 16174948553)) (node (lf 15906480301) (lf 7674674273965792755724) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 16107044869) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051498) (lf 8855392013067104190508) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610110881943) (lf 1022408384944848918) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114389) (lf 990910674807488526) (lf 16712114389) (lf 16712114389))) (node (node (lf 810742502202319010) (lf 963864884028997660) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1597507) (lf 9372026949020989390894) (lf 1597507) (lf 1597507)) (node (lf 123709890977997) (lf 1022424878693253158) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 990883187821690906) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3211591) (lf 990896382632509476) (lf 1384583)) (node (lf 6936768500368374268044) (lf 131952938975276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 9150548943038434689100) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584129097) (lf 6051207673089068548108) (lf 7584129097) (lf 7584129097))) (node (node (lf 14026940559) (lf 3359103) (lf 7969885255928744820796) (lf 14026940559)) (node (lf 33538930286629) (lf 139652204838996) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 8855473106447699329120) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 990906276626694156) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707979) (lf 1144013269854748677) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 9372026947921477763116) (lf 1548349) (lf 1548349)) (node (lf 66526963769431) (lf 1022408385213284378) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8191075027137100775446) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035923583082487942) (lf 1144009971319816220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111747322053) (lf 9371954894725486215220) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 1022420481854636088) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 990896381961420826) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597722763) (lf 3227993) (lf 990895283255083046) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 12080037940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027415695) (lf 9371909876321398472788) (lf 14027415695) (lf 14027415695)) (node (lf 811083) (lf 6789122472035066576908) (lf 811083) (lf 811083))) (node (node (lf 10403111059) (lf 6711115781) (lf 7969930296323065118788) (lf 10403111059)) (node (lf 34638441930803) (lf 131956428636256) (lf 34638441930803) (lf 34638441930803)) (node (lf 1531287650685304900) (lf 1022407284762116108) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 974931) (lf 6789122473134578204686) (lf 974931) (lf 974931))) (node (node (lf 53328528777241) (lf 1080987063388209159) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916332548268) (lf 7896044228741662457902) (lf 103916332548268) (lf 103916332548268)) (node (lf 136903762026697) (lf 1130500274231050272) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641107641) (lf 6936804516513626652694) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11879653541) (lf 1116994970222805020) (lf 11879653541) (lf 11879653541)) (node (lf 15503777987) (lf 1035945568885194806) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212113) (lf 120958896332860) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 7969741125347505913888) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 7674692299359418548256) (lf 1204363)) (node (lf 12550758563) (lf 1008926169741606940) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 9371864826031473524794) (lf 14564335817) (lf 14564335817)) (node (lf 827491) (lf 124809335324742) (lf 827491) (lf 827491))) (node (node (lf 112711552868493) (lf 3309929) (lf 8191201142220318539824) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 16107044918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 9371927891819419615318) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 8191102043237306908684) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777044238889312262) (lf 14228185172) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94300641405253634983526424) (lf 8264952087519248678956) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232775720983) (lf 1022418280012775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 990893082621181966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528357404707) (lf 14362001436) (lf 55528357404707) (lf 55528357404707)) (node (lf 1564833) (lf 9150566940944269787182) (lf 1564833) (lf 1564833)) (node (lf 122610379350171) (lf 1022421580024102948) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114587327) (lf 990910675344359446) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1237127) (lf 3244349) (lf 7010555471708161441828) (lf 1237127)) (node (lf 95119232770189) (lf 1117024657037197340) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 8855446063959214129210) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108012517094375590) (lf 5534662810227242549260) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731791) (lf 3408249) (lf 7969930289725995352120) (lf 2214731791)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 8855446081551400173658) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 7010609501709550452748) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 16643981319) (lf 14563877015) (lf 14563877015)) (node (lf 11584834533905444192282) (lf 963864884968865836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135804653068487) (lf 1022421579084578838) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 6125012669280108625942) (lf 2023543) (lf 2023543))) (node (node (lf 98967590600869) (lf 1116987273641295900) (lf 98967590600869) (lf 98967590600869)) (node (lf 14161584323) (lf 1144013269854765108) (lf 14161584323) (lf 14161584323)) (node (lf 123160135155916) (lf 124809335062566) (lf 123160135155916) (lf 123160135155916)) (node (lf 3416479) (lf 7674638252865355120666) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 3342663) (lf 6789194543922755797030) (lf 1646737)) (node (lf 8707709974640019669132) (lf 11677384750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 8486511192379956658252) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121098281) (lf 7231799293808627335180) (lf 8121098281) (lf 8121098281))) (node (node (lf 11879587985) (lf 3473791) (lf 990906279847919676) (lf 11879587985)) (node (lf 11363716799950966136868) (lf 126458199326806) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14295916739) (lf 9372063005305799114848) (lf 14295916739) (lf 14295916739)) (node (lf 16175194321) (lf 5682272792713718054926) (lf 16175194321) (lf 16175194321))) (node (node (lf 102264984453258) (lf 102261292744711) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064438813) (lf 7527082325669036064814) (lf 33539064438813) (lf 33539064438813)) (node (lf 103972048106303450790821912) (lf 1130506870898262042) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 6936723451720333836310) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288670247) (lf 1008905279020367900) (lf 3288670247) (lf 3288670247)) (node (lf 116561924366530) (lf 9371981916323250487348) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587351) (lf 1022431476971077688) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 990910675612794906) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10403045515) (lf 3391835) (lf 8191210143922015158310) (lf 10403045515)) (node (lf 97318524477583) (lf 117659824472116) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845521) (lf 8486511196778003169364) (lf 16040845521) (lf 16040845521)) (node (lf 1958125) (lf 7674566187574735667212) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 131950455947292) (lf 990910678565584966) (lf 14161240211)) (node (lf 31339772698647) (lf 16107044964) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 1022418279878557708) (lf 14295916741) (lf 14295916741)) (node (lf 13651122103079349665842) (lf 990879888481452046) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1297089471455625232) (lf 136347495727109) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 8855274920576303972398) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150593986187843240136) (lf 1022421579755667488) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056411) (lf 8191183113528157863958) (lf 2056411) (lf 2056411))) (node (node (lf 1400875) (lf 1008918473160097820) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1008926169741606966) (lf 1646665) (lf 1646665)) (node (lf 15101321433) (lf 1022424880303865918) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 6936768493214165762080) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 990888685782564896) (lf 90119)) (node (lf 3154468899) (lf 116554944118812) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 1144037459110920246) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961617) (lf 120959030550590) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 999920074696146982) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 131953475846196) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966939791) (lf 1117009263874310228) (lf 14966939791) (lf 14966939791)) (node (lf 1958115) (lf 7010501415318493364236) (lf 1958115) (lf 1958115))) (node (node (lf 12080840850) (lf 11677319175) (lf 12080840850) (lf 12080840850)) (node (lf 93696104730989123407855638) (lf 139653412798566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449557) (lf 1022431474018287628) (lf 16443449557) (lf 16443449557)) (node (lf 2007219) (lf 8191102044336818536462) (lf 2007219) (lf 2007219))) (node (node (lf 2617548835) (lf 1144040757645852679) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 9371864819434403758126) (lf 12819325103) (lf 12819325103)) (node (lf 9150593986187708924056) (lf 1022435873407041568) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 25502253116) (lf 990895282181341206) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1597603) (lf 3178809) (lf 7969849211738563002400) (lf 1597603)) (node (lf 26941055082509) (lf 1035951066443415580) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 9371900854828492554298) (lf 6107521091) (lf 6107521091)) (node (lf 1859747) (lf 124809335406672) (lf 1859747) (lf 1859747))) (node (node (lf 112161729937549) (lf 3285391) (lf 990910677089189936) (lf 112161729937549)) (node (lf 132503030849709) (lf 117660227125306) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078722576) (lf 1035945568885309526) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7315693645) (lf 7674638245168773726220) (lf 7315693645) (lf 7315693645))) (node (node (lf 117657945956486) (lf 15033171975) (lf 117657945956486) (lf 117657945956486)) (node (lf 16711622837) (lf 1144008871808253996) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 1022435872199081998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 990895281644470286) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274378863047984037892) (lf 16107044892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548465) (lf 1035923578652753966) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 124809335046180) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089201) (lf 7969714100451206758426) (lf 2089201) (lf 2089201)))) (node (node (node (lf 204817) (lf 3547567) (lf 990893084097576996) (lf 204817)) (node (lf 103915728511117) (lf 11543167020) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124496039062568972) (lf 9372026955618059157562) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 6913040425) (lf 6936615359831718608908) (lf 6913040425) (lf 6913040425))) (node (node (lf 5435957261) (lf 3375485) (lf 999920075904106552) (lf 5435957261)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609772716176) (lf 9150621008329054142554) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974511) (lf 7969849200743446724620) (lf 1974511) (lf 1974511))) (node (node (lf 14564139161) (lf 94561624227845) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 8486511174787770613804) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 120956346195990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6493974572352735019030) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811120682653817520134) (lf 954858784151683100) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505150531) (lf 8855392017465150701620) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825498701915) (lf 1022421580829409328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 7674674281662374150170) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138699) (lf 3342673) (lf 7010591501604692099110) (lf 1138699)) (node (lf 26941189316623) (lf 119858445107246) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 9150621000632472748108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 6493947545257412608012) (lf 909421) (lf 909421))) (node (node (lf 5570224147) (lf 95666571690012) (lf 7674728344649111994430) (lf 5570224147)) (node (lf 12148170917) (lf 14630551642) (lf 12148170917) (lf 12148170917)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 16174948529) (lf 6936651389728249266190) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983751221386) (lf 1008923970718318597) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074909) (lf 837765192095285294) (lf 4094074909) (lf 4094074909)) (node (lf 136903762043093) (lf 1022435873004388378) (lf 136903762043093) (lf 136903762043093)) (node (lf 8120901689) (lf 990883187553255446) (lf 8120901689) (lf 8120901689))) (node (node (lf 335909) (lf 116553870131228) (lf 335909) (lf 335909)) (node (lf 12027736542807803314182) (lf 1144016568389681206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332689952801) (lf 1022421581634715708) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 7010501426313609642016) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 7231952427191074488352) (lf 548875)) (node (lf 11745468587) (lf 1144030862041055260) (lf 11745468587) (lf 11745468587)) (node (lf 663625) (lf 1117019159478976566) (lf 663625) (lf 663625)) (node (lf 123709890896033) (lf 1022425980218163268) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 8191183127821809025072) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 13690830902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845455) (lf 9371981933915436531796) (lf 16040845455) (lf 16040845455)) (node (lf 1859787) (lf 7969732107153134878732) (lf 1859787) (lf 1859787))) (node (node (lf 14228553880) (lf 442373) (lf 14228553880) (lf 14228553880)) (node (lf 31339772813337) (lf 783720896786710572) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443416773) (lf 1022439170599796748) (lf 16443416773) (lf 16443416773)) (node (lf 2023603) (lf 7674638246268285353998) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 11543085084) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 8043744282121173909550) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909840411) (lf 138003474546720) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640414) (lf 8191210135125922136086) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 565253) (lf 3309881) (lf 990900780410650656) (lf 565253)) (node (lf 90673421184014633310388236) (lf 126450683117596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 8855401027962940342330) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 120960775381080) (lf 6912794663) (lf 6912794663))) (node (node (lf 1215997189231337478) (lf 3482023) (lf 7674692312553558081592) (lf 1215997189231337478)) (node (lf 11879686313) (lf 126456320278586) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 9150621006130030886998) (lf 16174948557) (lf 16174948557)) (node (lf 7315497005) (lf 6936804511016068513804) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 15435874309) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 1022401787874983958) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 8191210130727875624974) (lf 7852564565) (lf 7852564565))) (node (node (lf 99517145063587) (lf 94561624227868) (lf 99517145063587) (lf 99517145063587)) (node (lf 1515681) (lf 8855473078959908634670) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 1022418281623388198) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2040033) (lf 6936723453919357091866) (lf 2040033) (lf 2040033)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 990895283120865316) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 123156845821996) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121016393) (lf 8190993956846249820172) (lf 8121016393) (lf 8121016393))) (node (node (lf 9731956877) (lf 3473789) (lf 990896384243122236) (lf 9731956877)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 1035951066443448416) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 7969876222341210996748) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437539397643) (lf 963865983540641799) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150619963546) (lf 8855473077860397006892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 1130525562327777302) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 7305631311597431685142) (lf 7986798647) (lf 7986798647))) (node (node (lf 783718705347707014) (lf 1035923578652311580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115941660810297348) (lf 1008905279289163828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195735) (lf 1022435874480783408) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195149) (lf 7969840201240773361690) (lf 3195149) (lf 3195149)))) (node (node (node (lf 5033271307) (lf 3490133) (lf 7010609516003201613862) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 131953073193006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 963886875201421396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 6051252709085342334988) (lf 909411) (lf 909411))) (node (node (lf 1269907) (lf 117656804573212) (lf 990910678028714046) (lf 1269907)) (node (lf 16443187381) (lf 139652607492186) (lf 16443187381) (lf 16443187381)) (node (lf 12544308436063486623812) (lf 1022399588180606988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958547) (lf 6051252710184853962766) (lf 958547) (lf 958547))) (node (node (lf 33537319477261) (lf 1117010364392734806) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 1144009971319881774) (lf 12685107373) (lf 12685107373)) (node (lf 123709622509721) (lf 1022407286104293408) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775325369) (lf 7674638250666331865110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11342766245) (lf 1008908577555300380) (lf 11342766245) (lf 11342766245)) (node (lf 15503794375) (lf 1117009263874179126) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457250336) (lf 1130517868296405052) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490077) (lf 6789149504627947126816) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 8191183119025716002848) (lf 1138823)) (node (lf 11745452195) (lf 1080981565829988380) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 1144050653250650166) (lf 14564270279) (lf 14564270279)) (node (lf 15101272225) (lf 1022439174357893188) (lf 15101272225) (lf 15101272225))) (node (node (lf 95117487743115) (lf 3424615) (lf 7674692308155511570480) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 15033172022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 981902373222563926) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1663147) (lf 7010510422517748121612) (lf 1663147) (lf 1663147))) (node (node (lf 10256632912558071889926) (lf 12482723847) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 66524279119913) (lf 9371729710346070769708) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587159) (lf 1022407284896333838) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 6936804512115580141582) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 12482723868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819308705) (lf 8265123225404600696878) (lf 12819308705) (lf 12819308705)) (node (lf 1558295504352788506) (lf 1022413883442593828) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114783983) (lf 8191246163922941165590) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 319495) (lf 3440955) (lf 999920074293493792) (lf 319495)) (node (lf 103915728511147) (lf 1080990361923141660) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 9150566947541339553850) (lf 14698504387) (lf 14698504387)) (node (lf 1108016365720846534) (lf 1130525566756962392) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 783705509597364358) (lf 3539315) (lf 7674701319752812838968) (lf 783705509597364358)) (node (lf 16174686377) (lf 116561923440716) (lf 16174686377) (lf 16174686377)) (node (lf 16175079633) (lf 9372062999808240975958) (lf 16175079633) (lf 16175079633)) (node (lf 131957301805228) (lf 7969822179145682452492) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 5973155865) (lf 16107044871) (lf 5973155865) (lf 5973155865)) (node (lf 11584834534455804051482) (lf 9150539918246993887276) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804250415303) (lf 1022413882503069718) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114357) (lf 8191327224318187470862) (lf 16712114357) (lf 16712114357))) (node (node (lf 94569275629730) (lf 1008900880973791260) (lf 94569275629730) (lf 94569275629730)) (node (lf 4765294659) (lf 9372062977818008420398) (lf 4765294659) (lf 4765294659)) (node (lf 121510733455565) (lf 1022425978204897318) (lf 121510733455565) (lf 121510733455565)) (node (lf 3195139) (lf 6789194537325686030362) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3227975) (lf 7674728330355460833316) (lf 1646727)) (node (lf 8707709976289488486564) (lf 136350985551916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 8486484170782192386124) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584129065) (lf 6124994649384040972300) (lf 7584129065) (lf 7584129065))) (node (node (lf 10805715085) (lf 3383707) (lf 990900782289698876) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 119861129461846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102157552558725185994768402) (lf 9371981940512506298464) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385))) (node (node (lf 10404369013426299748362) (lf 1144013269854748679) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 33539064504365) (lf 9372062976718496792620) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769429) (lf 1022413882771505178) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 6125057705276382412822) (lf 16712130775) (lf 16712130775))) (node (node (lf 1035923583015338118) (lf 98959670804508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954875284611965122) (lf 1035926877187637300) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1022421581366280248) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 990899680496353306) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10403029131) (lf 3277145) (lf 8191201136722760400934) (lf 10403029131)) (node (lf 97318524510375) (lf 102266661453876) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988999) (lf 8855419056655101018196) (lf 14966988999) (lf 14966988999)) (node (lf 811051) (lf 6936696424625011425292) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 6711115783) (lf 990910678431367236) (lf 12013723795)) (node (lf 31339772796951) (lf 136354475212896) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531287650886656068) (lf 1022408384273760268) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 974899) (lf 7231844330904412749838) (lf 974899) (lf 974899))) (node (node (lf 53328528777233) (lf 1144037459715145824) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 8043618181331607306286) (lf 1564735) (lf 1564735)) (node (lf 136903762026649) (lf 1022418281220735008) (lf 136903762026649) (lf 136903762026649)) (node (lf 16711884985) (lf 7674674279463350894614) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416524453) (lf 1144016568389681180) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1080981565829988406) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321437) (lf 124809335242812) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 990883188224344096) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335435) (lf 3326257) (lf 7969840204539308245024) (lf 1335435)) (node (lf 12550758539) (lf 119853479051292) (lf 12550758539) (lf 12550758539)) (node (lf 972891882211819716) (lf 8265096210403906191418) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 843875) (lf 1022439174492110918) (lf 843875) (lf 843875))) (node (node (lf 94567664820362) (lf 3342697) (lf 990896383437815856) (lf 94567664820362)) (node (lf 11216124826914795094032) (lf 16643981366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 1008923970986836054) (lf 62128917192781) (lf 62128917192781)) (node (lf 925805) (lf 6789194529629104635916) (lf 925805) (lf 925805))) (node (node (lf 10256777044238822162438) (lf 14362001415) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308765289750265880) (lf 8855247897879028072492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 48934106488855) (lf 1022420479036063758) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8191183109130111352846) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 14630469660) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685090993) (lf 1008901980754280494) (lf 12685090993) (lf 12685090993)) (node (lf 121510733439131) (lf 1022424878559035428) (lf 121510733439131) (lf 121510733439131)) (node (lf 9408965512754617893054) (lf 8191327228716233981974) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1368199) (lf 3162431) (lf 7969786163542802956324) (lf 1368199)) (node (lf 103915460059277) (lf 1144046255204073500) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 9371954898024021098554) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 5903597691702104670220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3424633) (lf 990906279579484216) (lf 3288473615)) (node (lf 3691421747) (lf 126457528238156) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 9150593986731289870426) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 7674692288364302270476) (lf 8523735143) (lf 8523735143))) (node (node (lf 1319065) (lf 16644104312) (lf 1319065) (lf 1319065)) (node (lf 105016045559963) (lf 8486466138791496826924) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 1022424877619511318) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 7010456384819777716246) (lf 8523817079) (lf 8523817079))) (node (node (lf 1368103) (lf 1144008871808172060) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 8264979113515059462196) (lf 14161600707) (lf 14161600707)) (node (lf 121510666338508) (lf 1022439172344627238) (lf 121510666338508) (lf 121510666338508)) (node (lf 3514795) (lf 7969786158045244817434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 3457357) (lf 6936768496512700645414) (lf 1384601)) (node (lf 8707709976289488437388) (lf 102266258800686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1035940071327170636) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160192310947151912) (lf 7674521151578461880332) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 14027071633) (lf 3506559) (lf 8191291220809935880252) (lf 14027071633)) (node (lf 101716973740197) (lf 131955757547606) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 1117019159478976612) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 5903633721598635327502) (lf 16175194289) (lf 16175194289))) (node (node (lf 119857170497674) (lf 112156897542151) (lf 119857170497674) (lf 119857170497674)) (node (lf 4094124077) (lf 7896017207143898185774) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584074776) (lf 1022421579353014298) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1144050661371723990) (lf 7231871356900223533078) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3825541159) (lf 98962757812252) (lf 3825541159) (lf 3825541159)) (node (lf 116561924391109) (lf 954865381221548086) (lf 116561924391109) (lf 116561924391109)) (node (lf 1144037465621479638) (lf 1022435875017654328) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162391) (lf 999920073890840602) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11476787339) (lf 3440987) (lf 990906278371524646) (lf 11476787339)) (node (lf 105015240155279) (lf 119858847760436) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988943) (lf 8855446078252865290324) (lf 14966988943) (lf 14966988943)) (node (lf 1941731) (lf 7969714092754625363980) (lf 1941731) (lf 1941731))) (node (node (lf 12147957907) (lf 136347495137287) (lf 999920076843630662) (lf 12147957907)) (node (lf 34638307680295) (lf 16643981412) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510599237829) (lf 1022420478901846028) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023669) (lf 8191075022739054264334) (lf 2023669) (lf 2023669))) (node (node (lf 10625756950164750401552) (lf 136347495727111) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216672815) (lf 9150422825756193669166) (lf 69823216672815) (lf 69823216672815)) (node (lf 8265118743802991411352) (lf 1022424878290599968) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2056379) (lf 7010609507207108591638) (lf 2056379) (lf 2056379))) (node (node (lf 3154485291) (lf 112156897542172) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 1080983764853276726) (lf 4899528773) (lf 4899528773)) (node (lf 123710025179297) (lf 1022425979815510078) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 7010555469509138186272) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p36881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad412f52718d86467a937c7290d4a1e0a936c2b504260962406c8af101944861049120a4d706fc14c826ea4d313442e58592a33f1e0c46ad19f11a9432631490c89067172c3c747898f1220ca297c52f0e39496e104837906690256027925b0129224e36286388fab22bc44940ab8066230c3ea80aaa4cf00cc0555265894e05f443288a70fed1f1e45c87c7009d498e2539245a48a013a930c8911182233292fc8730fbf230c3ef457b8af60192459c8cb11661bf292ec17b249f493c3f14b2396460d6c597525b8f9e1f1292cc7f502fd495e40e88850fb913162628064904b230441252558e6222d646088b50df921d645c8874a4a71fc4928c8c30fa9493e45c87f4a49b21843e7c8c50f9d492e02781a70ff61f12924c5610f93013c3e48876a48b49143e344a9881a04d42f485610952491e43a92459172218a921c7d90ffb22e43fe524181aa01920a3c14700c9058e2b385ba82c3058c00e8160a47f0ae415b8064a47b080c1af8338a4770a9c91cc6c905254446888872b246f19ac3c0523583c60692919d21b0b5e1a6427484e7042a08440145231877e0eec288522f859e0b348e4522d86f647aa438c8c110e148ae07080649077211c41d5229854a0a4a44cc8af113146b61bd91aca44f0fe431b48d591aa20cc3c886f70669489644485eca4474524463522189a217142c8521fa3861a6290ec7470d7e1e3a90dc68f0e2e16ba90cc4330d31471644591c4a42f1c1c1668511242b0f4c01452138daa1a62908c4af0929483e2148464a41b10b426d85b70b5d442e3bf910906a2442c16682cf239d482e3fb92098f92013a884c77f0d2e087410f9108a40f1fd4415c8b91055481643c882f910a20ba901c4d10a4d46962b191a4a4031aec43d51ff8f821e3a452c6bb0f1d19ee452867aa3fb1acc8fdc43323bd472e364828e97931dfc38d82cd059e472c2d848c989ce00a243ec72b17911ef63de88c88f83235446c87c10f7a231c43e91afa35e47e63358786a37b109435591bca3ef1dfc10c8387069d47d610c869890f7222c43d91c4a34b13642a2487b90f61e3c3e086eb234947ce46b887aa38b16542c98671238944fe3bf815b087244fc8f8c77f043e056c1a851ef80ba01840c151ed8d8e45e28f5c74b0f25222e46a88d90f821ef4463887d23d51efe3df888aa333013c8cc8320a3d716542c9866b0dde1e028f4c0f50251479e35d874b0f1d44563569114a3cb1e2c3d951e38a9e149a2c0c6ad23aa1e3a2bec57d00c2160226ec4dd09be00a22a4c77f07121e7a2a1c5490e1a150a8f0c6c30e960dfc3c851df8d8e1a62218c435086200a28eec78123b746cc8ecc7470d7e1e42318c61f0c61475e21491bea3ab46cc3c351d38c46189c0e848a18f82228433d48818f7e22028e8c8cb10f9473e21c91caa39b02140ac91cb886e00a28e4c42f085600a28a0d14110f9471e012815e912f225c46d51c58dea1e3a8e1c6250c4e00a242fc8af10bd470646488cb115541160f681e7208922a688688a8a37f1ad48bc51bd91b21ef443e88d50f82231c3c086ef0b2146ee35d8790a373064c0eb51b784320a4a8dac0a9092946ce8cf88d4912f230444b51b183fe0a6c13751af8b221bbc3c251ad858a0cd28d5c209058a0cf28d4c13d0245469e34f8780a34b231c3c051a390a6226a8d0c87b233f235c4634813915e204a8cec1cf0d9e074a8cdc03f039e1b3c8ac5199905a1f2645387c8a32f07bc0c581b8a32b091c04f519389c216aa8c8c0c302f1463e07980f10e394636163834aa3171b24053809f0d6201ec10d8698a3131cd439b810ea30f1c3c38d85408a5b14b4299871ca30b05040325183831606da8c0c35f2249059e8bc86990efa059a8bfc1f103de095a815c405081640aa8bec191044145ee209841508c945e63bf82130d3145de36684290d313f860ee81e31fc145d601f81f300c945ce0778106a2e307a418d516f82ba057c1a4916d8b4e1a628b5c0ef22d3050408351678efa027c0509165841e1ad48b1c42d0d3114ee29e853b0e39458626d815ea2bf03bc1768106a2bb027c05086b504ad1fee46287faa2b307bc8ac515b872e0eac1d09090a2b300fc0c581d284f709ec8abc03f03e20752429c8c310a51e263e088c70f11455641988390f821efc46388810b261654377866b0f110ca6194832b00c9454e8a98789118e1f0441988b1066a19dc37e51538cd219b437e8335116a230441b515181da04328a7c4db0b6644b63be85d12259453602c857ea2971b5424d514991ae20ca8a3c2c50e960cf48a2d1270f21450e89985eaa2831ef446c513f8e3616c2883d1070b6144f61f98028a2771dfc109836f069d448e3579122a23f187439886a9223d44e62a785eaa26f1f8c45c87d8a26b1df421685aea22f1df488b5133a21a221a898c1b300c944be3be84e10bae44b621985a8a2571df427085d7086616c2894c72d0d5a0d943c15125a24a1f0446387850dd61bc43c98337224f236441ac8cb1069449641988d5066e1bdc3c95123811a08ca890c2c10669447e0d1862aa23b21ec43e87c10f7a231c46c911b8f024466333878ea22f10cc27085b0a22b1b0c0ff8791114719ec46c88cb1145444e162833aa22313342c8510f8776104c39a83daa21b235c46a510b8b5e1c6c1a851098b5e441e27384e90051) (ReplayFast.packedGroup 6 0x4e1e3618794a70b0dbc98253838e561e129a2d34506754e06107825aa6ff083c149537d82e60eca9bdc20f0d314de60d182d696971a943568b4aa6ef13342c95375879218aa9b9c53b09294dc616384e523194dbe1a1871ca6db10c434c536b903220ac19053698f0246cc3c9536789ca0d429b2c75d0e394d8e256936188524bae36692eaa6bf19d42c8535d8da21e7a9adc07500514c563699314a6b31ab43c053578e5a1cac5e353558d862eba9a0c38726814aee39692baa6a70afc3969348a6a31544293534f8aa2480a88ed11d23894d3609c8122a697103c92253498c3e1d3c45a5347858e0d32445c88b0f254d1633c8594a687087c1a7534184324b9299fc367267b1cb43c2533b8cd21e0299cc12923d203dc1a653378e421cac64853358f96231a905d20b02f14cce3e387d8a663018c02f8586a3c7132c8f1532f8e424a52996c69704b54cae1628336a653035c234532786ce0d845e0532583e60752991c05b00be060a990c36706d22c7a90fc15b02b20d2490f531f8cde1e3a87fc51f21fd4c7626d9318a63701642635319886616a298bc39b0f3d4c561c5879ea6270d9c0b8531180b2161a987c38925ed4c361018338a617132c277530986d21602983c4db241a16dc0ad88c0a60b084c1a55303858e1c72980c86d09e54bfe20781ed248b491425252fd8e7e1c8496a52fb8d4a4be63948780a5ef084c97252f5843a4bce10f84dca5e301e404f52ef8362095a976c4cd25b1451e2169146a5d70fe424852e98e561d242a792e7910e17b2972c36d23194b8e1c392aaa5ab44742c8866b0ce24b52970d1b30f1d4b7e39988b4a5b31cac888911d0b22236496c52dd908e218a443c889110e1ef4886911aa5b744342c892d98ce21e3a96bc3e10c6d4b563c792d391b24b463de8780a59f136c28852cda3661e0a965c6cf0c6d4b261b384f50f0621be43788d0a58f1adc34c5217a42e2342962c78324460cda961c6cb0eb2105c31b52c18d961d6431b52bf89b21442058c21b01620a4a95ed1d10b214aee1b38782a5731cac94a52b78796211402752b589b60f542db8510a56701f405b52b1881e232a912c54f22224892957c293052a085c0e952ad903a1f12955c21906954a8e9518594a5530b4400f815ca54f463c08352a58f8a207414f52a3a3421e0a950c6ad0f0544468e887bd22214a7e3ef87baa53b12b42148490a5370aac1548064a53316dc94bc4db0b514a563558780a4ef082493b52938e4246c635591b1252346843c0527786c21e0c939d223067149b62ab85eaa46b037c0c152338a62161290bc7bf0bd546c626891ab884a16428a3c5b50b51441e15982af00c9235e07a812291971f1440e82a089271a2c24948c587760fea461c7b50f7523061679216917f00e494940958056025245cc77d246522de01d929091631df488344a9819612a2457c37b228d22b63be9276914f1acc939489f8d6649b244ec02d2469225635e91b0911b0de48d541a7805a069a0d4c02d0351069601681a4879b00bc1e643cb805e0f2a1e7c02f079d024e0158092811f00ac04740918056024208dc0350235046601a8118823f00d408f411d806a047208bc035022d02b601980ac815f00cc05741c7806e071a0e2c03703890f4601783d0835700b40d541c9806e07221f3c03907cd0fa601c83e887cb00e41f243eb80720faa3f6c8cb0fd91f2e46b87ca90cb235c44a47b9914e1ee2403c8a7100d206e453881a8fb7229c3ed4859914e219242bc8a710b1213645c884c900b22e440247e391721f8a423c8b910ad208e4238822901f211c407486f911a21ba3f7c88d0fdd19ee457867a912322bc4564885918222fa410c8c1104121b6460886c90a323044484845908a2142434c845113d219e422886690bb211442e484b910a2272421c88510852076442881c9013221440447ff910a1ffa26bc8c509ad1ede46287b6907f231442547eb918a1faa3dac8c30f69200e461883e8f9b230c40146fd916e1bf23e5c8b10df9135e43484d6809f1f3402747c58f96013a3e1c7c5009d1eee3e1804e802b1eec00a47b98f7200523dbc7b7002918ae30e862aa35300f48d448938c46224a93dc4af24f548ee107923aa37300fc8dc519b83de466a8cec03f2339465606c9194a3d300f48f451938efa464a8c6c77f2319460e0f79182a2bf05048af41cf807e073a0e8c03f03a1074e01f81d283af00fc0eb43fb80820fea3cfc77b0f3d075601f81d48b5b1df42d645ab8efa16aa1a9c77f06a516c63be85b08b531df42d445af8efa16ba0cbc627032d0f0631283c08c7f188c31f4125807a0492094c03d0251049e01e8126816f00ec05b4123807a048a31ec6230c7918ee311863a8c73188c31c46378c4618da1a5c77f06950d363bf834c869f1dfc1a743518efe0d42906c77d2419486e3be921aa3a700fc8e947b58f6a0052949c40124c54a4605b807f0103020434c528f8b3a0582946c3fb0c4a0efc38e44e58d22087c10e871d09c7138c2728028a5171a44347808723854a2682f908905fa3daa943d0d70c5e41d2942c03b007e0a42941c6a9034608b2940c7570d8e489e3119226a4ff01042a1527d8c4e1a440dc82588af740b43148fea8af315e42bd527b8d8e49e62148496a4ef1cd426d871ca4eb005c00c815ea4e308241be9270a4e7)) (q (ReplayFast.packedGroup 6 0x172461947c98f92156a96ed2dd0945525e3e2882f22e1525633e86850525524e0c982d0a92303b4083497f8ece18a44bf548f8866125aa46c7f502f9522e0f981d2a91303b40945487831606d2a42c0d9013d520e136905ea7c313449f05481859a08741a5547f827e041a983d307241951f635a825ca8f7056c9a15307858e4c1ca3cc14322e551de3aa8636a653037c99454758dce0eca899c5570e7e44cc2f6547381a24aca464c697043a23242d44bc98e362f22a38c697043a087c458546f8e961e42975c429095e4baaa36c1f7037951ae3ae9370a8d3008c0dc54678c461d749c6c4d9271951963a484d125a9518e966878ea8c3211400a545f8e3616642d2910906a551768d08596a8b7008c0e754598bb21e7aa2bc7590712507aa2ac35107260d4aa29c059024551463ad85d90a931b442a44bc98b6210e45e4544f89c21502a26c1b1135951261fc875d0a8120ce3a48832a88f169488554458f8e4962a21c077069d45de3119176a8831b144e752f98b9e451a979c37725c9483e062829d011e1f3c40b4b8f8f2219cc19a48a19142202a5b9c2bf0f952dc612b825d0566028258ac71b28564bcc1a84b11895a483a43dc69f25f221ea4e3c70f05e5270e34f8786935b0b1c1798141021121ee43d869f0f021c844d649c18e1e0d424d6cbab0f5e2e7a43dc69f10f61e0439087291755222e886879090f721ec94a872914d521ee34f887b06aa1e1a43dc88b0d3e50fc43d8b731626271a43dc88b16221a7c43d8b15135a2c4c3c0872916f526b639a88e7138627244e692b50b6e136c906926f0a2226b41ad83d301de1ad44e08327020a441c5b1809d0136019401481ad05920bca5b1c25f04b606c410a8028962b2dc44e28b1386c21e1a43dc88b0d3e1aec2e3887b0f021ca45bd81531399222e34f888b0f022546394872d16c5222e34f878728822c4434f835513220da43c086eb0e520b1c39a832705e604145c7837712a2171c4454951970a0b1c5898349162a1ad40d9895117324ad40329107013a096a589c35104262c4a445c88b02920d441098a42971f4e1458a4b898a222d7e386877896231a7ca1f8a630d3e2c448d394430f0d2d76396835b0f052c46a2283771712153434f944b171e2d7458892950f0e1ca41aa8991231a0da41098b1496231e1c1bb8355132246341b4821316212d7635d8b5f16ba1d242e49447226744cc3c74b8f9712153434f86bb0f0e1e0437587290a062e3c3c788df0f7e17ac24e9448915322a43c7544b8d3e1cb43c054458a9a2e24a209445171e1aec3ca88df0f7e511c34f87870f0217ac394849d170a51262828429139a11941b486b51629511e24f85eaa88b140ca2054438e5227341b08b7a971f170c2e485c7263a2e3a4d6c9c306be26b2589cb11241a2c4aa20c69f287e298a9b8c77f26e12e2634f943f0ace1e043948b88a87f1cac3c0543d898e035424d44e38046007409084e2a87702f40bc5439a2ee0fea07cc0f901ee1c72a1bc075019e027c05080b726f710a436a937aa86b085ca19c1cd0d9e0a3aa18c15d268202daa17d4230f7511be237868308cd50b623184510d3150ae166821d06a150a609f8108a84f1ffc427428b85164deaa12c8630945508e3e681c504c202daa10c02b018e1eea3f4c45507b1126642e87e88927124c24c4f97807200d47cb541f8d961e7aa0ec05f0b09506e07084c6a83301642c2541788b6131a94cc1170022071293cc42d25312d063689278966f19f4345846a96672cdc2ab855516652cde59b854f16814dee35a937aa497190465748c3805a192c320924a84e703d48d4420b880a1f1a103c40f0db209bc13982070416030446154158d061a5c12b445d86460eca226c44d08ba1a62a09c5850afe1cd43aa871ca823184c263540f8c261612a06c3bb07b1502e07d871ca813063c0dc540783de073aa02c6130b0d500e289857ea80303bc08448838fb6220a9ffc07701414ff6041815ea7f70bf40c381c6a7f301a493380910f9e1f5a9fbc3bb07b54fd603480aca7e7140c08453f18de61be49f7c79127db449c19a53eb83ea06e29d9c43127654fa62e3888aa7cf04b49ed80e50fb21f8c08c4013a412013c3f2885d0236004c1f253e5881a17a40659262a7c713842a252fd8b964bf29f0c7430aaa171429250dba1c6436c2f3901ea7bf199c3c853dd817e02f480153db80e2499a9ecc0cb01823bca9ebc7e3022d4f5670d862f1b75212e99980ae8ccb1f144258664a7a7190c2a88c7aa7a3401c9e7d0a70bd24292271c4e30a894b2639692c8918b104c46253cd830e06929e5c243036d4f260a99276a78f1ca48ee4b3d8d4a1ab459e53c58996285a9e1c36927831ab43c353bf8efe0b1c39b83510d221c729dec143021d4eee109834e85870b0c0cd82daa7730b3c1a853b78a9e132c27953b581ae029a9d9c6cd0d314ec603b815ea75f01f40af53ad819e029a9d5c82105b14ea615f9348a74f1efc2f653a583ce48229d1c7210f094e861b4939f8e564a829bac6a726e94e7610c8352a73710942235397a4124e5a9ccc73f0f2513ae07e84eb0042057a9cbc8770ab949369268092a72b03d409253938dea19c42c853918f2a1e4c33386eb0f014e3e39f9368a71b1ce438e538b80b20422913c6cd0eba489a9c4c2bf11694b66266873f25b1) (q (ReplayFast.packedGroup 6 0x56c484c814327b63c2c06780650836424c1db83e6ab9b05a401580cb2ae304b4ac44775803204fcaf290972b9a5644ab88ea1081e03bc7dc80ed1ed60344785806b005602e401a80f301e256d46e18dc524ce1f6484d87c7025e04c484490992ab6140c305952f0e3a1d5c8a6476f8ede1dd48c755cdab9a426402e813f0c2e060aae6c3fd00ba579484b813f01da3dacae690950826424caea851d213a060c2fc909aabab00bc0768f6b026200d4ada80e302321f94ad09208ab9b03b47b583fd2bca425c011851f2b9a214cad883eaab9b573484980ed1ed604c41fe805d006a56d400e94212bb957360768f6b0a3e0ff41db95cd005e03b47b58131006a56d46e18dc52ba9579609f80df2136183c0c155e3887656b2af0c0392889577e3018182ab6318b431795b088af115c05055dd9d42576eadc909aab43370c6e280c72b41576623b848b212e030478555d7a6664f6aa8fc0db2a3d57563dd94212b430304ad055d388ae0f62ae8d59f0b05097e23d909484ab0954342825eab43568475055cf89164272ae6c85307c9572e22d909aab931f9442b83e4ab6b56d40f69088a26f44dc08b55c7828a55c2adad5b503ce0bb481d55c59d42117c84d55c3803a027aadac1d9004656d2ae0cdc31b8a463aadfc5e90bca425c23b909cab7b16742dd524fa49e05f2addc3b707c956e622f80a0a9d753ac0bc55b781ae0282adac1b903ce40eaad9c43b087e028475055b183a6417aad7c0c7087e0242ad6c06b012156ae3ad85dd26b94976096925d023156a626d85aeab4f20bc3f355a580d2568e05d9266a40f05e4903831eab4350dc785559f8a06426aacec075019e0282acdc47b212a0edc29183e4ab33136c2d55597928a0192acac07722b9564e07793f2841700e4105559180320192ac7c18f05a1563600b8064ab17463c0845589806a482aac3c1072312463aac2c45f09fe0f5a95bc7570eaa0fea2bcc039076e4ada16fc2df037112e625c8578ab071b3431c558185d645a2abfc2eb22d555f603c807b0d3155ee20e813d0a6a15fa902c561240a0c82a43c1ef290d55e64f8835b13bd55de1db862f07cd55d6034843f012555ce067809eaae3035c032524d880e030421f8069249a1292240c47509021a62a08c41d282155be1ff83b707ca0f2c41f8854aa831b54aa04281890a123434c427984f20a0434c556d8a3e0462ab5c227012555a62fc8182aacf1f14ab2c82f06354e960168131006a10449d2556383ca0bec18d53f382864fca8a6c05d229906a60ed81870351558642b9209000a0f92a46c0c92919557e01784092411557603880acaab70bbc28694b0aab326ac4cb837d132154fea9f816f02d633c2aabc6910c4e5524050805b01b206e412b55559a0e17a46844e059c0a17a47005553aaa205aca9053e7817a4f9aaa8cd670bd23592aa7d50f2941552634895489c1b38342f28e04aa9b17a46ef554b817a3492aa4c25d2a62096aaa2c6d91b0553e62819526990719246414c6b8c465514a7c83c918d6551e3208c66aa8b194c3218c650792322a008c0110349550e067954180ea02daa66d50f299954fe6ad816919fd50963e39424aa7705bc6818d0919da10440f6953aaa7b37540b78cfcaa7700bc3b38033017a4662a9cc6912946096aa9bc035119554d69048767105a0c82a99cdd502d635626f5cdeb02d6358aa98c62727d554be0a185030b0d54b606680bf1a4954ae06b9529827e060a925c6231966492c6555527827203b4084552580be06cc08755238c1a505aa90cded0bd237c2a8fc45b014154760f381e11b29546e017802d1b3d5466207840b1c21539606180cb1a0d28aea728a2a9403280432189feaa2f0eb412b55158a16117c1ee4c73995e32ac3248ca898df31bc6395513817a1f1ca88c7d924cd543e00b805101415436343868f0921542e17694e6aa1300dc0198d18a2ff45fc0e9550783d607846d654bd882e52f2a82d5051b0e36442f18d82aa0b541471085e51c5554162f485e71c69540e3f28118aa03389ca7fc6d91ba132be3118ca7195e194c65654b38c4652caa7ec12d29223512a7dc13f021d53e63118c91189f321c3208c8c989b31446278643189953de08c925fa4be156aa7ac0ef021952cea5994d129e719243298a2ea9e321dc2b054efa2e6014ca51549182725242a76d251015953ae3f894e98fbe045aa73c627294953963118a270c862892a71cde10ece38c2a70d4e1199e194c66a54e18c86192466854df803a0282a6ec6291afd536e0968118a9b300e401a8d40a9af032446554d5814231c600e8106941328243218a0698df188c638864318dd534e38587170a8e11dc2a254d18c46533e51b86431461533603280972385532e311862703a553266c694c79c4e17a471854c58cf2165aa61c153298317142688592a97f189427f83daa97b188c312853107f552ee3e7808ea973114ca5bc41907b152d617e8d30a967188c51eca33147a190451c54b18282043aa57c04f108a0f42a56c41901b6115c26354ab9b1a342c0b494791ad1505e06d9416a91b1f1ca4652ada55a0a72a54d197051d529e01d8041093552960fb81b88847387c71a851f1a990f1e35383c70846111aa51c0ef294301dc8e1549f80b6037406b927ca93b140c9de549b8d761cfc3c854998b96171c6154c299852) (ReplayFast.packedGroup 6 0xffc2bc431d825e0c72464c21f119154e633f9538aac300e4ab053d38aaa4f4a9f2c13527c913963bf84e4a51b010494651458e964512af6c0592801578e09b95ecaac71044af1530b8e564c2aa4cc12d2ac5215e39f88569853526461455578cfe555aa1dc13328754d36076934ca88f1664a2353f18cde4fc2912c5c5244949f633f927caaf70b14afb546f8d7651ba08dc131023555ae062956aaaef03049335575881655daa7ec0c12ae9456e21b915aa7f304d4a7e47e981764fe23edc4190fd110be21787da85bf07dc16f45fb8bf655ea9e6c1db2799527e33f949eaa9319fcaa453cb83ea4f2a9eec0c127b94f6606693d896971a7c5a554ed817e0a7ca768814aa83033caa0557380ea55caafcc13f28014fde20993f6a97f106ca5f541f8eb2507a8cdc18b233545161bd9145235957de101837b0669228e30f88a323b14b4e969946eab6b0b2cada55f5a59a51baaf9c83b11a61e129f7c6670cda4fba0a3c1f9028d57c6367863a85df050408782ef2b1557be20680cd0f75509e06d80a68a1f102c31480a1013e10ec11183d1284e069a27ec4fd0a1e1c7208dc51f01ca046aaf6c767063d18f63ae863cabd700e428f80138026558400187e5023557a601a81310f8d069e0f08629030e069aaf3c683092d579636a8494abc707b409b87c6abb71acc374484d8212043c00e95910366027a005c02f109a1f1c00583caabb3036482f55d781a64acaae8c68d0d2e126aae7c0db08b64ffaae5c1432baa0422ae2c67d0d1a095a40dc81b0fed57063ab854aab7f0214041869888af036c22b55b5859200a2a03c18b280d56ce36384290d621a62ad8c8b12b43056401453038efe4c0a13cc2792b3f034c45b559b8aae1da437a84eea383470436d5585a5760afc99a54198a221ce48b95137a7b6039489b400da4a21f7c933800d022d0a5602e9418851b0a54346828c897312e4232556d8ec21ecaa81c35f13dd119e9fb8466a21f470c88783bb0e3a53a61668028a827233c3ea862aa81718941ed525d855a48e28adc021004a139c0ae85aea13b0ec4374509581ae417e03b809e9b8b1a7c5ae48578e42518a3edc09b042a021a3b7c209115d12e635a809f08dd0f5e1d78778847b0424a338106809b482443b855e800b00140768f6a800b001402f80631b8637140268513047a04bc098908921321dbcae8423d809a0014031851300be08f484c95d10ed60f5a18ec31d090b53a441343d7800a0134289806300be08f484c95d12312570212fd58307f503f607e940a847b08f41eb411f80d2047a11ec04d0a3a427428f9095000a11dc84b840d09163c2caec8035022256d407193db0fb21f8c3e38117005a40ec0fb81ef25110136026825f1ffa18649918004823f02ec048404d84be3ff400280e3212e08f4026812f0262422484c81f320be12148ad8303023d121600281f7207607cc82f805b00c6007401287e70fc21ffc41f8485212618a4ad983d1035213b416994fa890b14141ed423dab42103c0778fb9006a001402d95b501c600746e18dc50972424c08c87e50fbe1f6c904956128424f6c01690951d42027c0508f0b207612342428461047a1a6225cd5a1006a56d407187752a05097e12f83d781de3ee212fc0e329b61f9442b93e71e160f5c84b825f009612e4ad89092908f061c0e244b988fe566c84e425f87ae425c01a812d01c6536c3f293e71e1656d4ad89093005e48241ff825e87af00d409680e329b61f9425c87e10f9e001403195b5004a032c92e85e92132426c3ba90932b0a13fc75095e307ad1dd60178407241112e6002805b2b6a00740b48ea12136576c050909308b600bc84b80cb081e4822002d5b501c600940768f6b006a1dd47fe812d000a425cadf8f0b017a571484c95d501b63a8401584b9212a504ca6d87e524120ffc4239092a827144c291909d0bf6567c8a644b98eea3ff40778fb9000a425cae29099028655b4adf8f0b01da3dac07980f1003200946e18dc527ce144cae883fb0972504aae2c7751ffa56fc78580bd000a425c0768f6b025a03bc7dc80352b6a009484d94b9212600bc20495d6aadb1dd47fe95bf1e1602f4002909701da3dac09680352b6a038c20a841d0832425484c90932ada557c3f255bf800a425c06a95bf1d42572cace55bf800a425caea90992b8a424c0768f6b0eea3ff409680ef1f7200d4ada80e3018605a4ae7817b2abe1f94ab695bf2129575600c8143083a0192ae7d5c5212600bc0768f6b0eea3ff409680352b6a1fd43fb87c72abe0ff484c81432b21571600290972b630094423d4b9213500163ba8ffd01da3dac0778fb92b6a007420795cd1d42573c0179093000a033caed4005ab9e001420787751ffa032c0778fb900463c2cae2909527b61f6442395b107cd5716ae7802f2126009420995c507ae142c84d55c5ab9e00bc84995b501de3ee40768f6b0eea3ff420795cd2b89573e20787751ffa032c0768f6b025a03bc7dc80352b6a1eec92895cf27b63c2aae7c0ed1ed61dd47fe812d006a103c06595b50f76575484a80ef1f7257347508019019e573c84c81432bbb105c03255cf81c656d40768f6b0eea3ff4207812d006a032c3dd95d5212a1f7c08c851d2b9d57560768f6b01c61dd47fe812d01de3ee43ef925110a656d420795cd1d42032c00c80232ada)))) (q (q (ReplayFast.packedGroup 6 0x2f82b90cc33058a2ff2701c5511c055c7e101835f2dde488c19a4cbb8e4a0b1461e869f0f0223344428cbb2c5656ac6154cbb8e4a0b1461e869f0f020bdc3248c3b0eb256ac65d56b7a83e1b2c3ac85c325ae5adab8ed4f5021a0b3c1a65127a24e0cf2b8dc75d07f25124b8cc2730a955c5e339833c916722cc45a88d9119a4f7ab30c8852cc20bd4b155715a2522dcc46352698e7e22928a0d269228220cab89c6bb10655c46adf8164ac3312bcb0c55b780ee56dab87c6c7095e57cc9fb8464ae1b56fc0ae570b90b2128ab70c69705254e7e1af96e1273d5c26346825aae0f1acc12c53dfa7be1e02b02d6032c0a16a2b82c8c7221a45245c757038f021e143568b1d06ce26dab80c6b304b55bfe35f8630985330a461f56fd8b962b62b41c3612d055bee0a98a2ca46f47443de92372c415be61be969eadef1ab49b45273a4e61e12b7ac5c325ad5bce3298ccea92f07a4a4b4cd58f025bcc34f8c3c9977233465d86cb283e170c96b8ad8997723344388cbb19aa170c9ae56f38f021e1434f836114515bc61b08784a5af1d0c2a884cb10e24b5c29256ef86be4e7a890c35b22412d76160933516b95bb68d09376ad73233497d534f8c92328266accd50c925ae46504cd599aa328c3a0934eadd707c415d56e996961e02b73c70323060bca65dccbd0c9232eab50c72517224a54b508725173e4a54b6988ccadcb0294b0a807b0b5d5b8e3ad871cadc3488c91e42e385c61c72b6fc5c326d15b762e0912eadb7549c2a356d98da65162b6bc5db26b951663ad9458adab052489556d387921c94436876709ed228e35f88a2ada31b0c26256cf8e1e1e7ab66d65711995a0e3c29683118d5b2e1e4969aad93070c31846fd8b8610a436384af25d64dec2488c3b16f20f848ec86bf03861bf2b63c6c7095e1ba2b62c5cb25d930a661492d8ad3f1b0c3c85675a43659d42d755f3895e5a7cb28488b9116231a9f8d2fb1449225e3be86c922c91bf644b86308cef19dc37e88b51076236c5c746778cee4fc2890d5f3224147d636491f4a5b330cc96c8c3ea8fb1b24a3e56c38ef61b4c8fa56c182b605648e156bf8b521c343cf56bd95024e2454b409b895e026ab5dc3450d31585e2579616ad7315443a19202aceb139c27496750d31594635884af2ca15ade2ee8ad8ad6b12bcb59c42908d15ac63c092fb0d56316ab57d2fb18715ab694f811887ef0fdc31b4b738e8a2dca3dcc7b902315aae296857cad53132cb2d56a79cee407421f901aad4b132c9a856a3885a11aab50c8cd110a58aa3b1c86d0e5618741e488b50ec613ba411c82311a5026e21486c70d62124493d93f7013611a2b4fd5730929026e04d809d016d5a76abe80a4ad371334b4cc8cd10da13d2b4bc68f0e39454e162872b22a55a56208804cad2712b430d42cb85920b2ab48c1530b2d598639584cb2cc15a3e21985aca2a7132c8a9451b8a3622d2b46c30b0ef15a2e31483ccad134fdc2484b5f8e0a2d7ab43cb4d0c822d4ab42c7070e1e1de28a9c75122a55a0e8a491f3099a054cb37568189c244bc30494488c7f00fc020863eacff1a5c12c567d884a111244ac1c3112959ee0c581d0acaf0afcb2b5679805e13d2b30c61f2cc159de8c7810caceb086c10b8028ace710e421b95b5005206c417947b98f721f92b38c4e10e3959be2cb8679067158ae392962aacdb19e419d52198daa4862b35c1490b5959a600e8108accf1b5424856658b2e19d445a5663a9ea3f2ab11c15315dd587e10796232c3e466c12b56618e9a22d2b2fc1110a95597636587590c71596e2a884f2acb31b44b2156578e4a4eaab21c4292c85073610b81cd032d119e237841308cd5956010802502b94d463a19350aca712b4b28c42908d5593e34186e8a2c71ac48b153898e8a4e22b26c75d1125592e04686af046159260fa81b6ac8f0504a00564584260b1c1b88350ac8712b424b547184320d3a5e4d47117920d42227c44f08c21a62b20c38d273958fe266963a9f8f3f1c75a8169202158f67e5901502d23ae2b1dc4250b2d58e6abe80a0ac6f2dc403b825cac6b036405356338cfa1a2c23256318eaa18e2b17cea11ff9471e01091c6ac5b3e8c0b68e729d433a840b48fb8ac571d0c2a8876887ef01041fb8028ac53036c82f56278c923382b12c08500ee11aab11c25b2b3a0a32b10c4cd0b2d587e12d959d26fd46a638d83430b5d461e8c391a90a95587616695f706a5586ea388bc906a5586635886c7085249ec248957327ee11a2b0bc4290d6249ecab9846aa57b20cc26885cb257a2362b0ac0770149584e07789ad036e584602f8108a4d71b14374926b1125271e37f89c6a5df0844977560f86f62a42b06c42d0d62487ab05c6730f21582639f874b17dd0b2e38d82cb239e16c2b03c433243d581621c8028ac07139c21b85a8ac0310b48df55ff8d66084c12b55fdabee50aaafdc1ff250551f610786b30d3147b6359843323d94be627092f8a7d71ad4a3e93eb04b557de00f802302bd4a8e21292a291430a6c0ff88a10461510e052807928854b361b281ff053644a4941880f901e234a262d2cd0f21130e26184c49907194c6415205826e4812461c64d11854ece31193b2802700d400953678efe4d9a90fc77f243d230638d88c0a5a71a7c96955f58d3e57d2af5c4032bd555960f295648af3) (q (ReplayFast.packedGroup 6 0x48a6369922899ab1bf42768cd52e394b662ed941e99ab1bf4163834d0292520427692d919aa584a96cc73b0dfa463434682c7069a520427692d10f3e1bfcb0952d18bb61cea33ac67523e65882703c1f92309335637e918d0d1a1cec37f87a70f3e170c3928cd51c0e1334392859311022344b744e078ca632e266accbd2dda5ba2652c05905752f3e07789ac96c34c8c1d947638cea5af239dc73b099a16243a286fd0e4a13b43b18b610b7628b465292f706da2d24a4083692742433c6fa88cd116a0bd417f90b320ea0c8c0e74bc58c3a4cd497d4b618ec61bf49a08ca496630c4415f836705b11d8e39d92d90ec6162427685bb099a1d143928b6106fe449c70388db11b24e243de8bce913f1dfcad947638e761bf410c92d92ada0ab436492d105260a3cace9197113e4d4437e821907462cc40a48353057a1d8a598c4cd0e4a335446391f32c7e165c5988bc50cea5c529a8c5890dfa47dc971807d059e057a968c73b0b1213b42dd86fd04320ab4364829325a20dbcab99650a5a3086436482ad250a1ac4971922f25a11d8e26687252d622334578876315794b6639d87450dfa1c949a0836d058e0d340a49192a3b70fcc1e05193a46e29a446c9126a28b0b3c0ac834c99af1d14463910d224e29a2660c7450e4a29a489388d90f7a5c0a652c725145a2f5418882bf267e0d9c5c1d3ab11991cee3b087b30e8a1bf439284ed1982335c2be873b1706334c6528a2d0c3a1a9426585510f0256144668bd5110a22d497b836d2c560bd45a4836921992e0e5c1874522892e0e3a2872523265ac4463910d224e5a845c1519389da1bf41b692f7058e0d348c686970d0a464cb87473b99ae1d843d984ed0dfa0ab496c85c104321d849a0873b0efe4d441d191db24360d4c3879676a3b7052466a91db1199335627685c10e4a33541889662a5b31ac421692d8a6a31bf49a084ed29ea47da8edc88515020c44b158ad899831d1437e8cc11972287497d88cd118e4d448868bcd224e4d045cb4cd78dfa1c9427691db19a628b43528781119a4d445ea92f706da0b1c8c6948128f60d34346864302b2584c66b86ff07ed4d4618883672cad476e8ed84ed2db9476e3b087b30e8a1bf439286b1085a476c1aa836d074e4b645b0912711b24d3e3de8784a5d70c44b2b52d98efe0864364928523ea1c64b608352a3b710b435887450dfa476c968914596c2449c46c87bd27e24cfc5e7d2fb179d2d864c88b61228a0c441b396cca5a31dfc971871923e9476e37e84ed25ee0b1c1a6912f23271674b0c5145a5f62e7a893c37f2d3d335694a8bc4987713849b24c2b8ca62bc2602c2a52c3d300e1bd82c50b5216bc2e18149224e1e4a5f9ca290ca628925d1c2032289272e011815c90ff13842eb971b22551bf639286fd1556272c43f87a7180a1a7c3c088cd2d6e300a43fc6fd15562e8c4e5887f058a1c945728af5099a1a7c3c088cd26925adc5794ba38f4e272a5c8c8cd118e22d48f9935e93972a5c43f87250e8a0dec6608ba3099a0b1446688c7116a47cc33a96fb2c4121fe3928b9113961e9c602887f17e5272e5c889cb15b2132c61588cd10e22214b30962b15e60beca0f85c326a130ae39296f113412e465c88a9697e75bc44f44b9193960dec652837b0e4a2e445d1d6f114592e46265837b058a1d1439288cd116a187466949cb93965b64a2c87a70d9633541bc8ba30c922e824e5ca9706f62be207cc0f9025120de27085b117e6464a37ecc2b0dfa1c9441b8b910f4e272c61d8cd5980a300e3248c02987730ec1b09153269e328a61dca290c92289a4e5c4e12db251642ec868b0b6205244e589e9180a2da434f927693970b1466a88c722920cdc446836113952e4641b8725172227a46038c0323b65bc2614d15904ad2e465c88af897e710b42e04b91858a1d143928b9106c25c14b784b91906e289c8ec8c3b11b120de5c8941f0bb21c945f989e9106e2334b784bf393420d848a98ad897231d843d9872506722e444f48bf32de2132c2a894c497230ce45c88a2d194a0d848a94b91858a5c7c3a2876109da0ce42be86230efa1c9497585c121de30a496885510d864b645c852eb858a5c7c3a283390c461c9461492d1112e19bc36188b309962e4219cc72525d627a460383612de21cfc463910d22921e4433996d506714bae392874515f213b497596dca5a31e44b0b88d90cda4b42975c6c50c461df48b181fd2c2e199c9b485c325d5585e3c8914511b20d8461dc7bd27e130ae61d8c2b0aa2132c39296af298b4c044664c3b97c21bf43928761298a30ecb0b87a70c9230f2b0bcc3f23ba1a9461c54c5a98a1764a0f54c589da1ecc61f96af118e44348f585c3225e4bac2e052d38d764b4a701c0bf119530a63b084ed0afa1c9459d8e0318514b66219947c9977501c31d4c2996922cec26588b296874564147487f919a19246018837a83e1b2c3ac85d92dea2fca37ec72509da16ec70386fd16861334b418745116a20dc43f88cd197630a44598cd50f4e30fa614c153185132ee4598cd50f4e28b2614d4c506792d0e37e84ed0b7630cc50e8bfd2e3e0d845a190cf06e60e8c5e6831121711bf627685bb1c12382c39287610dee5c84b4182c519761ecc96c8c3f18521bf460c92952d360f2461c46fd8b861bf4b0b4cbb8f4e32eab41c9e92d06) (ReplayFast.packedGroup 6 0x1d1416286750e8a1c9426689d9066a155c4e884ed0ec20b142dd88f50c3e38bc4d292c30286161a4ecc7a913a303ac577872501d61d1416284cd178a19d451a49c986f22d924e2c0eb19ae2c2a33ac153099a5bc446688c70cea22d247acbc5116a2334476c7810d3e2bf2473c2c524b51ee63c092950d3e31b23b7c5d32d25163e63b85c718fd12f610881ce88431b1c24a433d893e1a8436d4307a44e2b6a0e0c77d0c461b3c8b241558efa4862075c7b901d651641b0898e81d751641b0872106f61d1416280eb02aa07043559660838310cc2104155858a0dec3a28721060e222c26480eb085a1084333866d115e05242d885c30d4a16dc45d945906c24cd4afa878b065e070415a833d140e155c3b4830b02a9108644584c926d21e042e188c70b6244348a496b6867b1ad415a833c83831d141bd87212d5251641b082c52cc64d9451886a523ba2f4a0aac38f26fa44ca075c2c506f61d143908307111622ecb54945906c24cd42f095f50b7a277c15a8421097a449c3b788db11b2237c07588250f7a1efcb4192fb11ea287c0aa85c728ca134c51081c0897b27244ed89cc88431ad419ec6c9041e096c22d86e8860f51641b0872106f61d1416283070d56108494a93691116231c2e184c9221a45243c88673067a05242d5899e860f51641b0872106f61d141628b1f060e12f44fc888b099644bc4fd44bd963e10b425e945906c21c84afa837b0e8a0b142c788e704124bac60148e7939a222c26485a90d4a5b7a2c7c2b5085a1ad43be86c9041e4a14a689674897b4cd42f0858e860f51641b084bd11da5aa45018b1f09b62764afa8745065e27fc30e86a511ce0c1c4e248e78d660ad426d820f22b6040cb3244bd963e136c4ec96a928b20d84afa87450d6a10b49068c0303fa08244e882b504ae096c0d9809d29a2273447384bd0c865102a68c2b50d924a14a9c889693a31df451889d129a2190c8b286cf1605598635289fe963f51641b09661133d12f6aed84bd163d5986a2c83610e424cd41bd87452d5e1a944d14a218ece17b42f580cb081e59824efca211462276e35296ae93b351641ad83610e424cd41bd8745058a27644ef89db085a222c2648c030b5219b4b6f49dfa8b20d6c1b0872106f61d14b5786a513bd4f7e44385ea917722f445d87bd221a4f7ab5bc79102925c5ab58c4bd00c94db6363936c860f449c18388dcad5f171c9b456a98e425a861bd92d2a9ef04c4a7b5683806e00d418456818e7214441ea8b1ea66b0dec99a966b8e424b4a99ad33528b20d844d3566584ae096c0d88029239e01dc2d753358f6251641b089a088434da494a888b0b1a231c886914926690c1e10483070842300ab31ca0b06c251623dcc35f28b10c1e36182090cf507063a28305060e1da40e081310f71598618a83132415595e814816f1d915886a3e838e963f041403249e193c22c7c1ac89ba93c30d5c1ae89e0ac3f083c12b56178daa4dfab05c4110f8d581e10786c9054e0a3aafac35528b31d1439084c4a7e313642b19448a78b054cb1d53ab82a659929c4c6c70d6212bc1d386e897a7489c58144c5858a0dec9f7878317a613129b2d2d3278a222a757ceaf201605a47e15363ab3a0a429afc05b00b20cb21f8c75d07e215029a8c235048a1a6299ad60b06794cae362863aa5d71324445476f8d861dba968d22714d946b62e99362a327192488ad227155d335e3298b0099a7549c2a24ccfa68229ba2e7c5cf2d0133063298aac99730d8c61dc1ff0536592a61cc335152d0cce46c87bd246e0ccc3c24c338b8216a260cc149265513169f784c497e713344454bd3918e19cc8a491ac966310a4b8746fd8b4e487a19cc72516610cd637e833918660cd41c48cd30ca6336a19ac6fd17a60e2c5f987250dfa0ddc60c88c7229230e41628361066a08245344c399872194c61e4c338f4e2f4a60cd6f12d5d2f4e19c8af89167188c61d46f982a62b922c7c78b2ad90ce63b0878b0f661bf42c7838706721c9466b96b08b1f2f4c19c87450dfa0ddc392858f118e44348a488b306721be2459ca1d18665c8445946f98dfa0ddc3a287250b1e231c88687910ce647ac2e1914909da170455582c5067a10ccb35458fa52a1e144fe836118310ce63a286fd06ee1c9419c8cb9070e464c0a4858f06de084c37c4cb986722f4e3a286fd0e4a13341bb888b058a2aaa19ccbd319721bf419c8387199e0db41b78cc0999f2f4c37e83390d621d14667912711b21ef436391150e321a444b8960706a14456392960126b2293a667c3390dfa0e1c5344bd38dfa0ce41c38cd725f519de46c87bd25f50ce619c878b071e1bf219ccbd315ca1e2c3a286fd06ee1c9461c82c52e3e333c3118339112e2cec4db84cb0ced333e1628a25199e0d849f791dc99ab0d6416c467786c219da5e9c6fd0e8a0ddc3928aab13420b141b086a5098a19cc3c448b386c22e3a37cc77f06a21c64ad9458f899a464c976888b0b1e293c37c911514d103de07b81288f131e2419a488b916619a4337888b0f012f460a4888c979b1aecafa476390420b5a37ec6fd152d1cee39296a88dfb1cec3b1941f0dfa1e9c66a836f06da0d543929703119a4bac5e8864917a51d8e37e8cd525a2170c1b7836d06aa1c94b8188cd118e47cc9758bcd099a1d8c2c84cd58dfa13b466a92f72e39))) (q (ReplayFast.packedGroup 6 0x1c7c56183c92d324bea4b0c3c909e922ee39b8b0c90d35bb4a1f483187ea18da137c26f0e6e2bfa32fc74b098917c638f92d286670dfc96943158d92458a137c739159a302c137427583da155c2f5840f2d9909be53589eb066630e4361873f0cbe1e4446c87bd287e1a7c34d866d0e3e4d6446f87bf11b621b446e88130aae22ec3b483150e3e5bc40f686ff15fa49ac449849d037e17c413782750266032401988cb081613da32fc9eb0d860ccc61c85570e7e0c5431682d30e3e0dfc4b092e70f1e221c46d88d90bd622143de8769287e07b420781330d3e197c18d8869106125861998c3913d6172418383148667302c5358333118e44344f591e1153125760a488ed886616c2199c71f11da0ccc1aa878491db29449d089a28667302c4f5873f0e3e23b44ae833325d61e0434f96ae866727c44e68a1f0d860df41998bf292bb1c7c97b964506ee05243c086670d3e1e4446c92370f62330a476d2b9062a1c7c4ff92f72c8a23b44b087810d361a7c4ae86c518c123b64ff83150e3e1c0cb0086c511d927fe4f58c0b257227fc3828c0893ff306c4ff86511709302e9a0969297c71a7ca1f4ba7885a16c24f5d693160227ac463943f0d3e5af24f5c9eb0b862c04a2b831493d747cc18a8b010d961c7c38386ff06da0e241a687a725ee0524b749377119a4b5cb6b95ab192d25761a4921f2c6e06c48e648d5ac7e468495c46518d8608241be836111aa4baa18ad6c1174e5b5462096d52d822e9c38f8c0b0dae1ec461c8557062a1944645495b807200dc64c46518d821d045f1837d0f2223643de92eb13d50c563608741066a070c645895b12ba0dfc8f088bb0ca2193c8ee88dd0ed219b435688130629302eb6a864918150c5618a82751c0609bab6ad6d92da95b9e34f91dcadb32bec3d88c390aae1b5c5d396d90d861cfc38f96e706ee1e4445d91dd11ba236c3b4866d0d5a204c43686510c9e2a640e1831504ea09bc01980bf11965bc601784f6adcf1c7c97b8a9906fe4774b6fc6ad14a15b66b608b00adab2bec3248afc98833384620873f0d860df43c888d90f7a4bac517433386661e42b66c5ed0bd604cc0659566a74f1c7c37f838925ca1e9c97b868d2dd21e7c46885c3274d5b0657d86492d7b1e9c57e56b787124b94346879ead6b0db41a656af8f62310ab49caad066a2a62604c5d1228d2e9e5358ba718125a4ab54c6c9055a1ba2b49d341191530269a08aad01d62a625d3d693174e302419a9341155d5a4e324969326821e9c605cc43066a302ab49c7a717515836b0685c09917303419a8c44990b321464886431915313e6418c4ea5cf1cac2ab873f25cd5a2e3688490ad071244b3cc41707f5598e077807d02b959863ab8778acb70ad4b80529183d64a928d5c6ab0dea1bac94891aaa7eb1f649fa561f8b9258763a488a4abeb1cb49b452d58e924b528d8c5cb2361578e0d182daa5c34b8499755858b8e4bb2a9dc4d90ace1512a89c01f00460592a68c6cd0dfe1c0431c917704ef07c40c88277039d4a663a9879e900b1f8c4029298a99f0904a43539b884a1abc0468445080e4e6aa32c13f22e5516621484af08c951060529615043e0d42a1dc01d00b2041aa17c6df2af94fc61fa875e8ec744a41b281a30ec62332909c21924254df633c8444a6eb01ec0525365903a0a729b1c6c9041e0a9c99ad36304b54c46212867aa60f1c64b7351f58efe47d2975c72b2de1496e205968aa2cb1df48b25219843a58728b1c77d22c544ce0f695e2a24f006c983510f8b8e5192271c05309c538be0b5943a9c4b174c9f848b38efa22ca6c5c72f26e932663a396fe98ef1ac4b5a42df831e0b7a103c6bd040d300e01b942e97b304cca9d4bd38066544a58fc72d2b09285e020910e93a30a94b0f49c58c8618dc67447b98c86338a33ac0230441160e1bc8a72879b106c2c14335866a13241e684ed0f521e9c3dc88f50b82176c2168335099613241e686750e4a0b142d88149138a5bc41b088c722920cdc1bb941f15be194c3248ca6938b285c3298a1491eb176c98c47b98cea0cd426584cd1932194c64b46698322075a19ac7250e8a0b141e687b9066a155c47a8669298a1e0247ac725178a22d446696f10f021a7c3d38a308f731ea41e646218c92190c5ec43cd8cea03ac310872501d61d1416283cd0f725314b7847b98e4a2f1451a43cd879a155c3d88c38879b1d843d9867501d60f34310c4cb15c50f3639280eb079a1ee4466886d2cb623d21e6c9d10e4a03ac3a282c5087616d45e288f50aa22714466886d110a22d4b3c84ef2c561884717840b079a0c5418986130c2e20fc7128d8b0196260c3e149c58f025bc434f8a3e91eb19d40758ae28ceb23d43d3867511ea17643ad8725262a27141b096f1118e45244738a6f1443194c5354a078c9229b24e2c67510fe271447a86750bb21d6c98a84ed299e1a7ca1f88c72292192441b8bd1139d27ee1bc8a6e938b1ea447ac9c50f6219d427696dd138a1ec419a855711ea19d439284ed01d61ac41b096f1118e23448a487bf11ce27ec4738a7314b20ab436482030dd2444c24e81490bd6170c41b49fb94e62c040e089f98c862c1a4ecc05d262123d607589aa8ceb19d44e8872511ea27644efc38b2b55276e91188e693b30d84b7888c72292239c53348f5933e19d64e887a70e4a) (q (ReplayFast.packedGroup 6 0x1c1437f883119364d04546887f17e520c61bb85c306fe244c546836d227e4b948a294810d1a20c40144c9b84ea325c6338c1f0b8613d41378705193629848a38c390b92331643f8a64993718b464889fe85170a2c9138c968517325c63382750b8613d413787390e061c0437f8cc519362ae421686cd0ca62b7c31c961901360a2c93d4c9b998a307c27a873f2572231c88687910d86326a662cc67183e09d42e184f504de1c142e48c39228e324432987b115812fce2e180eb06fe2fcc2a885c918b230e48a38a6126822a8a661ca8f228e30e265fc6431535325e27a826f192e2a6c0758aaf268219dc5364c9789ea190c1374c918aa23162633cc1f04ea13d41378c670b8e172c61c92fb118e443432984f504de325c13093411936489c64880eb1967190c5574c9b952603ac5f94c97992e489c54991e114c9325e27a826f192247843218a6c99231ec454e4c8b81363312633ca9504de319c33b8a6698cf4d0455484f501d62a5262cc3c9257221bc9854c41a4c24ae261bd10d23c1307e60f826f0e722a4453186778cee478260fc4f50e72307c619c0eb1521307e39c934115492b2656485cb158d306e0bb817098270334063823091271ac438186ff0d8a224c8b182770dd1302e8f992da9813155c61c4c01884a4af24f5c1350196499213ac26f04ea19dc90e483397264d04617427584de5ae41378677106613d439f82750dfe1e3c35c86c313d64b5c9138bf3954e4d0453249eb955e22ee9a08a6c8b9f0fcc2484275917613d40758275106630e439f826f0dfe1a94976926f10ae233435c86bf152a2a6c96b85cf1525279e077815c917713d413a8833187209bc1b086530f62269a419c73904de13d439f883311760d84075873913cd20ce27a826f10661ce45f989eb18452fce33b926893d720cc13a87390f62307a45dd26f118e4434b078792906713d439f826f0e724bec463910d0f1e1b0c600427593d620cc27a873f0f1e199c45d8275287d20ce41984f50e7e1ce438f89eb243a1e3c3c991e10cce2fcc5528c01a682298a5f9c557287e233443888850ed20becb5289ff26822e3688a8aa693ff4b4453249eb8cee09ba45dc739152120ce45d88d90f7a09bc39c86a5106522ee27a873f01d61e3c333873904ea20cea1f8b13133509d627a873905a61c7c46887bf119a221439f8a91121e24442ab82750ed113d613788bb25f6231c8868b8d13fe27ac5f988bb171a1cdc38f826f0d4a0d849388a7125f6231c8f98bef15da178427a87390e061c042e185c915c220cc8974bef82a62fba5c6c8bb04de4bec463910d0e6e30049a08b8c98031cdc5594bf38e6e26a24ffd22d13fd2fbe2e391c4971b302c53848f58d4a50fa45dc8f5117513161af84c496ff426c793826720e927ae39b89eb15ed2db65b6837b16fd27ae3d884f491eb1e9c27a409b81365862419c4330b8251f4b0c45f1a1924122295c30907c2597a27ac8f50e6e1ce427a8c910d7614acb04826f0cee1e42295c8f50e721cdc27a8bef06fe0dec4f58b8c89eb13d441988f50e6e14ac5ce85f106fe30022f8c8330e6e13d460087371066332c2f888f48a5720cc39b84f5199623d438f852b25a63002295c52b268230da295c37b180113d629585c30e0a13d48a3873715ee23d45f9826f0a561cdc2e48ae110fe25863208b0489eb14ac2e187390e0a13d42198c3289eb23d427a8bf30d7609bc35287370e3e173c97d88cd118e21b48868c090f22477437a896118cd302613784f50b9e10cc5f988f50e6e0ddc60486d518261904557837b181d304e381870104324bdc9634c0984de4bec463910d0e6e19045d891e1181d13d639b8c0909ea2b82605d1e1153d13d613783c92572132c466886d0e3e13d2604c737158514ae47a878b0e6e14ac3d949ff8e6e2a7a295c9ff11ea14ac35d826f0cee20cc47a87370f1e1d2c60049ff91ea14ac35d826f0cee27fa5f4c4cb09e927fe3c7874b0e921cdc4ff85cf17f127fe90e8737181d14ae5f489ff04de1cdc463910d11ea487467388cd10e220cc665871f0dfe173c3668cb30c6e1d2426583e10f262f14295830118252fa639b91e511e920ce47a8737106647925e8c7492d8920ce47a87370e721c7c5e88833192227ac5f78333171920ce137871f0e6e23d46048c130d764bec463910d10665b2c5fc8be9235a19046074c098e3e1cdc47a8bd118120dfc559934114e1302647a871f25a62fce39b8b0897a32c24b508a9e970b1aec3ca48f584de1a9447a88bb0e6e1ce438286ff15a62c242148b8514e21ea457b943f17e6231c57691492dae176c1c485b115662f4454f4bf38e721cdc56984cd04de1a9430e871f287e23345f9838915662a7c1628641116a2c143a8922715c12fce13786a50e721cdc569943f119a21b4266871f2b562b842a784f2970b1cdc39c8ad311ea22ec38f87030e021bfc9bd934107161ea452b8ab32dae56ac57b96ef15da2b8446684cd0a9e4c0250fca57261e2aca4f5d341184923d647a87390e6e2b4a47ac8bb0e6e27ac50f88f50f5232fa47ac8bb0f5223d250fcb8513d609bc35288bb0e6e50fc466886d143e2fca47ac7390e0a23d25f9cc590792190466392271936153c9854b8593d61cdc665873711761ea466c8a1f8e721c142f088f58b8223d24ffd2fb04dd27ae266826f0e6e) (ReplayFast.packedGroup 6 0x30243b44b8397061e0a963c4d125f94aee0b0815d09b6007cb024cc38866330a94cc6d10852126a908c6c7008200ec2149210a47b1904557513d8d8e10cc3be86e92b3e1252645c367191531061b3933f1047208c16d488f98822c0a432c03d0082152a1efc3df247a2ac427085c322562194b8d8b0290cb2c2c49c912b02b605644d384e10b862a74432888e9b1723643de926498834aec57e488fa4ca23344638821221a47648f0837714de4d04543872d06ce0afc9c28a552bc62bf2432c2cd227a461a1efd23d16160f7c56f85c915e90f7e91e8ab1086624e43be85c32532453c0ac815b23864af416383df2c0616a43868865095a3104447837124d531062378b372d11223e256943720be590c249805d0d9a0fea432cac115a231046c543df96164a6495e822f134e24e40ad8159229e10cc2e185b50b3e4b1c1aa8369135a29540d8934100522a7453783df1b160f0444783e107ea219458181c319314b1e56086ab15a21cac3c188cf0faa362e560822f15a22bf46c5819906da2f3a95ed14f02b2043294cca9d1616170c94c836d058e0d445e4868d0d2e529a94ccadf0b864a649ab874b12722b44543961b09960afc1bb888aa577190c58451878e1e461a94cc5b32b3149c615282588a571d1c0e191e106fe237446d8899104a14ac64c523d95620e2491e526ba3861df4117871d09ce136ca268028a4cb4bec57e523d8b861b4494c8b09245b507c911cb030c862bf2901c59d0bbd467e05080a70d6655f28b1c2e128cd454e02095dca24b4d7c1d95115953e0dfc53850f795da171c58650c9858e5ad2758c1e929ad380e21985b10e1a4c52673c35d2619337607d815e99b70d7c101837d192f1b0c64b4cd98d5a0da43c14ccd86f6454a665c36924dd33261b09124998f02dc959934299871b4424d4cb7918e47ccb1d4cb5882a0fea658c299051932b63be96970b61327626692de8893231c3c34443889219ac2214c9b8d5659f261bcc37118d325e8cf8c970de24fb264bc7910dd6467a648c35f2af5323e1bd946e99171a7c3c14b8f8e962e3a640c35f0d5a080c41c88d102a61e0c378833a98f32034467878698db08bca0381cf03e60bca634c2cd043a0d4a62cd57d2329315e758816920190b7639683632742233441082dc985f06dc1794bf789a2172c96a4ab78e660b6a551c10d29ea4ee24e2c6ab25751ce635293c68e3f1df4b38426f84de1e0a365cc0919ba153c65b4551845e51aa27acaa7066a2a4a177c22f05de0bca137d223067508be38f826f09ea08bc55184cb0aa2531497d45258a4a480c1f382f70932045a294c7430ed20bdc294422f89ea09bc5518bf7066a190c4e2822f0dfe1b2c2ec8c2e8d97316427a826f15462adc61c86430e3e1ce463686ca90670e4cad546cb8d96315a39ccc5909ea09bc3298643138a20cc130822f0e7217749138c8a98b313d41378aa3156e30e447a88cd0e3e31a2617d6b722292fde13784f50c8627145bed22715352dae1c495aa938b316455184f516fa27145b58bf696fb08bc1c4883304c22a8c11784f504de1bfc1b696b725ca52043cd87a9187230243218653195a4e9c31c817304ee11740e74b6b866a30ba419c22f0f522714551822f09ea2dac41983350f4e2fda419cb6b138a08bc3d3883296d7271411786ff18f2176498a822f16fa1e9c5b54b7d845e176455184f50dfe0cd4b5b87a716f931e64e28c7904de2a8c27a8c3911ea233438f8c69045e2a8c27a8c810f4e2ffa640c3350f4e30d263cd34104de13d43218c59244e2eba636c8f5119a221443683c92da6566a634c557099a4c02633c3610f1131663d3822e983f1bec2c94bf386be48f4911926e956f1ea41174aa38e7209bc11787a709ea194c56849c584de194c27a4737866a0d7c59343dfa7ee0f741ef802100ba12cc05b849289df016c05b4275831a0882117c4f504de194c13a84ef045e31b43218ce90e72324c6488bf28e030db41c744ef84de08bc38f873909ea09d427787370d964bec46391f30e0210949138c7524421ec464047378c8631a46478701ad964ae2277c22f04de13d432182750e7213bc6348cc9191e1ec46048c592dba32c2277c7b109de1ce413a8ad489df08bc36584f504de0f2460487390dfe1b1431b93f70e6e170487b92270af90a2e34b8464845f0a2c13784f50c86194c13a87390dfe2adc1178b031926333466d88f5119a21c436689c5244e0f849f08cb4845f13d455b828b04de190c13a8739045e31e46648aa3244e3272117c26f09ea190c13a87390dfe08bc6478c810d8a18dc1f092fb119a21c49f0922718e908be27a826f0d4a190c13a871f18121334a1f88cf119a203443684ef078618a435887030e021b1c25795b318ee1ba40fe808904720a64a68822f16a52ade3d88ab704ea13d413786530e72324c5518bf3a44e32d255bc26f09ea190c13a86530f6233a2145c26f09ea190c13a8b0709ea09bc329827505162c2a551c4f504de4bec449c8cd10da1cea365c739156e1b2c27a8aa3066a2a3a418c7a715391b2e13a8ac510620e2436545298a520f8496048318e722ada365c26f09ea1bfc365941f0b864bec46692d72b562ae2145c4af112509d613a8c9718ce307c2e184f504de1c1414580eb10fe2a4c2e48c9119850a2e13782750516325c6338c1f09ea))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc3118627061a075cb57827b0d0e19fc17d82f91a6a365401e8139074e07ec374898719ee509c06d96b0930f36b411387ad16990c3613d837712b21a1c34887190cfe188c381830d250a0a3c149915905e60dcc4ea9573075228d43d686e92d5e09ec4ac862325fa2d34af3959b29ba05a44c38cf919ea342c68494b90ece51346724a35ad5e09ec4ac870b0e0628d43dc87791476579c4c3959a94774e845aa498782d233f468582fb29f233ba186c27b06ee256415283a70d0e1a4438c8703260e0bccb13828e84f7188c13d8c11181a0c343d686411829255e7028d7c861b09ec60686231822190c60b427b84f60e9c18649558c46189c0f881d292a7261c6bb464f92a636b2186c30d12aa09ec327895916a631146eb8dc71b3a411401683a91afa04cc064895726820dcc67049578c462f745ed8957147531164aa8387188a338613d8355156a2c0452c82c50d4a1ca43c44c4584f60c341b98a8a96a71a1c348862322b20e4c147430d84f60e4c6708149061a256434887190c46375c1a98311155e2d4c6224ce185a61a443438955250a09ec4ac9491130227546af828919d12756313862500fa03bc014498187260a4a187d62313550c36197827b05a60dd411189550c9e256434386910c46189c31283930752375c1478dc71afa0c3418781d322b20324031805f1b3a0a74a488107005a206469e80e30fc6082c08c8dff0a260fea4aac64f14e51e26101878892a70bf469b427b8c9e26044a98de713aa33844ac8dd50e32188c3138703006a0bf40978db103a6075c144827b22b2076468f8dc305e602fc4aa8bdb147728ec32292a499c325646ea86230c4e0b4c1868ce11b62074c0eb828904f6017c68f8dc3266a45cc6ad533580e253b46d9c641160134ee076812299c325646ea82fd13ab4d3469d495392a6193c38c89d525c62f0e5b28bc306c2278a5b2c36706b627da4eacb6506ce27524a9c9810c9e256438c870305e6254c4c5c98b135633841ae8a5899c329cc38c92e31569263669a862f1a81262e311870312b21c6417991590d0e1a4433f86270c4a06cc4c5825b2a720d444c68291266a01d4067802901fe56442558ce1135533a66aa8d2f05fa3562670c6870cfe0d8467086e9188d33863208c44931b2e041b089d493170a9415a969292a7188c8ac86870d22189c02a803b12a606dc1528290930f52d46b849839aee528ca9e464f8c9e188c313826103ae26040e18db307360e741c98d71130633a462249839b6236b4348871906a2260c4c28cf7045205bc4df4985a946014482f49838e321a441a8867f04b62514a5149818c462c1a32cc6910e320e6c1d3834a815701c405587f08c9f082416282610c46193c3d6865903863384352872918ce28d232cc32f0c46189c0eb838f1b65193e311862704c2075c4ac937128d636bc6d981ed07360e741c98dad1ae236c406481330cb2193c4c58ce5131a1914b07464f8c86193c4c089832c1d19669b88623130a261c6708ceb0cb2583e1af88caa8d7082416282610c46070cb448ce10e461a9463392fc92b358dc1cc96af28d6583c1bc8db302822562b07c687075a1a44b1b8399051e188cb498bb3175a1eb43218bb6a8d71c641d1869107320d2c3118c45155e33a63218b538c8231243d68c4692b35abc38c83a30d220e641a58687075a58dc14786232d425a946f396a12d5e070c3118687075a1a44b1b8399051e1c641d1834b2d3225643dc8ce9064e0d6c51d49598732188c34383ad0d2258dc147871907460d2cb5096af03865a644ac867f0dd20d7c1ad8b5317ba583c25a946aad5f188c6068c110c86190460b87ad18295a961bc9698ad431a1c1d686912c6e0e6414786232d262ecc5d687ad0c865a22b4ccaaf03862e02b4bd58d137d5a4e3118bb3176a19045d6568999d6305c0e18bb6a66b1a1c348867f054a4cd2b43c5d329224692b1fd63f1b011ee69b8862316121ee467456718822103c71054b98c4a52e2b2fc62f1b7158fe3178d70a8271a94394941325f558de31186272915262631186250bae0fea4acc9591312070c4a94a35946a28fa5f3c2eb29612d5e3148da4939327245e14b39977a0d6c5f3473796ae2cbc39b8b38ab1b0d7c1b489f6a7db0364ac6809e969b188c9f68b4cac4f189cb24544d8c525132b0ccda319ea10fc6cf56099ae608946bc4b23ac122c8ab07c6910cfe0ad412b560986ca0d7c5e1560199fe37a421f8decabcf33cc6b982271add0ba60db82e904b557761338d70ab37354c6ab822719e156666b78d7705aa35e2aa2cdd11b4e089c68554dd9b8236641138cfca9a307940f48d96812f03b404b54a79b5e18bc6ed546b8d2219fc12d81b301b60192a2bc6230c4a14e41fd53779b2a18a46da51318a0a4dda04bd1c30cfe18945b18097226151361138d02a7db2d5c3218b52a7c316e41ec53c7a9ba35ba9dcd5211af128ee3118bdb0c822f7251ac6231476190451a53a786e606da9b8c62326e14e863119686a6ef106ca055371a6e2194c3208ceaa6e3188cb138ce48483189c1209648a6af55146b9534384b606da986cda70c523852985cda10c52383a980c5b7241a10b4358846508da130482f52fd948228d43218a3aa5d708bc9b852e78c922c1a920c41d24814b7e7f59007044e3a0296dcc3915ed4b5e33e95e6a5ab) (ReplayFast.packedGroup 6 0x2f9c69f8d9f09da2d4e9d294f093ab52f43bb94f927e65274a8c8dd929b2007417881ed02664654a8d948d1b91160e70880cb0ec217a40ba8e13297a1ddca7c949d2a323764a6c82d305e207b4a8d919882af15742e686870d1e19fc5a98273176635fc0ab8af713aa160c70885e91c26385428193f30b3a170400e8d610f6611a40b586e9232a37a22c1c157176635fc2e6855d16a609cc4ea85831bb207b470a859d1ac21ecc0b581690dae1b9c6f48d031b920e4c22d951f2b3a37f40338d21147309a4a7649d58b86188c51c921d11b21ef497d8a328b07055c70a89a90b9a15742ce8d611766160c6bf4989883a54ba3f5c45b0b81055e2ae85cd02ae00ec4ea921b0fd6140c2eb857c8fd7055c2e6847f1c261fac0ab803b0d0e19fc606841f0dd21d9c0698e071bb11fae5d98d7f0aba1734343867f131252f420a8e131c2217a49d087670dd20eb46ec4157976635fc69080bd16a609cc2ae85890b9a175ca448d3f025a055c6b092031c291f5e0a1841d0b09055e072807127b644dc3eb80eb0fd6055a606cb532ad92ece2ae85cd0d0e1a3c09f818323de037c068898909292d4e2e685db0abb30346518e151bfe17343ce8dfd181a16f46e3845b1c26340c01580c30aba1e9ca59816902de35846f48ca107460e9c6908dd91b9200cc134956327e9157660685bd08b6340c061802b1b8e384c09a85bb09da2d4c2e6870b0e061de42ae950b03ce367a2aece130e161c0c3bc84111766050490488770aba144c23b8e0f0a3e049c69f4c0da652384ca358e1116a637fc3d28af7161217a46bf86d918192d4e3b08dff2652384c3b38dd916a61e9ca598e15075e0e8c2de8d7f1bd2116c8224b53a652384c6ff8e110f4e1d9c6ec93a10bd22d4aa35c7a71bfd4e8631194e09bff37fc9d0956ca89b03b48e153a1a7423852500c62314014e866e38dff0d0e19fc70987671bb216f425783ad0dd14cd6b34809e9bff37fc3d69334a6e3567424a53359bfe2bdc347867f1c2a371c2de8e13095e38442f48cd91afd37fe3d98dff265236d638586910e321c0c3bc83272c6e0e8c1cc916b292236d46f483511bfa358469f89e586620c0c4f24dff9bfe1c2c38187792653371c70a4dff828237fc97ec32722e541160b78d029bff35845a9858382d6160a403c12f05fa071418f8807105936b6169949099b304fc99481829107116ca1345cd9c2a385c6d685cd1106564c70985e5194735fc5e5c13f246926d617d9496910736b438587170e321c0c65688831a06116c2de48838e321c0c3858717195a371c0448d610b9a36b470b870b0e2e1a4433f8e130bca220c6bf8dff0a8a0ea41d88de91b92096c0b682291369173670b8dad1c0a384c441870b0e2e1c643818bcb0b1232b4ae78d03194217346904ca180762752441c5130a3232d470745cd9c2e569444185cc9797381438b870b1c2e36b45e5854108f6348401988650a8a03b48e1806707da524409c8e130b7a116c2588d0300ca00ac05d95112ac60c8c6ec4bcb9c2632d470785191426327c2de845b17962cec65081992825328664f862319421a4433f82590c821b9c6514bcb993e1a94394862319421c2c381836919b237a446787d50c56068c3218bcb15ee0bac3bc4cb58c46189465a4e058e161c5c38c87031c0936b66d68e111c2e1c2c38b87190e06178c7098e05ab2632b46e34dad8d0e1a3c6d68d7f027e060c0688496969b03945a681189bff04fc01e80ed2516375e06881829bab03b401e91c30d0e1a3c03a84969b8f140c2dd4dad9b5a36c609681351a7e53e47094dad9c2e3844065817d0fe21fd43ef88751b5a384c9f980e301da34fc5a694da9b5b38442068d5b0abf156c604855e9ab7385c2898b4d291234fa699c0cb01de564c7098135081a05f43fa882b10ea356c1698d331bb22ecca858d9f2a36357e0f387c69ab752440868d3f09da2d342ad4d33826a188c3138d3303b2077c69ec1d31b6934ce3b3832099d318446bf4ce583e209f48e94ce1ab3a340a4c5c3fd081a10044c58e12988b017c0db4c11875237a2606c3b11b912f7613f92b2976700dcb1b8db496a70ebc6bf4b4d8a26188c312851d0a46384cb3c8e0e947700dc0f087c2946b00acab34805815e20143ec498ba8ae383a4c3c24d2ae5256603a9194838b077c17e81c48c8b0a5c4aa82928b070e8c6f445398c8a232a186c0bd0192346a13dc6430c822c22139c27b2d5e09cc580830d06ee25643118a8b160e2ad42c18539130e29640d18d990622190458687ad1615261e13d8377061a5abc1398ab50b0614e43118b0716021a1c348867f054a095c12c937f2b3a4e243208b0a84e7189c186871904f60ddc348834b06de06ec1a996af12b21c2c3818a8b160229640d18d9905f60c446998b0d04e61de23dcc03b007e0a5a29cc6870d22188c8ac9531051d0c363dc82f1061a188c31381d70d2209ec1bb92e52d5e14e417c82fb1a6a00f44c38bb3131636c24c3d6af04f60de455a4539861a188c348827b06ee4b94b57862703ae256429c47b98e062564348827b06ee4b943118627061a075cb57870b146a0bec17c89871a6a1ee4a9380ed027204942b38778946b256413d96af0c46189c0eb85398e161c0c6d796a506062ecc5d68d39294e190c0768139024a14e43bc8bb6930f1c0c4ac871905e6)) (q (ReplayFast.packedGroup 6 0x2d4e0b58df6815719fc054950b02ae367cb388097298e1a1c5a986e91aaa02ac09a8e3081571a1c33f81571b3e1ba406c950b012e02ac70a951d16e201d4ab982a7016d2dc668b8b711a3138560fc94ca9aab07e431186271ace354c09a81e716e2074c6aa4b71805a00dca224b5381520c9ca5944a9807a5132054c1571b3e025ca63870b0e061de45a980a92966025c69f81571b3e1a1c38c867f0c4e1c0c37493cb05e64654123801d00ea58d42e6843b09da3852054cb5302ae367c04b86870e3219fc313870301521b5c37493cb05e64654123801d2c6a173421d94e309da389c2548e308153025c0ab8d9f1ad205ac7138df7074e02a25a9c70b0e061de470b8157021e524408384ed07aa52cc5a98d6887ab00746cf86870d2219fc31386e9208a46549e5948507aa2dc25a9c0971a7e055c6cf9671298e189c5a9816b037609346fb5045803a0064343867f0dd2521406c82b100c9385e0ab8d9f2ce2025ca6387170c4e1894030805f00a60164095940b07b25a042768101292245a40dc8b529c2b1c2c3818779012e52cc36b8e15015634946938d1d0ece12a270acd671aca32bc2544b53a9c638c46d38b531a91384e20684a3248e156a40dc81b0539384606480c319f137f66e487c30f9e02446854ddf880a104470d4dc9826a04b46a24db58a3e1f226d6c039006e36da5a6cb4d1c3934fe09a8d138266377a63dc02d005633d2055c097015605ea601c0cb2a950f5e63e864318f502a638587030ef2538ca7f8b08812f055c60180a907ae034404b86171bf9025e1d48db501a200ec38586870d1e1c5c38c867f0c46189438181830c3218141d883af0922104c46293f707b2151423596872ae6025c1794caf9ace1d9c6ac4ca9a49632bc617c6490c8632a21ebcc0302ae0ea41d783b10e061a4438c867f0c4e18942859515281653ec12d8063185d02a660180a902ae34a48988625297254546e48ced1a260f5c0b683a91a3d300e05481571a2a34fc7098d6f03ce00b401d86230c4e360c20791311b0e300c6b98e11019a38543fe95e91a6203b48e180752bce522c6b88dad279938566508d510fa23634312850b2a2a0f74679843b00d655aa601cd830c4a300c0638cf32a2a3632601ce131ade33946b8818701a644c46c38d83081e079c016803b0c4e189470a8cf300ea00a40768d310262300c18182fd1afa0e646bb4e159ae200dc6c1840f1ade079c01686251c2e1f1440483ad1aee38540448d7103ce1a3c33f846b0a164fdca93963f27f634c270bd1311b0e04dc0988d771a6207e48c28e1707aa549a70bc6251c2b0f742858d8c9c27384c6c64e119aee1c2c381854d0ece1de47084e13aa1635dc0f68d3f1b06103c38586270c4a1c0ca5f8d870ef204dc3b38e1127960904b13850b194233cc6bc822307ba4fdc6a880c7087636040b6803901293846343867f26ae1ba45844e0fa7422bda6ecc41327c24fda1ebc3d71bb252ca1ebc70b0e060f5a703c1dd0452099c9074dff80d253b2301c603179537f66da81829b93142cafc4db18f62060a5a6ce310a3e3522054c157169a02a4343868f1bfa36325a6cb4d0152055c343868f1b6237246fed4b9092a37a628593f69bb31a1c33f909c9b6b1c5c312806100be014c02c8145281636d41ec4dc981521a1c34786251bb2125420c80df07b237a40a28dc89bd302a434786871bb2125406f95df09353766347870b0cfe188c31280410826231494583d908d612b42588477030605142714db18152055c343868f0c46189406b8d9f1b62104c462849707b2174ca5e845f0306372638b806100be014ca058db5ad020f5409f9591020d36c634781571b3e1a1c8da4d9f8c4a1064ae94d7f9c7238742918d488847108c6b0cd610a3214746a04d619c36148c6a24d5b807a03d4a504d3fa972363269ec145030534863488719073a0ea41a54ce98d0e1a3c24a4ce18bee16f25a6c15701de17342858b4d19c233a46c680ef0b9a142c347867f0c4a04fc8b98d2107b211acb12898502ba34ce1ce92f69a4318148f74d03a69a151a674c0ef0b9a142c71c4ce181de17342858e390c022f2c6c64b4d82ae03bc2e6850b0c4a36345a6813f01be10641ec84ad03052d362e1868f0152262e34384968b9b502c03081088b07105ca2b41579c2a055c67481570b06183470845838b0635840ab85e10bee34cc70b458382ae17dc6d881570b06384c2e695270b72183401e80ed2386019ca9384ed02ae17847088d5b1316032c2ad887310ea49443fa957702f634840b48ce08b9b385c6d881570bc234fc5a687df0fe2183470880cb02f9160e30481568abb1c2c38b803d0082151a18ec03b26b5055e18e85831b6a055a18ec5cd0aba38540a185030bae15fc70a94f91a7e527416993f301c6055c3b08063063a1ddc6ec431d8c46189c0f6831d05fa34f2608c6e72835160e70a81570aba173438587030b3a35842c193f3182235fc0b58de92b021de2608d3f30e161c0ca3f8bb3864e1de22c1c5cd0aba16746b08583003a547c681816902da30446bf45838b0635fc09f8bb31947035c0c14c0d86e6027a5d9c5cd0aba38542ce8d610b0635fc681816d1821275628185c08b0738542e681570aba16746b0816b1bd2160c0b48d031c22032c4ea8e13026a103470987610e161c0c3bc934d2a16) (q (ReplayFast.packedGroup 6 0x44609095cf0076356c03a91c301c604446a441218c4e02ac9e5807502ae11fc23d817f0e321c0c3858717195a339402480b9009a0f0c34386910c46090413f879f06a609cc05b826102424ddc314930b2aea3674317885b155e20241bd81c8824311ec23f803b00ea470c385871715ce172c2e38adb15e2150409084ad24820a8c9d6427f84fe02da120d51f1a9105fe0558ce5009a188c6df8dab1c3e18a43178afa82af01d401d91c301c6547c088411fab920462088c111008e012c026847f08f635fc70e8119076e5722055c0c901960c347088dcd00ea547c6e8409183b207ac0f681e701223702054c68f0d0e02aa026c1572262013204bc6272a0e4f2ca8e40918d2219fc3138d9705d2539a035c0d317b90136035804d2a1658dca8e406b809a055c05494b92ce2025c312806b1c42142ca8a81411a1250046b395cd2a4e3512035c157015252e404b811f012e02442f4804d02ae02a4a5c967100d6082c09a830b0c4a142ca8a814107ba05fc1208d0708760f563e187cf07a902460ab80a90c4a024421d850b07b90fae343868f26e102460548157297259c4026806b0416025c09a830b02ae52e4312809109da502c1ee806108be539412087c3009e1f3c43384a31a0e05fc1eac1692b590906016802b18f5082eb1b8dac8123025c09a81572972024410582410946218c43a856107aa142c31193d318f90f56343868f0bee1242120c15729720f5470c420b82ae52e404b811f8172300ca7280752b71024609a855b10e6214c04880cb0192300c70c8dcd07d63394b2f40918ab621dc70995611c3101ae0ab8de9015101360ab80a90a16055c054809100d61c2c3818779012e34fca5c96710c4a0f749fb845f1a12341c67e87670bd2032ca938d050072342438587170a8e33bc28f896d00990246348867f0c46189c0ec81eb03da079c0f08dc11b3236bc0db824122fd01ae054809702ae047c03581691ab2142c07785cc80d7055c05494b9023e01ac04b80c300561c2c38187791a7e59c404895e11bb5047e0358097018600ac38587030ef234fc0ab80a9297259c4312811f0a16502c1ee93f700c210ec70d94010416359c3e881691aa9047e04b80c30056055c312876715ee047c0b48dd90a1652e4312940b07ba018421d817f284a549ca6c417fa802359208fc767012e23fca2240918c4a104c9fb83d90b7228aa035c097018600ac69f8157015252e4312850b28160f749fb806108765004aa8806b02d202443e8811f0416386c2f48e18823f2d4c0f6954c8153025c054811f1a1605a40b78d691bee55fc08f809702fe05dc01581691c6237846b48ca11a5200cc03495630fb2568a0bfc11f02ae05fc20c940b09da025c2ae802b018605a40b78e311ad237dc09a8ca12afe34a46f0803308221d9c0f692488abb02a4685411f82fe02a431186270aba016c07081d3023d157604b87e9026a18940ab817f08320f6421d80a90c46189c2ae8e1111de074c0ec8d0b1ba22634a6988c51bbe53646978ca1117d263647786230c4e074c02f8d3a91df1574054811f9a16541c04b80a91c221fa409a862502ae05fc20c83d90876502c3118627005628eca6988c51bbe36b43e180950f9e088c048811f00ce01ac47791c3020603bc0dd959a91df00ec694455d8fd202a431189551aa600f4020855d11f623e4477898d0a3e191c6af8d049aa725540ab817f0832502c31283d90152354c6858d5f92aa025c3f481350c4a055c0bf841907b210ec311802b018628eca6988c51bbe36b43e187cf0122047c0358d29194235a251dc097018600ac09a84a900ce02443e78dbd082228ea6a9c7170c4e0764a8e9681037134be01580950f8e088c11387d1230656b46a948bf80561f1c04a87d10446089c08f91831a2d1fa60ab817f083218941ec843b0152342404b80c31aaa1f3c3f4802b117e377c9ea8dbb1a5e28ea6aac091023e01ac6938ca11acd34be68486910cfe188c9fc8d3f05d6542c12e8df11b4a08ac4dc48bf82fe02a468487e91bbe386c01c8097018600ac312815708320f6421d8717281600fc6978d2701aa32846728d671b9e01ac0f580911bfa1f44a4888bf2d0134be061802b0c46189c08f87d103a622fe0ec81f31a7e082a3f4c62502ae10641ec843b08f61fa4693417f9c62025c71380cb02ae189433f80a90d1e11ac1ec841307fa0f7427694c7026a22fc2ad887710ea1fd40bf8d0b1c3a00ac0b4816f007235a46fb92092afe07b46f0417f819605fa45fc0971c4e055c312867f01521a3c23583d908260ff4031806107ba13b445f81ed1bc2188c313950b03a6547263dccf52a1633f245fc5131a5e531c31388bf005631eca8581b919fa0b4c3b392049a5f049ca6c48bf826a032ca63920910ee15846978e1d117e54fc1d194e2917f1d8406594c729661b5c45f4d2f9c3a144c28f93951a912d4e0f681e71bba542c6d143d58a26147ca448d428153025c0ab8d9f0152032c71340a982ae367c343868f01523284a5180ab80821252054ce1702ae367c04b94c70152542c05593f9021e524408384ed07aa2d4ca59876102ae367cb38809724b221d42b08d451b4a00d40168d5e96a7025c9fc9671298e055c69783a316a534be3118d671aa634bc01681e7006a1f24289851f118a358a055c0a9012e0bac0558b719ad2) (ReplayFast.packedGroup 6 0x10c3418f971a9e3534047947d0d62460c9d68f591cca089c4a481c98c5206a67c881a588265032047cf97006e3da40198eed04fa3dcc49b86d9008b11ec7cd404380663bb402180b300663bb402180d51f36033c73280d31ee6016c01b8f691f2e073c0ea9407032218cc7ac82590dd2089c4a6800980121b647b940439f2e353c0198eed0086353424688b6808700cc77680371ed23e5c6a78d4d050a0a02004c0371ed200cc7768d4d1a9e3e5c00482770501002636b80371ed200cc776827d03e2034c15d8009075a3df2004c24b1cca09247c480331dda088c0038043008a00243fe87d1011e05bc1d88f5480133e5c0048d4f1a9a088c0d48281046e08d40d241a98446092412281a59f123d6416a81a4830f099c14e417f8db2103c952415780b6017c638809e828f4ef4117958a827b04b4a75411f89f2141c38e411184724bc2025c5db24f1011e2e08ba70b75005605580151a62011c6a180cd076234da023c04b01560054698804701721c2c38b87190e060444ae7845b0b7a047c6564111802a3522025c0ab002a34c4023804d07861a3c33f86191a860304688959d0c22119200ac0150096186408841218032041a088c04b17960052076cdd1017e34a2025c047002a012c07680b9003a19fc347804d07860284232813f0c22060a076c13f0e32189c3818049020e03b49e583a505e5012e00a8047009601241d580edaa5a346c0608dcc8097542c00a804701721a4400e83a10756457200ac047015602e402686910e32189c08880151b0603040668d151ae601d46729573279625646b882231ade0d4402580ed296213b428740ed9af256644a98bb906c2275a00ac0ab02223544072804701da02ac6a88047017201341e186270092345405f80711ae64f2c6b793c712aa00540208cb5082a534c0a389531531005602680ab1b020edc021802f1ae2061c00a41118156011c09081111b05048605580c119423452088d5cf1b1903b600e951f1b19012e0558d6f19ca35c40c387190e060b4c17993cd0ff204441ca8d7c8093189c312831c808f0124023804b018a02ac6b980b92a51012e076804b29a632d4055804d0786188c0908955075634c46c3963f1b02147c653950b278d0486076804b29a632d4055895502420ec438587030ef235dc3118d872c7e1d9c607412192aa0ec44a940ed81da0122025c049009603b606380ab1b0603141d88dcc809703b402480c50176346c23d804b028a1074023870b0e2e11fc2a5857f0a063742076c3b10097012406280bb015634546b9847f08f602ac672963f1b0200ec698804d07861c2c38b86231b22152c2918ca7278e07d40a19240808f01240558047009618543038d8c8097031c05586171b05011e3858717008e174c2a24047809202ac0768121009604f40238d310c1e352209ecd870c1e38c2025c04d07861a3c33f860d08d9011e2f080c5017602ac023804b009a188c30c8d151ae6360467283b70a3e58fc1f48c53194e214c1e488730ab504860768049018e02ac343868f1b06389c2fc849081db178402480bb018e012c02683c30d1e19fc65a84691a863494710848b1c5603b46508d6481db147402680e529ee2b6c1e48ab88093012468280ab19e603b467680bf024103b60558cf308f6055a024ccef015633cc0258049017201341e1868f0cfe04fc07685130a46147c6878d090bfe04f467680c1017e341c67c841d0fae15fc4aa87610a0633dc317846d098e1b5caba91a30cc504f60558cf3027a055e68380cd02430ec467c40ed81da341c0668cf901560ec4679411f827e55a2076c0ab19e6047c07683e10d0e1a3c2e1849a823f01341db8cef194233c4072811e81db180c68740ab8096013406180bd015603b4a728ced19ca33dc23d8d05076e18bc0908cef194233c4072813d07d21264a6d413d88f63414291847f1a1d048607680c3015602f46768ce519ee539423d8d050c5e00ec026870b0e2e188c09c948908fe150492081f519ea18a457d4015802a2174aba40ed81da300c01d8075294612a406580ed1a8602ac6018ce51b7225646f680b90d221c646b2835102d604844f28e00824301d413f4111809202e4181942281db013405e811101da348c1db80ab0c4e4f2c68b8629009602e4343868f0936048401e8157083a17ec09e84ed00ca0f3c0f888491a32214caba41578222189c05593cb017a345c0768121007a348c02580b902ae05fc68c81f1027201920bfc04d076e18a4aba88550ff620fc0d483cf05a613b48a841578222189c05593cb017a345c07681211ab6348c02686290d221c6431184b3096a055cb1b839f1a32347c1a895750c5e215455787fb03520d5c0d34157817a0444693804d0156189c9e58d170c521c2c38187791a3a383c3b381771465048605e8d23009a18a438587171a22048420e84b31a4e151c28f8c9f02ee2852090c0bd1a22013405586290c46048469394d30a3e329c31789551a31048605e8d11009a18a405580490172188c4aa8d192aea18bc42d89791012051c9fd8d1c823f011c025811e81db02ac05e81110e161c5c65a841508ee34a407685450c0e1b9ca0b40ed817a02ac088804d0c4e4f2c68b8629196a105423b8d2908b634b4289804700960124a2b8d270bca549c276855b027203b40838879284e0b4c3ff82230355)))) (q (q (ReplayFast.packedGroup 6 0x4092759c025004e0b42746c06300be15fa332c62908161992593c28708ea1a6258bcb2706f22c5a587c37d06f62c3a745c72d06b6197a6ecc4250d42127c6ec85949cab065434c4e41803e016c0e74e2b8e3a14441e1804c9c3f08bc02f958a8d831b04b644e1b81de057a392c72525a938669138ae29c2f3ad40b790109c2b0c443a287689c270e1c6024e11960238065868653161537f6a3083ce9bdb018498d43dd87ba587a605cc0b118d2d6e35f86bb26a9042ead485af01e6042a4e4c9c906f60dfc5ad44bd841e12f20fcc1f903ee09526f4c2f30592073a08dc0350236100c94f455f8262100c28f855e9bb317bc0b4967c9b9b032c3b4895925fd36fe1b692ea9b3b171c6ce87930f2a22049c9417f83d605fa402c1dd100936e629a94889b6b0bec08e4d9f84320e1c1494d9d91be23442e393909acb1bec19b4d5fa4f6550cb284d5982a625ea6aac42528ba4a5263cc6ab06d231e48914d53918a1252215c42b0781353e0838023036904f617e813c9a9b0294053801d2715251e015802f1d661d9c76748e991d20da44a34c418e5a310269fc69f23aa587a69dced30c5e3a6a697c02d005e1a943154d2d80ee0572692c02b005a3a2c747851f1ca925f668c897c9a3f0b3c2184d198d4a49bc930802d005e18ae394862a9a2304bc17d8ca72b4e45c2683c0c9027933f63bf877d02c133de0988db499e308a44654cef845208947204ced845208947464be584b60854109815c96db2db41bf837d17c933963bd96e299ab1c5416782cd04264db207cc7170e1a1c4c38280f8998710749154ca7825e045a4f5c40d13d5228635e88a0830f02fc0c3413d81ca04f20a3c143028d201e0ef8806993f1c6c8c347638e5a1d8a64bc6b326c52f163948bc4981f1b1c60748ff810623fa27cc71309f1322e3bf9212827704ec0c14c7d8e5a322a601c733180531ee3959236908f1724974478987fe56ea21ac2c70f11021e21a8086835309f40d441db83b6211a120c5d9048131c62ed8cc294770e2c51d4c6b845e4c0a179c22f05e5257e26c895e801300d40044c53856a0dbcaff4c37845e584a450c6a311413046adf916e981f10a4af94b318d622cc25e7c22f179d300e1608cd485b31ccc16c4bdd8e5a44825b9c72716e52e9e09895ea8af300bc2bc4b5398d601324d6c22f135928ee1079228942b0bc4a6749e583d252324ebc2432bb126361b4836513c525ee1b0927292f330dc94a49458e664eda00dc03b0082124c00d85df086600ec02084950d8e24e4366863f92661904496401b928a00ec02084930b8644bc00d891b124646ac8de921d0f1e24cc35c875d0c7d006e00d84d912be484449689390ca624fa00dc041007610a44b684650036015c1ed496d8cfa1a0c24a4963887e40b24afc041007a159c3ab854692b304d4099876892a7010401e84e12b812536256929d0926550459b494997c646ccb0f48ff843a5682477c0f528a64aca45fc48f090e1a6243ec87d18122bdc2a78ae090fb2b2c563855515a5047e0a1811f028d0f5601583d490f30edc1ff83ce90eb10fcab54873880e00bc06581330f85216e03b859d02bd21463bf82c728cd2126390872d10f920e620e8c1089f3050c27c814690370c7c400d5a702391ffe134826720f51ff67898f0504ca3cb23fcc4df22c11fa6152937f051a466cae247318d4607fc14d822c86af0d5c16081a30e62208a3e8c2bf0622156a3c4c22f06e20bca372c131025e430a331c70f0e3621948ed80288c672be454b837b155517fe0b485fe89ef04c408c4087843602d404344f189ee1bbc2784597907220ec44088d323f2165a307c3992709180e77a8fef04ce3fea2ffc02b018655c22fdcef304da3fb22e6c69708d1158614d95fa8abb3c6413390668ab71cc49bc450f8b420592262c35b093112ce39592d289330df424c44a988ee18da246c749091910f61b286ab0c3a068c254911f2252233c406843d0cf512a642888cd225110f621e823289471b14a3b44998412325a246c5c90f1d09de15f827688bf22941eed1b3234d0eae3d785c0874b1d2c26243a18e660b6e15f82da873f44a4930911e863b0bec72a430d8e524a52185d22719650ba635d869f28c50b5626d85b30b5d0a8e35d8c00850331dc3d9427f885211b213bc61d24a909462aa87430ed1092635592a2848b1ad412c42418eb64f8a0e4c63703a5069e2ed93ae81271ab43c4408f8c2e3f72022c03f00761a5c3458296801f031411381a710021ff442287d124b6003c0494043876e013c2bc885d09da500c1f24009806e00cc7b48eed0086023c0e48e65048a011435891831eb206a47b98227129a252400486291f3611547c841a981a65baa022cf97035201147cd80371ed209148c18f590392399421f862912bd011601b8f69048a010c02291831eb207247328f97082a1b94a068f731f22089c3148948808b00cc7768f97008a09140e48e65006e3da47cb91831eb200244bd89630c520904a068f90848b072473280431f2e1ad43598245082a09047cd800912c5091602186b500663bb47cb940d1f22011402186b30d6a07247328009087e258a0e4c04300663bb47cb847b1f36091435a82510d663d6400481c912f5091601995731dd9090620a84131f3610fc7c84237903605f2047c0371ed200cc776827d1ee6) (q (ReplayFast.packedGroup 6 0x50c961542389b623b2961c5852586508aa5ac1072b0e007404f9214a8ff426ca3f9006a6eb55cc368849716824dd2a57c6411371529eb0191c6a9433e6485f907f1e665176097945c8b9b1a142e6540d858e5102a05d40b281a3b0c0b48fd0a81b05aca065499806a3e52a4bca4705362972a49c67f0d1e119290ac67f0d1e11b28e4d1c9242a4ddaa46d03121ba05bc76a547f82de3aaaa35cd11213519163488644a0c309b483054678b3a16f25fac21111611d063a187450e822fd2a30c2671e65517617e8804a8b31be47e8545787261e7a6b8c6231b2235dc6c08d311ae258fc29182fd17e9514e0a194009dd300d4774544d807200d47a75445a0ba3d843e34ea5805e00ac752503983da07ac0f390388cab192c32a8afaa83b018ca0e54398bb616f2a11c7a512c1505e08f82e527a950360b78e6ca8174084740816d1f5127be4ee835b13dd28be32a864b145d1ffe3ff87fca80752f46744ef184ca09a47785199826646629fdc1f123454fd633f869104b9364e6c99586a7c71a4412b42398472092c34c53e18cfe1a4412d53dd802e057225cc4b901414cb6341932ca7b319f4b844c5f8ca6192462f4a3d8dae53cc51e53d582864a9a5a1d41f0da62d0a4dac12f13690f9e026963f1a2a360c6c083e719e54f4e35a846aa79b06340dd5065886212527bacf75215a0c0c832504b8d0659fa5ebd04b0c524342310c6d70c42194c5eb53b186b629229d2c35b16594dde01484dd0781481e2f390e4a04b04cc9034e7d837250249bb4e799cf2419c8124e459c8a39f2774c0391dd14e4623f80baa467524c7bb4b518ca62d4285bc1d903aa4172766d00f20163f8c8338e749d4b3b347525079806e00d47a24e458192391273ece45019a031473e4d97a78e579c5284cf9809a095467c8dc320ce365a20bc417246541a6214849492c325849c8504783da411a7c5ca9b0c822a627bbcf77216e3e2c17e90789eef41a47bb82f91ec541a617d830320d14e8617d830320d54e4e17d83031fdd4e4657f864915f52586329896085171a14145538b83d207747f74ee3806a3b8a0c9c19300513d8601a8f609e1f0324787531b85f23d128c8d1911e1d494e6158af6a323033498d47f380d2464492987f3053652ea766c6d91d99428e205840521454de60c781bb26ef189c38e5371a32e41729b5c22514a14d8e0168629081652ba9adc1a5077650e27b0c039006e3d82771c03700663b8a823c1e7208d3b7e01a8ede9d6b3ad47f34f6f806a04c466f4f6d9eda10fc7b75355ab4a4f6c7335141842e083c0db4edf80663b7a66fc1ed1c5919769aa8af68caf197432b864d19bd3bce01d91408907120c9604e459c8a030c0658ea69c8b39cc06390028177391477980bb1ce53be69ad8ef90183031c0608e3e9df339f405d8ef8a6b7030c06580bd1c953c3e9ee93d91e1d4d5632496f29c8b030c05e8e4484ff09fc2634081843602041485329a6d60a7298dc0bf1df14c0e1138a509dd300cc7745045844e411297fc0bf018a38fa67bc03519ed38de19387b29c5b1044a9a4e239bda048a6ebc0db098d34460728d109b131ac4a2c4d859bae388c6c28d8f1b121df42f08dc6944717242e28a229c471df42f08e231c5a17a471b8dc71c75388e3be85e10bca179c97f8dc71c454bfe2f38e28a5d30e3c1d94dd7827e1a4c34484970bc2375a96dc77b0efa177a7d3c67f0d1e11a26c9c2e5023d36266c985e31b1139fe73f816d1f4d4b5611782e70e394106820908d03c6411a820c1e503d2410282ec1eb03da078482e52a39fee077c80a529d889a028a929c17924a602b2414c27d03e2073a008c1e505f6526441388290fbe1fec0088116a52b569c18d5273859e327a930ca8f06fe298292dd2db159549664d4808d14ad470e8e18a86a4ab1d742a3524b970a49a488a4d1f870e4b8c64594811a3d201613388049423171c5085247a39211a2920c419098d30161b98c04a46f47248df4b8fa2924434162837b171d0b8e11782e299b71ab466d522b81de4ec2914c03b2481484e20c941aa41f06340da52058e0e1c6c28852038d121a4c24a51f989f616ea8edc07d01060a4a8eac411026a17943e44001806a003493380010f751f4e20784a487cf0ffc1db94fd07ce21743e951c3953a0c445844ca580be32928dac023003a08828a1c54f2c3e17248a15121803e4482587cb0f1491468e0c981d29d674a3475983faa32b0ffc8cc518782a62ac2187c30f156945be0308106943b284c2e58a1ca2c3008c083515d8e961d1c3a48bf497c30b045f04beb86f20df45f5514181a6019289bc7a50bbd1be64d086f915554276744909d15f144c621486cd0929448600e82d097c30afc5f049e582662792780d1431709063e0c781ba99db33b4780511f81aa4acc1c3816097b71cbc3998bdaa13b5bf45725067845641163148a509f2f017403182ba9f231d5ca9d4f7d953a0dfc5374f01a096089c75f4e47844e3b02677ccef1e02089c7234e899d122bbc2e28ae29d1317242e38ad68f731a1433e87b8962f29d41bf8a5a961f2c3c58b4c07805e00b40158e8896f32de461f8c0706f22e925bccf7d16f20dfc5f04f7d86fa0dec5b44f599e262a3278cc37b14e53c4e1be837915413c160a991409ddb521c0de82a9051d0c163a583049da7078c4654eb58c52) (ReplayFast.packedGroup 6 0x52dc03e896c8d971b2c63a85550a9e3252b09c4330b5d4c06885815902b64724967948108aa1bf2935d3012b660f4c47f4395859a520493592ef03620e544e355818e6a4b3a42bc6ab10ad1b96ac086e51ea5583eb4282f2abf70a3411055f3a1c240842f290e4abd7438481085e921b9440eaf591030bca179c88055eba06a40dc2f19030abd345a48c28c6b03e64cac3af44c189825ac2332c1e70cc9579e2f48ed4a207440c2f491048b57136ca1485aaabc303bcb8651fd8efa47f2177c1b105dd258e818840d1df212541fa88c512c61292aefced92c2a3f72aeed03702de564482f8edaaba71ca4a3155778dba1132262c6ab09894a764d189a90c8626928c8c6dd2321477e5868ab515420cd456a51958d66477a4f6c9ed148139265318a5d066a297a6d0c04d26c615e46d04e43aae60294a13807b092d13fe2dd85bd09fe31da60ec32300c92f7654e8a6f15622a1c1bc8bdc97d7533c9de4b8781d62a5a507ca0f04ca09a47214a0faaee39224fbcb8717d630724f6ca0f13ee0cd44f64f3188163cc28c8c6e10d31334606d929c85c70b44171919098ff412c12c821526ed2ffe3568bfe986b10743744bff840609ba5a2c0c901863ab22c7c58f200e0314740458f8192030c755441ba08e521c82e43a58286106c2828586828f102c02640ed8f5a03b42b3836d277903b607685d701da159ca29883681db159c07683550a9a051c63f8cd1197a1cac35284cd298a1e0a0a3c1470ace0dcc9de4147874e051c026802f0ace1d8407687a504e616ec1ba8dd105a60c9c6f081e9074a38e429a8531002a3524a6c8e1d025e46521d2c58f186a171c5a28bff0e560e92ae7c03b0082124aae6c431092d563e558837d14dd37fe363964f092130f635896c6986b30f461a8c46828f1e943d6814697db09a46ff4bc78d4a29424e5c01f1395051e2b38757178e1dfc0a34bc7ab1e159c0768355178e0dccae68a0b166a2fb46114bc7ab1e159c0768355178e0d54ac780ed2b9b4e0c4638ab1171e2a72ac7c0ed16150b6615f82d897db1ab458988c7171e2fb261ac5c718692f1e5e38c230e5a197c5f653fb8b8e2baa649cc4719264e7c5aa5201a3460a5a8e0c6d304324fec14b4f6d8d3e48020b1c69f2382270a076c3a701da564c0b14693982e0dfc52f4163872603b436b95ab2256058c3d946818d021a4c23442e385c6563a72ccf6d1cb1572642983e8ab8320dc2dd55bb90661ecaadcc0e529b556b6214968a9b671904556495b9b662c1a498c94312b624c2597c29b165d553689585ba900f3e6485f880720fd4c964d489ab132e03ac4ca4d93974a047a076c0ed244e2582076c0ed2a02364a66ac71919a927ae2f489ea974b1c1c5d24f19a64a553260bc3791e31143e042850e830f07740c3407f80fe305a9eec0d727b9569ea01898aa4e31754b2c46458d0e1912060c0cb018120e6309883889f31c3427c45258df61492294c6fb0a512e0e107927087ab030c1ea417f819a05fa50bc72d17050fde3ae83f693631df4b3a484b845e59ca32ac77f142d03b62b88d930ae61ddc1c983a9009a00bc36b8d8d1ba2378470481eb0266102c07680ab01aa11ec8308e1d087626c2076cdd103d60134017862301da34a413480330caa212aad1c99f1356171c4d04d938ace1ddc3ab85131b253f8e7f182271ce956860b48d0aaa6b4dbc0b054f1aafa53c2a4cc0392931364e3b081432a4e4ef40849189174a0b4c07195351b26352c6f1812f023207a4ad38320936300e402149af937a26c407589aeab3709a492bc0bf015e495c14e498b8d1e262a9b8d37120714dbe3bf936eab33000ca6d4f6785f60be47b3557784ce3a5a798c4051e6153c6a78809e974b1c5438c941696932d2414d8ba4a853177c8bec4332b51312636a96e12bc919862078660982f0a148be4b6d96da50a46248379182d50a65b68bb698bf317ca1455478c4a188c34786872d0538ee71c95771c7650da819d5471fb5288e33e8685051d287680486d9206528465088a2d1446286a508ca1d14462842ac8d0e51fbe05ac81b5581826604b47bd55779db63f7c0b49036aaeb44ec9788352aad7523436c947eaad30bec8124e6f844a08a473755619bf205ac6b5554da80e075c16482f2aa9703bca3c82c702c9551e36c8fc0aa830d1c1c7553d94be3c6452e51cfa39e56a24b1c9631d0152be14d94ae83270104ac183f5032554ee35d915d115322a436d469d8d3a1a8c52855399516291453b8cdb14b554d66e98dd1023d52bea578a509aa744ec978834e966f10a459b8d5308dd54b606a92b2a853551c63153a586ca4e929eed4df28514aee9ee92baaa2b441ca4252ff8b7a1704921c4db0b612c9e59388b68357490c0d540bba5fe02eaa36c2ed28d9544635a8c10a5530dbc1b992a8a9ff4acc24a43cd8a0a0f32a7ec191039d53c635a823f0d3153b6522835f14ed4efeaee8d14a7234e4497fc0c925fd2c5658a93bea9d71ad412d519184220962787cf0f232112f625e940704b1538685294e1017e3cca402c0bf1009539619382f2a0af00bc0169056a9c3528485254dd82d23b52a67c507282d531e02b80530b0952fe05082532af952ee8038f531dfa3fdc80a8267100d52e60f4920aa243091cb1a5061883a131a3ffd12111591ff63ff87fd20c2427a961c7a50f52))) (q (ReplayFast.packedGroup 6 0xe5416992ef2392500409593d10542206440f882b10ce0c843e990be872b4174a4480ef1e1e041c0958c8927a101be186910303921ecc3b085a50736088c3be948918620b4c117806f2b02500402f805902564ffc722825505ce06c438e875503a641741b58ea527a21b647cc90bf1ede44021b5ce4527a20a8440c881f1056219c19090bf21763ae421f87d280df072418687b30736440c61882d3291203bc2e195eb06ee088c1e181a5072a391412a93d917ca066463a9477065e0e1c78c806f2ad60dac517883d0dca2c8a1cac1a503920c343d9839b220630c4a4480ef0b4e088cace8d2d27fe01dc24a896d2bca0e5402d86cd233a42dc64a93d10db2538264acf0f034a4f443728c8985422064a508935081e5112618c0ef29ea041cac0916f00be01641ec93ff184f009c5b3c1b904a9258e12d820f071d1bf61b0836714ed0c360e487b316be1df418686b5085a16a423e86fd26f60e3a186c1c9061a37b4a00462b81b64ffa186cb67039210cc6f6849d06ee1df494b95810b8611fc23e8477272a03bc08383c3242652b4a5b8ee918220b4c9c8825522b61a6c0cc838728ee501c037895b0f2a23743ea8f8b0c5624ac5358afb0386258c780406f953a01bc8f588d90f7a2b041868afc96cf07243d94b65964a2d94349835b16cd27de0ea89f7093e309a616cb0f0d260d7c5b3cf5916cd309e7bb8aa0984354ec24f926097e7563c58548f5a7a223d411495e71d012c8e520944480df504c671406d80de01b433d48f59db208a49e79004919300343f8469d8d3a54ea457c377119223d44578a5916464e7c5f98c88964730c42a78c26915f1aec59188af185a153c6104b238d7622bc91e48c9953a2c8c34e8b8523662322621ceb71cc20bf474c48f59606324c90e86bf11b222bc3de8c4311ea308a5aacb0316aa2cd433a921c97e32fc4754822b207d2fee858907305fa3e125f8c229044a3a3a5efcbdf019202f47884bdfa00a02fc77d4bbd9d8e43a4833905296b743bc2f29028965b3e841819086964b2c5c4e48bbc89eb2b1c27a8ae096472fc42a78bfa948300ac69d892e943718bc73d496392c63fbc4d7c13719bd258e82e81351c5a41aa464d43f164a46045ef4863825e3d423cacb5b0f29168e7cb941a8833194c56d41c9883247b44318b3110c610642d191ed2bd6442c0a4961503925234a7a95272c8e50041699341179e1b9402c8a41280e4acc20685e91dc63fdc9518ef91d023d4c80a82fd1469072620c910b0b46440c8f688630d8e57ac4b19481119226449718219055a237c147870f0766122c0f981c8919323244d549638f5a05241c3839b1322232436589bf2bbe08a48534863883247b4885877d24d6106488585a32206286c8f685a72bd60524b0a89af291a522452085e9164652247a98131006a523474080c700561034363910b02b2056c36b948100522cb41d695d7202a258cab18862965b3a0401583b328fe51b41148ed31fd52c8e8859615291a57ac0a486d707320e6c722947f03d6103c3728a410bd23a047a9802b045254da520d5df02de40d24d7c4192216168c50d91ed135e57aa50dc387055a4d044fad16b076526be3d68149132223244df8a1b148226342aa822f2bbe40d49678229279e1b8c0d2913c9193440c2e187ad0d8626644ce89a90e924b822d1c419221605643be85a3119210cc8c845a38b461064885944708fe1b1c3d6847711be53d46358bcf19761d7a2d1c419263a11dc3d684bb096a1b1c2d148df84320e1c92e45a38dc2442c26d81590dfa57a4a3a44198832168c64a8b30917350bca424737856a30f22d1c4190e6e22e44fa8b232bd6440c39b88df11725a5c36482ad0b861eb4b09870d0b4626bc4d8949509164b2c94e49f59a9a502a46fc7371646106445c95eb0f5a0e3c46f96728e6f2c8c88185c30f5a57ac20c877d0b4e387c15686c928fa27d4b2380ef076630441bb869b06d20d8439b938f165927d688185a70efa51f4af59697055a440c2e187ad135e591c1d949af86ee26bc356835f271e27d270fc4192c8e03bc70f513984ea08840ca82f29c3f1df4363970d0dc64ba264acb23056a307636395da967b0c9419184c096472cf420c877d08661b1c2d784e916461b844d84b238e1a12ec25a810d1c3e01941928b22978f1cfc2ab93de967b1b1c60e4b23871e51d258cc6ad178d22e636384330d6622e246fcb0f06be297c7ac869323bd19d646f87bf11b21ef4a1f91391679106626d965908321ac489a86752d465894a428c3c93cf0da458c4675895e10662d584192206169cb2c877d0d8e279c15686e30ce9279eb2c841928321b1c88185c32bd6279c36387ad0efa0ddc64a92cf045e03bc59193a52e193256b2a86c7192a593a4f3d1db13cd19d6adf86990cea5c32a0cd6550d8e440c2d385c30f5a136c3be94ff259e506411780ef02825c341d983772bd64e9459154ff87b2069402e94fe88331b9c2d59659263a10643648c1d8efa03bc370970c883359f411792cf083204142d3877d0d8e12ec60e9622acfb169c3be86c722d6588e1d986e12322588cadf8674aceb0a441c75673a1de43b42f49028a74b1a6c9c793a515114e3e390938eacbf0fd49bb56598d661df436395e10b55593ea5b86e8aaaf555c03b9548ac471b1c6084c9581de31d60d2915b02ba) (q (ReplayFast.packedGroup 6 0x1ac03789a115b2293c1b490e1204237d47c38f27026a02f428f817d21ae1fc423b925121ba5694057926713d601cc45048e386ce0da458e451786d2293a247c98d06d20d84594406b8a2e11fc67e85df286e169c247848b23d2088c03794992cc647b44d0948d11c64bdc9a0806b28fe163c12a915f280e1b9482e87b328ee2904ab592b091c70564086807d10ce238c15280b68a2f47a403785c30bbe27cc8f6851725ee0ddc57c8a9715ea2bc439492d28a2f177c8f689f721c237d47c388c915f2268456c8a8115ea1d2c28b869f163d27de4d08367150127ce0a4806f0c662be44d08cc9155527be4d08361155523268709021026a40847c38f27017a23240be49e193de0d841b38bbe93770aec1d949b3994a0eca4c6d503136d252e37183b291eb0eb417948e3842647f40ac825527b22f948df919711ea238c1c38a2291eb56043d941f9876607e419648e3834a23d424a94ff11c64aca47ad4b72482238e013805b037122feb4080a0915f27741b289b690cf01648b9483d95562be45278cdb14d11f7642187dc906b0bec5d3400d826220d2000c00d00021eec3ec800327ad207e06d881f284d20d609b8f488fa700bc0168fe88ceb2f7c8028efb20263d44a2e8ff48a7304cc0968f7886fb2fc48268e47213101bea44806e855319d479a406f86fa01bc29c87d307360eb41548e892b223e8486382fb13291fce3f98e28903f4bc4226453986fa01bc3e995f3103e0aa474495910a723f7c81b8fa113560cc4683899706fe51c44c8481f8fa60df403783990a723a24ac89037220a3e84863899d11c603242a981e92ae11ffeab08d8e8fe717a4719437da3d201bc3e995f3220648ac1be87f305521ffca3a87b30912207c0b78e89206d207e3b08a111f4240dc86380c303da55a23ffd16b167a38da3f9c7f32be50df603787d3220648acaf9837d0fe7122488180ef07320e6c88f86e50b1e14e467e8e8902be4ff481b8f39010a46440b787f3134d0df63ff9475076637b43d9837d28011ffe8b58e37064612d625a84bb23091f4e03785de8d3b1b5c3d946759e6617a477e4539a156429c2f2900689133b6c76c85e51d01115650d8e7088571c34288437d8e6a484c5c4432b89b64834b7241c993e60d7c4dd406f83921df43d9806f1c6e1db4195958680df07243d9806f16be584a1b5c2df04a90c363958bc680df072403787b3055f0c9c8b542a996b643ca070c9e116560d8c5e0406f81c20abc1d991030b4e07243d9806f0552056c0ac948100520c34aeb8ca5231250048b99231231a1a3424a430dad0a4aaa154c1c900de038488195eb0f660abc1d996730b4a169c3be836b05560aa436a830d2caa1df439a80ef02ba5c3403e86b712da4ad4b4092b70ffd0dae616958d161d0abe070839b27a21df40e487b322061694157834706920e1c03791e906ee170c1be845506d655acaf6905e86d74f440f587b30ec257ac99082d318d61b94a00875500b210ac82f88f506d511560e4806f01c21ecc88185c306ee47a41578387068e1df41cd93d106fa0d24ac088ad0eaa10acab5895b20be55cc5c2805b11b207543de87d310f510ae46293d103d6440caf5932116063c643729499085622fc787836903d629444a5853888571adc230843b1c8a5234520934a86fb26441be88ad134e1b6414d89b3137e19d45c2437d8eaa52bc4d342af839201bc07091030736169c3be838f0daa1ecc157830dacc657949fb80ef1a5a5c3423786b6855f1b5439a80ef1a5a0574b86808300fa1adc4b68291166e18d43bc40e183921ecc2198807055e0ecc0e4806f01c20aa423b847d0b4a1ecc1be842b01de53d4186815c86fb056c0ac8d1f29020df435b442b8efa5604077921308aa5c32070c7b30766038415d8ca52d0a07d41799172872b26344df42af87360aba1bec02908aa10aa157c1c908661ecc1578806861b007c0db960e855f01bc0e482af070e1eccb2a847d061a11fc1be86850522460c3d9960f29e90df60e4814900de12741bb82af070e170c3d9965508fa0c341be847702aa07f4a3b88af1e02256a1becc93153a47ac46c88350cea308c59a8ce714150c363be958101de52dc22a8c10855f07243d98433100e01bcaa0837d05e6460c1c7822f05a60d240ac815b03921ecc3b091e906ee12743be85c308fe11f4608847719a21adca3b9301280230dc0958185055e256c1868395250e2dfc5364395817641747748a4129763c040b78e2d1d710c361868990855f2c0c5aa82af28fe4a1c1148d3a86fb07243d9843300de201c1c781590f661df423e8c110d6e1154ac094f4861b52bc34e42af960628c439c8a3e84872ce41b3848906fa2d62037c1c900de0c3488185a70f6647a4b3995eb07660a9415782992d0a4e141ca93d30486583c5b24395ace62fcc88185c316ca1a7c11787790eaa30844fb430d839201bc3d9830d085a0e54403cb5f0b510e560e4806f061a10b43be839489130d9c5dc43958d6a11f48df95e0861b1ecc1d98ded24265604a00406f83920c343d987612206169c1cd82230efa01bc35a93d32c4a50dc78780ef29125444ae28489233641741ca87d3100e0b4c97791c9280204ac9e886d9265242fa403c0ef29ea47240c293d10db2201a3e9d3d10db2518483f4395a0ba03bc78786b52c4a10ec3d987610446) (ReplayFast.packedGroup 6 0x1b5c81588cb1aea35cc8c84f798d6222bc2344f5fa69e22227abc2692549206e097881a9eab1a3c3454f4faa2a0eca7a4c4710a853d06a7a91169e6b08fc12986989e5b1044999400185f60002792d09f1e5a42e47c68b3720f5206e17d881a9e473f5478bd02902d23b22788cfdd1e073b640b490349dff103420090fc8a5f14dc2974efd806a1fc43fa87df2b321f1a77dcefd1fee3d4c80a8b37200d3b6e7aa9009202e3fe459b8efe9da71d9cb4a4875881e104420590f4800f00dc01a80071eae395c7b188751ebd3b163b390049d83469427149e786ce279a006c1350019390e80f8e431f9d0b8e171871c9c8f391c84c4ebf881243425eac03500663b9a5dfc40d080e434a5ddcaf717aa2eec0758bbe9d3f310c0b48fd31f660c0c7a04e7ba6363d22733c87719da2c3a351d3ff0d465852724d53f1af1381e8578f83212e381c7914db5825e36d2723d0b11f0a3c9459b90729c8705a47604e339d7e3f340b4901c8d032844340918e9c5309a47814e1f9ffa3f8480d93631fc9385602a80289c0f2cdc8384c939e4e324c7c3426da0ea433c1368f269beb5244a4e854489c7043c08693bd09c537ce2f285e3203937bea409512963b3f0c58e90ac9af7438c28f8f889acb520c7854d3b8a1a146a088c0d9022250b228dc13f254d145628a851a9a0f43ec28f8f989a03155470a4cf1a9ea0434274913499d7437c2f4902299cf068c63c4ce38332314a66fc29b02c52e4626885c517211c9e3938e1496932d244734c0b8e7e1c8422f4b2186d22c825aacb5509a2302a4f3c36113cd336e34f826e8b031b0c2c04b5596aa47fa668c26724ad3336afe81b8997714642918f84996f35ec6ae8df302d217a4680845b1bdd32567938f872166324e84d8b3720e93226052943b014d31d68038fc102d23aaa62ad62d02d605bc7334c519cce3eec21f8fbc98973a7c7db81691ff531168e8963a98631b1cab9927b1c852fe63a48bf88e9b1d343a18cea938b32dc4e242778ea209da58dc721234d12fe1b38369163511ae25f86b108d530b636794768d470acc89240c7818e5092118c6a3053607fc1184bf98e7e1d2c5fc43ef8d9a0fbca3b41cb839658c2612c72b0e4230925fac7210e860b045fa933e9843436486a851d1f012ff61bd874b058a0d84224487b91b21ef443d4bf5918e47cc46684d12755213e9b2884e88932e3c9f78448972f147428c8f94908345248f98b970f07054c6b2966e8b2b054c137866b0b291bee97292f518d5164e3db884084df1e0c46391f302a616542c986790df609ba5cbcb9711ce2ff25f8d481186d2f96396824897bf13449e249ef8e1627ba5e3d26f2dbe1e0a5aec72d16b92f06053809f103e50b422786b100f611925dcc44b23212ece4b684178286105a5c4c751058a22d25b2d03129ba3f6a5accb591b192d6ea558bea96b356846b44b558cce1e1a5a4c83b11a6270a59ed2112a1d2ceeac88e39299d2ce693c93ff014201ec9214b37817e517259ac26904da418a595c687196a126a058d19d016117c62f89090965310c49bb4b238e522fda58ecf17211242bc36c807095b32b64a5f80a695b3118ca784a2f86a60dd2345c77d0d061a2c2169638945b147428c8f4e945301a47034a1b95520d6c53f4a1393864e0c5684a11809a0f0c7d349f7a8be16ba4f9d3e125aa09524f7c7030e321c5c715455783ee06d2177c2ef1896155c62a49e9a8e2331a4eece4914e126b610794a8931b1c0c38587788be317c482493031d7924be0f48cf091c70634b24407180e228e212fd17504bd232601a80331dd522be341868b0dd1228605794ec90ef41448658ec520ce439a403c45b1b0a50b2350c2ad2bad157e9ec95da88ab1a1434686e8886b00ac22a892e85df15542a78c5083171df42198bf5232902f617d8ca6815f0d949d8406f80d601bc84e85df1c7101be035806f24361c6438187170e221c2c715862729ea591ca008c4505e501be02683c30e061c2c0379493242a362404e84ab0f660ca43bc406fa4361c0c385955700de2ecc3d9406f8d2219fc343965b056a18ac374406b817a4274037806b015e02f42af877f065e056c0ac9603005210cc1669481252e16a4971837724b61c344d094f528021eb41778059194a0f7c04f947f16922a5c2598aca817b01ac03780bd015e01ac03790e5206e1a8443b880701de43940ad960324f2522401489ad2c8e50047d084350316431c02c90872bba0bf44f448778b5653d410992792bfa48ac9f546a1a06e1a8443b8807a1ca48ac403487781de43940ad9603005210d4b0a88079db605bc4d044358362314c71b84348d4340dc87285ab042645cc02c93ff1db60dacb2d816f132228a45168a1313fa27744f4837f0d421d24afa45ab91c622ba28bc2132cb50dae1c382a525c60dac1d940af80d602bc28b855fad1e427228bc06f015e01ac05ed591134102be0b080bd00d61ecc05783270866201a057c06b015e53d205ec06f017a1eb492d40bd80d64c72057c0ef257501ce0a98fd080d7177c037806b015e01cc3be943728162682057d10b0bbd01ce035806f0bbe16acb0984e902522be456c8aab159627bc66688c880d747a4037806b00e6122cab9847f015e43848108f8721ba3b0c86b840d0196147c2af8a13167621dc046970a815f145c4d04073a3d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc08891ef027e060c91a810701a200940ca862307f633a20cac13f020e4c8ca7d813b13ce00146a7818301a248d40b08d3b20722c748e181578db2437209dc02316cd0446a9580df819e177c3d380df02760eb41d380cf0bbe1e743cd87990f4e4b6c0b08111281616ec2de850d0a165244214815708fe122cb5986810d6a041c4f381a9194a57c471e8f8b17e5055e0b0940b09f6142c286815713ce3924953918f0e3a01840298ca5010e065423b84591caa47220cac49503263aca0abd5490d6a10bc953918f0e3a4d4412e96b300a6065423b8b28822304ec0889573054a550a088c13b01b20e9c06785df0f3a1e6c3d392db04724bc40ab82bb052e0444a65883284730a9411c862317b908e612580d925b658e421482388277033c2ef87a70276037e96180de8277033c09d83a304a60b8ca48847f06ea177c3ce879925b6097c381867f0d221c5c026927d142209641e18ce10a225492171d49105c5120e20685e9124e2792171c0cf0bbe1e9c3cc879d02760e8c129837514762f7431192db04bf058412f963d1e463d7c17d8a9314ea2a7c5468bf51529097e1ba85bb0b7a143427d86b5231e0b8a129c0cf0bbe04ec1ba822307461e9c96d823f049a094c12f959d2a8611fc245943722ee09840269039005e5244b3894d9002a120c956800d27f2361a241cdc112c2470a12fc13b019e177c3d3879b06ea28ec1ba92db0bbe2f7431184831e69090e95394e72a7e4f846cb413b819e177c3ce83b30f321e9c09d85df22d20504012832d00c6016c12f92c08277258406fcadf16122a1c5588bf515d5033e2ee80cf027634f406880df01ae14c41d7839d07620ea412187b30dae13fc4f38bed219d04ee2ee813a9eeb26b4a434f3b8ffa27725f9d3271c7a2a72121d3d9265a1252070cbf301c217c209dc0cf075e0e741d883a90f6604eca48824299270fe492a42438d8e4c8c0b08b6929f604fc0c19235020e03440118ef70b7a3e5c79d83f903a64abc792824319253cee210925518924cb40e889e719253bde63b850b2ca104ee3d986c7019e0ec406b813b1dee1b84a6984af1e761c4cb1c4ef78d8e30f4aed93b496b714cc5ad4db5aa7e365a66dc9610e6f2c2454e8b0b01d62ac2399c961111d141e8b4801d0a0d033e28981610b86033c2dd87371d7e502c791835507460e9c1ba94912c7a088c7af82fb1b6a2a445468a75152a1ccc66d4737819e3dec086810f00b2210400e87370141033e0b080cf1dee0e8c7ba4ef7819e058477b83a71eeb502c2de850b18ee210277bc0cf0a26058477b963d28160dd4a4882232b763afc36b8db49def033c14095bb196f16f42858c76850316f41d9850b0f3a0a02067c0cf108317743d9483382c2279c40f8cb68ad300748b44565a2d2556c01180f10e3a52949f140cf819e0eb48b4801d187a141e9af80a0819f141c419850706ea0e9c3d988410a6614c42b280cf01b6569c90194ce8acb15942b48b3d00ca489c12683a7072630f40fd959d014248ec00f81d690831ecc36383751082362606d95da90831ecc26c94911e75141e42085dd0aca15a429887b3167a48fc6c480cf01b6569c90185071ded36267c18505020e3624a6f48418bba210265bd5eb28b104462de81110c4619145eec96117b921060b085c30f663dd437386e301b20ad415680a713ce2104af58cb7277222e27bac7b329223dd47d2c0db1eff1b1c61e95db19113dd63d984d91e772cf43638c3d014e028435995db003e007403c94d308ee4db438485469acb27246b24ee1a2a615125d0ca2323e92e7e5d08643173d05de0bb81752d59394610992f09c7b3cec7ba8f7f05fa41ba714c50b01de143c2344b2f965e2e026fad3bf1ae530fe0ea81d700be45825b4c7050e261c3438b84d92ced25ce3218972968f29443218b4681172da4045822714723b825b4ce3d00e23942420cb7915ee38a4463910d10824e6461f48e981b23e92271c4e31be909b6823948d0182103c0e78ee311d2433caf5826d1e762da2474d6571f6e3d9c7d988e924113ede80a816f1d713ece3f2882d1ece44cc08e8f9c9f5f07b40f390429e773dd417d82f91eb9394e729816f02d63942729ce5302da3cea7d3c02f005a416a7d2c1112c713e8e7d08b37210d3dee087810d00b2570a793d4e11f463bea77bc53327a93b0e9d08f671ef52fb6859909b1e4e3b0c0f48bec9ddf3b7c77793631ded15ee96f857b14a13e8e9e882a90bd23e748418b3721853e5e8598fcb02da3ae27cac6dd103d3e267938fd1219e41040384db598ea07a42c78f23054220643f18db51ebf3d4c73181691e853afe1ce8ea18726502a11bc0c9046d39d670b8e7502de27ac75b4e759cea3bd47fd900f045249325dfcbbf1d7d138e26c84e29cd339a47508e749cd305ac0b78e689d4305b47d24e29a7462bda2f7cb791d4217ba4e4c2651c51090e5b689c904853a9e14696072ae53a867af872116d9272618889c8801f003c80d4e1f980e02ec77187c71c3e206475082a1053e33bc1338e9502d23eba5f0cea71f7a05a48014bbb97c22eea7a3cfbf02d23aa26f9d0011ce63ffc7fd90051e8e3e8c7f6802b05f2077c006811a99d7436c6f98cea9f0b00340ba86749f0730f42de4a2f872628ba5f0cbe118813e060198f569cef1dfcb5d400f9fe23f940078e769aeb) (ReplayFast.packedGroup 6 0x296c7b38239857e285a10aca8715fa295454e91c3057e1d8a0fdc459089639da0f9c1f3019f1b5c002834506de0d540a4877f0b8603bc8b9916b28f2017c06795f70d8e4ebc0af81b500ce0214adf86b128ce07ec1d3919120824f4410a8a39055107ee5728abd17ca2a02067c005068a1dfc2ce85a7074e1e9c8c882150b3a03cc0fd8e4522e604ac02c947922d6524436b8005067e0dbc1aa85c3081e106c06792b309160984b5486c9144652642eb8f7504724f44952802d00563a4211cd2631a4a259a067c8df019e4f44154803304d224140bf40cf95ee29a455e80cf15f10856a3c916b000a0cfcb398af721de1d9c85c41fb9c8a45cc095805928f245aca488005067e0dbc87681fb2566122cb5486c914463dd481c8f99220242fc41a90fa83f743b472286d71f32440476a8f330836429401a841100563d5a0fcca81149e0e7c57841bd88e6464206ec0b70bae0a52067c6c310ad030680682fd1fe5003e00f8017003a08549b64005819e001400781f903f6037427f940b0b3607cc1d6949101ba06f427f825f001a502c3be86e7056e0ab436f86e30f4e279c7248e330d32567c060920f17aa54e411c84ed241a142c11f85e920363b347f281ed2d4e4d8a11fcaab14d22af42628af883f7001415a81f3019d06f6a4e93bd037a502c159832a83f30014067877d01de53d4a3c928f13de07cc36f86e32e1907ce2ed87b2837b050ca4e940b24361a2c085400f874e00160678005001e45aca58920d0a0d003e00280cf0efa0ebc1d1916b29620504a05955b0a16003c3cc8242801f00148b583af0746502ca4e825f2962142c067859b22d20074011814107321df43d981f9065a279c2ab81f30be258bc7248633037a38cc2f496a7001d06f623f95fb232106a686589eb2031001606785db0009055e0ab909a82771e741d94069947201c40348e6a81e71ac4b5140f1862a0e3a002c00501de057404180cf0efa51e4a7a859d13de45cc02994650bae01ac3d991fd06e90286006853910c6404a002c23f019e001408685c101e6584a002c7b30dae028407883a926460e7409f9529020e034409d89e71a9e00140d4850b1f1106a6991813f0f660ea408392352a5202e4068813b1a9e06a422a92388353279c00287b30dae3e24a488bd5000a1b5ca4e945b180e09342f88b1d10ea2db459289c906324a92078c0cf0f661b5c05094910efa03c402f81d9020e008c0d4837513ce0ecca05962f1c9252742cd850b04be00340dd838f128e464414181fa835303c402f810701c600740ec805b019e1ecc36b80a129221df411186b3037a0e4c0d4904b17060964ad480b70d225274285850d01764a9c603853d03f618d4774823b0542206440a87e324a2225c20488ca912f3cc4acd93db08223f4a11dcee90176428c11d88178f8e1eec3ec87df26aa3c3478480bd1dc914f63be805f0a7a4a9a204c00d0a72225a11dc00d0a7240120d4c35500be041c00e81d900b61ecca488199047607bcb0380b7081252740d44409a43647f20d4cee301761ecc11186d717763e142888817009a06a4204955f119620b46e0864f2265205e8fe87b2837b258c1d940f1819e02843be80f106ea279c1d9940b0b36142c0de8816928f09846038bbf128e0a240034817ac5e093460394912816527412f800d1c921ecc36b838f04c210444a38289000e0a1c8c84007980e391414f92a5102e1f3c003494781762f5495244bdac5e02ec6038bd5254a232c67782671c3e023474a424d83d2078c82140f1819e1ecc050824d0f661acc07884bd041e2e0ca1981b8897b1ecc07884db2c261df42cd86c524fa1acc34c84bd05a2115244bd013204e02f47a848339e8e37ca168c4772655084608380532cbe00a2078c4db0f660844b0982d101e249f426d877d0a1a1c7429ec5d70ebd0b4693e86b309b61df408382d100a6473c285850d0e3a06e43af853d18fd084693e821123f9144668c892a849b1acc1c98962847f0284067877d0f661ac411f94f528f2167407789ef2d461b74b86423f8142033c90694fb277a08fc1ba825f019e48342eb887c847f1ecc9c480a1019e4834a7d810f00be49f444b92e88383251c49d40a1819e125427f85c30f6607041aa8393049a08fc41985110142249e02d805f29a9144624a84ff047e188c8fe40a1892a13fc3d9959d2476170c2888495014245f2424c7fd1e4e29a2050c49509fe1ecc359859b0a16028406d81d18d8e1ba2050c7b3092a13fcace923b0d661b5c111952b29221df40508021003e007403381d1020e3b8c030812b26e2175c363919507f61ba4a8d8015028e35d44658bd31a3520ce1aa849509fe1df4906842d013a33c4087805f1066144431186c515b120ce75394cb112d14468ef89dd10921e14463910d243a478454d44ff991248347bd449581de34b20e0c1c100b6017c0878107241a537a0e0c6b32a560ecc3be84950c461b140e0963900b2041c01181b9282a58820e0c1c1071d1256a9583b3187a0e3c217c6b3192e083c614411182222aca06ec0dd2a510b8e74f901284bf390c73f816f02d639aa12ed01302d23ada129ccb70b75092e92c8ac2847346d408641a99b0e359c0b48d08832b292452c8a4701d6295a088c15315d9037e6de8d491a522cdc6f040cf819e177c96d87a70f321e7406f83a90762)) (q (ReplayFast.packedGroup 6 0x31a4a488219051e017c0e9812b2cee0b3c1308beb0f1607cc17182118a16021c1084385a04e3f4c0b48ec685c70e9c1978c7503d211fc791858f1ebe2d94788838505f61034421890f0f8908e60038001000a0d8c89d83550f660e8c11c87990efe2fac1d38c69073e312c00380050f660e8ca48800106c631a43bf879922760d541d38beb04720e7cb1e83d900be073ca4b869f05c6102427d850d0e3a0af450b8a450536296a1cfd491073e0f6402f81cf08262a7ca4b87671e8e3b12209c41305f60be472b8f3d02d23d12209c10b05fa3a5c7f981691f61102643e85d90b750f66087850d254d0e7e63a8f231ebe0beca4b4239953a295454391c30d5a08e21b1c005000e0e243d9434198aa58ba12ec25d1f91001e3d38006867f2a7c2aa8a9284d73a7c7a882fb204d001e0028001000e1dfc135839d065b0d34383870f0a3509ae0038001281609ac159d12b04a509ae00380012816527412f9491000a47dc28b942b0b86177c2cd826b2e3a51ec8a2850b22d2084461f808b056638f4121426b800e0004a05949d04be00148fb85170b860ddc1cc826d011609ac159c5ab097e15541b38b2084db39a47574263825e04dc7a8423ba3f6177a0f9c91112160c4449e410b9e9a396c0b48f3e8117022c3a2874b1619022e54f873f1541001ea4883a3074e0e4c002836f07520d5436b80010efe0cbc2e180070a2644ac1298c7516b658f40f48f230dca3d7c2c782fb103604743f3881d10860a7c1c182610e7e08ea003d491000200141c98c6907460e9c1b783a906aa1b5c3bf85df0866022c34286b10dc20d4c383870f059e2e948d49677254e142c02f80530256001c04388df09162ca2003c001000a31a40dd8c0710ea40e40e7958304c6001c085821504ca3a4c7f781691f59042e0f9810a84c739145f0826309163b8c92288171cb2039462842639ec237cc9f2883283e7301c72285c3000e098c0f9823b22ba1d3211dc1a704860c441bf8a8a8217170c135915d0e822c32045c5df08661b1ca488001000a0e4c63483a3074e0dbc1d483550dae1dfc2e191f50d32087c1a0810b293a1664136821508aa4e2423f84770b821434285871d26e21cf43af93cd0a22069c121821101c608ec15082b301160c0418c8b1724c21abc50b431995c6155457c42b394b2290c5228a4b0e5a25e2150c0691e3509b62ef8005000210cc363877f0d32042c2cc834123ea0dbc13683550b864e242e0850d0e3a1cf40d3824306222c5c545426d8bbe001400084330d8e1dfc34c810b0b320d048fa836f06aa170c9c485c10a1a1c7439e826b834e090c1888a4515062a2c354872326d1090e52e8aa10b02291a085d10900a6042a10acc571f8907ce0f9826b1572293456d843d14f907ce4a792a4834f29c4586858114ad05c604285a702bd000600280010e321a440b8834b075205c400087190d2200141a5877f034e519c508847f0d0e1c2c2ce95bd074e0a4c3818717270a4de41d1903924ea02ec23f84ed087611dc25884ab03e6017c8b941f380ca474c09595091b41069e1d481f282e300040028d21000a0e1c000833f0c4601341e182150712167412185df04e6189c0eb81490b8619641cc81a711b21fb4a4894791942534c0b8424398ee519a10ac00500021dfc1ce81f3a95627bca7a41a78f2a492c7be4001a8ca00020c7c36914a1033e4b08214815b07e4a334001800a033c0d3859d04860a8405683ad000102b6aeb93af059e4aaa000c005019e069c2ce81f304860a84ade84ed28ce10ecafb92750efe0cbc3d9878b0f321e6ca4880ef22e651e4286850b09f609b40af923702561c740c78067194a098443a8ef9180e0acc2d580011dbe3b340f68eef0f8e1f64056400190ea3be40b780010bd2232475b8ecf1d1e07b49b140019df221dc70b8e5f1c9607b401a800085672f547d787c50f8e210c3ec80ad070a3c82150c243019e27d2121c1a7000a0e2406781f30f6505c60b88961238639d20b8c17112c2381c4f58e4683e71674afb91c724ea1dfc36394670d6256fc01482cf03f20d2c34b8c3d0d421e9c0f984af18ee108420983da83e7177c2578c7703e610820fcc77f069256ca0d3d465034d06d61b383691489069e00280cf036a090c4fa826d01de1ecc15081a728f253d48b98ca5255648141e1826129021e2c02980ef065e3be48e092c1077600a403381f92ce60aa41c287dd24cd0a8600280cf29ea06d43d9879b048627d4136948122e6014c02f947901de0dac9c295d7039e4814b2e95ab000a5204462906484db52048b9805300be53d4077847f1bda11dc23e91c923ae1ecc10f8ca5258248041a54243836a1e743d941b5819e45cc095805300be51e48b59491000a145c3d3806b0a26090c4fa948128ea0ab435081b504d9090ea3c917300a61e9c035851701de1dfc1cd8387069208fc121948c849b51fc0f5840f017629040bf88cb16fe0d8c1148fb7135e3b62121c0ef047e45cc02c92b301762da436b812b00be0184a3c916b292256cc2eb8c93238e57dc61f81b50836103c77183d9180e3c9c931423f8dba1b8460840cf8752033a0f9c5090a75033e06781f329ea08fc28684fb2a6a1e643d9423fa2e6017c0f980ef02be4ebc8b594912bee033c002833f068a0d543bf83a70f661e6c14995bf039e1a6c79287fd14ba) (q (ReplayFast.packedGroup 6 0x27ac7c08ef48217391436b800105a6170c0f68263021609ac24583850f8a559c41782fb06420cac3b38f70870b00e401a893d0ece3e4a195d567254a3c4c1bf8ab484d748e4210873d034e1d7c58782430c6a1024135410b82163dbc1c242e3874e0e4c079800105e20bac034812b045e0b8c3cd8799282e0b4c9a680112ae6029c052942705263904424401198ea58f479180111ebd0b8e1d3839301e6000417882e505d601a4095822f05a61ecc1719041065500460978d111f5239b47d5822700210cae36b934d0bbe1b1c29d852d037a0cacab9896d2d390cae372949918ea58f4791858f16ca0ef477f892524c50b8e09580f305c60caa1decf5f16ca3c4468885e91f510cae21980f300020bacb1e83a718ea0db48ad87b305e201a4095822f232216bcad4870d09f2562c03083db0af63e9c5b284831e210b8e1958d4c84770adc26040f380020db4172822f02c233f42d2871d0f3203bc0b88cfd00020db40b0928f092a01a411d87b3232203ca11dccfd000208bc172836d02c2169438e934d01de05c44e5928f2cc60bac034823b116614cc1c983a70f66464491c81d7109108ee3d983a719fa00041b680ef00d208bc17281610b4a1c749a681712caa4a3cb3182eb0726464491c8421034a105c967940100c20fec31a884884234b6c11d4191ab6616f2067c23b0ebe19f424591830c7501fe0f690a32acd01a634686950d0a00041b6812b045e01a462c9573103e4bc4b4e805905ca125406780990e3a1e6403f40cf8d2e1a543428465019e06443cc84fd2b15064634b868d0d2a4dcc2ef40cf8d2e1a542d795a9019d01fe22a87b280d30e9c000836d089a08440348695269a0bc417282eb025608bc16987a70f32505c38e80992c7a31d40f48263032201fc1718413063620bc7af8f23006a344454b8a9f121e1f142ac8fdc83231a549a68263089a0004117871d013231d40f48191051a104ca4b8a9c83231a54000822f0e3a02648c786970d0a00fc0c88451043600a426e83bf077a562c2368ded2bc911460c88695000208bc38e8099231e53f433482212c224b0403384fd08ee301c2bd8875000e2f4c154444d8d1a1a5434295e0889705a474d42799612155456f4239953a27ec55842118f3a01a634b868d0d2a1a14034827904221eca034c393000208bc34a823905ca0f6404c871d0e7a4d34175836d251e04ac1aa85c3074e1ecc034828d0486104c20d821480d34a3c1598191007e4a3c34b80010b8601a410d8455065a12bc23b85c102064dda034c73d00d2085421ec24308371a4c60b8ab480d31cf40d386d708aa0654a7e8243093a0764204838500d23d1c2f744098eca0c6434996f680d30e1403482fb1dd50f6628196aa873f0a0c1c743638a0615f2196c50b08a61702131c13304c50b8e23f8e4484731a54000836d045e0b4c11c82eb05ca4d34b1e82e30bbe144c2968f5f0dca0e4c1d38f2318ea0bec400917085c71a5434b868d0d0a16bcad4870d2b16017c0298059136222dc1c983a729fa3cea11cc68d0d2a1a14000836d2bc1084623f845482570dcc00040cf8e1a562a04cc59923f101ee043848b26ed00163be916c80030014000807b0e321a4404c94ef06a1026603d86910e3200040028099071253bc1a94099813201ec34386910e3219fc00080050cb21ecc51796290dd102661b7800480f7033c0958001000a01ec1c4913b1aa60264a21407b819e04ac002807b00021ecc3bf82111106322423186c711d21ba2108d49d29221dfc10986b306a208ec387871b0a8e010466a40cf82560014108838918d2000403d836f0efe50dc1d3879b0f321e9c8db943908a22b6402d81cf0c72033a108c0050efe1ecc10895b300f60004108845b0f660e9c22a407b80f604ac000800504720b8c1c48d530133017402880590132035c9af8f4e85c708e400080050efe1eccad984af1ca20ae47bf423980f604ac000800505c60e241cd823885c744eca214239800a00043bf87b30d8e3e948cf407b82560004002807b07520e8c3cd8799074e0844a48877f286e0e248db836f103e31a411c805b039e2fac42442398efe0e241b792f12aea113c7bd8ba524090846002800106de322203dc00506de04ac000877f286e0ea43d983a307260e9c7ca9389003631a446f80a7014a016c02c801d00f627dc0e781230bbe2124298842083f31c3c5d241f38efe58a43158213089904ae0028001025642541b795b70d6a035c7288ca300a601dc0f98389260a03ec917879b02cd07ce3d98005000204ac06b8e51113e56da095c001000a1dfca1b812b0f660e243cd81f32bb2417c8db805b00b24d7c46b83b303f256ac3bf9615068a50b482f94372bb246dcb148295109107e60e785db243107ce1b793050d4603ec0b891be82570004002812b03e65854aec905f26be07e41d941f3800200143bf82b504263074abb862a82570014000877f068a0dbcad99614800f494c57a4001800e1c6400080050d225152003c001000a1dfc1b18007065a0ea4003c001000a0d8c89d80070efe04ac8fb834d0e0e1c3c16792a722d226ca095c001000a0d8c63480070efe1ecc3cc83a707461e6c11c82192c8246dc1478707059e4a9cb3b805f03a6121c09582112c7904ae11c8007000a1ecc1d383630f3646dc3bf87990002590438392a7090e) (ReplayFast.packedGroup 6 0x1ae000822f074a0d8c9f985030a661a042e04005801a000c15b8007000201ac00294672b7a167428585cd020a463406e400580060eb4003800100060ad4156800d032203bc4a586df00f60bccb2488e32902001203dd5bf05920b1c110800480d71b9c001400d8736000e003806b2816000c61e85c08007001c035940b0566001c000800307660b84035822f2816026496d871d000e000c3d3800107661d7c362873d001a01aca05850304be0bb42858103114e43241a086d70b86177c2cd808108aa1ba4078949528661ee403d40f19cce033c2f48e6f14a22c3c75a40cf8352069c121869306310206319848f03510036003806b28160acc003806b2816042c003800300020ecc3d382e108ba01ac117940b01321c7410a803f0969000e003806b2816000400185c10d6216ec216800d08d20e9412f877d0f4e0ddc2e1808105ce11541a880f08103229c159925b0d962ccc5fc879306d246cc9e0400d800e000c035940b095e1702001c007000201ac0408003058e11541a84003800e01ac1a0839904da07a4a05850304be00343d380811c8a142c000822f0dae0594173855f1ef221d42de91830efa033c28988b30a760e3c7b08261053e4a9440c802f0056000c21a87e329b63972067c007000208bc035940b0132142c281808102ca0b9c7bc85bd0efa1c742af918308aa1e9c3af86c5071e033c148416586820e6413681e904be00343d386d710ea0e3c6038e4504be0d041308947254a00d47294081800e01aca05850b0002040c117809901021dfc163964526820e24635942b06a231b434b821f07320854179853b036e01549bb4081800e01aca05808104a5020e4d7876712f90206000808305ce001c035940b0dc21b743d3850b020608bc04c877d0b361c748c88165031a1df438e875d0a7645641e0838f010238548a041658f4e0e7c10a4083800e01ac1cc826d2816140c12f800d0f4e142c000809905a6229c17989c70e2a020c2a38281180e0d040f484ed28161b5c2cd847b23220e3c05d826105060a7c771816510324a94247882b0ab20c82041c00700d6502c12980010732001c17982c90e2a01aca05850b180e271c1a0826d03d2140c12f800d0dba1e9c08186d70b36464425484770105059620884bc81070e3c130828704362ca405d8ee902ca4a942a9855912dd01ae003806b0766591c0418ef728cd059657b897312e1037635880ef02ca38a400b84c081070004003806b01ba463404183b32c8e1fe463584550002001c22e918d268253f43d3847f042a21443fe823d94da29c43218a6a842b0b443af41919b1e37e40b78d0c81bb001c03583b30f4e00040a082e108ba03bc67e8171089a05748c8807d032248e411e80ad8ffa297452f8a7301d629c2035c0ef000e000411786d7015a33f40b887a7073208fca46801b042a0b1c9a082f3280e0374134806b0a76593412640dd800e01f49d780dd0bae01aa126cee30dca0932134c4170841085605680ef19fa08fc3d381610bae0646077815d00fa006c003806f17660642056c0ad251d001e1d4800682571c4406fc9ef2a4d01a60348d77025e34c2034c12d026634e2003d34d000d00460b08af70df232ba003c3a70256037c000836d06e601a402683c30d1e19fc169839307461ecc2ee85db02c2085417880070c8a55cc2348ce10021001e311800712ae258411c42158c4e0b4cad3941d0afa55cc0db8503002104ae06f8841093a037c000837300d2188c1aa85c3000e2d2c3c388d10f7e17ac4b0827881bf04ac000836d06e601a438885d702c2037c29a853f2a4e27bc1599573110633a206fc3a700d20e4c09585d707461a1c33f86e90d0e1a44311862708fe12bc1498ce103ae037c6e8412ba9120e9c03483930f4e09cc0008bf90bbe0db41b986870d2219fc311862706aa0e8c134921b0dd2170c23f88830526097410a81d7025509a603486870cfe1ba4034870b072600041b6928f0d0e1c5c34887190e22188c313822f08fe0a4c0eb87d71c563cea034c3a900d108f60ea81cf004608f2131c22f00361b1c131957d0a760fccada42638d8e303cb4e42118b4a13aa002c0052e21064622682108257104c12140f395ee2af457c86ab271d01c61468635189101a603880f300d1042e3be825281e71dec9c487b280d301c400082e500d208bc07980990e3a1e64ad987b281e70e9c1c9807101e6000417882eb00d20db4095822f269a56cc3d9879b0f32505c0859573103e113c1498f0f20821b947d3800727a259cc1548875047200cc13487c720661f64aae410b80024d34169801081e303c40c8407181e6000417882eb02560e4c1d3810b0ef61df43d985bd0dae363c6b58dd32082382c03881691a564eb4686410b874e0e4c079800105e20b94175806906da04ac1aa822f05c602642de83d90b82166c285810a805b00bc01690570fa617a482c410b800208bc38e87990f6646442e1934d021655cc05380a52472017401080670a2221d441e82631e1e1b5c39e912b08420fec31a825d1dc641747c2908b0aba4a92131c875045e14442e1871d0e7a07b41319239034e44ac12e8243032a10248138bd31e55042e3cc87b3232244ac085425da47210f2085cc071c8a1e643d986d710ea042c10a8fc7189607ac135848b04ba27ac7f1944d001a232a135c2a1001a)))) (q (q (ReplayFast.packedGroup 6 0x4f1c1d183511af227c419883991af9049e348871907460d4405596712a16002c02681272a4205c431483272af105c66d285e91b45049e3d7800b0ec2188c51288f1144e05c42768127064e2782093c04d005e37c409386472491090e33f9516847f013467f90451b3508560558d73018a33ca0c3d55519e503360558d83019a35ca0bad67100161d84026802f0f8649243e78e212b5e34220b8c141064e043a093cd79026a37c2085c10b29a2078c6cc40f19b9203c2092c04d07861a3c38889ef2cd212e2070c1711a26361a04ec0390066348a005c7af02ea002c0a29235013a002c0ba87af0e32189c3bb83b101c20bcc09293e1264606da092c00b0f5e54aa070c67f0d0e05d400583b10dd202743d7804d07861a4438c8627264634f41ce87a50372034406b949f06960a4c67c80e10db2399a04ec3a9001705d43d7804d07861c2c34787170e321c4433f8627013a1074092800b042a033cac9846d0eee20e417989f3036e016c3d6827e8017049404e81750f5e049c0c894a30016257ca29400b824a1ebc0ba809d024e0644650947901b64ffc21d8d5b002a261411194a3007e050c20e804d0e32188c31296790afe13b43bb806905e6051c04b800b0af2275c40c8d231b6e061c6e541278a061faa092c1750286027420e87af01da15fc09382150206049402686230c4a05d43d780ed2cf2050c04e841d0afe140c0938e1d07fe085417882eb07861a3c33f846d09da00bc00a94d900d220e4048823f0f8620fc43c423f809a0f0c986412782ea049ca3c898506e21252093c1750286027420e87af01da15fc28184ed0c461894b3c804d0e161a1c3478711243608fc59d909d0f42049ca1e843b1c3a35fcab7423f82ea050c04e841d0f5e03b42bf8503243644da0e8c0bf1a2902760ba87af03a2159c0769453032205d43d781d101da159ca2980cf0286043c2b887190c4e1ddc179884d00b606dc04e85c0844338e471385e71b1907460e8822083e701341e180ef2b2608fa0e8c17503a201341e1868f0cfe11a43d789d516b23284ad341d182ea1ddca4480690c461894b3c94d9002a050c02683c32a321ebc3b0802f0e32189c0e881f305a6514c8a6933504460dcc17993cb02d607ac3e288cb105e4d5c190953282d7370c6ab816b1ae508fea49954e8443551c0ba4215a93a52aa0f9c1d102ea040c024940283a305d402683c3293a524c0d4d59d2b4d05d64c683af02e9069e6b78d7920ce33ca0bac98d055e05d206cc0d91b0d06960778711294600b442d89ee82eb05d44c64195809a00bc956938b03d254ca0bac19502ea0e8c06741958e2227bc5f3819196e236320bac7af0e161a1c38b86910e321c4433f9637064e0eb43d283a3073215a42b28351051e547c4f393b9107905c609b81351aed05966c88d6d02d2343a085d4d11b8103ce34786270c4a056cad840f19b0e04c469840dd806e00d469a40d99a1205bc6f840cfaa7e3924679816d1aa102661cb834a8103015c02884c680f717a40b78c4280e34d34001c7a7000501ae03589af1ff501ae82e92a5135e180a016c01900a60422001c07b000e00b4001877d0b761ffa001c02d000601ac06c82b525e256cc6a6406b800600b43638c3d1a9a36248cf402d80f6000c0038001045e00b43bf82c72c8a0d44a1b94410d1a1a5c906881f0bbe14ec210402d80060004035802d00e21df496d85bd08b60ad415b957324060fb408293ec80e300b40408002805b01ac016877d1f0500b6001806b00e200b42eb85bd0d620742038c6dd01b6116c8cf402d800e00041178003286e01ac03d86d705a6170c2ef859b0b324834363919f01b60a54210802d0766022c170871d08aa1d7c03891fd032a0da412e80cf219900b68cf80db034a0a5405c805b286e026436b8377071e0984a3e80a5003e06dc43a839901e60654016836901ba402c4d7901e81bb05d49488fb9207642647b58f0b212619942aa93e6813300d40198bd51dbe05ac76e406b80f6000c00387ff00d6020606c82b525e21b1c5e0406b80f6001c3ff8007000201eca148103000650dc040838f076611748b181d500d50206a149437045e1b24040801b0132462c02d82630d0a25b4148853b07f2468a04cc6b325de10c4a3e40818d92036c40f937b233d01ee001807b0efe50dc00082c700ee001c11780ef2456216c0b885a5010214b429d809924aa2f3ca00964713ae456402980591ca2027c35996650782115c79380ad95ee30e41eb4099800208bc03d877f058e000c040852d24561694077885b00ee4afc22b801b0132576406c82b1117d0266001807b01de216c03b8001045e02043bf82c70a5a4afc22b801b10a214ec915800726823c6404c915f2bfe58541e991c911fe065a04cc001000601ec915822f0102001c42893411e3203bc42d80770efe0b1c29692bf08ae006c2d294370b860ecc1bb834901321ac41e996651e4e2bdc5cf8b4706d22dfa04ccf191e4e03ca040c0ef02e2216c3bf9437000e1b1c59e81f304d201ba03dc495000501ae75380ac801b15f4037400582c24ff48c640038f4e000c1d68007000a502c1598007000a0004a05800d28ea01ac12f800304da432415a82ad00f6501c209833f107901ee00380050002502c006947500d6097c001826d21920ad415682b70dae37a4209833f0101) (q (ReplayFast.packedGroup 6 0x377c026802f07861a4438c8a2f05e209ac085920b1b2d079e1d1867f0d0e1ba436b804d005e0f0c347869104460dcca489371002a53646ba88cb2b1234da0e4c00b000e52ca0cac001296505c61c4928e827704ec3d94121801652ca024c60d009103c60f391d48093182402440958016013401b8daf1b2a25fc6dd40698016188c62780948093184403480490bee024c00580cf032901a62fb8dd50bee0124b3885e1009a00bc38587170d221c64388867f0c46189c381801501e21514090817127960eb4179917f01ba0a0c3dd80690fbe16e4087810d00c2038c94684231ae2536c6a28ed31a7105c602485f70242002c0b881958f6252ca0b8c6910cfe095c0b881b32a16088c2fb80f1002a528cb38868702d601a4b2194cb2a860374130819482e3189c0dc89270b725492090d5731315033600586870cfe1ba4a5940958016188c6424033801601340198d271a3a25fc68b40498bee0e4c3d487b10092024e650898a8093002c34887190c460122034d59d131501261a98cda8017090c005404386be024a005c043012a051400586152469011e0348dfa8017010c1d88095019a011c33f804300161a1c34887190dd201242ba839d0696048412d8df72a020722090c04d0786524c0a2868f0d2219fc06b84b9014e571c493801d0566095a066c0950086182c02683c30d1e19fc2818cd90b81025604a898c80d301a40264095875e010a034cd0f20ce36aa033c6910cfe0964aa28a50809301341e194930cfe1a1c3748262808f0ea4021c00b009a00bc38c862700ce097402381710092015c01e8031007e0104029801500d20a0c0a380cd05e64f2cb138223024220e4309843b012a010c6824121808e05c438c825d019a0bccb1382230c4e4f2c0058049007e0a0c0208147006200f401d83e7009a00bc00a80692415033602480530241012602381710e32097406682f32c4e019c0a181f51986189c9e58049001609cca008575220d09ce02683c32a321a3c33f846d1b1a37847138d0b1ad204cc0f6843f11d60f52066c0670286011c1398839198610ec0ec80472a62019c0b893bd292201a40664273850e52441394287808e012402683c32926019c0a1953102e2002c1438575220e3222143c04d078654640179151002a36346a490472ae10126033804902e2011c12e813c850707b40f08dae84e7011c0b8895501ba54c4a8e8069002a09740d3800b009a00bc1e19519241504f628181430e32189ca4e82f3279607d46618a110b810126033856d0c2617f4aa3404784ba019c005804d07861a1c34887190c46189414180472926485420e80db02e204f41798143109a159c08196790092090c03281ef052209cc6fa963f139d09ce141804d0786011ca49921501b6019c12e871902e204f40a1841d05e6002c121806503b2213408180490ace188c3129679013a051c01780ab2416522403442438016188c47c88fb0f5a190447e413d82e201341e18283008e485421d80670016188c313862526e253bc12181bb0372465ca92949109da159c00a80690af259e46ed8d631a8236dc09e8d808487011c02683c30506485403381432926036c12e867f0e161a4438882572969033600a86230c4a13b42b3967929b23682023c067008e181c281841d028615fcac986072a99011e03385030cfe1a1c0338171050e0974374860929f2564c169800b0ec21c5c3118047297a53640668a371462282c1d987a50e5609ca066c24303da0332143d49d00cd09ce352837723ba09ca066c04d07865464066802f26ae4664121428384ba019c38c87770f5e0a1c154825d0c4e0ac4141825d0d2219fc12b804d078637dc6e88da7261a4daa143c0670c46189414385672cf2051c2bb8575050609743bb87610e32033415782d305e6040c15993072a0e36b4150c04d005e0a82159d3e103665332157c25d0c4e0abc158c1bb0372249c9f042af80ce1ddc3118625050e159cb3c82830ec20334026802f1b1a3784a808e1d1b4e04cc01c8664850f097403387770f5e1c6414393bd05530bcc3d6841d0d2219fc31394111bae016c9a142a19b1a46646f042878cfe1a1c374828304c7002c131428380ce140c1d54281919609fe112822919e909ae02683c300724c2c47b425d84ba188c312806701da59e4005804d005e363470e80ab00720ffc3bb8de103da04cc905426985e206ea131d501009a282c51883c914050976033825d01db15b4076425d80ce52740a1850302120074304914d1d1a57544ea8c0d1421090e6ee86d91b81069638587170e22189c38193a71cf905c63bb806780ce2632093d6712aa217fca488d430bd23512033c14125fa542c3488719024e019c1d1835127ea05c46fb41759ade4f1cb048a5080cf049c38889ef00ce05d406d8141266905d63488be72a16090a093c0672a16049c1d193f5075a33e411f86910e320d440b8c3271141049ea8f801d064e45a2033c1271942188c313814129165424077957f2a161ebc005804d280213b40d293f51df2019c0c381712771019e9fa804d07861a3c33f84690f5e002c313862513fa289447989b72c32580401481a10456019c6798d09026a05d20d2d4a3034a54144794171834e419c0b841a7a7ea069c026424d809a0f0c347867f08d227f42479600824f049c6a8950b001601341e186910e32) (ReplayFast.packedGroup 6 0x44019800b0c461c444f780ad2992363471885e51c7211dc70e83b7007204d4055840b005e01a43738dd103d6013c42e8845079e01d428993970c860fa203ac0110066002c311871113de02b4a648d8d1c62179471c847718de04ac5a64047802200cc00586230e2227bc05694c91b1a38c42f28e3908ee387401c813501560134205802f0e161c5c03a804718be0bbc3738c090a8e374433281eb22a2369c169806baa160a82019c0330c2601aa03ac00b0c46317c630827b18c901ae008804d0786524c01985e10c4618946c68e27015617f4a8696790b06144c2b18d492b4e04b4035817b2b3a514c5ac406b825a013420380ab0016188c3fb8efd10b2195c25340478016188c62640338f621c4400889ef0e161c5c0198601008e334c65a4047802238e40058e310e161c5c2a08e1d0a3232a2019c0470022002c38889ef009a0f0ca498b530c3601d403594b30ba6004438587190e22188c381928d006601740308063074e04940d2806680eb1c4400880de80d70044005870b0e2e151c5a68c72808f004438b912c806700446fb8d8d032205bc9158d0a802300cc02380110093014c0288182808f004401980470016010401e870b0e2e188c43294c7084625bc4b4864312d5011e0248011002e011ca8f806a80930124008406b806600440058007019e167493a40498016188c48088f90c8623ea023c011007602a2019c687002200ec34780410bee126a008c01107620044035804900161c2c34380330dce025a019c0470066004403580492a0a02743d3865907360ab415a848f16f2379a023c3a7002100ce03580491c0900460248033027e48d4019801100d60124343868f0e2e1c6433f862714221ba42de85b12646519402381b701060ebc179404786e64f82019c011042a01ac024800b009a00bc385868f0e2e1a4438c87110cfe188c31387030066096c023950b036e06ec8c1806303b20b4ca9780e100ea1e9c9a6854501ba4a3407981471ac21eec429809316561e2465082632965024e0668093019d01d6023950b0092002c33f80110d2200cc12d83b3230601ac3d980d904a61a44343868f0e2e01d2079c04d005e37947168e3481b301ac02486910e3203641a8404780221a4433f803304b601ac024870b0d0e1c640ba8cf9008e08fc13f8a5102161e7c1c48399091e0bcca4e80f282170044348867f04b633e411f827f14a201ac023804900161a1c31187b30dd226240798b4715ed03ce02685e516ad00ce008806b0092002c38586870e2e1c6433f86270e06020c37489890f4e0e8c070803305e2069427181bb00be32d48b9814703ce32b484e81648067002c024867f0d0e01ac04186e913120e8c07087a70726004410a804d07861a4412c8d9701e60db4129810b0dae0134017868f0e2e1a442d88ca1247200cc41e8e0d0bca102c6e78f811a4d00ce026802f1b56379471a80330ece1992079c06b0092020c00886910e320dd451780d981e6094a03ac5b1194259d2008c0492a56012438c87030e2e01ac38594a3195a371c03a800b0d0e19fca8286e90f661e7c1c48399002102fe1ce834a813b002c3858687012f4c5c3d94095801628aa041c00b0e161a1ca2b87b280eb036c035804908b61fac59c85bc80d701ac1d8807500d6020c373812080eb020c035800b0092025c34887190c4e000405f82f32796033c03a834b251d01d60b880748107027404b806b009201341e18627048602fc09e80832a624f2c0fa8a110b82040c082928b1de6122c20f408381c21a4438c8351009a0f0ca8c82f312aa0a0c04a8121056a03640d3808304990366a488015009a00bc0278845078658d47bd843b09da0f4490593c6817f0eb4035409d8092002c000809700d61c643138243019e4f2c47a4097874e01aa041c127030d01d623b800b13121c2c38b859d1a06177a035c04900d604fc91a807500d601241d780830cfe1a1c374800b0d221c64313825b264606dc1798194810701ac024952a80ff294413d8b51169d01d61d4806b8092002c343867f00d60d8ca978dc70bb230d43d9406b8392012400586870cfe189c105813b01c21b5c37484771bbe01ac03a8883042a020c0dd81b723060b4c0ec94750f4e01fc12e86910e320d441c7407f9b5a013401783c304c24a949a68dc10c9e01fa041c04d005e042c1358cf9050208fa03ac67f0d0e1ba436b804d005e0f0c34786910c46088c9f082572a3e528c22d8075013a10bc04b80831ae6345405f8d74812f188c0ec967b012d020e055804d005e535c3e38dc31b82355c68d87f51c5d01ae33f8687001601240e4820b02761ba423b8ddf0dae0384026802f07860004169816b11064c1c10a80cf01b236b4650898300d62f64041416b809a00bc11193e12a3e528c03a816b013a07ac46594d703a1082e0e4804900161a4433f86232a16095c0ba827308ee220c1058cf903d608fc13f8a51050e26f432189b8850f1a4433f825702ea02ac02683c31b6a0364a3395bd026a10ec2768da084e7012400586870cfe1ba412182732965090e02494a3048505d6348867f04ae01341e1817484e7002caa98e0e84c737ac6c042439422519a0e4c04900161a1c33f81c9048630d4a9742438092072400580070d0e19fc37484771bbe0e8c07081e71106090c12ed4671dee56f2121c21501c2))) (q (ReplayFast.packedGroup 6 0x1ec4002409797f21e4a034c36914b1001600280ad0b662bac3d487af000a2c240568b0b258e2b7c26c85d32892223a002c7af015a00142d9899f0b6626a43d489991356033c03484d90b865124a7940058f5e02b400285b3005f2bb43298ae6800b02b42d987a90bee1ebc017809719ae13642fb800528921c848d388c7221a02a605586491535001639f8721234e231c88691bb06ee17dc2d9800501524e1406c821925560d4c1d380ef01be057a06cc4d901b1037e36a91da81b31c848d388cf101a512406c40a98e1e138a04bc4d90f522b0c5869449160a025c55981530152048204bc4d91586512458287470c3e01a4212869f012e05242c680df000a2a2458f8a9e81bf1a7c1bb8393070e5b9c4518a71153e1bc40fe89c10a55025e30f86bb127624f4561869f09da04841bb8005151231f44e288cf09aa134c42f9311012e295c89d80df222904863a396e723761bbc62288d8812f1094046939b0c8208141008dfd088d00be0908721234e233c463880d005e4b1c20c402fa3e604843908ae3158a13445ef8d55156a0524017800522762a2c52c808d197229cc8fb80a7154202c41d18cfb16e500be0a4869f07360e4c1c38a731542025c54580b1057e00ba04bd645012e2964092c29b068104865618b0d05462b82002c10306da0014864411ba69a3e42085c00b0efe31ac95340dd912a2962067c99f1332267415189aa815b033c4d39527019e1ebc2df85f7015a13842a2875d147902b64d4899d1336224c05640cf8f5e033c06e87a9161503762df85f70f162c245688ac1266e4ae4466886d0e762b7c7a08a9d0e6e25e466740cf819e1ebc2fb95270b7e037427082410a8a1d7407040dd819e1ebc3d48ac5161a2b8c56a88932571033e3d785f72a4e16fc06784e11e8215143ae80dd0e42469c463910d0c922afc54d80ab12f222ea06ecad3153e042c25993410151033e3d785f717f216fc06780ef280253d402c811b0e42469c463910d0c9246ec1bb8121291e1a3436a86cd25ca0372090c07d2861046e5708ac315a61cac95c88cd10da2fa41e48afe82172b4c54f91150965033e5fc80cd019e2334463886d221a46ec05484f501e71cec6198aa4819f270c06791a681c34b9c58640ab991e192455740a7814e58d402d80aa81bf0e1c9a0836f0d46024206ecaaf159e194453640d98c922a145298abf197229b2067c361184903365e483932c3502c65458b0d06222a82056d1a70e561c8450640abab3a0294053828d003e02c2054cab306f62a7a04ed2692c3a2e5204bd64528190256219913f059a198a049c0fb255102461b7836a81070dbc28b40758d9e072a035c23511c501a68de91ab1149019e37b8524809f1bc4294404d826e38b2023d3cd1dd900e6098811a8067100c67b402f86ce285a00ac70f032500461b78e12801700cc023814500721a1c33f83b1001648d4374400b80660ec40088dd1001652cc026840b00660044005802f0e161a1c3d983af073a0ea46f08e090f3e37dca5e8db906ce00546a494d91369011e0088e310e2227bc019804d005e53eca9382d3002a352401a89af075e378201cc011009a0f0c33f8039162201340198011009e342c03380110e2227bc01995f91ad253ec005804d0786011c0b68df717ce0bc4a71930d18c5019e21f86191c4d013e388801113de4f7401940398c2e00ce0088d8d0072002c0198711002200b44f794c70a2601040a3803d002a00fc0188011009a00bc6a48dbd1c3a04b40f083b70c5e57243dd4039807200cc008800b009a00bc1e18d8d0156013c27681430816019c21d9493242a10743eb80db2946144c0328d6903b201a46a48035025a4a7cadc40698a26004402685832ade3872033c0110072050c6c68069083a20e403580111a1601a40268039009e102c6c680ab006600bc3138dd10122019ca858de1026601d402d81ef20c236f436b8037119624bc11182691bed01d633f86270c4a06e40db810305e22d8a035c0ab002201341e180db0c565674a1380651ad234a411181d9124e06cc9ed82d3261a06ac6d34067802201341e1930d00cd01a601c804f09da00447138d8d006601340348221297a3874035843f07d6342a035c04d076e0044713840b0156002c3118c5f079620fc43084a480d30044713800b009a1a1c33f8e0f012a1ba4034843f1a1607cc8908b7080d3002c57b862318b6190c62e404f802200e4019800b009a0f0c4ec933100d2050c032841d292600cc0058623002202b41108e27009a013c0358a01087e06a4685404f8066002c3118011266202b44ec804f00d6572c110404f801601340278a0480d700cc0088d8d28a601d2034c03900d600cc005862300224cc405689d91b1a01a4ae5945300ea0882035c011007200cc00593310c46013420583c30e161c5c3888703191a321c98686471cfa0b4c005896500223634055806a80d3188c5044039809a0f0c0088039242a10ec019800b0c461c444f780ad2992363471880ab026a179471c84771c3a01a42a78c09294601d4388801113de002ca9394d3143101d6008800b000e2dc2034c011009a01a42bc86e703d63742023ca010016281201cc039008d013e1e48a3280730044019800b0c461c444f780ad2992363471885e51c7211dc026870b0e2e00e42a78c0907925b6c6554039809a) (q (ReplayFast.packedGroup 6 0xb6e1b089db16250b5e3a88b9085430da4150418b918a114cad6400f8d661df4007818a859317e416440c7887e031a138c6d51b3d08b61df87a5152e08b42e182d713422be435d874b0f1e23643de827115560d849378af084e32a5c57c874b05b61df44d082d70d7608b42e1878f11b21ef463e8a8112520db41e0944704e21d54579864115e10b6e4d082d715f21aec11685c30f1e23643de8c7d150247444948ae50bbe47148ff92ed0eae052437c8355162a2b2a116c2d7134208b4555836105b629a45a48a9685b726841168aab06c20b5c1db8a4f05b62be435d8ba3152d0b6e16b87a507160b6a1dbc3cb06e62bc439483b70ef60e2c1e843b795e21ca44d0822d15560d841db82d6879726841168aab06c20b5c540872d07960e2c1db43cb95021cb44d0822d15560d8416b83cb076d0f46152820f134208b4555836105ae0edc3f48b43032a0952116c77f045a0dbc1e88a69070e4d0415287e929020654048932316cd0f461e88af9152e478446c87bd25f62bc21e8c3d105ad08b616b822d15f20f461c483cb8f4a0b6ea0f865c845b293c1e58af705b629a411683d1150108b616b829b03fe26841b483c103321cc4116880b0dd62a5c886837f23750f4616b92cd15e10b6e16b89a1149e0da49a08a810e5a31f4466882115e2068c16d8a9687970b5c3c586d72ad90efe57b8c2b05ad0ef62cf815e85af0b5c57c87a715e90b5e57a87ad077a2bd457b82d7170e2aaa16bcaf1152e0b5c33b8a6885af268416b836707a10b5e57b872324de2334410934115020c4415f8ce305ad0ef64d08a4f077a2aac1e58af706d21c8495088cd10422bc41df8a69152e1f441e8d34115010efe52789a106d21c841df92a087971eb457a43c186da0b1ca7243bf918e44348f08a96877b293c4d0835d152e55ec41d88d327810ede54b8633179a2be20fbd16903ee51a21d5c6ff08550e9692f811c873f1034a1043978a3a0472172c2e502d508566eb8479042904d609a960a872309549ec89ac871f17a486243858bce179485e4371953e070c538436b955e054c4d2435b81da598219fcb05066a2b3a0f8cf9b21820bf484040d983e20362195c41d28090c66200843f25ba1e2218ad1f725c60a941c391db19b90b5616a800724850c1e1b2855a845b1ab4950880f04590bbe01e927e85cf489c84e42e38eae07d2145c0050c3509ee1b091550406320419d8881183d06e61bf874b2da106063ab873509b205aa06cd4071bd10276396835b1b8a0b04411407985c6453c2dc84ad08521ec403c965327a611bc3d487af01b206042e181b9013a26420dccb991736194c5ce409d813a2eb45da8653176d027604e8a428303453c96b81810a0a186a0c0c3a9073a0604a3989e905dd036625685b900f2594c17185d30ac61dbc96b83a9073a0604a3989e914bd02761b487c1013a29ba03cc30705c626443d4954305ce17f42e1914f0f620bbc3d785b9095a09ec14580791ca2087410983d3290a014401488c10372040c4a8831501b2055a18acb9b176a2fdc5c941b984261dfc1aa836d12a22f1c463910d03721cf453788a514e509ee18382e30f52550c17385fd229e0bbc2dc827b240a48aca2a427b860e0b8c3d4914f0f620bbc3bf87af08c245dc13d43078f5e1ec48d6827a85cf16e42568429129a090e24b92d722f61a2434682432c6509ee173827b175e194c5d842ef96ee2dec5c08b2316e90b9e5d58a0717510b8e17187b114dd0b8e1738a730d760b9c171832f229e16e40b0830705de55640398f0514ca0ea42b1876e860f054c4c842ef85c60cbc8a785b902c20bbc2e5899114ca01cc2b1876f07223f52177ccc9139a1ebc32989d285cf16e421487a324e2550c2358a6f144229c2171d14f14cd01ce1b0807285c33bc42fd42c98be60012159d679015905ee359817a856310c42e78028855f072423a923a8553592417942a3860e2582150c6bd19bd0a466108cbb1af507eeb2a8020800b1834002400b801607ea146c00b1741003e005800e837b002c0de40038016000a143c00b177101c600580708507002c297428180164a9a13fc00b0df5062e005818a84e7002c403427180164b52137c00b062909ae00588b884d3002c40f42638016464212ec00b232909660058d9284af002cb86425380164dba126c00b164d090e005935a847f002c68f42358016322a110c00b19c9047e005811e842b002c8cf420b801644f20fac00b0e3d07ce00591d683df002cb3b41e7801656fa0f0c00b2d85074600591648397002c9bd4155801605520e4c00b28f9071e00591ec8373002c27e41b3801656ca0d5c00b18d506a6005848081fb002c07e41a78016562a0d2c00b2719065600594368327002c45b4191801622b20c3c00b231d060e005918a82f7002c8bc41678016059a0bac00b22cd05c6005869882d7002c38e4165937e44a44f140058f5200120a3c1a3156d04ae0e38270800b1ec4002812b235a1ebc399414594de478454e413d86c209ba095c0050f5e16d42dc87b11c2204ac09dc02f15d504ae09d812b0b961064570413b96124b1c56f412b97f24bb456392c715a5049e36895cc82432ba4575864915d9037e55380eb152503661b38a8715122a2c53a8b172cd5033e1bf8a92804300840138437116102b6219966681570da41b08a48800b) (ReplayFast.packedGroup 6 0xf2a008c3e7118e443407d89ab132a00448f089908023265407d89ab07ce231c8868403132e0deca3789a70d664c94008820f0f560faa201c77f07ce231c88680fb13560dbc4ca91e113220e461c39341054a1fa40ca839087af26448f08994802300444d480fb13560f9c463910d132a479c1eb401181f626ac1f388c7221a1d8439f92690f1e269c35c86c30d66264499281f300210fae07d81552b450fa62fb860d0c22182414543e7a5f6268a1e5c7af04590efe906815b224e000a07dc9a30f4a26a43d38653134d000e00180fa871f000c1e5400f8006003a164c00305910e360018dbe8517000c14542b180060ac20fdc00303f5001600180048043000c01041278006049a066c003019908ee001823a801b000c006427f800609fa1c2c003096901be001806e86bb000c260434180064dda11fc003047d0ca600188fe85df000cb0d42cb8006154215dc0032c190a460018bc883c3000cb02415d8006212a092c003059503a600184c28183000cad8409f8006517a040c00325d5019e001944680cb000c9d9405780064d9a02ac0032535014e001921e80a3000c272404d800648fa024c0032215011600184308083000c8e6403f800622c2014c003005100f600180648077000c194403180624e4c06040319cf63d32016c385071e430200dc0030a16040c923401980362a4c2ee8018803700643d28a9f0e421a7c3c088d10f7e231c8f988cd110a21c43a185c30baa176c1168a950aaa2e4491094c10c92196c2f6876901d2109c4ac80668033265400c8a9b0c92006a00cc01900371e9454f401980362974a0f837700322a5434f872107124f24546401b8eb24c5200cc7a50d3e176c54f87210f0223344368019284644ac548873b152500660a4869f153e1c842ed86491536507c1bb838907162a3493b8a5c802f16f40c885c0800700ec0208017092600c400d88e5003200b41168921000624e4029805100aa015cacb85df1a7e16741b0836706d2105c48c4031808200ec3cd8c71003600b400b83e70b79006e00c802d045a000c49c8921002e006c961841f0f36127c1f3891a805b005c029805100aa015c01683e92b2d00b600c80170006010401d893912421aec1f589231802246c898863e803300644af802c803324fc01880190c9224ca00cc041007e18f200bc0190c0200f400b8045121100f6018805300aa014402b803d2b2e1aec00c8923095a246c60082ef1241005e01e805300aa014402b95970032005c48d914f123a1cac4bc8912802f00f400c8017007e00ec2da92f90ffa0a64029805500a2015cacb89210e9200c435d869f0032127436d84031156172c3de84ad1246246c8a792b91239011600b8041007601148a5403d8f520062018c00312710066001893900a2015c00c8031002e12744728053007e00ec02a959712321a7c35d83610932058c65889088063000c472804100760efc63885dd127208b448c892312421a7ca6191a1162500660018081093a239400c81e10da224e448481f30542240a00cc49d00320d5400188e500a6014401d805500ae0dbc49c959712061aec150816312120a6413840198006014400b80550092006497b93411c6e26ea00cc00311ca014c028803f007600f402a8057121a24e4acb89130e5a0d9c34f8e3d03720eb41388908802f000c026808100a2015c018849d00a6010401d803d00aa24e493a822d18e2565c00b9279081224742a191431241005e0018939009a014c02a805100ae010401d88e5006249d463895970032005c0ae834919fa02041bb85c308fa2e141db88d912061ef4665892c809b014c02a805100ae0064018801702ba0e24acb8913000624e493a83770966453c48e4031873a014c00c8107024a246447080030032239404f837305a600c401d805706c20e641cd838d2a464fcc13680bb0682097c0f4804c813f0e4c029801911ca04240288017013e0494a0593f30006239448c890306ba0a442e185f5010216dc491827b82a609ea148c041007a150c1488920824b000c472805300a2006400b805512720e1c48481072c8a0db404f89030576049220fc041007a341c880440980a6015c2c389530afd000e3d8804900050e3601f803b007a3252001c38d24ea000c020803b0d8e10cc24d43f98ebe06aa001c7b1071a0fe402088e5007a000c25185c30032005c0ae8933038e1d1c35f930912050fe63d3805300a2015402b9596871b1e9c1fc838d0f6225da1fcc91311ca00ec1fc890306d24f0c463910d171e478448c88df12110fe61fc890923c223643de92fb12590e363d388e500a6014402a805708120e341bb87ad2b2e244c49f91d90e4203ac46c91dd12321ef4356933f082f240cb22890c871b1eb401d803d1226014c02a805100ae1e9cacb85e111ca0104001893f01d624641c692732ba20d4a1c6c93f0bc2014c01f803d00ae24842c285c90aaa0e347cf830321091026020803f265624ca201c6bb11510bbe309860105dd0fe610782a70d924a121c6c041007a43ac7c7851f21e107861c681e087d71744ae741e1808a1ee40f043e98baa573a1f3c041007641a21ecd2170f0d0f5e3d689a687ab1d3c36040fb81f653a40ae43d3950a190c54140a381b6028a1e8c9db0f090ede21483b6879708bcada816a877f00ec02095cf253202021dbc6b502e1))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0118185016e0164069810918ea13b411380c7113a3f743fd850510e63f5a05cc0391fb63ea4736802b105231d48198227081e3ac2009c0870072502c01982eb1f960bc47d581e5269a3d0c06a847b00260bec7ea8289016e007c0eb92c10e01004e7a1847f1fbe11ec7ec85231cda3ea4061812d080a004a043c039281600cc1758fcb05e23eac1698e6d1f5235ac9a68f43025a00d47da82fd010e3f7412c80b91fb611fc23d8fdf1fb2148c08e95650fcd02e605c83fd0802101c7ec8fd70a6e0eec95b80bc817307940618a34810f3d0c7da82fd03ca39b47d480c31e8604b401a802b174e3f6423d848b1fb63f7c0a08396806700e47368fa90186502c9a68f43005600cc00e9169020e04347e5814309da3f7405c80871f6a0bf4071408780660074083805f003e021c0e740e5974e3f62071c0c7174e3f6c23d8fd88173077c0f281e91f6a3eac50a8fc0806700e47368fa901864d347a1802b017245a4083810d1f9601640a184ed016e3f7401981df03d23ed413e8fc08067031c7ed847f08f63f7c7ec85e50065031e0968035081a17a401987c91fb214742458fde817300e40728fd7017211fc7ed8fa9018e3f742f4840d01c600949a68f4309163f6428f810f09da53da087c10f00c20f6a072c039017211fc7ed8fa9018e3f742f48e6d01864d347a1848b1fb2147c18c40c7807202e4a058d6b04b217f43b580068173038c01c8e6d1f52030c9a68fdf017200e49de85051fae502c6b5825901c64d347a18fa9025a00d4736802b0ed6039406385e10bce3f6c23d87d71fb2144c1ff8176818f3f5c736802b045a184c0638fda81cb502c01c8d6b04b21dac9de85051fae050c73681d924523f6c237843f158629e418b818881733f7c7a18fa9025a3f742f2851d249e13da01cc03901723a8205ec143079902e61ce8039a69a045c05c83a9085a039478b81691e0604c40b683a32c7a00e417d80bd1d021f9c3ef882f0fe20c7c3b081c502fa0e9c2c741c58bc2001c244416d82da06261d1963c82d302e408b83a9074658f40b680b9022e0ea42168f17074e163c63a81f902860394b1e80bd1a221f9c169881d020e05a41308285053a088c5174169803a13bca2d4039822e0e9c05c8117075210b401a963d025e039478b80bd02da05a43ef839f16ca00ac17d858f007211ec817416d83ca07a42178a1518e9050620687e50fbe48241cf80cb1d01045ea0580d1022e3e5c9a683a5028204bca7d952909da178430286190c2e0ec4215816d06ce433c87290dd05f60a9a0a0c2d3022e02e40b6827d01b1045e1d7940a8173045c1d780b9022e4d340a082d3076205b67cb83a5072a05b4a3590ce827f04fc83d41418752045a09fcec31f1a0bf485c41178172502c175963d05e210bc0f282d3269a10b420983c9063502e6a48813f085a039405c814302823c0cb1e8413194e1f9c41791332c7902e6a48813f085a039421b80372816043c0838189017203540698b6518ea07741d1963d025e104c08b890f0fca1f7c3ba95ef1e0614142184189803a04fca059491016e09841d1842d01ca10dcb1e8413194e29d43f3880903b607140c48c40827f5244068813f29f60e84a94810709da178430286190c2e0ea41d883af003a10ac1d280b70262288c9c089e721ca437471e82a686373b249a68f8d02da433c17590b9025e0bc482a81e505a60394242831a886f112c7fb4431a05a05a4768442f9fd605a4748442d9cc605a47a941a78e1a13640d3442b9db205b487043a5874a398a1e4c0e505f604bc94a80bc874b05b47c343a181a204fc8648107003a0b3c9ce80b6872b398c7558e6d1d92344475c4383a10a3cdc7cf90a9166e43121b2c77f0c650d66446899085bb0e2413f4187830e45a2153c40d0a3a0e9213bc4e9005106ee153820f2e0d059654581a314b104de09b83c90b1206ec13b830f02c21eb41ac800102ca16ec6b582dc86b31ec409b42dd8396026a13bc1370f5a27b40ddc77f026e0f240dd8213036506ee09b87b102cb04dc1e485890b762cc209bc13706b22ad4109836f154504de1ac8277074210ac7008a8b14b2068c3b08ad5099a2f6c2c48365225207ac466886d10420e5421685bb02ca2adc16e84f3057e0e4c09b831f2432209c0dd880307064152216ca5915160d941ac8277074210ac1ca81a30b1210b42dd904e885b1624afe81ba88572cbc62343a1951629640d1827715aa0d9489488cf119a2034410928303fe0e845b743958f5e38020b2c991147e0e540b2880f0ac109de1ac8ab515aa2f6c2668a8b079210ac89488cd04ee19049d48c1484ef2b5489488cd099a2a8458382771c3110ae3bf81cb14b10d6656a89ab02a62a2c16083590856231c937442ba3e64524b36842a87932b5456284cd15160f2435392c9002110ae2669690862b1b541b7831482d7137c167816a818f101c0634427884a4fec65e44258b8e08b2211c3f50051108643d961e883f21fc557441782b60302075ca7701d629d2204d4911d81100e107815487d737b488143e78dea16421ebd0090bc6400a016c02d202640442f19016849b03541264193968a40240628e8281f71a3434280d5032500461f388c7221a03ec4d583d701f626ac008898f07ce231c8a488cd1042265464889972682264c3968365057e578c4d143cb8b92) (ReplayFast.packedGroup 6 0x431a004c017005600240b4877f2bfa2d9c02f87710ed60a0200bc169042653ac9968255002e16a43d780d8802f05a43d782910056095400b834728120b7c5b04017801205a410994eb0ed6005a004c255006e01740b4821329d64cb412a877f00c201ec1a3839d051600ac00491e901ea048c0c0805f009a333203dd68526090186109968506a101760b4821300ba0184b4280be80c30954109805d05be026202ec16904265c04a75814116be5a141a8805d0eae151407a87af1c4501760b493d904aa05045af805d2c62084cb4283512e0253ac996806100560244a96849b082a0fec09284c680c31ebc0b4405da32e45643aa81aa806f0b7c307400982d2024412a802b232e4f64b188b5f001200dc0b58010806f05a499693d92566017402d849116ce009c95b854507f500260b487af045a084cb80816904aa00ac8cb83b30f5e4f64b18822329d6104401b800920ba39141a380a10ec2440c1eb8017154645cc276806100be2d9c01392b7086a232c9cb8a2d143900de82e8e450ec208b4675802d0bca17a476b81f102de4092004c037006a41e40048f631eca3d6c2f286d912e900ae0b4876101f6084cb8094eb04aa088c1699645064e4d040b6934d1a661ebc08f80e50eae01bc2e0850b005621d4722905d014200441168ceb005a0c84416817d241200dc01a9079122201ec7b1417d9d4a24d2015d52d045a02ec771905d014200440b5817d005605fc79695a482ff00ac0bf816f0bca3ca20bfc9af1de905f60be817f19a239cc2f28eac82ff3a742f28e7082fb38fc2f28e4e82d7028433a8e4702de310c7548e611c9a201474c40e5858e1dfc0d5801700de08b41f580e4823f0b1c3bf876b023d05a612a816902da03ec109816b0e1e0d2c1a8817d27b24cb40d880ef268206240a4970104b653ac0c2839d0e1a4cb40bf87b307d216a20c4c07d2a5a062401493f1092105fe3d983e902fe51fc008417f8f660fa49a6932d27b225840bf8fa31e7105fe3d983e90eba04c424d849707ea05fc09d88d515922b520c2cb09030a2a720c4c07d2a5a173c014418594de2bf40c28ac082fb05040b48255042605ac387835106961c3407d9701265a05b41ce934d01de1ecc1f485a9275e3bec78e90b31d7241ac846816f145105a6109816b01f65c0412d87b302d205f20c2cb0b0e4625e2098c131158905fe30987db075505f6387835128ca2a8ca3c94a707561f6c145416ba7b209540b58639232e05b69a0940682d7084cb808732818344fc060859f2c0505a61f487b28283084c12a82df07320d2a092c05b184d03ee9ec838900d5036626d804c80d75b3c982404d8522056489f877f0b82580c2d480290e0a1c340d881ee807352044e54021867e2aba002c7b1045a0ec43d687b100e20ad400283a70dce1b8c36f839b075a0ab415b82b91b0a440c07d81432816454c0f3820b028645cc6f7954b0551001601083b1293a001411687ad027e0ad40da86e7074e33aa010c06b07621eb409f83e9045a050401094890dce0ec43d6813f055a0ad46c283a7075a0e6c07d826d268e036409240218f5a0ec409f806b07d2050411682ad056a0adc15c95c1020a040c27d804d07e200842de823b1b0a4d341d383ad073603ec01c9157069a09b4092c16919d50086082804d07e2040c15682b505720ec459c85b1004204949a68697087200a48ab8543032e11c417682f119d600b41cd834d02d3104c05c41418a060d8c41b8dc680d733f41d89593000a08b41d8959301de1eb409f82ad056a0e9c1d6839b0dbe1b8c3738ceb036a0504163918d00d60bca0a0c1e72272143c0b8413f859201c209bc18d04ea00a407790c882632ae42e58aba813f027c0d5412d8d52574a08ec37b058a1d2c22441178e922d52087c72111b6236444287bd265e3732086c3bf0321032606494b8821341f485082671e5d041e17681f681f71b8c13540ed99fa095a072c705034d038e020841681ab1a5407d40d38efe05aa068c2550be1031e1b085948187402c7a582fd1fe102f609b8b0081732a341af8a46811f3b0c09f4059a60a44eca3d800280731c6c3878ee1193d00ce37e8010802701641d48033002655cc02c8247032a374c4c38da903c6550c130877d0ef6088c6c794891a9604b411b85e11d12177c71d4033802606546b5877f0efa0164019847f0ba61be400380ed0fe60ea46c74033802606543bd80331c161c4c384808f0a9611ec01c8d8508120d92047c0132ae601641b9949080730b4c009957300b2091c1758d6b0072374a043d6a90f650166009957300664eecace86b5032a550c6b58e0b1bf20a944e88dd306ce1bf49a682ed0073352c6888de28067004c0ca839d07261ffa009c013073a00e402c8fc1002600cc7da8fd504ca4d347a1830303ba39b406280d12a52021c7ed934d1e86023c09783af1f95023e01a802b02fd021e30a847b01ca3f7202cc3b1002500ce06880b901a254a4736808f00564d347a180d12a523f0406286191fb6178401a8131081a3f6c7e0903303d6498a009c039281600cc1758fcb05e23eac1698fa9269a3d0c73680131fb6016404340b984fa02dc00f8828810f0794061812d006a00ac207956680b300e40098fdb010e502c01982eb1f960bc47d581e505a639b47d480c3269a3d0c096803500560bec7ea82890172)) (q (ReplayFast.packedGroup 6 0x4462aa800704f104261a5821f069a0ca470d40ff87124e1207ec7590eb62b7407e87a70eb630ba07ec7530eb62b8207dc87f196503e62e3845e81cb03943bc40f581ea3e745cb8fa081eb03d4882852321f903d65cb90fe81e731a41a7834d0d1a087c16783f681e30b6c00840ef8efa09dc1c740e5864e1db43b980e481d329945318a73129229ba072c77d030d0366af5859d19d5035e1b58ae881ab0e2c4ee40d1a3d203e4476402180422a6a060d2fb15cd02fe57780bb9552047454a40a9815202ec75182251d0d02ee1158229207902a68249091044e3af2052cdcd24d9028e265872f1711005600a86368103443498f87ca8047020454e401d8046007407e803e81032ac419a8ad080d71b5c0358aef0102453c3d94081800e2a8456a91df00221c8434f8781119a20844368339151608bc1638649160e22cc39d8ae280e70d9c008406b8dae01ac09d80070e421a7c3c088c7221a49a42e1949b06ee0bbc466886d011601cc8f4808126821064442886d0e421724116914f014a1cec5488727057e145428e80a2814b22143908a7b14ea132cb1582f505f622d4051c3e91a8d020604091e1019e1724116914f0e762a42040ca650b9208b48a7873b14c501ce050869c80d7001c390869f0f02231c8869269119a21b4035807310fe02a2039c00701be1724116914f01e501ae5548c8f1529001e039801100d6000400380a30f321e740528ab3219202040d5827f0421029605d8a57002201ac051879d0f32170c13d80a4817701cc008806b0002028c05f89c3118e47cc3ce87990b864bdc5598aff0e52031c052d6d715d9028e039869c80d701ac0528b0d0116028c22f40a58022029452b93c3119e226440683690d3e2a7c05d8a71054230ec16d849d15862accad6838907c2507c1ea8b0481774c543ac8b050c822bfa052c06b00221a7c0688a9f14e20b6c559930f07120dbc9828a89283e46e41b38b0506e241da035c0bb161a004454f80d515660e24052836f0da201aa052c0bb161a004454f80d515660e24ad58a9f01822a2415f801118fa233439680bb161a03545598389283e2c149a484c90c3e21b40398af715c24b0c2e289450a2a14845768ad30da223b421996bf02b616dc8f480a50496398206ac69f01a9030654f80bb161a004434f80bf1386231c8a480c106e60db452b8ab304060b6c8898a710292380c08840c1802202ec5868a9f0d3e030455980d585b629c4068d3150eb22582060c0bf00e62bdc987934107125adc52b8a71283e1d6c1508b051e324b0c2f1837120e502fe1b48361143d02ee03986d723c901ce03980a38e522bfa039c0110f522c3405180bb06da01cc57685d1257a033205dc0a30f522c3454f80bb2682445496940bb8f52028c0458a9f00221a7c1f48b0d0d762a24039836715da2f34a31804906ee170ca4094a701c5028e00887a9161a2acc1b0865f153d02861f4912e810b1e143c386ef0de219b42cb833a80df02fc0844053845e0b92028c0fd077a06aa020cd2f125500a63d380290f5a0b1c9a086dd00820e741d792f7231a4d1c179821f2bf204dc13f94070ebe0fd431d40418f621b8437386dd26821e9c01487ad00820b1c169877f00de028c1799475049a5224a038ee30142417402980850b7a4274143845308b6064c1a48edb017607044d7825f00a102ee84790b51e3e09b48368a291d75014e05194750f4e01043d8802900de1b8436e80bb019a168402940bba6820b1c05182f3280e1e9c01487ad00ce0b441fc40a386460e12042c4b70bbd017e5288643167d00a6163802906a2017c020877f11ae0212014c6e70f6200a2028c1790fea04d4905840b21f100a6346877f042609a40148349225612bc2de8ebf002100a602f80c101d20d74117934711ae086406a82c700a21d7410e8c6d0426087c28987ad008248d406b80a31dc603bcb2382ed005213b4116801100e2529c1968c07047a02ec0688bbd01b239e47f340d982de179476540bb81760b846b2816f141e3a1475680f11d51035e91a94748183017c02d8db108b902fe59a8f0704ca3c5202fc32500820b1c3bf82f3027203fc02f818d010b098c0de8f4880bf1b7402f804502f606da020c41d0286010425d803c80830b1c0a187ad045e1dfc0208697043e0874042832b020614141a04085883a0a0ca074041858e0d44077877f06460bcc13181af010a01040af4073951202fc0608ab30b12058406c837507d201ca060c0d914ae4cfc463910d0e5a2fdc57088cd119e0d9c3c58a9f01160afc8f080d714e2039433786bf193a0302072c6ad0e5a2fdc57085d301ca0a641d882ad1612058c24e828b0ad615bc02a40e58daa08641c3889915c224ec49e828f037e489c582861f2752326426a84d30b1610141f2867b10aa081410087b681b34cfc463910d0b12036454f91e1062a29c206cc3671566047454f40d797ee1f049768ae1243a03065698e25160902fe54484250e5a0d9c5fb87c1243a2b8404cd2271609024626c822080f7208403bc339002101866ac801080bb0004008404d919a236c88d403790d621b488688cd223500ae109802b0012035c1099595006e017c0d68ca3001256dc03b80d7042601348e38003017d01367aa80c1228d00de00480d7042656541ce92f728124c12015c39d069d005e7d0908705fa) (q (ReplayFast.packedGroup 6 0x30f400141538dae41820a8cc530005053615d80028137026c00141458392000a0a1c1c7000504f60d980028273576c0014131a502000a086d23b000503ce0c1800281db1eb400140e58dc6000a069c6e1000502963638002812b1b1400140918d66000a042c6b1000501f63d3800280f31ec4001406f8dae1ada032c6e90005018e390872d1511016e001805b00ca018c533887f14da19045354063884a018c0378a61235a29b432487af000d01be531872b234e231c88688cd104226444838905065e2354b4d814902a205341e287af000e526c1bb913b2192290c0da8a5b06720e04161859280c7389408d8a6d0c92001a02dc00b14e629941e585c3001601bc2c4805b213a04c403c83e900c501be001800b00d501960058a7280b7162402d909d0e420092031c429095a253423395430485016e53991b114c9007615e87072d1a1d8a005c011003a002c0d5838900b602441c68062802b1c3c00a401f81b6007a030c77f02c500963d88024806b00d40bb401f882a085200ec7a90f4a01ba001c01d0f5200743d78b09003e2b440018adf1c4a488a001c01d0f5e2c243908b0b17ee000a025c5670e6a38dcb3040318b8e4cf401688c711b247cc1f3878e803b00740018589006204e4ad583770b861d6c98a83890f4a29bc5588b0904121c840304031800600c401688d9003a012c0328b0b243a2c0c913801c80cb01945b58ab080cb000c3c288c723e6054a018c22d003a49944638031161601940118ab080cb007c568809100e62a1a018c355000647cc88691c51b3a48740a4833106ee2c0c0798ab0803b2b7c116803100222ac4001918706c20072018c003045a2b7c0188b0b221e012e3948afc8063004400f8ad10f4a02441c48b09000248b200ec0852985000e0258aeb003a2c2454e80030062004455882db0bb629bc98a8759244500c6001801d0e6d000e025801d16121c840018a9d00ca00c43c088cd118e22148868adf161634040a29341150d00c60188aea80cb01f4116404b8d562b0403e801d0f6601940258aea8123002c16e407d95d6453c032c01f15a10076575801d153a007c56884db0f4a2c2c0329341035629bc3aa837f16061ce457e4065950e007c568801106ce1e945858735065e0f7c3be813d267e1d5408688c701a6064488682cd028a08640b186b700c900763d281431561000e575801f15a22a74001801d0e6e1d5c39a856701c900768958003014213843d987570e6a06441298094800744bc05085d9014a49e43ad9315086644ac36880030482235c4778ded092d000ea2880a501421e94584912b02921b44219822d0bb207ec390875b262a08e43be854d0a02024400e82bd000603b403e869b092e1e0424e88c711a245243df85eb07be4b141b08358814b02842ec87a5014a052441b40a5a66e514400f8c230bb21d6c98a8b8b06f208244bd8a0a813f013404088b5118e027a00fc0a5003e050e5858117153902966c5801f161605a454e874b2b0a2bac2f080a50e5600dc558921d028a2c0c9a08a8710fe251456f40a587be04e204ac2cf0eae13842eb8c9f227e195404a401f82d2178439584ed126e24d454e87a51612007c60487450712050c01895ab0b862bac56f9293244a444444488bd014905a6008822d09da05a43d7801e82d308b43d7822d0f522c240b48a8706ce4cf4466882106722a720b4cb0b2682362c0a2416386de0e420a9c0c70021001600280108287002c9ae414188363d64a9e413d96062c2c90e88d90f7a49bc57e413b954234fc5494139884e2c2a09bca730842299209acee71eba099c7b54083810648acb22412786be2ffa092c2ab016609c2077c217043603ba08dc5d3023504363aa810c82471ebc0354121a5f62c0208fc77f045e0b1c0c0809100d5045e5fe80108213487446c87bd267e0042083c7850f0e1bac88c40ff82a62fbc042d1a10109028e30e80a281fb56740ca84af1b0903d62e58116813f1bb499d408f87e6327a018c5db006101fe97f85ac80df0e24005800126b9018e04f84eb2191016e00596b68063002c2a4402da3a21ef48d74027827a0042012c0071611008e1b08010803f008c584400b8f5208b400587590ea62a7c54d86491061002e1c480fd0eb21d4c3ad870d00161e643d3801f23d2529c98c9219004a522c0138b2d21e5009604781d300c650741fd80f4803f0e24005870f0eb259041a68c6903ae0e8c9a6808e80171e6438780ff071203f43ac87530eb61e9c012835500160bbc2de8b19003e127408883d9004f1714090401f8e1e0d4cb208b410d2e1a143ac875b2a86062c234400b804a0db41c487a70e1e03fc3ac87530eb61dec1a283a90746007c36983a705260a3c005802d283a074c01382b3243100b601691c3000e19241888a8480170d1400586b70351007e012875b23d20ea41b683890f4e03f43ac87530f2e0e9c00f803100b6179c7bb800b1bda45ca02dc11100b601bc1c192c314dd016e43392b2803f07540eb806300b6009c00f9219016e0fec2d0849a804b0e2438780ff0eb21d6c971834b069a4ce43348025002206d48b58e3c804b1d6438792e307120d2c346875b069a52043d380ff01fa1d4c3bd8109004a041c0939375198e575c02d8295036e01fa083d1c7290209a461b85b71796140c2d183b3020e01fe088837d00fd) (ReplayFast.packedGroup 6 0x1b4019872d002a01bc4508785118e443490e808f08661df42e186bf091a1d1c30f86d5007e05c434d80ad154e29341608b5d024e13244ae40ad845a00cc00a806d00de228435f872d0f0a231c886848d243a023c01f84330efa47641bb85c3119e2264018878b225602a405680990eae01ac0b640a98daa1d1c35f878b07c20fb431881bf051e0a5c00283a70762015423d869d0ae633aa01fc4330e5a1e14463910d23b248742e19149119e22643a386bf03fa085c10d803f029202845248aa701520f843188a8d05f20bfc3b18aac81531cb43c288c7221a48742e18433042e086c01f80990eae2acc3218aac81331384b8c944e811f005403788a1006202ea037c031002a00cc0378aa91d162a52037c06d0066042403687470c3e0054019822d0b861724219806f001e44ac2d8869f154e13245ae406f829210cc3be806d002a00cc3c58011267e233c4638899221a24c48ec806f1b6605140a0406f806608b4008933f11a21fbc4639149221a233441088cf002a1bf421985c30efa088c3a3861f0e5a3a2c16096f9067622d40fe866d0cf208340b5806f24f2072c5318c03156e4c4c0998c1b118501be2e1822d086613242d482230b8213b4547889110be1afc24f833d0c82111422081eb0c9603141dc884f079d01b600a8033155e3a2c54d4031845a00cc00a842500e61cb40188781118e443490e91f3238a443c2c4801101ae03fc9138aa6808f03fc00840459816001a018c6670cd601cc0184015802a00cc396822d0f16004499f88cd118e22148f9910d008e4784036909d0bbe47ac8f38377008a2b5c68080ed15d90116008877f045a443c8e28a65029208640bb91f7027a01141a9406d845a00cc008933f118e443402391e10e9647cc00a877f0e5a01b40378425238a03e40a492d1043205dc09e85bd002501be9138ae880db08b40198011267e231c8868015243a109403680ed0c822b9a036d33f118e443490e878b21ee190c5734047802a2a54019822d00224cfc463910d0e5a1094887921d16fa2a4a00ac0330e5a08b40088367267e231c886801500c2011c3a591e10286016602d82e8808f018452e86c3091a2a4c036836f23b248741bb85c300b24c148a2808e802b08b400a80470b9202640378f8b1532190c0768a9e813321fc5494047802a00cc1168011267e231c8868367243a011c10c809902de02a43398a47151e339c54c40a9a43a123403740999a7e01be549806d90fe2a6a023c033045a004499f88c7221a487400a88cf102620341b3872d008e1a7c35d8d3f05d2302c379805f00de0a84118873105364b340ff84a100da067c0cd8661113649443e69267025501be529887f1499011e023803300224cfc463910d243a017c36193870f1e1cfc0769114808f00cc1168011267e231c8868015091a1b0c52e40158066004499f88c7221a0d9c396874b23c2005403782e9243a0ddc116933f119a20843bf8099043204940b780f30152011c167815906a502a615f822d267e2334442872d1a0202a405a876301da2bfa05ac0ed14ad02a628982fb01da000412580d11cc9026699f88cd110a1cb402f8d01013101be0198011267e231c88691e1119a20841b3806f1486016c53587d1013303b4538406f845a10cc00a83770b861e340198011267e1d2c4668821119e226410c823501324d4c26485a900de00140c481bf0c620f8406980ac80df1d2c1b3806f24f2116405683e10c8218c456682f905b1026609283770b860bbc0ad86d502ea10cc11a821902b2172415f933f119a2084023836700de49e404c887f149a2b6c0a38ac681330d9c57d8acf028e294a023c37706ce00140b78189290e011c43f8afb14a61f440768098808f0afc55c8129149a2b6c046830703460c7200ac22d0066004499f88c7221a47843a582bf119a20941b3872d0f221e4c96991d911161ae42e185c9099210cc47685a902b2056c02f8219070e05bc2e080150686011a02fccc514d9011e27680050e960afc2c4877f030a011c0df8309060a04bc073831102321f8426b83b501c6073456e8181160900560c180050efe03b44ff8219070e4b8c0c2816d29023af4a4382b1002a092c054805e806700cc52d8a7523c223643de92fb150500ce05a8033016a004403081b4816b08b4541926f118e443405a8a8901ca29fc0768a832c3e29f443f8641150903961168a8324de231c8868729016a2a24212910f243a29f4542813123ce29d205ac0b501d503360b185c0816b29d400893a3118e44348f08a5b019a0e9c13880b5070e08643bf876100021c843c5869d027a29e40228353029203940ac8a7f084a0922072c15f02aa034c0b48a830c862a14a1a8422808b0b341678343008a4bfc00940cda746231c88691e114b61b541c387610f1608fc34e92e323ee039416791db002a0f4a057ca932e262a52050c2c1015e0cea024c049019a04fc008408381425b7202dc6d700b5012e36b804a8007020c00140fd81fa000a088c6d7022103a636b80e8805300a4001413f827e000a0c6c1bb000505ee0bd8002801f003c001418b9abe000a0c4d1cb000500160028002830f0abc0014185851a000a038c0710005060e618800282ff1b5c509417d915e000a0bcc455000505de46f800282df09bc001416d84c6000a0b5c25d000505a66ff800282c7)))) (q (q (ReplayFast.packedGroup 6 0xb416d8cc0805b176c1c583770016035452f942306c23062011c00f005d005e9138015001e006400580070d3e277c8c9864901e229b200ac00f001a0384007800d154201ac0459227000e08b458d88cd110a21c42c48721001a2b8c84e811109a22e4412882f70a4d003e006800f0f4a2a845718751002a2ad4162801715aa132c5e28b00802f003c3d2800d045a004400a8ab515c6048446391f329862bbc26d877d15421a7c16d813706c20c9c1178103020a005c3aa83ef00a601543aa84330ef230b49f985a908ee055a00bc00d0f4a256a00ac00d001e1e945508ae3045a0b1c9a083c1280e005c00a8ad503221d544ad4017a9121e94006934114e62b8c193822d045e42742ef8017002a2b5408284fb0a06042c0908755119e2c1c44c81c307aa3da428f9084802b1cac5f1886f276d003e3d2800f0eae1a7c117800d156a2a843bf82c726820db41c68057034a07d4539922b06ee0e6c0a48ad515de21a463d85c305ce204400480dd160d003e006800f002a1cac5f188cd0f4a2a8457782c5099a4d249138b06802b1e94006804b15a9003e3d2800d1602190443f8b06801b08b400a800d005a003c5f18949118e44346478a9310fe3e2a007c00d004600b400a8589001e1e2c018806b0096003408e8a90806308b4006802d1a7e00445fe8a92805b00b400a803101da2a7c54c887f197d00c6016800d002a00c4048802315321a9424c840314b900c6116800d065e00b40768bf91632001454980b9148e2a642e4926f040604b4467867110be058c5478011011a31e43148446805b045c006c015001e08b4006802d002200c4019803723c223643de92fb2786050c5284037845a003c00a800d005a0db40188029000a4d0453592fb118e44340768a710c8629b402f88510b9205e49798096806700c426d81ab0e7a4d0452e8a9906da00a400292fb118e4434b4f817925e500c62c4811f00622a4c1ee8729153100c63c593410b12047c09b84db035601ac3aa873d0f16478446e889912620dfc96987290de2236c41288130faa2b6c0208afb0b92070c1ea864d06120f8c28f8113022a081c780402d801a00542c4800f045a1e2c016806b00962a9c1ee8729155900b60768015156600b407d8aac805b2acc1168aa70aaa17243908005002a2a343a58915122e0134443803f0bd622142f68aaf093a1da44ac81730196025420781ed00ca05f409c920b0d3602140558071271e06e403f82fb252247a47b9400d801a2a3400a800f045e08b41639341152200b40768a9f181201149a08a5d045e0b1c01680ed153e1e2c04586c3121e244454985c9108e1234087830c805b16243c5806b12920b8c549400d801e00b40199341001a298c8f088d90f7a4bec566400d845a003c9a0878b0e56011c006833301d1003607680470e5608b400a800f26820d543a5878b10fa01643168095001a170c0268887006e00c42f585ed00be2214b788ae1123e25e46e6400d80a20a440ac800d0b4205340bd8bf0801b0784006839d0071014616391f10efa08bc386805080b30b1c8f8877d045e1d7c1fc805180ce139c148832900a24b941ce800c808f00540079341058e1624117878b05c601ac022d12f0bae026c2e04033805a00541168aa5008a1724553912f0066231c88691e114be1b5400885c103a202aa022c031154e107c01fd21d11b21ef4019d2fb155900c63a5872b006e4eda016c74b002a08b40168aa50e564e0c46688c710e24434018921d0f262abc43f8aa723c6132c180809e806300b45528031000a08b400a85c9154e03348974031845a4e0c463910d23c2297c46788990e561d2c00a8589001e1e2c69f806b05d22f3455387570b860ddc43f912b155e02641f980ef015100b63a58015001e4d0401688cd118e21b488691e114c61cac02c934123c2298c00280ed14e21cec5328163010500b69c1817f274603b45694015806600c4007822d007e109407a802d002a23644638d9d243a47cc1bb91c5029243245c6403f95522a549a08a6723c223643de926f15cd00ce0198117152900ce0188047045900c6011822d006200cc01f8a8d0e962ab439480f901d900fe00780310066109411680ed1eda0524864964506ee367446c87bd25f6063c00840338066003a018c00f006200ce5548a952682299c8f088d90f7a0302018c355001e08b4212803100662acc9638aa680671e2c04593410066052488e93e90e424452019c04500520b1c002803280630d5401880450f16022c01f87290e422bfa01fc029058e001488e8149006705e41a8403195660c2c5564015884a00b446c8106801f1e2c00a8031001e286c05f400f845a00cc00a803f00da01743968785119a22140078a8d10fe2a9c68080ed1565003e01982c1045a3a2c00a803f00da003c02e872d0f0a231c8a4910d086621fc54987490b9212340408673099202840a485b1002203b4000405d8f1634fc43f8aa71d1604ea007c033045a01b401f878b00de3a2c007887f0275003e01f887f006601bc7458a9301da08b4019806f05821cb40368785118e4524886848d0ce60cec0a4805d001d01be019872d045a01b43c288c7221a1df401f862d002a01bc219887f028a2a9c52f86c3091901be69f8b8c80db01cc019403f802a01bc450806d00661cb43c58785118e44348ec8141045a) (q (ReplayFast.packedGroup 5 0x2a2c0768b0d0fa22c02002c00d00062a2c55082bf000a03b4586808b0162003c52c87631601003e0068a8b0e5a003c56280a503e62ad45e183d1002a29ca007c22d001a2bbc15f872d265e2e44571922700350016116800d15de2a840018a8b28961a7446788c710be45240028ab51786239c539800f054a0054562849f1936022412a8199013900560e58cfd061e3572007c00d00062a2ca258a5915160d5c5804005801a2bbc0028a59001a2a2c116944b118e47cc0078a7323ee4b8c0a4870f29822c0405e8ae30ace0072007d2cd160100163bf800d1516512c46887bf118e47cc467889110be084c0088367000a00261db86cd12b50016006806114e61af41168aef158a16f46ec849f067a170c86e829900560024af980db02a5000e00a800f001a005c55a8027001a005400b8ab5001e4d04076800302422334442886d01160db41638aa105e64d34a03800500224e140348e3c800b0e741b682c723e200340768b0d045e00140118ad50092040c1a4801106d22964048815d02ce2c0404a89f88047003439d8ae31166006e5838643160100161b682c723e208b4006934114e603b458687211282250c00292890186256400d8ad518121cec278872517f613cc205831313b2133c0648035016e04d200dc22d06da00a4024810301b200449f98071240e4372001c00d002a003c00b8ab5268229cc076836d00520b1c55080112bfa31b4011800314b21ab41b481ff2786233c406802705e64d340cc8e3d224608cc1ce8ac5011201c4042801b0315009e1b68029000a0e640bc92e48047003457780ed161a2b542668c090046000c52c40238e4253149ac4017801a005400780ed161a1c8419791df15420b14002822d00220d849d183d1118e29cc8f99149002e008c577830f018e1e0c19d81270b860ddc0fe8a59021a0dcc60280fd29d5008e1168011001a03b458683612746231c8a487210efa021c24e8023029248348958ac515c61aac2aa83d90b86508a011c337024e0ddc0c38a58802f03b4586801106c24e8c467880d10be2a8439083d114e60cbc8ef82c51282250c341869b012202140698a59158a2c0410181270086023463c83c72c960524187814f02960ddc0cc81a1033a1ed416a80a719da2054609829e802b01f4007c00f12c2005c00a800b001e001c390822d0d3e00b48d38023005e507c00c85c30062009c553402f802a00b4011800f000e1c848d38017045a0e2c00888c723e6002c0178a8d29862a4a017c00b0d3e00c40178aa68063001c3a288cd110a21c43908111009e2e42017c2db14c900b600a800f00224b6400c800b000e1a7c58d88c72292) (ReplayFast.packedGroup 4 0x1e94002c003001a00145508011001a2a2c15f8b0102ca3102002c005001a2a840018a8b001e004c3be82bf0e5a0034116801106ce4cfc467885f00122ad41e88a73054a274412a95c50d36024435a8089032a4dfc5628377093e4df4633400980224cfc467889110be0d9c3be800d00120544006806114e61af434e822d158a127c19e829904aa571458080890c82110c58383c328ee007c5eb4009842605443be80088027000c0068aa10332003454582bf18820042007c005000600345458aa10e5a0d541b78ab507a229cc107800f049e0552007c003001a2a2c550836f156a0d5439683d114e61b540068aa106de2ad41aa800315161cb41e88a73041e0e9c00281d1130200345628aa106de2ad41aa800315161cb4116801107a229cc99f88cd000a1df42c48195031a01ac24f8b010c822c1c3aa807510fe2b8c0518ad5032203dc049942301660fbc23f803b007a0e4c0809232800b000c0068a8b15420afc396822d15de00141aa83a7001e0dbc55a801102c20c3c3c283d1118e0b5c53991f322922b8c36a820f268a1e0c2e18377244e585c147801322b216f41398244801f00341168aa100062a2c39682bf15de296489482d715c600141aa800d14b22bbc0018a8b22522334410800f0d3a0e8c05e873506b5003e0068aa10006))) (q (ReplayFast.packedGroup 3 0xe002806b0002001401280031906000c0008005004a1c845fb9227158d000e2c48001000a00940038b1b119a231c410910d0c92002c0068077000500360088339244e2a12005cb7d015d001e0008005004a1c84003800900d62c6c5fb88c7221a192439f800923760ddc452800b2682016c8f080cf15360db4165400b81be489c010400980f20002003cad5000200140128079163623343248b0710da1cec70c40058f5e0002001ca8b14f629f45e88a7e800300140058003045a002403180110dfa000403e8007001a001c58d88cd110a00640038d01001f194c151400d801629d453b83d114b60e2ca0f86208013) (q (ReplayFast.packedGroup 2 0x23643de92fb258e1ebc57f400595b6000400486530009000e0008003000b1ebc0124003800a001c55c80030002453c9638aba800f001400180010012389408d8abf0c920092002c00100121ebc03580010f5e002400080250e4246c40074003800201e40038001000a00940018ad515162a8458d807b1199) (ReplayFast.packedGroup 1 0x21ea4004800100062c0432987af1619000e0048001000612b400380050ba64d843d78960800f00040918008800b000400480052e26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36881 : (runProg 6 (evenMask 217) (s36881,get4 s36881 0) p36881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h74 h78 h79 h91 h96 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s36881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7427,(R u1 Z4 1)⟩,⟨(R u53 Z1030 53),(R Z4844 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1825 4),(R Z5485 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2488 128),Z6578,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3739,Z7620,(R u65 Z214 65)⟩,⟨Z1165,(R (R Z4945 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u103 Z2013 103),Z5773,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2739 117),(R Z6789 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4040 u78 78),(R Z7833 u46 46),(R u74 Z470 74)⟩,⟨Z1353,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1353,Z1353⟩,⟨Z2174,Z5992,Z2174,Z2174⟩,⟨(R u121 Z2931 121),Z6949,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4689 u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5234,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2291,Z6322,Z2291,Z2291⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7250,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7449 u46 46),(R u65 Z30 65)⟩,⟨Z1070,(R Z4879 u78 78),Z1070,Z1070⟩,⟨Z1871,(R Z5545 u114 114),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6654,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3801,Z7657,(R (R Z276 u66 66) u78 78)⟩,⟨(R Z1208 u32 32),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,⟨(R u53 Z2756 53),Z6819,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z523,(R (R Z4088 u15 15) u79 79),Z523,Z523⟩,⟨(R Z1420 u32 32),Z5085,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2202,Z6070,Z2202,Z2202⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6992,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z877,(R (R (R Z4744 u15 15) u78 78) u79 79),Z877,Z877⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2330,Z6374,Z2330,Z2330⟩,⟨(R u128 Z3295 128),(R Z7287 u46 46),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3608,(R Z7508 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z4902 u78 78),Z1113,Z1113⟩,⟨(R Z1945 u46 46),(R Z5572 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u52 Z2667 52),Z6717,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,Z7720,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z4998 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z5822,Z2072,Z2072⟩,⟨(R u53 Z2819 53),Z6843,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4117 u15 15) u79 79),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1478,Z5162,Z1478,Z1478⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z7183,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z928,(R Z4768 u78 78),Z928,Z928⟩,⟨Z1706,Z5336,Z1706,Z1706⟩,⟨(R (R Z2400 u78 78) u126 126),Z6450,(R (R Z2400 u78 78) u126 126),(R (R Z2400 u78 78) u126 126)⟩,⟨Z3341,(R Z7339 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3690,(R Z7574 u46 46),(R u68 Z172 68)⟩,⟨Z1129,(R (R Z4925 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1969,(R Z5694 u114 114),Z1969,Z1969⟩,⟨(R u52 Z2690 52),Z6759,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3898 u15 15) u79 79),(R Z7759 u46 46),(R u68 Z379 68)⟩,⟨(R u74 Z1317 74),(R (R Z5026 u15 15) u79 79),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u121 Z2121 121),(R Z5856 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2899 128),Z6903,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4492 u114 114),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u62 Z1510 62),Z5201,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2268,Z6262,Z2268,Z2268⟩,⟨Z3052,Z7220,Z3052,Z3052⟩⟩,⟨⟨(R u52 (R u4 Z980 4) 52),(R Z4795 u78 78),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1765,(R Z5424 u91 91),Z1765,Z1765⟩,⟨Z2454,(R Z6518 u46 46),Z2454,Z2454⟩,⟨Z3424,Z7398,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,Z7431,(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),(R Z4863 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R (R Z5494 u91 91) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2492 128),(R Z6586 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z228,Z3759,Z7633,Z228⟩,⟨Z1172,(R (R Z4949 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u103 Z2020 103),(R Z5778 u114 114),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2743 117),Z6798,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R Z4056 u15 15) u79 79),(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨Z1367,(R (R Z5051 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2179,Z6010,Z2179,Z2179⟩,⟨(R u121 Z2935 121),Z6971,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4708,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1583 96),(R Z5271 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2295,Z6332,Z2295,Z2295⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7254,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3582,(R Z7457 u46 46),(R (R u65 Z34 65) u66 66)⟩,⟨Z1090,(R Z4885 u78 78),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5551,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u52 Z2576 52),(R Z6660 u46 46),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z281,Z3826,Z7679,Z281⟩,⟨(R u96 Z1213 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2056,(R Z5803 u114 114),Z2056,Z2056⟩,⟨(R u53 Z2760 53),Z6824,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4096 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),Z5108,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2213,(R Z6086 u46 46),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6998,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z888,(R (R (R Z4748 u15 15) u78 78) u79 79),Z888,Z888⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5299 u114 114),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2342,(R Z6388 u46 46),Z2342,Z2342⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7303 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,Z7522,(R u4 Z153 4)⟩,⟨Z1117,(R (R Z4907 u15 15) u79 79),Z1117,Z1117⟩,⟨(R Z1950 u46 46),Z5585,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u52 Z2671 52),Z6722,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7733,(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R (R Z5013 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R Z6852 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,(R Z4167 u114 114),Z599,Z599⟩,⟨Z1487,Z5177,Z1487,Z1487⟩,⟨Z2240,(R Z6218 u46 46),Z2240,Z2240⟩,⟨(R u57 Z3011 57),Z7191,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z942,(R Z4776 u78 78),Z942,Z942⟩,⟨Z1729,Z5379,Z1729,Z1729⟩,⟨Z2407,Z6462,Z2407,Z2407⟩,⟨Z3355,Z7348,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3699,Z7582,(R u1 Z176 1)⟩,⟨Z1137,(R (R Z4930 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6768,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z3989 u78 78) u91 91),Z7771,(R u1 Z404 1)⟩,⟨Z1325,(R (R Z5031 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z5865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2908 u116 116),Z6910,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z654,(R Z4600 u114 114),Z654,Z654⟩,⟨(R u62 Z1520 62),(R Z5215 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2272,(R Z6278 u46 46),Z2272,Z2272⟩,⟨(R Z3075 u64 64),Z7224,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4806 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R Z5451 u91 91),Z1789,Z1789⟩,⟨Z2472,Z6538,Z2472,Z2472⟩,⟨Z3430,Z7403,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3538,Z7438,(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z4868 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5502 u91 91),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u128 Z2496 128),Z6606,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨Z250,Z3778,Z7643,Z250⟩,⟨Z1178,(R (R (R Z4956 u15 15) u79 79) u91 91),Z1178,Z1178⟩,⟨(R u103 Z2024 103),Z5783,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2748 117),(R Z6802 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,(R (R (R Z4063 u15 15) u79 79) u91 91),Z493,Z493⟩,⟨Z1398,Z5061,Z1398,Z1398⟩,⟨Z2183,Z6034,Z2183,Z2183⟩,⟨(R u121 Z2939 121),Z6977,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1635 96),Z5278,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6338,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7269,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3587,(R Z7475 u46 46),Z88⟩,⟨Z1100,(R (R Z4890 u78 78) u114 114),Z1100,Z1100⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5558,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2639,(R Z6674 u46 46),Z2639,Z2639⟩⟩,⟨⟨Z310,Z3833,Z7692,Z310⟩,⟨Z1221,(R (R Z4975 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u103 Z2060 103),Z5810,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2782 117),Z6830,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4103 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z5131,Z1450,Z1450⟩,⟨Z2220,Z6174,Z2220,Z2220⟩,⟨(R u57 Z2955 57),Z7009,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z895,(R Z4754 u78 78),Z895,Z895⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5304,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7323,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,Z7533,(R u68 Z160 68)⟩,⟨Z1121,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1121,Z1121⟩,⟨Z1959,Z5669,Z1959,Z1959⟩,⟨(R u52 Z2675 52),Z6748,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,Z7742,(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),(R (R Z5017 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),(R Z5839 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6859 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z608,(R Z4232 u114 114),Z608,Z608⟩,⟨Z1498,Z5184,Z1498,Z1498⟩,⟨Z2245,Z6234,Z2245,Z2245⟩,⟨(R u57 Z3015 57),Z7197,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z966,(R Z4780 u78 78),Z966,Z966⟩,⟨Z1738,Z5398,Z1738,Z1738⟩,⟨(R u103 Z2429 103),(R Z6478 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3375,(R Z7358 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3719,Z7591,(R u1 Z186 1)⟩,⟨Z1152,(R (R Z4934 u15 15) u79 79),Z1152,Z1152⟩,⟨(R u103 Z2004 103),Z5756,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2728 53),Z6780,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4023 u78 78),Z7788,(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1331 74),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R Z2158 u10 10) u46 46),Z5966,(R (R Z2158 u10 10) u46 46),(R (R Z2158 u10 10) u46 46)⟩,⟨(R u57 Z2918 57),Z6933,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4652 u114 114),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨Z1531,Z5223,Z1531,Z1531⟩,⟨Z2276,Z6298,Z2276,Z2276⟩,⟨(R u128 Z3090 128),Z7233,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4820 u78 78) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R Z5472 u91 91),Z1799,Z1799⟩,⟨(R (R Z2480 u46 46) u64 64),Z6550,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3469,Z7413,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,Z7444,(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z4873 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2500 128),Z6630,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z258,Z3789,Z7647,Z258⟩,⟨Z1182,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1182,Z1182⟩,⟨(R u103 Z2028 103),Z5792,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2752 117),Z6813,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4068 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1410,Z5074,Z1410,Z1410⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z6983,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,(R (R (R Z4739 u15 15) u78 78) u79 79),Z864,Z864⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5286 u114 114),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2322,Z6358,Z2322,Z2322⟩,⟨(R u128 Z3243 128),(R Z7279 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,Z7501,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R Z4895 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R Z5566 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2661 u116 116),(R Z6690 u46 46),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z334,Z3854,(R Z7701 u46 46),Z334⟩,⟨(R u96 Z1228 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2065 103),(R Z5817 u114 114),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2806,(R Z6835 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4108 u15 15) u79 79),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1471 u61 61),Z5156,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,⟨(R u121 Z2982 121),(R Z7031 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z4763 u78 78),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R u1 Z1668 1),(R Z5313 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2385,Z6426,Z2385,Z2385⟩,⟨Z3323,Z7333,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,Z7541,(R u68 Z168 68)⟩,⟨Z1125,(R (R Z4920 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1964,Z5684,Z1964,Z1964⟩,⟨(R u52 Z2680 52),Z6752,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,Z7751,(R u68 Z372 68)⟩,⟨(R Z1311 u10 10),(R (R Z5022 u15 15) u79 79),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 Z2112 121),Z5847,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u52 Z2878 52),(R Z6874 u46 46),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z644,(R Z4368 u91 91),Z644,Z644⟩,⟨Z1506,(R Z5193 u91 91),Z1506,Z1506⟩,⟨Z2259,Z6250,Z2259,Z2259⟩,⟨(R u121 Z3036 121),Z7212,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z970,(R Z4787 u78 78),Z970,Z970⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5404 u114 114),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2439,Z6502,Z2439,Z2439⟩,⟨Z3385,(R Z7379 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3730,Z7599,(R u65 Z207 65)⟩,⟨Z1158,(R (R Z4940 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u103 Z2009 103),Z5767,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2735 53),Z6784,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4028 u78 78) u114 114),Z7809,(R u65 Z428 65)⟩,⟨Z1346,(R (R Z5041 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u74 Z2166 74),Z5982,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z2927 57),Z6940,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4676 u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1564,Z5228,Z1564,Z1564⟩,⟨Z2285,Z6310,Z2285,Z2285⟩,⟨(R Z3102 u116 116),Z7243,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4839 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1808 103),(R Z5478 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2484,(R Z6556 u46 46),Z2484,Z2484⟩,⟨Z3488,Z7420,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7428,(R u1 Z5 1)⟩,⟨(R u53 Z1032 53),(R Z4845 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R Z5489 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2489,Z6581,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z218 65),Z3754,(R Z7623 u46 46),(R u65 Z218 65)⟩,⟨Z1166,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1166,Z1166⟩,⟨(R u103 Z2014 103),(R Z5774 u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2740 117),Z6790,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4052 u15 15) u79 79),(R Z7837 u46 46),(R u74 Z476 74)⟩,⟨Z1358,(R (R Z5047 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u74 Z2175 74),Z5998,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u121 Z2932 121),Z6961,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4691 u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5251,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2292,Z6326,Z2292,Z2292⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7251,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,Z7450,(R u65 Z31 65)⟩,⟨Z1076,(R Z4882 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1877 53),Z5547,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6656,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z277 u66 66),Z3803,Z7660,(R Z277 u66 66)⟩,⟨Z1209,(R (R Z4967 u15 15) u79 79),Z1209,Z1209⟩,⟨(R Z2052 u39 39),Z5798,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2757 53),Z6820,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4092 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),Z5087,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6995,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z882,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z882,Z882⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5294,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2332,Z6378,Z2332,Z2332⟩,⟨(R u128 Z3296 128),Z7295,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3611,Z7512,(R u4 Z144 4)⟩,⟨Z1114,(R (R Z4904 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1946 u46 46),(R Z5573 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u52 Z2668 52),Z6718,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R Z7723 u46 46),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),(R (R Z4999 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2073,(R Z5824 u114 114),Z2073,Z2073⟩,⟨(R u53 Z2821 53),(R Z6844 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4119 u15 15) u79 79),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1479,Z5165,Z1479,Z1479⟩,⟨Z2237,Z6210,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R Z7184 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z935,(R Z4770 u78 78),Z935,Z935⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨Z3351,Z7343,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3691,Z7575,(R u68 Z173 68)⟩,⟨Z1131,(R (R Z4927 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1970,(R Z5695 u114 114),Z1970,Z1970⟩,⟨(R u52 Z2691 52),(R Z6760 u46 46),(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z387,(R (R (R Z3973 u15 15) u78 78) u79 79),Z7760,Z387⟩,⟨Z1319,(R (R Z5028 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u121 Z2123 121),(R Z5859 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2900 128),Z6904,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4499,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1517,(R Z5202 u114 114),Z1517,Z1517⟩,⟨Z2269,Z6266,Z2269,Z2269⟩,⟨(R u52 Z3060 52),Z7221,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4798 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1779,(R (R Z5425 u91 91) u114 114),Z1779,Z1779⟩,⟨Z2459,(R Z6520 u46 46),Z2459,Z2459⟩,⟨Z3425,Z7400,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,Z7434,(R u1 Z11 1)⟩,⟨(R u53 Z1039 53),(R Z4864 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5495 u91 91) u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨Z2493,(R Z6588 u46 46),Z2493,Z2493⟩⟩,⟨⟨Z236,Z3762,Z7634,Z236⟩,⟨Z1174,(R (R Z4951 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u103 Z2021 103),Z5779,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2744 117),Z6799,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R (R Z4059 u15 15) u79 79),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1394,(R (R Z5053 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u74 Z2180 74),(R Z6014 u46 46),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z2936 121),Z6972,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4725,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),Z5273,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2306,(R Z6333 u46 46),Z2306,Z2306⟩,⟨Z3211,Z7259,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,Z7461,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z4886 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z5552,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2585,Z6662,Z2585,Z2585⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3827,(R Z7682 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1216 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2057 103),(R Z5804 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6825 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z546,(R (R (R Z4097 u15 15) u79 79) u114 114),Z546,Z546⟩,⟨(R u96 Z1439 96),Z5111,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2215,(R Z6088 u46 46),Z2215,Z2215⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7004,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z890,(R (R (R Z4750 u15 15) u78 78) u79 79),Z890,Z890⟩,⟨(R u96 Z1649 96),(R Z5300 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,Z6390,Z2344,Z2344⟩,⟨(R u128 Z3307 128),(R Z7316 u46 46),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7525,(R u4 Z154 4)⟩,⟨Z1118,(R (R Z4909 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1952,Z5663,Z1952,Z1952⟩,⟨(R u52 Z2672 52),Z6725,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,Z7735,(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z5014 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z6853,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z605,Z4173,Z605,Z605⟩,⟨Z1495,(R Z5179 u114 114),Z1495,Z1495⟩,⟨Z2241,(R Z6220 u46 46),Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z7192,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z950,(R Z4777 u78 78),Z950,Z950⟩,⟨Z1734,Z5383,Z1734,Z1734⟩,⟨Z2413,Z6466,Z2413,Z2413⟩,⟨Z3357,(R Z7349 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3707,(R Z7584 u46 46),(R u1 Z180 1)⟩,⟨Z1138,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1138,Z1138⟩,⟨Z1974,Z5702,Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z6774,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4003 u78 78),Z7779,(R u1 Z405 1)⟩,⟨(R u74 Z1326 74),(R (R Z5032 u15 15) u79 79),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2131,Z5867,Z2131,Z2131⟩,⟨(R u57 Z2914 57),Z6912,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z655,Z4604,Z655,Z655⟩,⟨(R Z1521 u32 32),(R Z5218 u91 91),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2273,(R Z6280 u46 46),Z2273,Z2273⟩,⟨(R u128 Z3084 128),Z7228,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u52 (R u4 Z989 4) 52),(R (R (R Z4807 u78 78) u91 91) u114 114),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1790 u39 39),(R Z5453 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6542,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3443,(R Z7407 u46 46),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,Z7439,(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z4869 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z5503 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2497 128),Z6610,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z251,Z3780,Z7644,Z251⟩,⟨Z1179,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1179,Z1179⟩,⟨(R u103 Z2025 103),Z5785,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2749 117),Z6807,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z503,(R (R (R Z4064 u15 15) u79 79) u91 91),Z503,Z503⟩,⟨Z1403,Z5065,Z1403,Z1403⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z6978 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5281,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6340,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7273,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,Z7476,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R Z4891 u78 78) u114 114),Z1101,Z1101⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5559,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2658,(R Z6676 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u103 Z317 103),Z3835,(R Z7693 u46 46),(R u103 Z317 103)⟩,⟨(R u96 Z1222 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2061 103),Z5811,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2783 117),Z6831,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4104 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1453,Z5148,Z1453,Z1453⟩,⟨Z2221,Z6178,Z2221,Z2221⟩,⟨(R u57 Z2956 57),(R Z7023 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z901,(R Z4758 u78 78),Z901,Z901⟩,⟨(R u96 Z1653 96),Z5306,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2375,Z6414,Z2375,Z2375⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7327,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,Z7534,(R u68 Z161 68)⟩,⟨Z1122,(R (R Z4916 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨(R u52 Z2677 52),Z6749,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,Z7743,(R u68 Z366 68)⟩,⟨Z1288,(R (R Z5018 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5842 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),(R Z6865 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z609,Z4252,Z609,Z609⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨Z2247,Z6238,Z2247,Z2247⟩,⟨(R u121 Z3026 121),(R Z7198 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4781 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1743,Z5399,Z1743,Z1743⟩,⟨(R u103 Z2432 103),(R Z6480 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3380,Z7365,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3725,Z7592,(R u1 Z188 1)⟩,⟨Z1154,(R (R Z4936 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u103 Z2005 103),Z5758,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2729 53),Z6781,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4024 u78 78),(R Z7791 u46 46),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1336,(R (R Z5037 u15 15) u79 79),Z1336,Z1336⟩,⟨(R (R Z2159 u10 10) u46 46),Z5970,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u57 Z2920 57),Z6934,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨(R u96 Z1537 96),Z5225,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2278,Z6302,Z2278,Z2278⟩,⟨(R u128 Z3091 128),Z7235,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4822 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1802 103),(R Z5474 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2481,Z6552,Z2481,Z2481⟩,⟨Z3470,Z7414,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3548,Z7445,(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z4875 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R Z5526 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2502,Z6634,Z2502,Z2502⟩⟩,⟨⟨Z264,Z3793,(R Z7648 u46 46),Z264⟩,⟨Z1186,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1186,Z1186⟩,⟨(R u103 Z2029 103),Z5793,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2753,(R Z6814 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z517,(R (R Z4076 u15 15) u79 79),Z517,Z517⟩,⟨(R Z1415 u32 32),Z5079,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2195,Z6054,Z2195,Z2195⟩,⟨(R u121 Z2944 121),Z6987,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z869,(R (R (R Z4741 u15 15) u78 78) u79 79),Z869,Z869⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5288,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2323,Z6362,Z2323,Z2323⟩,⟨(R u128 Z3245 128),Z7280,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,Z7502,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R Z4897 u78 78),Z1107,Z1107⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨(R Z2662 u116 116),(R Z6692 u46 46),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R Z7708 u46 46),(R u4 Z335 4)⟩,⟨Z1231,(R (R Z4994 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u103 Z2066 103),Z5818,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2808 53),Z6836,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4109 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1472 u61 61),Z5158,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2226,Z6194,Z2226,Z2226⟩,⟨(R (R Z2998 u114 114) u126 126),Z7173,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z4764 u78 78),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u65 Z1689 65),(R Z5320 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2397 u78 78) u126 126),Z6430,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3327,Z7335,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,(R Z7542 u46 46),(R u68 Z169 68)⟩,⟨Z1126,(R (R Z4921 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1965,(R Z5687 u114 114),Z1965,Z1965⟩,⟨(R u52 Z2683 52),Z6755,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,Z7754,(R u68 Z373 68)⟩,⟨(R Z1313 u10 10),(R (R (R Z5023 u15 15) u79 79) u114 114),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u121 Z2115 121),Z5849,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2883 u64 64),(R Z6878 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z645,(R Z4397 u114 114),Z645,Z645⟩,⟨(R u62 Z1507 62),Z5194,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2264,Z6254,Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z7215,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4791 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5407 u114 114),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u103 Z2441 103),Z6506,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3386,(R Z7384 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3733,(R Z7601 u46 46),(R u65 Z208 65)⟩,⟨Z1160,(R (R Z4942 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u103 Z2010 103),(R Z5768 u114 114),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6786,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4032 u78 78),(R Z7819 u46 46),(R u65 Z430 65)⟩,⟨Z1347,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1347,Z1347⟩,⟨(R u74 Z2169 74),Z5985,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z2928 57),Z6941,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4679 u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1566,(R Z5229 u114 114),Z1566,Z1566⟩,⟨Z2287,Z6312,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z1018 u116 116),(R Z4840 u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1815,(R Z5480 u91 91),Z1815,Z1815⟩,⟨Z2485,Z6558,Z2485,Z2485⟩,⟨Z3489,Z7423,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z7429,(R u1 Z7 1)⟩,⟨(R u53 Z1033 53),(R Z4846 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5490 u91 91),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u128 Z2490 128),Z6582,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3756,Z7624,(R u65 Z219 65)⟩,⟨Z1167,(R (R Z4947 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2016 103),(R Z5775 u114 114),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2741 117),Z6794,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4053 u15 15) u79 79),(R Z7843 u46 46),(R u74 Z482 74)⟩,⟨Z1363,(R (R Z5048 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u74 Z2177 74),Z6002,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u121 Z2933 121),(R Z6967 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z811,Z4705,Z811,Z811⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5252 u114 114),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2293,Z6328,Z2293,Z2293⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7252,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7453,(R u65 Z32 65)⟩,⟨Z1087,(R (R Z4883 u78 78) u114 114),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z5548,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6657 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3806,(R Z7674 u46 46),(R (R Z279 u66 66) u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z4969 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2053 u39 39),Z5801,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6821,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4093 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1432 96),(R Z5092 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2210,Z6078,Z2210,Z2210⟩,⟨(R u57 Z2949 57),Z6996,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z885,(R (R (R Z4746 u15 15) u78 78) u79 79),Z885,Z885⟩,⟨(R u96 Z1646 96),Z5297,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,Z6382,Z2334,Z2334⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7296,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3613,Z7513,(R u4 Z146 4)⟩,⟨Z1115,(R (R Z4905 u15 15) u79 79),Z1115,Z1115⟩,⟨(R Z1948 u46 46),(R Z5576 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u52 Z2669 52),Z6719,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,Z7724,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z5001 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨(R u117 Z2833 117),Z6850,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4120 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z5168,Z1481,Z1481⟩,⟨Z2238,Z6214,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z7189,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z938,(R Z4772 u78 78),Z938,Z938⟩,⟨Z1717,Z5356,Z1717,Z1717⟩,⟨Z2402,Z6456,Z2402,Z2402⟩,⟨Z3352,Z7344,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3692,Z7578,(R u68 (R Z174 u66 66) 68)⟩,⟨Z1134,(R (R Z4928 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1971,Z5698,Z1971,Z1971⟩,⟨(R u52 Z2692 52),Z6761,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7763 u46 46),(R u1 Z398 1)⟩,⟨(R u74 Z1320 74),(R (R Z5029 u15 15) u79 79),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u121 Z2125 121),(R Z5861 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,Z6905,Z2901,Z2901⟩⟩,⟨⟨(R Z650 u78 78),Z4579,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u62 Z1518 62),Z5207,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2270,Z6270,Z2270,Z2270⟩,⟨Z3068,Z7222,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4799 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1787 u39 39),(R Z5428 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2461,Z6522,Z2461,Z2461⟩,⟨Z3427,Z7401,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7435,(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R Z4865 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R (R Z5498 u91 91) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2494 128),Z6590,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨Z248,Z3763,(R Z7639 u46 46),Z248⟩,⟨Z1176,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1176,Z1176⟩,⟨(R u103 Z2022 103),Z5780,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2745 117),Z6800,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R Z4060 u15 15) u79 79),(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R u74 (R Z491 u66 66) 74) u78 78)⟩,⟨Z1396,(R (R Z5055 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u74 Z2181 74),(R Z6016 u46 46),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u121 Z2937 121),Z6973,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4727,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,Z5274,Z1594,Z1594⟩,⟨Z2308,(R Z6334 u46 46),Z2308,Z2308⟩,⟨Z3231,(R Z7261 u46 46),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,(R Z7464 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R Z4888 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1905 117),(R Z5553 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩⟩,⟨⟨(R Z304 u39 39),Z3829,Z7688,(R Z304 u39 39)⟩,⟨(R u96 Z1217 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2058 103),Z5807,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6826,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1444 u91 91),Z5112,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2216,Z6090,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7005 u46 46),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z891,(R Z4751 u78 78),Z891,Z891⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5302 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2345,Z6402,Z2345,Z2345⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7321,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3635,Z7526,(R u4 Z156 4)⟩,⟨Z1119,(R (R Z4912 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1954,(R Z5666 u114 114),Z1954,Z1954⟩,⟨(R u52 Z2673 52),Z6726,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,Z7736,(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5015 u15 15) u79 79) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6857,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z606,Z4175,Z606,Z606⟩,⟨Z1496,(R Z5182 u114 114),Z1496,Z1496⟩,⟨Z2242,Z6222,Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z7193,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z956,(R (R Z4778 u78 78) u114 114),Z956,Z956⟩,⟨Z1735,Z5390,Z1735,Z1735⟩,⟨(R (R Z2423 u15 15) u39 39),Z6470,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3359,Z7356,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3710,Z7585,(R u1 Z181 1)⟩,⟨Z1146,(R (R Z4932 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1975,Z5704,Z1975,Z1975⟩,⟨(R u53 Z2725 53),(R Z6775 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4004 u78 78),(R Z7783 u46 46),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1328 74),(R (R Z5033 u15 15) u79 79),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R u57 Z2916 57),Z6914,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z660,Z4609,Z660,Z660⟩,⟨(R u96 Z1527 96),(R Z5219 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2274,Z6282,Z2274,Z2274⟩,⟨(R u128 Z3085 128),Z7230,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u52 (R u4 Z990 4) 52),(R (R Z4812 u78 78) u91 91),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u103 Z1796 103),(R Z5469 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6546,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3452,Z7411,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z7440 u46 46),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z4870 u78 78) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R Z5505 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2498,(R Z6614 u46 46),Z2498,Z2498⟩⟩,⟨⟨Z254,Z3784,Z7645,Z254⟩,⟨Z1180,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1180,Z1180⟩,⟨(R u103 Z2026 103),Z5787,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2750 117),Z6808,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z509,(R (R Z4065 u15 15) u79 79),Z509,Z509⟩,⟨Z1404,(R Z5067 u114 114),Z1404,Z1404⟩,⟨Z2190,Z6042,Z2190,Z2190⟩,⟨(R u121 Z2941 121),Z6979,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1637 96),Z5282,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6350,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7274 u46 46),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7479 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R (R Z4893 u78 78) u114 114),Z1103,Z1103⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5562,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2659,Z6678,Z2659,Z2659⟩⟩,⟨⟨(R u103 Z323 103),Z3837,Z7694,(R u103 Z323 103)⟩,⟨(R u96 Z1223 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2062 103),Z5813,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2789 117),Z6833,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4105 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u61 61),Z5153,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2222,Z6182,Z2222,Z2222⟩,⟨(R u121 Z2975 121),(R Z7027 u46 46),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z911 u66 66),(R Z4759 u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1659,Z5309,Z1659,Z1659⟩,⟨Z2376,Z6418,Z2376,Z2376⟩,⟨Z3317,(R Z7328 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R Z7535 u46 46),(R u68 Z162 68)⟩,⟨Z1123,(R (R Z4917 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1962,Z5677,Z1962,Z1962⟩,⟨(R u52 Z2678 52),Z6750,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,Z7749,(R u68 Z367 68)⟩,⟨Z1299,(R (R Z5020 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u57 Z2102 57),Z5843,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6870 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z619,Z4309,Z619,Z619⟩,⟨Z1500,Z5189,Z1500,Z1500⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z7199,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4783 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1749,Z5402,Z1749,Z1749⟩,⟨(R u103 Z2435 103),Z6494,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3382,(R Z7366 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3727,(R Z7593 u46 46),(R u65 Z202 65)⟩,⟨Z1155,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z5760,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2731 53),Z6782,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4025 u78 78) u114 114),Z7803,(R u65 Z424 65)⟩,⟨Z1342,(R (R Z5038 u15 15) u79 79),Z1342,Z1342⟩,⟨(R (R Z2161 u10 10) u46 46),Z5974,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u57 Z2921 57),Z6935,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z771,Z4659,Z771,Z771⟩,⟨(R (R Z1551 u78 78) u126 126),Z5226,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2282,Z6304,Z2282,Z2282⟩,⟨Z3094,Z7238,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4823 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1803 103),(R Z5476 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2482,(R Z6553 u46 46),Z2482,Z2482⟩,⟨Z3471,Z7418,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7447,(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z4876 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z5531,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z270,Z3799,Z7649,Z270⟩,⟨(R Z1203 u32 32),(R (R (R Z4962 u15 15) u79 79) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z5795,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6815,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4084 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1418,Z5081,Z1418,Z1418⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u121 Z2945 121),(R Z6988 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z871,(R (R (R Z4742 u15 15) u78 78) u79 79),Z871,Z871⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5289,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2325,Z6366,Z2325,Z2325⟩,⟨(R u128 Z3247 128),(R Z7283 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3601,Z7503,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z4898 u78 78),Z1108,Z1108⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨(R Z2663 u116 116),Z6714,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,Z7718,(R u4 Z339 4)⟩,⟨Z1235,(R (R Z4995 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2068,Z5819,Z2068,Z2068⟩,⟨(R u53 Z2810 53),Z6839,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4111 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1473 u61 61),(R Z5159 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2232,Z6198,Z2232,Z2232⟩,⟨Z2999,Z7175,Z2999,Z2999⟩⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z4765 u78 78),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R u65 Z1694 65),(R Z5326 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6434 u46 46),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,Z7567,(R u68 Z170 68)⟩,⟨Z1127,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1127,Z1127⟩,⟨Z1966,Z5688,Z1966,Z1966⟩,⟨(R u52 Z2684 52),Z6756,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,(R Z7755 u46 46),(R u68 Z377 68)⟩,⟨(R Z1314 u10 10),(R (R Z5024 u15 15) u79 79),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u121 Z2117 121),Z5851,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z2893 128),Z6901,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4399 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1508,Z5196,Z1508,Z1508⟩,⟨Z2266,Z6256,Z2266,Z2266⟩,⟨(R u121 Z3039 121),Z7217,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4792 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5411,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u103 Z2444 103),Z6510,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3388,(R Z7388 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3735,Z7602,(R u65 Z212 65)⟩,⟨Z1161,(R (R Z4943 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2011 103),Z5769,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2737 117),Z6787,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4036 u78 78),(R Z7823 u46 46),(R u65 Z431 65)⟩,⟨Z1349,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1349,Z1349⟩,⟨(R u74 Z2171 74),Z5986,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6942 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4681 u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1568,Z5231,Z1568,Z1568⟩,⟨Z2289,Z6314,Z2289,Z2289⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7245,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z1023,(R Z4842 u78 78),Z1023,Z1023⟩,⟨Z1818,(R Z5481 u91 91),Z1818,Z1818⟩,⟨(R u128 Z2486 128),Z6570,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3491,Z7424,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R Z7430 u46 46),(R u1 Z8 1)⟩,⟨(R u53 Z1036 53),(R (R Z4862 u78 78) u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),(R Z5493 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2491,(R Z6585 u46 46),Z2491,Z2491⟩⟩,⟨⟨Z225,Z3758,(R Z7627 u46 46),Z225⟩,⟨Z1169,(R (R Z4948 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2018 103),(R Z5776 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2742 117),Z6797,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z4055 u15 15) u79 79),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1364,(R (R Z5050 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u74 Z2178 74),Z6006,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u121 Z2934 121),Z6968,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4707,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),Z5257,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2294,Z6330,Z2294,Z2294⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7253 u46 46),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,Z7456,(R u65 Z33 65)⟩,⟨Z1088,(R Z4884 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1888 53),Z5550,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3823,(R Z7678 u46 46),(R (R Z280 u66 66) u78 78)⟩,⟨Z1212,(R (R Z4970 u15 15) u79 79),Z1212,Z1212⟩,⟨(R Z2055 u39 39),(R Z5802 u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2759 53),Z6823,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4095 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1433 96),(R Z5101 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨(R u57 Z2950 57),(R Z6997 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z887,(R (R (R Z4747 u15 15) u78 78) u79 79),Z887,Z887⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5298 u114 114),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2336,(R Z6386 u46 46),Z2336,Z2336⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7302,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R Z7518 u46 46),(R u4 Z152 4)⟩,⟨Z1116,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1116,Z1116⟩,⟨(R Z1949 u46 46),Z5583,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u52 Z2670 52),Z6721,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,(R Z7727 u46 46),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R Z5012 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2082,Z5829,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6851,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4129 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z5173,Z1485,Z1485⟩,⟨Z2239,(R Z6217 u46 46),Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z7190,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z941,(R Z4774 u78 78),Z941,Z941⟩,⟨Z1718,Z5378,Z1718,Z1718⟩,⟨Z2404,Z6458,Z2404,Z2404⟩,⟨Z3353,Z7347,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z175,Z3696,Z7579,Z175⟩,⟨Z1135,(R (R Z4929 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1972,Z5699,Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z6767,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3984 u78 78),Z7770,(R u1 Z402 1)⟩,⟨(R u74 Z1322 74),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u121 Z2126 121),Z5863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2905 128),Z6907,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4593,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u62 Z1519 62),(R Z5208 u91 91),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2271,Z6274,Z2271,Z2271⟩,⟨(R u52 Z3072 52),(R Z7223 u46 46),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u52 (R u4 Z986 4) 52),(R (R Z4803 u78 78) u91 91),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1788 u39 39),(R Z5430 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2463,Z6534,Z2463,Z2463⟩,⟨Z3428,Z7402,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,Z7436,(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z4867 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5500 u91 91),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2495,Z6602,Z2495,Z2495⟩⟩,⟨⟨Z249,Z3775,Z7640,Z249⟩,⟨Z1177,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1177,Z1177⟩,⟨(R u103 Z2023 103),Z5782,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2747 117),Z6801,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R (R Z4061 u15 15) u79 79) u91 91),(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R u74 (R Z492 u66 66) 74) u78 78)⟩,⟨Z1397,(R Z5058 u91 91),Z1397,Z1397⟩,⟨(R u74 Z2182 74),Z6018,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u121 Z2938 121),Z6976,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5277,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2310,(R Z6336 u46 46),Z2310,Z2310⟩,⟨(R (R Z3232 u61 61) u64 64),Z7262,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,(R Z7470 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,(R (R Z4889 u78 78) u114 114),Z1099,Z1099⟩,⟨(R u117 Z1907 117),Z5555,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2623 52),(R Z6673 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3830,Z7691,(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1219 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2059 103),Z5808,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2763 53),Z6829,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4101 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R u57 Z2954 57),Z7006,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z892,(R (R Z4753 u78 78) u91 91),Z892,Z892⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5303,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2346,Z6406,Z2346,Z2346⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7322,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R Z7527 u46 46),(R u4 Z158 4)⟩,⟨Z1120,(R (R Z4914 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1957,Z5667,Z1957,Z1957⟩,⟨(R u52 Z2674 52),Z6728,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R Z7737 u46 46),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R Z5016 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z5838 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2845 117),Z6858,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z607,Z4219,Z607,Z607⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨Z2243,Z6224,Z2243,Z2243⟩,⟨(R u57 Z3014 57),Z7195,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4779 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1736,(R Z5397 u114 114),Z1736,Z1736⟩,⟨Z2428,Z6474,Z2428,Z2428⟩,⟨Z3373,Z7357,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3713,Z7588,(R u1 Z182 1)⟩,⟨Z1151,(R (R Z4933 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1976,(R Z5755 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z6779,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4016 u78 78),(R Z7787 u46 46),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1330 74),(R (R Z5035 u15 15) u79 79),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2157 u46 46),Z5962,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2917 57),Z6932,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z666,Z4612,Z666,Z666⟩,⟨(R u96 Z1528 96),(R Z5221 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2275,Z6294,Z2275,Z2275⟩,⟨Z3088,Z7232,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z999 68),(R Z4819 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1797 103),(R Z5470 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6548,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3456,Z7412,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,Z7441,(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z4872 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z5507 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2499 128),Z6618,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z257,Z3787,Z7646,Z257⟩,⟨Z1181,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1181,Z1181⟩,⟨(R u103 Z2027 103),(R Z5790 u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2751 117),Z6809,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4067 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1409,Z5072,Z1409,Z1409⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨(R u121 Z2942 121),Z6982,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,(R (R (R Z4737 u15 15) u78 78) u79 79),Z859,Z859⟩,⟨(R u96 Z1638 96),Z5285,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6354,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u128 Z3242 128),Z7275,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R Z7483 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,(R Z4894 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z5563,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2660 u116 116),Z6680,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z328 u79 79),Z3841,Z7699,(R Z328 u79 79)⟩,⟨(R u96 Z1226 96),(R (R Z4992 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2064 103),Z5815,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2805 u114 114) u126 126),Z6834,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4107 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u61 61),Z5154,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2223,Z6186,Z2223,Z2223⟩,⟨(R u121 Z2976 121),Z7028,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z4761 u78 78),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u1 Z1663 1),Z5311,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2379,Z6422,Z2379,Z2379⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,Z7540,(R u68 Z163 68)⟩,⟨Z1124,(R (R Z4918 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1963,Z5682,Z1963,Z1963⟩,⟨(R u52 Z2679 52),Z6751,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R Z7750 u46 46),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5021 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2105,Z5846,Z2105,Z2105⟩,⟨Z2859,Z6871,Z2859,Z2859⟩⟩,⟨⟨(R Z625 u15 15),Z4311,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨Z2254,Z6246,Z2254,Z2254⟩,⟨(R u121 Z3028 121),Z7202,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4784 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1760 u66 66),(R Z5403 u114 114),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u103 Z2438 103),Z6498,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3384,(R Z7373 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3729,Z7594,(R u65 Z206 65)⟩,⟨Z1156,(R (R Z4938 u15 15) u79 79),Z1156,Z1156⟩,⟨(R u103 Z2008 103),Z5764,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2732 53),Z6783,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4027 u78 78) u114 114),(R Z7808 u46 46),(R u65 Z427 65)⟩,⟨Z1344,(R (R Z5039 u15 15) u79 79),Z1344,Z1344⟩,⟨(R (R Z2162 u10 10) u46 46),Z5978,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u57 Z2922 57),Z6938,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨Z1553,Z5227,Z1553,Z1553⟩,⟨Z2284,Z6306,Z2284,Z2284⟩,⟨(R u128 Z3097 128),Z7242,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4825 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R Z5477 u91 91),Z1805,Z1805⟩,⟨(R u128 Z2483 128),(R Z6554 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3472,(R Z7419 u46 46),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3551,Z7448,(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z4877 u78 78) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1865 u116 116),Z5544,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6642,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3800,(R Z7656 u46 46),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1207 u32 32),(R (R (R Z4963 u15 15) u79 79) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,(R Z5796 u114 114),Z2044,Z2044⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6818,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4087 u15 15) u79 79),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1419 u32 32),Z5084,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨Z2946,Z6989,Z2946,Z2946⟩⟩,⟨⟨Z875,(R (R (R Z4743 u15 15) u78 78) u79 79),Z875,Z875⟩,⟨(R u96 Z1643 96),(R Z5292 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2328,Z6370,Z2328,Z2328⟩,⟨Z3263,Z7284,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3606,Z7507,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z4900 u78 78),Z1110,Z1110⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨Z2665,Z6716,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R Z7719 u46 46),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z4997 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2070,Z5820,Z2070,Z2070⟩,⟨(R u53 Z2817 53),Z6842,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z4112 u15 15) u79 79),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1476,Z5160,Z1476,Z1476⟩,⟨Z2233,Z6202,Z2233,Z2233⟩,⟨(R u57 Z3000 57),Z7179,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z917,(R Z4767 u78 78),Z917,Z917⟩,⟨(R u65 Z1700 65),Z5333,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2399 u78 78) u126 126),Z6438,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3337,Z7338,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3675,Z7568,(R u68 Z171 68)⟩,⟨Z1128,(R (R Z4923 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1968,(R Z5693 u114 114),Z1968,Z1968⟩,⟨(R u52 Z2689 52),Z6758,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,Z7756,(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5025 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u121 Z2119 121),(R Z5854 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 Z2894 128),Z6902,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4491 u114 114),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u62 Z1509 62),Z5199,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2267,Z6258,Z2267,Z2267⟩,⟨(R Z3050 u91 91),Z7219,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4793 u78 78) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z5421 u91 91),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,⟨(R Z2450 u79 79),Z6514,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3422,(R Z7392 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3737,(R Z7619 u46 46),(R u65 Z213 65)⟩,⟨Z1163,(R (R Z4944 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u103 Z2012 103),Z5770,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2738 117),Z6788,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4039 u78 78),(R Z7827 u46 46),(R u74 Z469 74)⟩,⟨Z1352,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1352,Z1352⟩,⟨Z2173,Z5990,Z2173,Z2173⟩,⟨(R u121 Z2930 121),Z6943,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4683 u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1571,Z5232,Z1571,Z1571⟩,⟨Z2290,Z6318,Z2290,Z2290⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7248,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4843 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R Z5484 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2487,Z6574,Z2487,Z2487⟩,⟨Z3495,Z7425,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36881 ok36881)
