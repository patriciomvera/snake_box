import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 999903577189629984) (lf 90117)) (node (lf 7046832169) (lf 1080989262411497479) (lf 7046832169) (lf 7046832169)) (node (lf 16174948553) (lf 9372026955618059157562) (lf 16174948553) (lf 16174948553)) (node (lf 1941675) (lf 12751495230) (lf 1941675) (lf 1941675))) (node (node (lf 1812045835) (lf 3408249) (lf 120958627840056) (lf 1812045835)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 12617996332616565440534) (lf 1117019159478976590) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13651140117477859147826) (lf 114358605185036) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10182836929063844724740) (lf 119855827861550) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614280873) (lf 16912449582) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 9372081021903331885156) (lf 1810525) (lf 1810525)) (node (lf 1121531562716496056) (lf 8191345238716696985614) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612439) (lf 14630469639) (lf 6375612439) (lf 6375612439)) (node (lf 125908377215173) (lf 9150539922645040398388) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208364209916567371846) (lf 1022408385213284378) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3522847) (lf 90170020102166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3293529) (lf 15570108448) (lf 1335435)) (node (lf 3959808043) (lf 1144040758115811430) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 131955623329876) (lf 14430134467) (lf 14430134467)) (node (lf 7315693613) (lf 16846028880) (lf 7315693613) (lf 7315693613))) (node (node (lf 1206988890464952324) (lf 3473791) (lf 8560181070686570725444) (lf 1206988890464952324)) (node (lf 12550824083) (lf 8043744281021662281772) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 8855464092651374805076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 82472901722126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83573018345606) (lf 98964972617780) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998013082) (lf 981902372551442478) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 16845471756) (lf 6376087639) (lf 6376087639)) (node (lf 14020088513050675216444) (lf 9932374036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613441822734) (lf 16912449541) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8486466154191170060422) (lf 8855464075059188760628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 127558583386144) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 8560145016600784257046) (lf 3359023) (lf 3359023)))) (node (node (node (lf 319495) (lf 3457381) (lf 104464611000356) (lf 319495)) (node (lf 33538124849165) (lf 94563234857004) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726248130400632900) (lf 139652607492186) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927727) (lf 6124958620587021942796) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 981879285692973100) (lf 2214731791) (lf 2214731791)) (node (lf 99517816152213) (lf 9372026947921477763116) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764505) (lf 9150566962934502342742) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549861) (lf 990869989521358862) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 1117024657037197358) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832836817) (lf 1022407285298987028) (lf 14832836817) (lf 14832836817)) (node (lf 1148555360443678942) (lf 990873288056471572) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274414891845003001860) (lf 981901275925528660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 119859250413626) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 1022421580158320678) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408183) (lf 990876586591125530) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3539307) (lf 127554489745446) (lf 1253511)) (node (lf 26941189316623) (lf 9150395803058917769260) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 963886874261880910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 999876089398689804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1135001672419213319) (lf 1543675923) (lf 1543675923)) (node (lf 3422871575) (lf 954865381221548078) (lf 3422871575) (lf 3422871575)) (node (lf 51133398212635) (lf 8855473103149164445786) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 936826793187835918) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094669) (lf 1116994971095728186) (lf 10403094669) (lf 10403094669)) (node (lf 5570601027) (lf 119858847760436) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 1130494776001740822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 84672461881366) (lf 3227913) (lf 3227913))) (node (node (lf 6912598055) (lf 1035945568885194759) (lf 6912598055) (lf 6912598055)) (node (lf 44535523139599) (lf 9150539925943575281722) (lf 44535523139599) (lf 44535523139599)) (node (lf 893027) (lf 855785090914435128) (lf 893027) (lf 893027)) (node (lf 3277117) (lf 828752495148040224) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 1044942872669356064) (lf 286731)) (node (lf 12416524455) (lf 1117018060974129252) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 14362001486) (lf 5839167571) (lf 5839167571)) (node (lf 1958059) (lf 15235317828) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 3219847) (lf 990899676335603772) (lf 10403029131)) (node (lf 16174686353) (lf 954857684640317484) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 1135043453861691470) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 7674512145478718750734) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 131950455947310) (lf 12147925139) (lf 12147925139)) (node (lf 1116994424494424216) (lf 119852807864366) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832853205) (lf 9372063008604333998182) (lf 14832853205) (lf 14832853205)) (node (lf 1040507) (lf 127552879132686) (lf 1040507) (lf 1040507))) (node (node (lf 1812127759) (lf 15301640199) (lf 1812127759) (lf 1812127759)) (node (lf 1026937276495052932) (lf 8412679166894570913844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 8191147084731138834454) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3440987) (lf 8560036937906308562980) (lf 1597603)) (node (lf 11611234467) (lf 1144046255808168048) (lf 11611234467) (lf 11611234467)) (node (lf 8043744303020015894674) (lf 119861129461846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177901) (lf 15235481688) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 94567060062252) (lf 118760544075846) (lf 774698310208405636)) (node (lf 31339638579237) (lf 9298122878036193493036) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 9150621005030519259220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131093) (lf 7010456380421731205134) (lf 8121131093) (lf 8121131093))) (node (node (lf 117657878806662) (lf 981883680853491719) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860085) (lf 1026940568519524398) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 1022401787338113038) (lf 69825364418639) (lf 69825364418639)) (node (lf 139105000128748) (lf 747678906030800916) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 8855473082258443518004) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 1022408385884373028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 108861718052886) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1368199) (lf 3408231) (lf 828753594928267302) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1080958476085477420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307530437) (lf 138553766936676) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194343) (lf 78074720927756) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 1026915281966759980) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 837768490630152238) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 9298185951520720978006) (lf 14564368585) (lf 14564368585)) (node (lf 16443547829) (lf 6125057700878335901710) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 12483354682) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 1144050653250650158) (lf 1040447) (lf 1040447)) (node (lf 14899937488) (lf 124804502355988) (lf 14899937488) (lf 14899937488)) (node (lf 9408965512754617893054) (lf 108861583835156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 1035944471454072916) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 136351925076026) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 1022435873809694758) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211577) (lf 90170288537626) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253509) (lf 3441009) (lf 108863462883376) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 7822257251347178405932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1117009263874179150) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 7674584201973245181964) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 98965106622510) (lf 10134659219) (lf 10134659219)) (node (lf 1396149973103722518) (lf 1080966172666970158) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 104576584825608357357895706) (lf 9298239996915272777818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693419988130136120) (lf 7969849201842958352398) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10335977612) (lf 1089614) (lf 10335977612) (lf 10335977612)) (node (lf 13624729795) (lf 136351522422836) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 1022425977131155478) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 82467398877206) (lf 3195149) (lf 3195149))) (node (node (lf 1035920284480454790) (lf 1144031962022789206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 43435743043599) (lf 9150548933142830039098) (lf 43435743043599) (lf 43435743043599)) (node (lf 909411) (lf 1044959920468590648) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 11140382752) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 13288128544) (lf 1204357)) (node (lf 15637749925) (lf 1144039658604183652) (lf 15637749925) (lf 15637749925)) (node (lf 5839151123) (lf 16107044942) (lf 5839151123) (lf 5839151123)) (node (lf 2056363) (lf 1022439174492110918) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 3441021) (lf 990910671452045372) (lf 11476787339)) (node (lf 3959857203) (lf 1116987273641574444) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 9298122900026426048596) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 6789077437138304417806) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 138547525812270) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 138546787237934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 9372081032898448162936) (lf 16980353243) (lf 16980353243)) (node (lf 2089211) (lf 7674521155976508391444) (lf 2089211) (lf 2089211))) (node (node (lf 6375563279) (lf 15436144742) (lf 6375563279) (lf 6375563279)) (node (lf 56630151012419) (lf 9371909858729212428340) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870068535266394278) (lf 124805710135328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 101165136543766) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3195229) (lf 96768029491236) (lf 303109)) (node (lf 12550758539) (lf 1144050653720461432) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369429) (lf 136353804124246) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135039063399366828) (lf 1044959923018727518) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5301985295) (lf 837764092583575559) (lf 122059750096976) (lf 5301985295)) (node (lf 31339638464533) (lf 8855419034664868462636) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 9298239993616737894484) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 84671925010446) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1026919680147488820) (lf 3825410071) (lf 3825410071)) (node (lf 1423205656064114740) (lf 1135026961187029038) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14967070935) (lf 1130494775464869902) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 7231952420594004721684) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 119855693643854) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 9150666023434607001652) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 1022424878559035428) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260721) (lf 8191345243114743496726) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598023) (lf 3539303) (lf 882796790993616934) (lf 598023)) (node (lf 130304007577765) (lf 6862999537914772619308) (lf 130304007577765) (lf 130304007577765)) (node (lf 134705007239381) (lf 138553901154406) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129454063665) (lf 675616912067182604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1035922481355735084) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 963869282075574318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762026649) (lf 9372026971011221946454) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712130791) (lf 7010510423617259749390) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 981886982274367546) (lf 6107389979) (lf 6107389979)) (node (lf 12819308721) (lf 8043618184630142189620) (lf 12819308721) (lf 12819308721)) (node (lf 1876195) (lf 1022439171136667668) (lf 1876195) (lf 1876195)) (node (lf 3293443) (lf 127553281785876) (lf 3293443) (lf 3293443))) (node (node (lf 6641602578041397330052) (lf 1117009264881107028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769540) (lf 981886979388588090) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 16845684774) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 10335256602) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3359091) (lf 122057602613296) (lf 1384593)) (node (lf 26941189365801) (lf 9297996777246626889772) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775720983) (lf 1135024762163740750) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367650955440) (lf 7231871351402665394188) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403111059) (lf 1105966) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 639022) (lf 8120639541) (lf 8120639541)) (node (lf 122610379350171) (lf 9372081016405773746266) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775325369) (lf 8560172033800502018062) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120956615032972) (lf 14227767303) (lf 120956615032972) (lf 120956615032972)) (node (lf 1613893) (lf 1026919677798498356) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 999881587292880918) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326221) (lf 972859988789952534) (lf 3326221) (lf 3326221))) (node (node (lf 2751782949) (lf 1080983766262743130) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 9298140900131284402234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811083) (lf 124807320944700) (lf 811083) (lf 811083)) (node (lf 3162439) (lf 999895880608120864) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 999920069864292384) (lf 1204359)) (node (lf 1400875) (lf 1117019160351539302) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 117661971955796) (lf 14698586323) (lf 14698586323)) (node (lf 7584194661) (lf 1022435876628267088) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3359103) (lf 114361960628286) (lf 1155085)) (node (lf 12550840499) (lf 8855392013067104190508) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 9150566961834990714964) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 7969669057857863204878) (lf 2056371) (lf 2056371))) (node (node (lf 204823) (lf 12080021509) (lf 204823) (lf 204823)) (node (lf 105015911276699) (lf 1080980466318344238) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353237) (lf 1022413881831981068) (lf 16980353237) (lf 16980353237)) (node (lf 68727329235005) (lf 828743699054985236) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6375858199) (lf 16643981317) (lf 6375858199) (lf 6375858199)) (node (lf 98531217821732469624815622) (lf 9150566944242804670516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 15234203680) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 10066821142) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3514795) (lf 101166076067876) (lf 1351813)) (node (lf 33538124898341) (lf 1144052852877934716) (lf 33538124898341) (lf 33538124898341)) (node (lf 51133264076869) (lf 126458467762266) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584211023) (lf 15571116136) (lf 7584211023) (lf 7584211023))) (node (node (lf 9664848006) (lf 954857684640038917) (lf 122060555403356) (lf 9664848006)) (node (lf 93091568007182266614972436) (lf 8486529189186280128556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900403601495359512) (lf 9372081013107238862932) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980582645) (lf 78069352366094) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 1116991672560844852) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 1144039658134208558) (lf 4228341807) (lf 4228341807)) (node (lf 139652943790294) (lf 15234875406) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544365527102) (lf 101165002326036) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894308389) (lf 136347495546887) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094345) (lf 9372080995515052818484) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 16845668388) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424565) (lf 127553416003606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598057) (lf 3359083) (lf 104464745218086) (lf 598057)) (node (lf 8707655931444491223180) (lf 7896017206044386557996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771093) (lf 139654083887216) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 84671790792716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1116987274514333740) (lf 11879456909) (lf 11879456909)) (node (lf 3825623063) (lf 1135006070465789998) (lf 3825623063) (lf 3825623063)) (node (lf 1794139) (lf 8855464095949909688410) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 7674638246268285353998) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1035930177937129530) (lf 14698111115) (lf 14698111115)) (node (lf 1556656) (lf 9371783757939645825076) (lf 1556656) (lf 1556656)) (node (lf 1876069) (lf 1022401787874983958) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855876) (lf 981902375571374166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521035) (lf 1135009369000886330) (lf 6107521035) (lf 6107521035)) (node (lf 9150634525732254580904) (lf 15235153968) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 118757591285786) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646761) (lf 3506547) (lf 8117450199120411656248) (lf 1646761)) (node (lf 62125695688721) (lf 117659287601196) (lf 62125695688721) (lf 62125695688721)) (node (lf 12617996333166656897094) (lf 1117012562409111630) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 958515) (lf 96766418878476) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 116557292929070) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 15301640238) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675162) (lf 9298240002412830916708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136904835801273) (lf 108861181181966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128795) (lf 14362001415) (lf 4228128795) (lf 4228128795)) (node (lf 11953940559313576148996) (lf 8043735278220454035508) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 10067140630) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 10066591766) (lf 3293461) (lf 3293461))) (node (node (lf 3288670245) (lf 1135026961791287386) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434513) (lf 9371972912422530613306) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958125) (lf 127558583386172) (lf 1958125) (lf 1958125)) (node (lf 3457359) (lf 12348489760) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 12751192096) (lf 155655)) (node (lf 7046897705) (lf 1080989263955099748) (lf 7046897705) (lf 7046897705)) (node (lf 16174948497) (lf 9298276008120105762874) (lf 16174948497) (lf 16174948497)) (node (lf 1958115) (lf 16845881406) (lf 1958115) (lf 1958115))) (node (node (lf 2885787659) (lf 3424633) (lf 122058139484216) (lf 2885787659)) (node (lf 11879686289) (lf 136350985551916) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1135033558256894030) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 118756651761676) (lf 2023669) (lf 2023669))) (node (node (lf 10182981044251920580612) (lf 125353251864622) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136901614280857) (lf 17046683694) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605909) (lf 9298240003512342544486) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121530463204868280) (lf 120955809267726) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228128783) (lf 14630838362) (lf 4228128783) (lf 4228128783)) (node (lf 954873085387358340) (lf 9298113875234985246772) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208364209916567371814) (lf 1022413882771505178) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3178785) (lf 7010510428015306260502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3342681) (lf 747687702123823140) (lf 1597579)) (node (lf 3154468875) (lf 1144040758250029158) (lf 3154468875) (lf 3154468875)) (node (lf 14430134419) (lf 136353669906516) (lf 14430134419) (lf 14430134419)) (node (lf 8389500973) (lf 1022439175700070488) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731940491) (lf 3506559) (lf 122058944790596) (lf 9731940491)) (node (lf 837768498751226002) (lf 8412679162496524402732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8191327264458147414166) (lf 9150611997831264501844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 693632410088325134) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 954862082686615559) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126002723126591642) (lf 1080981565829988398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451407) (lf 675618016075104270) (lf 69825364451407) (lf 69825364451407)) (node (lf 14020088513050138345532) (lf 7231862348601457147924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 158331889188880) (lf 16912523388) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035945575462789254) (lf 9150611980239078457396) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243881) (lf 811040) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 104463671476246) (lf 3408175) (lf 3408175)))) (node (node (node (lf 581639) (lf 3506533) (lf 6789194543922755797030) (lf 581639)) (node (lf 59927477723173) (lf 954857684640055340) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762974726248130400632852) (lf 126459138850916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735119) (lf 6493893502061884063756) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 981879282806915079) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 9298276000423524368428) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 9298140915524447191126) (lf 14564384969) (lf 14564384969)) (node (lf 16980549845) (lf 999877188910317582) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393367) (lf 1144013270325116980) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1135039055815114798) (lf 8523341883) (lf 8523341883)) (node (lf 122060556402896) (lf 1022408384810631188) (lf 122060556402896) (lf 122060556402896)) (node (lf 1148555360443678910) (lf 9932603412) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044227608580) (lf 981901276059746388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012103) (lf 125356808634426) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 1022425978204897318) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 999883785980084250) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3285391) (lf 8560118009296671146032) (lf 1384583)) (node (lf 25841409253391) (lf 9297969755648862617644) (lf 25841409253391) (lf 25841409253391)) (node (lf 9002984002601856041108) (lf 981901273039798350) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 9395503116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 1144008872278605868) (lf 1812111379) (lf 1812111379)) (node (lf 1396149973103820838) (lf 963872580610506798) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 66527500640313) (lf 999877188910546958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832328853) (lf 1135009369605242938) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 125356405981236) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1130500273559961622) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 738672804677025814) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232238784583) (lf 9371900854828492554298) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007725) (lf 1130512370469748792) (lf 1007725) (lf 1007725)) (node (lf 3309885) (lf 11006148640) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 13153894432) (lf 548883)) (node (lf 15637749927) (lf 1135032458745249797) (lf 15637749927) (lf 15637749927)) (node (lf 6107603027) (lf 14630469710) (lf 6107603027) (lf 6107603027)) (node (lf 1859787) (lf 16845930564) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 3375485) (lf 13153894460) (lf 11476770955)) (node (lf 1080961228892078224) (lf 963864884029276204) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610110881943) (lf 1144052852273938510) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 8559955861018387841038) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 136348368306222) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 126450682937390) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 9372081023002843512934) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 675621310113693716) (lf 1007707) (lf 1007707))) (node (node (lf 4228079639) (lf 15301927012) (lf 4228079639) (lf 4228079639)) (node (lf 1026937276696404100) (lf 8486466143189543338036) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143297191) (lf 15234973722) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293473) (lf 96767089967126) (lf 3293473) (lf 3293473)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1135043453861691397) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 125358687682646) (lf 1744981) (lf 1744981)) (node (lf 16980484325) (lf 16846094424) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 810742499852582956) (lf 120959567364166) (lf 1171471)) (node (lf 29140480991253) (lf 9371909854331165917228) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 9298194957620464107604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 7969687072256372719630) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1026919677798285317) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 1035947767908483118) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376054863) (lf 78071969611790) (lf 6376054863) (lf 6376054863)) (node (lf 139105000128732) (lf 7010510426915794632724) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 9150620987438333214772) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 1022413883442593828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 8560226081394077073430) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3424615) (lf 8560118003799113007142) (lf 1630343)) (node (lf 97318390292645) (lf 1116987273641312300) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 139653278580836) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114734831) (lf 6493920523659648335884) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 1026915279751708679) (lf 5435957261) (lf 5435957261)) (node (lf 828761849185206420) (lf 12080021550) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711885013) (lf 9371972927815693402198) (lf 16711885013) (lf 16711885013)) (node (lf 16443416757) (lf 6789140487533087719438) (lf 16443416757) (lf 16443416757))) (node (node (lf 14564139161) (lf 102263507501114) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 1144052852273938478) (lf 8523341871) (lf 8523341871)) (node (lf 14765719760) (lf 1022425976996937748) (lf 14765719760) (lf 14765719760)) (node (lf 3162371) (lf 114359142055956) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 1035944471588290644) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 138550948364346) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 1130525563401519142) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227961) (lf 91269800181786) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384581) (lf 3457393) (lf 114361021104176) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 8412553061706957799468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106587207) (lf 1135023662652096590) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919587504) (lf 90169349013516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 102263507337262) (lf 10403094675) (lf 10403094675)) (node (lf 1396149972701069334) (lf 1116994970222805038) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 104576584816600607743361050) (lf 9372026973210245202010) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496542763149099064) (lf 8191210130727875624974) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 120956615032972) (lf 1105998) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161600707) (lf 138550545711156) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644037) (lf 1130512368188047382) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244301) (lf 855766396733489174) (lf 3244301) (lf 3244301))) (node (node (lf 126455112851590) (lf 1144031962157006934) (lf 126455112851590) (lf 126455112851590)) (node (lf 52232104501263) (lf 9298122885732774887482) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007727) (lf 12348842040) (lf 1007727) (lf 1007727)) (node (lf 3227973) (lf 828759092217905184) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 999913472794427424) (lf 1335429)) (node (lf 12416589993) (lf 1144039658738401380) (lf 12416589993) (lf 12416589993)) (node (lf 6107586627) (lf 16643981390) (lf 6107586627) (lf 6107586627)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 3473789) (lf 14496235580) (lf 13624270987)) (node (lf 483379) (lf 7896161321232462676012) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 9371909876321398472788) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 675618013457858574) (lf 2023603) (lf 2023603))) (node (node (lf 14295670933) (lf 139646903238702) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558541550600218) (lf 963886874261880878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 1022395190134030348) (lf 16980353237) (lf 16980353237)) (node (lf 2056411) (lf 7969669061156398088212) (lf 2056411) (lf 2056411))) (node (node (lf 6375858203) (lf 16107044869) (lf 6375858203) (lf 6375858203)) (node (lf 56630687948871) (lf 8412697181293080428596) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 96763667415072) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309861) (lf 936831191234347030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3244381) (lf 828752495416639524) (lf 565253)) (node (lf 837764100167843978) (lf 1144050653250650119) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132995625029) (lf 138552827412566) (lf 51132995625029) (lf 51132995625029)) (node (lf 1957999) (lf 14898978910) (lf 1957999) (lf 1957999))) (node (node (lf 79174434898054) (lf 11543085061) (lf 127557308317776) (lf 79174434898054)) (node (lf 33538661720085) (lf 9150566939844758159404) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 9372026969911710318676) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564565) (lf 747675606019473422) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 1035926879268028468) (lf 5972893719) (lf 5972893719)) (node (lf 1423205656064114732) (lf 1080989262411497518) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 17114587355) (lf 972855591482097678) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884832075870) (lf 7674674278363839266836) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12013854883) (lf 125353251864654) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 9298239976024551850036) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 1022431475628900388) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 120956346138646) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3228009) (lf 11140562982) (lf 335889)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237781) (lf 139653412798566) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510992464) (lf 6124994649384040972300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 1080958476085460997) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 981883680853491758) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 9298276023513268551766) (lf 16711885001) (lf 16711885001)) (node (lf 16712130775) (lf 7305658328797149446158) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1026922978548154426) (lf 12550627475) (lf 12550627475)) (node (lf 12752191664) (lf 8412553066105004310580) (lf 12752191664) (lf 12752191664)) (node (lf 1892579) (lf 1044959918052671508) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 693636808134836246) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 1144030862511161428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1026922976333381690) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 124806381404208) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 8191210137324945391642) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646737) (lf 3391859) (lf 936849882932019256) (lf 1646737)) (node (lf 26941189365777) (lf 9371783753541599313964) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 1026940568519524430) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 91268860657676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013723795) (lf 8926117934) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 14227767342) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238745) (lf 107761669537806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14765162636) (lf 14228185172) (lf 14765162636) (lf 14765162636)) (node (lf 55531042021443) (lf 1080962874132250676) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1022439171270885398) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 990874387567869974) (lf 3195157) (lf 3195157))) (node (node (lf 3288670247) (lf 1117012562409111557) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644899552838074382) (lf 9371927876426256826426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811051) (lf 124807857881148) (lf 811051) (lf 811051)) (node (lf 3211591) (lf 11811553312) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 14764703776) (lf 1335431)) (node (lf 3154485291) (lf 1117019160485757030) (lf 3154485291) (lf 3154485291)) (node (lf 14295916739) (lf 119860995244116) (lf 14295916739) (lf 14295916739)) (node (lf 8389533805) (lf 1044959922079203408) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 120959030493246) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 9298140914424935563348) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 8117243010447808053262) (lf 1859795) (lf 1859795))) (node (node (lf 5838675991) (lf 12080685108) (lf 5838675991) (lf 5838675991)) (node (lf 105015911211163) (lf 1117009263874179118) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 124803965485068) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 936830091722489876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375858191) (lf 16644087928) (lf 6375858191) (lf 6375858191)) (node (lf 127008023044291) (lf 9298140896832749518900) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 124807857881120) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440941) (lf 7305766419586253045782) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3375461) (lf 855774093315112996) (lf 1613957)) (node (lf 33538393350181) (lf 810742494416715820) (lf 33538393350181) (lf 33538393350181)) (node (lf 51133264076821) (lf 131956025983066) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584210991) (lf 16846225512) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597698182) (lf 954857687928700972) (lf 127558113624156) (lf 9597698182)) (node (lf 93091568025196665124454420) (lf 9298185928430976794668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601361141784) (lf 8412697199984778100822) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712114405) (lf 855761998686978062) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 1116991671687872519) (lf 3825475609) (lf 3825475609)) (node (lf 516155) (lf 1080990361923141678) (lf 516155) (lf 516155)) (node (lf 14967087321) (lf 16845488142) (lf 14967087321) (lf 14967087321)) (node (lf 14093884496544365527102) (lf 882786895388966932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894341157) (lf 138547391594574) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 12482887738) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 1022413883576811558) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473717) (lf 828746997589868570) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 118758396592166) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 8043591158634331406380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134704470204565) (lf 138555109113976) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 792710503452639244) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940557) (lf 1116987274648551468) (lf 14026940557) (lf 14026940557)) (node (lf 4228325415) (lf 1144013269854748718) (lf 4228325415) (lf 4228325415)) (node (lf 52233044189267) (lf 9150612001129799385178) (lf 52233044189267) (lf 52233044189267)) (node (lf 1144050661371723990) (lf 96766553096206) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14698373275) (lf 1080966172666970117) (lf 14698373275) (lf 14698373275)) (node (lf 12752191664) (lf 12080234548) (lf 12752191664) (lf 12752191664)) (node (lf 59930430971973) (lf 124804636344342) (lf 59930430971973) (lf 59930430971973)) (node (lf 3383707) (lf 8117261029244364079126) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1026938369496236037) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 7896161328929044070458) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579047833768) (lf 11812167728) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522875) (lf 8560289133987883630618) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7379454317793767374980) (lf 3539315) (lf 108863999754296) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12617996333166656897046) (lf 1135026961187029070) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 811091) (lf 101164465455116) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 117656670355502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 15435874350) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029609626) (lf 9372026978707803340900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933528) (lf 114358739402766) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375612443) (lf 14362402902) (lf 6375612443) (lf 6375612443)) (node (lf 97926681115941660810297348) (lf 8412670159695316156468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 15234940950) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 6125057705276382412822) (lf 3326229) (lf 3326229))) (node (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 1513254010252492816) (lf 8855473085556978401338) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941731) (lf 811068) (lf 1941731) (lf 1941731)) (node (lf 3490127) (lf 108856349261856) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 891820483057057824) (lf 548871)) (node (lf 11342766245) (lf 1117018060839911524) (lf 11342766245) (lf 11342766245)) (node (lf 131955422724240) (lf 9372080998813587701818) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056431) (lf 1022431477776384068) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 3449251) (lf 127555697705016) (lf 5033271307)) (node (lf 16174686381) (lf 138550008840236) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1135039055815114830) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 666610812324053006) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 126452763508782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 116553870327854) (lf 16711622825) (lf 16711622825)) (node (lf 191321265094740) (lf 9372026979807314968678) (lf 191321265094740) (lf 191321265094740)) (node (lf 2056315) (lf 8560289127390813863950) (lf 2056315) (lf 2056315))) (node (node (lf 6375612431) (lf 15301640197) (lf 6375612431) (lf 6375612431)) (node (lf 1026930679425286276) (lf 9371900851529957670964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208364209366475784230) (lf 124804905009178) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3211553) (lf 91269531746326) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7010510435711887654948) (lf 1335443)) (node (lf 3959775267) (lf 1144046255673950320) (lf 3959775267) (lf 3959775267)) (node (lf 14698569923) (lf 138552693194836) (lf 14698569923) (lf 14698569923)) (node (lf 16175177957) (lf 1044959922616074328) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988683) (lf 3539327) (lf 114362497499206) (lf 11610988683)) (node (lf 1482805) (lf 8855401020266358947884) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 9371972926716181774420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599349) (lf 6789095451536813932558) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 981883680853491717) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1135024762163740718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087631) (lf 1022399588314824718) (lf 6376087631) (lf 6376087631)) (node (lf 114852565098911132447113276) (lf 7674584206371291693076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 9298185932829023305780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 1859616) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440943) (lf 8560172038198548529174) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171591) (lf 3539301) (lf 8560081975002093977638) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 963864884029014060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726246480931749908) (lf 131956697071716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523735087) (lf 7674485122781442850828) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 981879285827190828) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 9372062976718496792620) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885015) (lf 9371927891819419615318) (lf 16711885015) (lf 16711885015)) (node (lf 16980549813) (lf 1044913185855111182) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 1144013270459334708) (lf 14563877015) (lf 14563877015)) (node (lf 516143) (lf 1144046255204073518) (lf 516143) (lf 516143)) (node (lf 14899970264) (lf 1022413882368851988) (lf 14899970264) (lf 14899970264)) (node (lf 1148555360443547838) (lf 7305793440084505690132) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99517413499043) (lf 1026937272199315540) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 126456320278586) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 1130512369261789222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 1044919782924877850) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646727) (lf 3375473) (lf 11811651632) (lf 1646727)) (node (lf 34637770711055) (lf 9371756731943835041836) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002017000365523092) (lf 1035944469373550670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 6125057699778824273932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 1144008872412823596) (lf 3422724115) (lf 3422724115)) (node (lf 1396149973103820822) (lf 981886979388424238) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 104576584825608357357961290) (lf 9298194960918998990938) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1693419988130267224) (lf 1044913185855340558) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14832328845) (lf 1144016568860000314) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 126455917625396) (lf 13624713411) (lf 13624713411)) (node (lf 134706081112293) (lf 124804636573718) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293449) (lf 747680004065984534) (lf 3293449) (lf 3293449))) (node (node (lf 92370185240710) (lf 1080981567373705302) (lf 92370185240710) (lf 92370185240710)) (node (lf 44535523106831) (lf 8043744288718243676218) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 1022435875017654328) (lf 893003) (lf 893003)) (node (lf 3350935) (lf 999890383049900064) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 936857579513495584) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1135032459349426276) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 15301640270) (lf 6107619411) (lf 6107619411)) (node (lf 1859755) (lf 1022431477910601798) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 3391869) (lf 13288128572) (lf 13624254603)) (node (lf 1466419) (lf 1026915279751987244) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8043744303011894837332) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 81373390077966) (lf 2056439) (lf 2056439))) (node (node (lf 12147957909) (lf 136348502523950) (lf 12147957909) (lf 12147957909)) (node (lf 33539064422427) (lf 131948912164910) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810651) (lf 9298276037806919712880) (lf 1810651) (lf 1810651)) (node (lf 1007675) (lf 6124994653782087483412) (lf 1007675) (lf 1007675))) (node (node (lf 6375563287) (lf 15435874309) (lf 6375563287) (lf 6375563287)) (node (lf 1630279) (lf 8855401024664405458996) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 16845586458) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 7969822184643240591382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3490139) (lf 6789194542823244169252) (lf 106501)) (node (lf 11611234443) (lf 1135043454465704056) (lf 11611234443) (lf 11611234443)) (node (lf 51133264076883) (lf 126458199326806) (lf 51133264076883) (lf 51133264076883)) (node (lf 15906676909) (lf 14764761180) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154255887) (lf 810742494416699399) (lf 122059079008326) (lf 3154255887)) (node (lf 33538930286629) (lf 8412697176895033917484) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 9371981933915436531796) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 8117261024846317568014) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1080983764853276718) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604055) (lf 124804099473422) (lf 8523604055) (lf 8523604055)) (node (lf 139105000063196) (lf 7231871355800711905300) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 9298194940028278063156) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 1022418281489170468) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 114359276273686) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204807) (lf 3457383) (lf 101166210285606) (lf 204807)) (node (lf 97318390292621) (lf 1135001672419229740) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785989) (lf 131956831289446) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 1026915282100977708) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319140) (lf 98961281417262) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564368537) (lf 9298194958719975735382) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040562678857908) (lf 8560027918612425900046) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878684850667668) (lf 954865384510095418) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325179) (lf 102266661453876) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 1022431474555158548) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 118757188632596) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 1117009264746889300) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638077641) (lf 139650460008506) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 1044959919260631078) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277113) (lf 96767358402586) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646725) (lf 3482023) (lf 118759067680816) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 8855274919476792344620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106587159) (lf 981902372551442510) (lf 48934106587159) (lf 48934106587159)) (node (lf 8892402629997261095088) (lf 747674507984289804) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 102263641554990) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1135009369000722478) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 9298276025712291807322) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496542763149099064) (lf 104463134605326) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14765211796) (lf 14227767301) (lf 14765211796) (lf 14765211796)) (node (lf 14161633475) (lf 139650057355316) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644005) (lf 1022435872735952918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 882787994900365334) (lf 3260685) (lf 3260685))) (node (node (lf 126455045701766) (lf 1035947769988956250) (lf 126455045701766) (lf 126455045701766)) (node (lf 100949364644900102929465414) (lf 8855419042361449857082) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909387) (lf 15235219512) (lf 909387) (lf 909387)) (node (lf 3260741) (lf 96761050169376) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 13959299104) (lf 1597573)) (node (lf 15637815465) (lf 1080990363332509798) (lf 15637815465) (lf 15637815465)) (node (lf 6107586579) (lf 16912449614) (lf 6107586579) (lf 6107586579)) (node (lf 9224444023323630321834) (lf 15235334214) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 3506557) (lf 14764703804) (lf 11476885643)) (node (lf 417827) (lf 8043735273822407524396) (lf 417827) (lf 417827)) (node (lf 122609976631447) (lf 8486484175180238897236) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 7010438366023221690382) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 139647037456430) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178115550791936065562) (lf 981901273039798318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810645) (lf 124803965255692) (lf 1810645) (lf 1810645)) (node (lf 2056379) (lf 82473304375316) (lf 2056379) (lf 2056379))) (node (node (lf 4228046863) (lf 16107217008) (lf 4228046863) (lf 4228046863)) (node (lf 98530627489893313900199942) (lf 8486484157588052852788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 124806381305888) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 990874387568099350) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3277149) (lf 7674674287159932289060) (lf 1155205)) (node (lf 1417261) (lf 1144050653854679160) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 139652339056726) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584211047) (lf 16846143582) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174434898054) (lf 11543814188) (lf 122060286967896) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 9298140892434703007788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691760790363645214744) (lf 9298276022413756923988) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852564533) (lf 792711602964267022) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 1035926879402246196) (lf 2214797333) (lf 2214797333)) (node (lf 1423205656064065580) (lf 1117018059967332398) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 17114587351) (lf 1044959917650018318) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832075838) (lf 7969822183543728963604) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 8338730055520019054755) (lf 131950321729614) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 9372026952319524274228) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 1044959919126413348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 8560289131788860375062) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3260777) (lf 7231979452087373643814) (lf 598033)) (node (lf 792728653582860428) (lf 810742496161595436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134704738771141) (lf 136355548954736) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510992432) (lf 8191029985643268849676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 1080958477495304236) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296204436) (lf 1080962874132037678) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711884953) (lf 9372081014206750490710) (lf 16711884953) (lf 16711884953)) (node (lf 17114783975) (lf 91268994875406) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 1026922978682372154) (lf 14698111123) (lf 14698111123)) (node (lf 12752191664) (lf 8855274923874838855732) (lf 12752191664) (lf 12752191664)) (node (lf 1859779) (lf 15234924564) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 6789095455934860443670) (lf 3482023) (lf 3482023))) (node (node (lf 8412526037914533249156) (lf 1144030862041055239) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 1080966172667134010) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063144) (lf 1044959919931719728) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440955) (lf 104463939911706) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384601) (lf 3424627) (lf 12348522552) (lf 1384601)) (node (lf 62125695688749) (lf 11543363628) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 1035947767908483150) (lf 47834326425623) (lf 47834326425623)) (node (lf 958563) (lf 7674638245168773726220) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 9060335662) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 14362001454) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 9298194966416557129828) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641238713) (lf 8191246159524894654478) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214813719) (lf 14362001413) (lf 2214813719) (lf 2214813719)) (node (lf 55531042054213) (lf 1135006070466002996) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1130525562327777302) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 999881586956828694) (lf 3227925) (lf 3227925))) (node (node (lf 3825541159) (lf 1117012563281772634) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 8855464078357723643962) (lf 1712209) (lf 1712209)) (node (lf 614443) (lf 124808529051708) (lf 614443) (lf 614443)) (node (lf 3227975) (lf 972878680487821344) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1044957166320730144) (lf 1597575)) (node (lf 3959791659) (lf 1135033558861054054) (lf 3959791659) (lf 3959791659)) (node (lf 14295916691) (lf 125358553464916) (lf 14295916691) (lf 14295916691)) (node (lf 7584194605) (lf 13959454800) (lf 7584194605) (lf 7584194605))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 122058542137406) (lf 1206973497100812292)) (node (lf 12148170899) (lf 9298113870836938735660) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 9371927890719907987540) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 8191029986742780477454) (lf 1859763) (lf 1859763))) (node (node (lf 188435) (lf 12080021511) (lf 188435) (lf 188435)) (node (lf 1126004372998078634) (lf 1135023662652096558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909938767) (lf 1022431474018287628) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050675347548) (lf 972858889278324756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613844508694) (lf 16643981319) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 963880284776317062) (lf 9371927873127721943092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755045) (lf 124808529051680) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457325) (lf 7674701301061115166742) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3391845) (lf 936838887815741476) (lf 122887)) (node (lf 26941055082509) (lf 837764092583591980) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 136354072559706) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735143) (lf 5534662810227242549260) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 954857688062918700) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 9371972904725949218860) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384981) (lf 8486484176279750525014) (lf 14564384981) (lf 14564384981)) (node (lf 16712114389) (lf 936826793187606542) (lf 16712114389) (lf 16712114389))) (node (node (lf 5972959257) (lf 1116991672695062580) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 1135033558256893998) (lf 8523341883) (lf 8523341883)) (node (lf 14967087313) (lf 1022399588717477908) (lf 14967087313) (lf 14967087313)) (node (lf 140204310257855) (lf 936830091722719252) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88253503491431971867082756) (lf 138547525812302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 116560715481146) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 1022418281623388198) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522869) (lf 84666422132762) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1106053) (lf 3457387) (lf 120957419880486) (lf 1106053)) (node (lf 1062944631225090188) (lf 8412526040109193527340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 139654620758136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 76969840738316) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 1135001672419213317) (lf 14027202705) (lf 14027202705)) (node (lf 3825524759) (lf 12482723886) (lf 3825524759) (lf 3825524759)) (node (lf 51133398278219) (lf 9298185953719744233562) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 8191183109130111352846) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868939) (lf 1080966174076698682) (lf 120409073868939) (lf 120409073868939)) (node (lf 1507504) (lf 116560312827956) (lf 1507504) (lf 1507504)) (node (lf 57731139018789) (lf 1022407285433204758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 3154452519) (lf 1026938369496236039) (lf 3154452519) (lf 3154452519)) (node (lf 14698504331) (lf 8043735281518988918842) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052578913616040) (lf 16845766704) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195197) (lf 122056126218266) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1138699) (lf 3252619) (lf 8117540271112959230008) (lf 1138699)) (node (lf 11216124826914660876304) (lf 125355869110316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12617969311018801217558) (lf 1135032458745249870) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 811059) (lf 9395732492) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 117656804573230) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 16107044910) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 9298276031209849946212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531563521933496) (lf 8191327224318187470862) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214780943) (lf 14630469637) (lf 2214780943) (lf 2214780943)) (node (lf 125907571876035) (lf 8486457135990288580660) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 16845553686) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 6789140491931134230550) (lf 3408159) (lf 3408159))) (node (node (lf 7046766629) (lf 1035953267681312868) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226540187664) (lf 9150666026733141884986) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056429) (lf 1859644) (lf 2056429) (lf 2056429)) (node (lf 3211601) (lf 122052099407904) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155659) (lf 3391829) (lf 936856480001851424) (lf 155659)) (node (lf 11879653543) (lf 1117018059967332359) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 14227767374) (lf 1728595) (lf 1728595)) (node (lf 1958091) (lf 1044959921273897028) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 3187075) (lf 972885277557686332) (lf 9597722763)) (node (lf 16174686377) (lf 139649520484396) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 1144046255204073550) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 6124985643284297842702) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645284720644) (lf 131950321729582) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622809) (lf 117653516173358) (lf 16711622809) (lf 16711622809)) (node (lf 191323345494106) (lf 9298276032309361573990) (lf 191323345494106) (lf 191323345494106)) (node (lf 1024123) (lf 122055320911886) (lf 1024123) (lf 1024123))) (node (node (lf 6375858209) (lf 15301910628) (lf 6375858209) (lf 6375858209)) (node (lf 8412670170696942895236) (lf 8043744285419708792884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288167) (lf 1022421579353014298) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244321) (lf 792716001816215574) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3391835) (lf 7305658340891777351716) (lf 1597587)) (node (lf 3959775243) (lf 1144046255204073479) (lf 3959775243) (lf 3959775243)) (node (lf 14698569875) (lf 139652204838996) (lf 14698569875) (lf 14698569875)) (node (lf 16980517101) (lf 14496325720) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 94566925844524) (lf 8560262136579375169606) (lf 11611021453)) (node (lf 33538930286643) (lf 9150548925446248644652) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076770979996205891734) (lf 8855473099850629562452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 693632411967373326) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657945956486) (lf 981883683739484212) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504365) (lf 1144031961552699438) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523604059) (lf 1130485979371716622) (lf 8523604059) (lf 8523604059)) (node (lf 1139548161054703836) (lf 90169885884436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 9371972909123995729972) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 2056224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 107762206408726) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3359079) (lf 96768163708966) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 981879282806931500) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510599237843) (lf 136354743648356) (lf 121510599237843) (lf 121510599237843)) (node (lf 7449731119) (lf 8190993956846249820172) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 1026915279751708677) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 8855464093750886432854) (lf 14564384921) (lf 14564384921)) (node (lf 16443547861) (lf 9529720846) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393365) (lf 12483338298) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 1135043453861691438) (lf 8523341871) (lf 8523341871)) (node (lf 14899970256) (lf 1022418280415428628) (lf 14899970256) (lf 14899970256)) (node (lf 1148555359906676926) (lf 8560172037099036901396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125905692565667) (lf 1026937269984591879) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 131953878499386) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 1022431475763118118) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 10335027226) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1187973) (lf 3408241) (lf 107763951239216) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 102266124582956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834291348) (lf 1080980466318344270) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132506789224625) (lf 7231862344203410636812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570224147) (lf 98964972404782) (lf 5570224147) (lf 5570224147)) (node (lf 1396146674166186006) (lf 1026922976333217838) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 104576584825608357357961242) (lf 9150666044325327929434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693419988130267192) (lf 9529950222) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14832279693) (lf 1144016568994218042) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 131953475846196) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 855766399216762902) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 828744798566613014) (lf 3326217) (lf 3326217))) (node (node (lf 1035920284480454790) (lf 1135024762768031830) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232238784527) (lf 8855401027962940342330) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 1130525564609478712) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 1044926379994693664) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1044943972181000224) (lf 1138821)) (node (lf 12416524453) (lf 1135032459483644004) (lf 12416524453) (lf 12416524453)) (node (lf 5839151171) (lf 15435874382) (lf 5839151171) (lf 5839151171)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 3416479) (lf 999913472794427452) (lf 10403045515)) (node (lf 434227) (lf 1080958476085739564) (lf 434227) (lf 434227)) (node (lf 119311441649815) (lf 8855401042256591503444) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 675618011578810382) (lf 2023651) (lf 2023651))) (node (node (lf 14295441557) (lf 138547391594542) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550665770) (lf 136347495546926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 9372081028500401651824) (lf 14832853205) (lf 14832853205)) (node (lf 2072827) (lf 6789077440436839301140) (lf 2072827) (lf 2072827))) (node (node (lf 4228079631) (lf 15436128358) (lf 4228079631) (lf 4228079631)) (node (lf 56630151028807) (lf 9298122882434240004148) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 124805575901216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 8191183113528157863958) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3539291) (lf 8560081973902582349860) (lf 172037)) (node (lf 12550758563) (lf 1135043453861691399) (lf 12550758563) (lf 12550758563)) (node (lf 48933972369477) (lf 131955757547606) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980484269) (lf 15235514460) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301739535) (lf 837764097616855084) (lf 127556637229126) (lf 5301739535)) (node (lf 33538930286613) (lf 8486484153190006341676) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566549) (lf 8191048001141289992206) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 1026919677798285319) (lf 2214797335) (lf 2214797335)) (node (lf 1423171021246464044) (lf 1117012562409111598) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604047) (lf 1022408384407977998) (lf 8523604047) (lf 8523604047)) (node (lf 1139548161054703836) (lf 96766955749396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013838499) (lf 117656804573262) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 9371981916323250487348) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 124805576097828) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 118757322850326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335879) (lf 3506535) (lf 855775192826740774) (lf 335879)) (node (lf 97318390243469) (lf 1144008871808188460) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 136354877866086) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319124) (lf 954862082686615598) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762026697) (lf 9298239994716249522262) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114800375) (lf 90169483231246) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 963872583764852794) (lf 1269787) (lf 1269787)) (node (lf 17047216314) (lf 837768491972378676) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 1022435872601735188) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 122055723565076) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 1117009263874179079) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 954865381221711930) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 15235072038) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309881) (lf 101165404979226) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253521) (lf 3539313) (lf 120958090969136) (lf 1253521)) (node (lf 1450033) (lf 9150422824656682041388) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1080981565829988430) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 7010510422517748121612) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 1089582) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1144016568389681198) (lf 3825639449) (lf 3825639449)) (node (lf 122610379350219) (lf 9372063002007264231514) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775456473) (lf 7305793436785970806798) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14765211788) (lf 14228168788) (lf 14765211788) (lf 14765211788)) (node (lf 8338874188302428700867) (lf 981883680853704756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 990874388038123542) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 936831191234117654) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 1035947770123173978) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 9150566947541339553850) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909355) (lf 16845832248) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 936845484885409824) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 14496235552) (lf 1138823)) (node (lf 15637881001) (lf 1080990363466727526) (lf 15637881001) (lf 15637881001)) (node (lf 14430150867) (lf 17046683726) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 16845946950) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3539325) (lf 14898937916) (lf 13624369291)) (node (lf 417811) (lf 8412670155297269645356) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 8855419056655101018196) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 7305586271203111387150) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 1035944469373550638) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072797) (lf 1022408384273760268) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 747678904554356756) (lf 2072701) (lf 2072701))) (node (node (lf 6375530511) (lf 16107044871) (lf 6375530511) (lf 6375530511)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 124806918242336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 999881586957058070) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1220741) (lf 3318163) (lf 8560118002699601379364) (lf 1220741)) (node (lf 26941055131685) (lf 1144052852743716988) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 125358956118106) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523751535) (lf 15570108515) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174434898054) (lf 11543085063) (lf 127557845188696) (lf 79174434898054)) (node (lf 93091568025198314593337364) (lf 9371927868729675431980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048106303450790821912) (lf 9372062998708729348180) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852433461) (lf 828740400520101902) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 1080962875541815348) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1135032458745249838) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 9530269710) (lf 140202699612375) (lf 140202699612375)) (node (lf 1720444884831944766) (lf 8117396136133673811988) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1351717) (lf 136348368306254) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 9372062981116543303732) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 15235055652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 122055857782806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598041) (lf 3309929) (lf 7969849215037097885734) (lf 598041)) (node (lf 1062946280693907620) (lf 7822230229749414133804) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 138554572243056) (lf 119311307415701) (lf 119311307415701)) (node (lf 111225344864161882050265136) (lf 82472767504396) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940559) (lf 1080958476085460999) (lf 14026940559) (lf 14026940559)) (node (lf 3825623079) (lf 1116991671687872558) (lf 3825623079) (lf 3825623079)) (node (lf 9150562459341049888920) (lf 8486529214475047567450) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114783959) (lf 792711603769704462) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 1035930177802911802) (lf 12550627467) (lf 12550627467)) (node (lf 1556664) (lf 9297996781644673400884) (lf 1556664) (lf 1556664)) (node (lf 1859747) (lf 16845537300) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 693636810013884438) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 981902375437156438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107521091) (lf 1116994970222968890) (lf 6107521091) (lf 6107521091)) (node (lf 8855486620552901755048) (lf 11811971120) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 114359544709146) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646745) (lf 3473779) (lf 7969876246530466807864) (lf 1646745)) (node (lf 62125695688745) (lf 116559775957036) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 1080983764853276750) (lf 52232641372183) (lf 52232641372183)) (node (lf 958547) (lf 8191147079233580695564) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 116557158711342) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 14630469678) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 9371981942711529554020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641107641) (lf 8560181040999756775438) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813711) (lf 14362386518) (lf 2214813711) (lf 2214813711)) (node (lf 11953868501719538221060) (lf 1144013269854961716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8707908163813707907236) (lf 1044959918186889238) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 1044917583901622294) (lf 3277077) (lf 3277077))) (node (node (lf 7046766631) (lf 1117012562409111559) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434569) (lf 9150611983537613340730) (lf 62127843434569) (lf 62127843434569)) (node (lf 109412288176133264657432618) (lf 124809065988156) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440975) (lf 999900278654697504) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 14898937888) (lf 1204363)) (node (lf 3154468899) (lf 1135033558995271782) (lf 3154468899) (lf 3154468899)) (node (lf 14698602707) (lf 126458065109076) (lf 14698602707) (lf 14698602707)) (node (lf 8389501029) (lf 15235416144) (lf 8389501029) (lf 8389501029))) (node (node (lf 1206988890263601156) (lf 3441023) (lf 127556100358206) (lf 1206988890263601156)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8486529211176512684116) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 8559964868217642598414) (lf 1728691) (lf 1728691))) (node (node (lf 712727) (lf 12080701492) (lf 712727) (lf 712727)) (node (lf 1126004372998078618) (lf 1144030862041055278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451415) (lf 15234859020) (lf 69825364451415) (lf 69825364451415)) (node (lf 14020088513050675347516) (lf 999880487445200916) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613844508686) (lf 16644104312) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1035937878814244998) (lf 8486529193584326639668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 124809065988128) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522861) (lf 8191210135125922136086) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3424613) (lf 11006345252) (lf 188423)) (node (lf 33538393350157) (lf 11543101484) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995510293) (lf 138553095848026) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927759) (lf 639588115048153100) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 981879282806915077) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 9371981911925203976236) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043093) (lf 8855419057754612645974) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114357) (lf 972855590743441422) (lf 16712114357) (lf 16712114357))) (node (node (lf 5973155865) (lf 1135006070465789957) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 1144040757645852718) (lf 4228341807) (lf 4228341807)) (node (lf 14967054545) (lf 124804502126612) (lf 14967054545) (lf 14967054545)) (node (lf 140203773386943) (lf 972858889278554132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274378863047984037892) (lf 139647037456462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 117660227125306) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 124805710315558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 855768595756744730) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187975) (lf 3506539) (lf 122056931524646) (lf 1187975)) (node (lf 1062946280693858444) (lf 8855247897879028072492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8117540287063797563540) (lf 139654889193596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507191877809) (lf 936825693675978764) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248256140) (lf 1135001673023848492) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4228276263) (lf 102259816349742) (lf 4228276263) (lf 4228276263)) (node (lf 51133398278171) (lf 9371972930014716657754) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528306077785) (lf 101164599672846) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 981886983751221386) (lf 1080966172666970119) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 117659824472116) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1022408384944848918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 8559982887014198624278) (lf 3211529) (lf 3211529))) (node (node (lf 6912548903) (lf 1035945570965700694) (lf 6912548903) (lf 6912548903)) (node (lf 119860392116362) (lf 8855392020763685584954) (lf 119860392116362) (lf 119860392116362)) (node (lf 909421) (lf 124806918275128) (lf 909421) (lf 909421)) (node (lf 3244349) (lf 127553684439066) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1006739467) (lf 3375481) (lf 118759604551736) (lf 1006739467)) (node (lf 11879686313) (lf 126455380754476) (lf 11879686313) (lf 11879686313)) (node (lf 12617996333166656798742) (lf 1080990361923141710) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 679987) (lf 104463000387596) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 119855693643822) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 16643981358) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 9372063007504822370404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521802424) (lf 118756785979406) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228128791) (lf 14630821978) (lf 4228128791) (lf 4228128791)) (node (lf 125908377182403) (lf 8855392017465150701620) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 124804904779802) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490079) (lf 738672806287671318) (lf 3490079) (lf 3490079))) (node (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 1513271052884049936) (lf 9298239979323086733370) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1941707) (lf 2056252) (lf 1941707) (lf 1941707)) (node (lf 3244369) (lf 491552) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p34009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c61e586fa919b1a648f48955119a1c546ff82891261255634c91e90c22181438a866f189237fc49880db04b60bfc4aa8a6b16a5255619491ea92630bfc498910512a60ca4496493192aa0ca44984699a3d21a3434286fd0ba2173c34c48cd941a283c8e746999bfe233434c8327065247b455d48cd8e2a478c1ae46998d32184434291eb059e00dc4668a0f23dd2336195803723da23348f7d1cf06b947b6142835ca3d724c45d2892d065601ec8e78a5d014e096a8f4c6990d1a1c5434291e70b8e37fc18386ff1bde05241678d57055e2e945a9835d06560a1452e51e78d1a1a1437d814b0df929ae1968a6aa3cb201422151e392aa254c8e751e18f1a1d7a8efd0db0f811d8e3b1810310c61dda8eec3ad097644c602d9131103d476e3b0887d0ffd1e3e43e878ea3b32844509807aa3af035c03d51d5829601ea8e9c4c5094947462918c70a39f0a24143807a88cf431c35785e50e39117e22f868908cd47361b5836308b9472e385829302a2439c27387db8fb61f9c41751c98e221b543268742a38f1c3419e8736a27f1c3c89f431d863a1d0a408c8851021471641c87faa387052c10991c181ba01ea8dfc7e70fb546f63e291bb90da21328a2c70d067a45128dcc70d05260cec18751b7913244828dad0f9111546ce1c98e14a363056c866514f8a9e453a8d7c63d220546b6305869b09f946ae08f82eaa3530e4c2c050bf81aa02d2394c6270e5142f61e4807a86471c5485e8323217e0a7c150916ea34f44c402d50bd8e2a184c1178231217946963c387cb90fa1f2a8d1c0b11e0d1f3e41b87cea343103423d5197897a465a8cfc5890bb1466631b9198863b1a4c18e519d8c6e440a42ec85d0bed466e32587408e57142c395868909ed45b636b874097031c5434f829f054245b427f43258e2a14340ad84fb09f2184c34f8324911b1abc5c047538ea622323adc75b11161c7a8ccd18b220546168c28810a32f105c2525195895a1182412c89b1049464e2f69102a323191488147398e121ce20aec71504620574191518f8d861464395518d8c961d1a8c5c707113222743ad87531116209c27484e70bca19dc38e518981e204a2190c7150641461e176826f06a512a620d841d0055128e254869109451cd63228709068e1cd28c2c885113d460e384871d0fa64606384863d0e6945fe2a78584a2fb082c102857483cf154c2ab81e6a2f743248814859904a2164272867b0bed45e63ad88590bed20b641690c122051d5e3ab882ca2ef133403d51758e2a0c8a8b9c5230e1245cc38e888b0eb6226439951738a460f5432187090cee440c87a84e4a2e3223c413516f87ba45b61ed802aa1eb43d4413516b8c5e095a8b4c84b113d459e2aa8557005545962949102a2c71954446888f10cd458686188648f4318748ab86550f42226c432515f8c6e4486384873490b7154431691208fa744ec44c47ab8a9e17dc42d87530f46212444e826d0b0a0fac39d47558a9e1f4c3eb87530eaa1e8c424885d04da16141f485f68eb31d643d5515d8b06456e3d2884b910a212a8acc22104cd455e10d827504cd455644f9102a2a718242fc8256a2a31824302831ca29f0e4c2c2514d909a21b4409514b8e76452689a8266a28f17dc415886d10b94516149830ea28708841498316a2830514090513f8a261cba89ec8252277226c445513990da1e9a89bc70904420d04136873b226b1e9c43688a0824702ec05c801f00de048a899c0e9022944c64318762a25f0d8c1cf42d5807208140d581d485970b2c34582d4a25b012410381e4a2571dcc444878481df107c27c40ed81de03b4350512985320c72244c3bf0809120e24184890d41449e01b814700f544962c483c30931448e2a9858b0c29403e0d581d2a01b012c8915007840e081412b5005a00a0eac1d49006a00b40341d89004a013449480783a9201144961d783b52009448e1b4839ca2431c541158614a23f07cc1008fe68933012424c40098092082403d4001801200040fd81bca23b13d430a5113a22609ea88dc8890f5912660f480290741124e24c84930d41446602583c300f5445e8108651202944562a987110daa1a82889c7ad0f1b22243c65111840a01240d581e8a21f012410381ea8fe3221c3f8477d862e06843e9888f0ef944363ad888b0e49442e38387d10fb21d6c3ab888b105a139c27486770bca1c92884c70f0c561b0439451078e1e145c35c872aa20b0c14183807aa2071c241a4873aa2030f3403d50ffa1fa1c94445875b0fa221c418785f30d0143f62f085e70d020c3c87dc875110a1f5287cc89b0fa143de3848293062e437439a50f58ea622722eac5d509fd433638a90cca1e718bc12d50d58a9a1ad431090d4a1e30a6416950ef8aa215ca876c11302d91cce38486430e6543ae17f82cea1d30f1c37d50e782a20c5a872c11f0339438e35c90e18e1e1caa86fc6b10c460cb438f50dd913a436e44787d2a1b30a4418750d78e1e1ca286ac1bb0ac5434e38a831ca1a30f242ed50cf8e122094413875b0ea6222c44e871d0bbe1cca866c22b0641432e384864504361cd4864c5f7113a223c42d50c78e16102c28184e4a18b0d8c1de86bb0d7a0e1a189c70b02a20c4a861c89b11311cbe361872ea1831d5c45150bf89fa1a7c19150bd89fa175621284270055174e2e980790ba9) (ReplayFast.packedGroup 6 0x1f0c42682db11ce24b4499864504360d1c2a681e120aa4094737855d047a160c3d3d15b04cd0b6e02e806b0026079416d89030f4e27ea16dc62303760a3c358805d00d6004c0f280390e3e0d1c3de82b505b640aa3dec54d0e0e00dc01d87bb0f7a21b43f38841112e21ec2b187250d021404203843311ee1af4232484d8072244c4a18a11241628823e1c8a711c6233c3d3c34703c2413a38fc0392081161602e806b002601a40f291f7007200d49048707007618140338011001e0cdc1a680b30242483c2c2871f065a239c4998645043607843d38f7b1d9239940cb823f22951e9e10d8645047609048a58e53032e390238fc00f00ce017405980370072229c45588cf03c240ac1598e871e1a05f478b458580761814035801300ba00e401a920903ca47dc1a6920f066e1c1c2c28903125a23244fd821b051e078486f864511262244445886d110a226c3d387c3113209b490882ea8b0b00ec302806b002601740348039006a48240f291f7069a483c0088121066e1c1c30f86ad0b0a23ec47389330c8a0784811884d10da224c38f484d8436153401a803b0f4e21341338583047a157473848fb866e00e414781bb204623ec482864513921b4c7bf89de93931ab430f854d0e0e272490d889b10e22264340873b080e146c29691d293931ab42a687070d121af44e48705113621c444c86810e76102428d91d3a3a6277a47dc28f066e00e431e81e1242e1b4c47d8f7f823e3dfa90bc6ad0c3e153438392192436226c43888990d021cec203851b0a5a485a90dc54d10761ed42b082b50b320bb437e52198d5a153438386890d7a23dc382889b10e22264340873b0812146c90bd1d311f51c16356861f0a9a1c1c41d87b51116158c15d843f0e491616356861f066e47dc3838039114e22ac467864503c2408c38f828f0a9a224c448886d110a21343e185850b060b8c1c685990aba0ac438252158d5a187c909c7070e3d48460cb873aa41f0174035801303ca00e448989431422238c510920d865a482e0dd81e1204547de2a991f6a4130a141158258a40f1b3c3d55205823e22143e182e48f33153441d87990ac209142cc826f0cd5480e8198f7f05ba408a900c7bb0f3b21b43ce51ff8996117a8fec3d5218d47ee17682caa3f300dc01c86bf21e11c863838720a1b3088486c51f78b7e1b4434c51f584de099a8f9c1bb207d47862df91b78c9219aa89dc71f227646da3fcc86d0ff1476e28f910289e300dc01a8011001e05cc0b484f102bd1d6e3ad87d09a4f10f46934485890a1a828aec2a30d41446e386822106720c3a886c28504bd43ee01b80391c41409e01b803921e13d1e15a8f45908221b43dd4f2d83c240aa71dc83f110a1e6a710c2ff0595379e2c18dff061d378e304866e9bbb44e43eb4dcb910a101c71d4dc5a1f61a026bec64103c2457413549d98aba38e2466c1f11b99216602d89d901411eae32587428e0b00dc01d8f2d1e8a15fc7a343e9843618840dd83e88d3319242c846118da6131437d43e98c861c241a381e11d92409c1f487aa8c0b154435d85c70ae50fae1f580350072233434c86110c0a199c12c85bf0e261c4438286970e2a1a1442c4d7590da210242cc037007626a44c78947134622d44bf863d043a187c356832b1aea25a44b7852307aa140c88688588c0b0fac01b803b0d321a5c30286850cde268c1428d7d1aea25ba6bec6ad0e261c4438287151352251c45a897f11de0cac281840b06820a4c87f4d758996118a6b5c63d0b011d8643e876100b50ff61fe91db00b526be02d91e10379255641f888511211a360a1807a87d723341f589af0c0a19bc4aa868d0d0a0a248e7910509aa1bfa6b1c4d500f535868dd882a935f01140258d610df2358c6b589ae90e7223c43986809ad7388470b83e51a7526be34b804700961a3425389af1c5611cc70b4d63808e35f26b0c0471afa358416e8dee9ac301246e849599afa0b746e843eb919a255420183ea91fb2564194893487d71a3434283eb0dfe199c47e91048ec71d8c02d48fd9c56377434b868d008e0114024804b1afa34ec6e88e17094e098423988fc9a4f349c081881b0ee722243b947698ed2446c13e4d3194ca0ca45394d27876612ea4eccb530ebd207640e887d11eb1e1c0d143eb88061be433385d109aa14fc26291eb2232011c0228d3113b2358c6ba8d271ad609841f588f493b334c46b089d905ba379a4ecc47713b1358616e8de293b31c4c38889af13d6148c4ec4d31809201140238d311ac237146e591f188ee0fac4d751eb89aa47a6201807aa3cf148c5ba51e3910a1f0a8e8c6b52077221471dc8750d011ede44787b69c1721f440e4dffa3761f5a6dcc479229a16023fec7fd16a722243b44a0f941e147c8e84a0f998614a463d48cd8d32255434a868d0c0a1a1433586690dfa479c10980dd119a2d4c03d8009009616445078a1e919b23345a9c039007638ec6dc855d1c1529ae19583291155233606e86850d1a1bf410991e70e221a54302871500f6002400d804b0b220bfc1428351119a283c4ac8a23126a23440dd8329067a40ea507ce3b1ba215fc70b469992aa1a5434686050d0a47a434c85c70cd619a42b986fd0aea084c06e803b00f6006c466c21305fe0a140e8469992aa181434c88cd0426174433549558d1a181434285cf0cd2)) (q (ReplayFast.packedGroup 6 0x175638985d48bc7178c87e4885868a358a2b9c5510ae5220e2a78d7c8e571c4c395431d8e220c7243ec645226d21ee38690e690f30cf487b47fb8a9e1fea43bc709113121c638690d890db153c6b5486b8c524432431c6292411215631d91568247011c09148538672450a2afc54d0abd040601781008b03153c2c041bf806206fa0e0c031038106f601881bc86f300cc1bc437780660dda1bdc03306f5027e016809e813700b404d409d805a0272050c02d01410416017810483c701040f14107805e041a0e1c0310385040e0178102872f010c1cb439980860e621cac04307291cde38487368b07153c2c14807911e201a41ec88f10791d9e44d8766908f226c423480d913620323dfc89b0f7d1fb643187ec8f23218c3c8476d90c61db241cc86310a91ec643187b09003218c400474f90fa1d3a3fac87d10a51fae43e87ea8eeb21f43ba47e790fa1fd23e3c7e70f8d1e7e3f3879e8f031f9c3c0481590722052405c83910151dfe41c877e90bb21b442e485790da21aa41fc88511051ee644287b89013221440447ef910a20fa3f2c7e50fdd208e3f2882290071f944014837906e215a3f1c8370fc51ece41b87b28f2b20dc3ca4793906e1e4a3a6c8890e9920c644488308fd322243f447dd91121f723a5c8870e951a0643d868090c321e4340485f90ee1a023b3c8710d0117de43085f68ecb217c2fb405b8ece016a3afc76500b51d763af805a8ea31d7402d400d8ea200323a7c74f00191d363a6800ca24b2274413c88f104e13b2187c70d061d0c5e386831686231c3418843158e1a0c5238ec7070e391c9638387248e471c1c39144e98e1613a2276c70b09d9139638584e489cf1c2c27344eb8e1613aa2b0c54d0ac1158e2a68562a1bf011c8a050c58e22481a3d5c7110f5542fe02290be8d33154c34c43eb8e1e0faa860c71123191ca63878728a0ab1c448cd504f8e2245b2397c70f0e5d40ae387918ea04b15448be500f806e44ca7e0c04b225d3dfe115916a9ef7011c8c44f2d8c864592077c71301dd3cae38a91289e2f08148074f0d841644920f2c04903c907a602481e883db01240f643a180960e821d2c04b07490e7e025839e873b012c1ce43a380960e8a3a2c7110e891d0e38887428e8f1c443a347418e221d023a4c7110e9107ae02481ea83a700e40e944fb8e2613ea27cc71309f113fe38984fe89ef1c4c27b44fd8e2613f20dac55703690dbe2aa836e8177011405d45978aa6165a092c047024904a60238128824f011c09340b9808a02e205ac045016902a601a80a8822b00dc08a4121808e04822bac5510ae915e62a885788b2b154c2ca45938aa6164a2c8c5530b21163e2a9858e83a300e40e841d9807207620eac03903a9075e01c81d6870b00ec1c2438380760e0a1c4c03b07110e1e01d8386871700ec1c5431f8e2a0c7a764c70721bd15de2a885768af715442bd472d8e1e1cb2393c70f0e4d379e0228de692af1c1c4ab47d180721f42302c6250c093a1e38991ac83cf01240f34e7180764312189c32b02a2442c1894e6b847e08ec735474b8e9600321fecddd04d902ce1d583fc812702cc04880930c2939be7e58fe902ee3b52732c60d046208bc3508e538842108c0154d27827200cc6934e4182e605b404480a88ff718f42c1473b8e12190c1f7873b21821fea6f3c0d7012602d26b1c6450a5e02c4881913504d92846297852d18e1277e35d85c70df5272618d8614936718840dd824492af1c2c3848cf091f7012c25148998c821cea2b9c6bb21d215ca43ac6d30d7a12fc37f47038c8a18f459e47018e021a0c381484d8a9621062698d628fa3018c00d81d48f333f047b981891d811d6e35e84cf0df51c7e44d88992205017601b80391c4201722c2c8a7067222ba16dc54f0c82272205bc8cf114e22bc2a7864103c208846f3405d87d6268c16d803b0c0a213402e9207016e239c49689171286187c1f4c6ad0b0902de1f5805d240e268c16d884d0076181435880b70c460fa44818953142216161a0884087d30fac4d182db109a017405b81bb240e0fa4475891306861c7a1f4c3eb240e0fa419f834b12c90fa601c81bb208102de01a803913be0b6c2c2833f11f501764d183eb05b62134383803b0c0a0174009806b066e07948fb80b711ce24b448b89330c3e0884149830f03c219043aa8920816f0174035801307d6268c16d884d03ca47dc19b8707007618143ad8623016e240c4a989fb043643640f086410eaa26ca05bc9a307d60b6c426875b0c460a3c35883370e0e00dc01d854d037602dc475821d061e1f443ea889b110a222c38288750e4a23dc34085010d7a101c23240b787d6268c16d884d0eb606ec009800f0c461ac402e806b03ca47dc19b870700ce005401c806d0436255c86c87d111361e6432580b7073e263c4b483e91351255e0dd91f700723cb44ab49dfa21a229a4e4c1e10b0523ee01a8039221a22ba426c035007244345358917065a22ba420c6450f871c1c89d47bd806e00ec8ff475b866e161616d80350072443435887070076181445388af1192436430f875a85b747e402e806b002607948fb8039006a482401d86050b0a481c16d87bd065a239c4a18933068e078481282411cdd1ef601b8039114e238c45588cf068e078481282b31e550b6e02e806b0026079401a80390076) (ReplayFast.packedGroup 6 0x1c44280904f0dae18cc3018745066e256c3658417097a1a8425084a5053a048403784890a91256e38392bb0722102c6338b1917be0f540a892b287231c1c956895f12b62fec5ef8ae917aa07841ea9141016220ac414916d22721fe48dd92cf04da09ac1f982db052a0a5c111821b01a20e44100910d00194ad61a692e10e8d2d0638380b30a021b3c42782ff0e8a12b41a692b5098a4aa45a092b109c94ad6256850110ea4ac45a084e909ca05442068be6968320a44178811237e4a9c5a052af8c7a4b3c8aa524f8d76493a90cc6b10d5e2dfa7d0c6451675339e36892e2816702cc61d48078da64b8a059c0b30a021454608880718b12ff61d58398900f1ccc44e917122823082173c28f0d624b3a059c53d0a76140429a80b319d2333c642811f081a0f54272882923c62044240838d0726340c36a91c90c9a165c19b834d03b62ffc14982ea8167140438380b3197e047c1738bed06760a4c28a8c970d5e102444c832b06522ac45cb884f19ce12bc23d880f102e201c43987c70886153417280fd19b20bb4524c1cf0595213e36792e285cf047c63b834d2392338431f8393149245fc4278851102a1f1c240867f24b20b9a524c34d239233840f08b2c8167140428a92a9256213944158829105e1e7489c8781237e20448f192a90e0e14040598a4925762ff27cec11f1f3712bc23d4a498e0e1b3c9718a491682047c240838d1f0647243268597066e4ad27c1c293255d2d065f38b2302a2214a524c70725ca1ac496f40b390222024280834d252e4af41ab83592392084c137910f25d24b7c17f82991e564aec18f82190c0208ac117814f02c60a2c1698073017a06dc0e99219074643bc1b880b3068a2c645a08b23095e1102059ca490c46091c01692eb023e11ec7cd8f6b03423e747c18fa1027a0f940fb80b2a5d731bc95f8b22a5d31c1c14786b1259e40ec59d8c7f0be64b9e1a292be97fb4ab45fe8bdf17ce047c25791a0a5cb4ab45ea8be725ba2fea524ca49257e2a3a971c6bf05fe1bfa970c6091e554b7e5b98b8d17524b7608f839309014b6e0a08120a5b30a648ba482d82a2221c27385ef10594b5e0e7857490ef21dc96ad16905b54b4e0f082db237b46f417152d1865a1c92967c54f20754b3638a86d30d7e0bfc14c8e65059e058c8ba52cb85320c7a964c33b1801462e8c58736a58f0b6481d505b8c8e416a962c6cb0226118a961c26f257d4b0610e832b23714afe058864704d14ab60a8829325594af60948f7b01e60c7a95dc6a50d5e32ba95cc76711154ade14991aaa56b076c8d54d6b8e162c6459d86af0816153c6b552b390a61f6c27452b187aa3042957c28f16a94ab644384e70be62182875c6bf21d54aae309825aa55310342058c8ea54f047c8d052a587aa02c432383eea5470a4c18852a1828a049a94fc40d253b0884443529b841207aa94cc5f90c020c7294bc6830d1645443a152958d96044c230529388c2117c948c6c707094a3e25e928d882e1182945c6cb059d4a2611790d2a50f0a6416752858ee61d72941c1cf250318b42bd527f869a49ba93ec6e9107e1f5293dc22b21a549e614c86a0a4ef1a948675275913a1d4c38e52738c3e1ab438e5271812202ea937c22b1e5549b62059192a4d714342a2525d8da24972934c3670705499e36a864d0e81433e86784e50bca17b438e87d32205499635b903aa3271abc2818467219e139444e9192a4c70bfc37e5185a30a11ea930c59924bf0e342c7525d8b76493292dc22b02b645d292cc2ed06ad49362c785950bf2409492652578832117292ac7d32425494e0d781d0a4a3056c191524f8da216ec37d86fd095a0c1423c838d0b1e16542fc924d83ca06ac2ba524b85220ca4923524986c60e72923d213236a0c42922c0b11dbd490e32686d507820f3c2c752418c9a1b542cb858f041617722e2c4d30b8a1bea91fc41708b948f60ba8fa2a477059406f5239836648de10581e4a46b225438e523386ee1f9402d52318c561b04393522f87820f0c37d522d8d4e157a2e6c84710fd15ce2e68572a4570bb416648618eae2182914c0e90241489e3a98880a44b02c477a522381e248860a18120a43f085c2eb521d8d4e1674373521b845645d290cc2170bb5485e1ea840d1092213c8b891c5102a13b41f98189090148468b890c6a41f11e44088828a413023c05d5207839e0b328ffd13d0e4947e63118724a3d7080c0fa87fa88cf45c43a98466a3a71b1c87751cb811e02d28d6c6cf0e81466e2658700a31f228444f91bb102221b423c8599095a1c02421c6c10c56463a405c80b1085463e2888726a31b44f438e518981ae02e28b6c3d522da431a8bec7f9105545b641587f907dd45ae28684f6a2cb3b1c0bf8ea0a2af08340ec514b8d721bf28a1c2150bad4506205913b87aa139289bc28304fe01ea899c027024144be0788120a2531d7c886c7b304f943fe25184a10846048287ec531083e13da87bc221062d439e10a85da8fef1fdc4088478a1b3035405c505b843621726dcd05b0afe42a26bec363074135ae81d882909cd358e25786e48b0b1ad490d40b78b0a02da3aac6470ea902ce02180b290b300b442c489b8e12452a3bec70d0ef9226638390fe862708741894093808a024a447c54f1b71222620091ea910f0cec8e544678e0e119a3d0c2750f41))) (q (q (ReplayFast.packedGroup 6 0x1b8c2ae8edf058a3b3a2b8c9dd00823b549bf8edf0dc6273c49d843d05623bcc7678571070d162e0218ef900823b542c586830d7e39c435d94011de63b3c21e855d138d50260218ef900823b547868f0913ba05141e0812509ae03a435f8e710dee1aec7468ef31dbe0b54767892f8562157449749dd80823b540218ef91a7634e44ee8145091e0f04a02c125004e03d42c683a0892f125c24f86a093bb010476a80431df234ec69c89dd092e127c35080f5036626e40f48075024126e60218ef909363c1c69c8d3b093e03d477f80411daa1624a0292671e1226e437192211dbd28ce3b98100937328cc29789b893bb010476a80431df227742c68d391a7635f607a812893bb3bfc0208ed500863be46be8ef3281244447868ecf0af23c242ae89c713ba12bc503449980ee01d424c54099e1a50240a18700a813049478680250e02501e10481e8a80b16242c686faa01f0504807540383560742a00c1d505aa08442c85289853e4a2291bc597246e163a9ffc57b042243ba9d1c6a727454ff636793e6a7f7199432f861497031a7c5c045d58c2608bc11885d4a7f3103427653f7869a43029fac1210945464e205852323254fce142866a8e3f1c7c43f53f18c9216fc33453ef8c4e4bca92ad25522054fb69f6870109a61354339d1cf0ce319cc2fc8670a7db100c29f8401220a1c028d4c54f23514fae35c8728a7d31c7489e913aa7cf0d343a152358eae186c91a53e58286049a9f1c84711154f861a68b40970313fc1ee8b8091eb1d8447a53df8c5a096a9eec3f50b32194a9edc5a90dc94f661c98fa8a69b227c41f86e4845b08a4116934ca7af46fc4529120a7ab14c407753d3a7421b929e8c6e50b9a16029e7c29d01da0b4a9e6d1210bde0c3a218c7b9107e40ec15b84310dd14f2e373883f10d14f262dc86490cd14f1e325904e90bf217442f53c5a64e44829e1cd75105543a61c583c921d14f062998740a77f0f241c553bd851e1d9a9ddc3c907094ee633c86770d46478c40882e508f60bb425686fea76f087418753b58b324ece1378654a76306ac0f253af8c6e16a49c8d39122414eb610885d6a1cb0d24872522b9142227c6ba883f0ac21b9c0db922aa7334e6445053ab8a6212829d4c1cf0c5a095a41ec83d10cd4cee99d889ea74f16a42b093a5a7421b9a9d1c5a90abd2b5e35286b115ad4e8641e888082130a7408482cea73f043489b539d8832143c94a539b8b36157a9ccc8570ca94e5e358832924254e568b09102a72723bc478925115ed42ee2bf90baa5af18b496b5391a2c2194a9c7c6af0e394e3616d81e110a21f1c175538b8ba2017403d46ef8de61bbc350538982861bdc3789387824a03d607a80f30d414e1614f822f22e94e0e0e393818c5a15d29bfc14304120c2232dc6610cb618529bec2c302294d961e49364a6f718942ec53798a8219ba9bbc6c90af54dd61af8376a16f19343a447e586ee1dc63f287709b7336e485b537387860e8a9b8c6830d2211829b7c6f90bb5458e30d9162a6db17fc3098256a6d70bec1a95369842e0f3c37c85dc88ab112422a86a0a6cf46ec42f53658ace0e1299ec0d326794d8e2b78386a6c315bc1c2535f81ee1a829aec6ef0bba100c1c2801d21794d6e0d781d4a6b315bc2ee53578202001c04d5355891e04929a9c6f906114d463c9876ea69f038c081534d853a00aa9a5c08701a602d29a4c67d268f44849a2d0dd061d4d0e10681d4a2c7458c38e53418d96044c16782d3041e074a85ec03b21794cfe2b7838aa67b021c054533b907e1b9a99cc40d0812326a99bc5df22414cd637493338ece21fa998c29311314cbe06180c11fdd4cb606780c51d693c8e017803300623c8a995c6230d5e484a913d2270e4121b68c0916910d94ca611082689afb0ef46be5327907e227a992c1a703794c8e12781d281671434059532183c2221298fc22b26064c763459174a56b0e341f840b3a56a145c0598ce8a637062475d53198d8a0a6486b860122e94c5e14792ce863f0d3418f531588123e728fcc6af23f10c7e18f83210d2618243a153138eda1dda988c0cb07fe1ff404d530f81e20492986c28f05c94c2e10d92bea6130bb4983c11f05c94ad628b92b4a60b1d5c45191c6a60718bc86b489b8c8a226a980c3cf0bb94bfe0dd86b50ac14bf61a48736a5f70a3c81d52f98bea0c5a97bd0db10f521c61948870a56b136495a5299869a4a5c94c90d6a5eb0cd43f1800ca5e71b1486b52f1867e088443d52ef8bce1c92976c0c701414bae0a88314a5d3102c27352e58d9e4b7e26586faa5a3073c169528b82264a2a95dc3d50c8e0fca95ac0b318ad4ace0f091aa8bef1d642fb40b3816630ea903c6c9240d4ab638e87d30e6d497617f9219869e0d5a8a8c039006e0b2a059c5150165442e7329174816702cc9368c20900f13144034d6b8d9243ba5fdc6bb24b9257e2f884e492b71ac431192d0872302c478392091fb902ce62c80b312be45441c88bfb0dae256c19b874492b7499c280904f0c6614544ad43918a021b3c5a092670e820cdc31985151f061c1c90c839102a235ac1108853110e442c205832916fd0e465ef840b07214546059834d0e8f1d143a3869322a12d06367874492bf02cc5a0895ea21b188c38e495fa56a257c5fdc5150e0e140495d92a9255a2f1a4afd2b524ce) (ReplayFast.packedGroup 6 0x55c0a9916681270354049545d8d121a4437f545b8aaa154c34d868f094251661df839ea8af083c12a54558c4e44faa29c63b04d12c2e3268b0aa89f438435c86c516d14396a2790e4a8a30a64875544f8f022294881544d8b7e1c02a24c52d2891511e0e381b4870f15542a88386833f511c0cf539b8c324e6aa25c41f0a6e13daa24d2fd21ca511e3bf88a2a88b1a0c34982cea887186c9cb54418d4a4952a1fc22110f150f68d3881f097150ee06788f4a87318942ba535f81f24d7aa1bc07f017e0272a1ac0330762469aa19c3c100f550c637886f701d950be0788168a85b0204a0f425f87920e0a12ac2550c02097a9b0c3c926c1271e4e384b4a6a7052c9a9542b87860e7aa14c3bf0739509e0e8849703a950960a586f9079e135aa11c3c3073928ce51987f2a8430d8c1de8382a83f032c04e541d810202721cac3ab0729506e10b807aa833171c312866aa82f0f041ce54158f0a068aa09c0e90249504610b835ca81f106427c540d8022006403d540b801e005c03d42c5858a0af43504d5196a63542424c873109245fa15fc2bd03a9023608a82bf058e1a82045c08b011a1852a04c48b28054d8e1e493628ec700bc3b154058d864382a01c145261d50061bb87e90fe54d4606d808d0151027e04f935126494ece07182b102014ebe03a80770b12176a9acc3c926b11dee07181390876040e3bd8102a71303c486f537f83e2069c0e05357842e083c2ba5249877a4922880c0dd22014d561e68404a68700cc1d991a6a5af11cc6bb4dad9a8236b46ef82b31a8d48be3288d9c9a7f34fc09c8d9ea45318bc8cfc68721ad327e2d08c9e9c47032c0504e07855e04dc0804ba18aa62e8462a8ba38b36313a5d0c5a90b3a31325cfc5510aa62e7c5d185a1174138167028e070762386a466ce23119a36d2898c2b32649353e09e81351a9d3c3630685530aae401c0f44e71807200d412e47cda34e1b8c3e682f89a93020404d4bb18aa2155c9a14bab97622eaa6a0ce711a920ab46a04e71855e0ac46d74e2383fa07dc6d44db1806600c46d84e0587720ed470249af834e26ba6a6cd4d0eb9347606380cf1a39354e3b0875d0ed635463b993569a9b1dcc0834d439a8635426a5c2c31ae534be020803d1a5d35166a28dd503e637326a2c20103ee36ea2dbc3c10b6d350e2a98d531a9a35146a186511a960f8c2bf8c7e9c23038c6934ca98c324eba651cca30b3632a25d8c59b176135ce2a88557096d281e87c87b493bb010c01f8d68939f033489449b98d1e1a6c2a98555073e129a49dce39126338a43718dec925f17d427549238aa2155c10881d48deb382421e8e288b6f154c2aa8487074116361e2838485030a0410b866a8b1715442a9806500c6175a2b8c68f0d0e0f3449844bb8d1e1a1c91744b7841e075224fce111c4611cc6b9445b8aa2154c03b80750bad0b5641791bf062104169d98256809f05640aa802a809b1b2496b4003807e000c7504005a26212d2001cd3b1a72010c0208ef91daa01342c4858d000a000c37d86fd091e4e22001cd391a76010476a80431df201342c6800501ea000c0828efe80070b542ac800300823b549bf8edf1a7234ec0218ef9009a163400280f50b123c242be8051009e1b8c2db8839103e12dc25d812485ab000c0208ed526fe3b7c0218ef9009a162478482d51d9e116c77f86e312760ab4773445b80823b5469c8d3b00863be4026858d000a03d4082400580863be40208ed5009a1624784858d0006001469d8d390d161af4363937f05aa3b7c767845b1dfe115422c8ef3125e3a3224cc2d52806125e31690ee809b010476a80431df234ec69c804d03d200940d9849f092e1264092449f80863be40208ed5009a07a401281051dfe44447678003000a1af4363937f1dbe116c78483c30bb1116e36386bd140e1b8c779893b08b60ac47464105828a4d52026c0411daa444476780431df201e403a804d1dfe123c1d08027024901360208ed504123b7c1058f0900ea000c25686e30e0224ec15892291d19000e0218ef91a7234ec00280030d96127c07a812100823b5469c8d3b00863be400286cb0006125c0d9848f00ea26e40f4400380823b540218ef9000615c40a1814509323b7c77f85890dc63c22001c005054a10ac001804d0ae2044425d8e8d10361dcc08245718ae2001436580411daa010c77c8d3b1a72501225dc00508560134028814509763bfa25bc0050856010c77c804d00a211a424784b71dfd15c62b880431df20f041de8077000a1b2c2318417083a04922b8c11300090b261e084d6800b27740218ef90b16123c77f89cf05923a340028ef31ce20d8c78686c90ad615c4784400585923a340218ef90b16123c77f846913ba010476a843d233e248c002855905aa3b3c2ae82b11e123b7c37a937ea33f10f42348003009a014415281050ef71dec41184b48593273c0218ef90b16123c77f89dd00823b5480782c9058e1afc3648ecf1dbe3c347798a071e12082c8cf4a078dc615745034f0d86c60e1a4e7c0431df2162c247849b077e1522002c005009a014425a837b138f1fb440f458b8b1601dc093458ba8123bfc0218ef900823b547868f090b1604940a081431d1a3b7c38086e3139e10f49248ef28b1727740218ef9004e009407483a11d1a162c2b886c9070e3bcc21e89cf138e)) (q (ReplayFast.packedGroup 6 0x1b9421793a2aab701240258596970318d45c055598a06555a390c43111221c82273c14f09cd555e2929140aa5f102ca974431851e10c2aaac15b29891ff63fe83faaaa718d42d0858297a72d3c0268bd2aaa318b42bb554f8a1a056c9ea554d81c60402aa5c02f00661112aa4c5a10dcd551e0a89522902b18e432a47658a9e0f5428e8393102a1d928aec02700524572405c80b0ac553d62a694f4aa8b4ccca825543883e1a828bcc63f22f1481e36485fd009a073c80c920726ae0f2412a80a7224d358e3548d62aa0b1aa4a82554180ee01d42ee553f8faa13aca9ec5f12075539e2c894e70b2d54ee133915b0b0554e62cc804ca98f0a6ca6355378c9a1b542c8553581d60452a99cddd257d54c63868829105e40ec8df85f3062d10c63548430a42f0f1c1c14f378726485c8d44ee3814a05ba76ecee31dba3cdaa97c3d509d53b1680e8ec5032e3ddaa63c229298d54562a8862d0bfa5454a9454f1a9e2057aa96c039006a0952a95c15f01d605ca12fd37704be15d2a94c5fd04be0132a35c61918914b46013815ea0ef4d7c0af50198d924b427fec25502c20b2a7fbc6d90d313e5e06c80a89f1f058412e4f73a2e21e8a79ac16105860952798ceb91ed2065c7fe4ee39e6e10ec21f90769d833b047b9819720313ade75b946b1f2d3ade0c0817d1dc53a467488eb69dbb3cc421c8f349d6f3fdc7b381971d6d3a4676e8f8f030a3a4278fcf0b1e3e065c74255279cc238fc0cb8e50aa4b088c3a55523881614941ea84ec8b9b07842e64b818b4219522eac5d5170245d267ccd0d19f2167468155218b52341aa8fc7c105c954762a781e12911546e0db82b8a74f18649d355198c3216a49d1883d907a1952a8bd22102420434167551586ca1852a89c3650711544631d8654aa1f05cc06c8e40aa1b0724015550b86ca0e0aa84c05b10060feaa83c6bb0b762feca108578aa0b12bc37455038b3206dc2ba5501829204521cdc04b073600aaa7fc07909ad53f62cd8d0a90cb211c432507d828a049283cc5a119ed3cde83e8f37087a41e2a7dc40b09d50db61b68428a9f3321c675851d19a153de9ff85db21dd173631a85a10b06173437354f5a9de2202a79c63f0726485c8bf54f1804610a2a77c70b081621ca812d0250aea43442bd4815902a1202a76c57b27fe0742a75d1bb22fd53a68bc8864a9cf0f0c2ee54e5850a538e314866ea9c3088414981e129bf0b8c1339041a2721f1273fd041048239faa6ecd7510ae158411d8654a9b7166432a54d99dbe4f947504091a41202ec0489174a9af4f940938141059d53561498151081a371495154d38bde44828b7c61f0d5a158214ec69f053a45bc27f54d18a1a109ea66804f09f213ec21394cf87ba00aaa66c42507b613daa65c02b009648daa64c02906d648daa63c1c50369531614c921aa6db0b2c9b6825502c213f2a61d213236a46e22fbc3d50bee4afaa60c629297f08ac12b54bd8b524cee99d915e8f4f07843d3949ea977085c2ee53998c6e18648af85a9273152e6313862f153152de3678742a37b07848de94b58b3a0b6aa59c50d24a152c635a85a9292d067e322852f0162067c39c54af8e5a4384a56c5f90d061d0aa55c619184152a628585330e571cb42ff872aa7974f2c32a53a18c421ad42d4949727424bfaa53c5a9294b0d1ca4b932722bd47a620091e8a947186c358915f0b52228444f889d1aea20fc3a985610dce0ab490954a1a72e46d4438549f8b360b6a9dbc291064e4eda64fc5a9193d525e17886e6a9030854a4048498a9e21229c5c5cf2715442e38a910a8c1f183ca4b549d8c3649d2a4dc61b0f850dde1d98376813f07c404f408d828e0232786c5fb1e194d761e3935ca42f149490b52af8e124aba732c7151cc9439629690e4a69317a49a4482d8a4e20b23d0c63b0f4152661499498a46f193491b4059842a0162a3bc13728ed51ce1e29472a8af084ca2b53b3826e4eca898c1f122610a063148280a6df085c9b740b38a3602ca2e2c6d10b89119e2818466a8cf0f34a3342bf841e0afaa09c14128254d661089358a6a7085c9a9532583e24c929d1c61927454df60a3937ca35318fc8d453c98c4a4f22991c20d26454cbe062932ea65b034499653b18a5e1cca941c20703d1214e3868852840b08149d84003807a000a85bc6d5216d17f6364928287d717f41f54fc1877a3f0278bc0391e2d4f5e19e93d72289526610e833d061d48de36a9236a92f4d7c04b815e9dbb05f40c08edca4eb49d48905465853a519289ad135257d040e09c8102a54b149495254958d9e4152a49d4210b1d0c761a6831ca68f177c2f39346a92302c4323834b0a5e1ce445091390ff209b42fa83f2a3ab084c8ea548f841a0742a46c3cd0cce522e10a85dca91321cc3e082e2a90f1b1c2bc54858796135aa41c3bf074552068e785daa8ff1b642ca4d6b83a235ac0e9547d834e06fa3b8c6bb0ae9016633182510515014e02c805301421dc41bc547b81ae472a99fc3c9267d51e606a91caa8ef0ac408354758c9e1012920d2410ba551ce01d80db00f651c600e8384a8df036c0545101842a4402a36c097012a1852a35c1851d2551a606e82150cce0a2aa33c66721cd519614d802aa8c700a40e951df85260bac8ef830e938f0ec421c8377938e0ddaa30c6d70f5549e638a9278a8bf) (q (ReplayFast.packedGroup 6 0x23044618a470dd247a43228221096212cc84c94df019e077447a5663867a21fc86191210bde1efab30c54f26ce0b6ab23c33d05261cc408f96132432205c1769646ab1316648f486708f7f0cf4149888110fe436c86187bf062e56248e3565f987e1aa419e861b2cbe166419e82932bde59840268c36acc30cf4149960314f5597e8af88a110ae18dc99d86552cbb0bb4b2dc26f06b9591666196451735594eb299659ac4a2d82b29c2930d522e6c1789658884b0cf4b12965287b718dc53c8c2b2a52013421283db0b32437432a821904de4ea2a1fc645287d57061a495c0acb318dc1a4915f2676228444f85990b4244e43fc91e319ca0b8c0ed8c7b28fe14bc1c68b3101620fcc1f885f50ca24afab2bc61b0e3a224441f86e7230e458ab2ac10d02994c2e13a930aa7bf08ac9ef5653ab822e32b28c149059d593e058852f1dd54c36178930caa1b1b24a8651b985e21c3421885e70bc256cc8dc564da68e1f0a93ac40b24e9592e44585ef21f245123d0c5a103c21e82b24c2212369591e3e382e4848f086c13a8246aa07525ca8182b8ac8b0bc4a8256438fa649caaf1c6492bc616e436c912d0d315906257963f8a424a9aad3c6a92b4d49161789244aae305d47f4432382b655c4191963f02de005c02f94c5015158fe0ad957102da0c8cb0ec0192c3954fe0ad957102de0c8c02f80a8925f0a4c38581512bea54fc497563d81e604a2b1dc6290cd546d68da830ea5830cac96091b5a36a1c92b1cc6492bc558deafa9546ac6b061469b55f78a4257e293ac50324e9561e0e79586a4eb57dc2f085e924e958ce28896318c5e1cb2b17c1db05c558b634485ff09f94d261939348ab83584c29688112b8158ae1c685990b294db6ac3936c88631c1c35482f106524e5ca6188910be610c2aaec61b0e0e1aa438e92b9112622446ba883f2ab958a62d494dcac4f1ee415a562586524d223e7c6c90f9d588e1cd8596ac43144492854898a9e07841a29488ac3f186c38e561d80c20452973c21b04ea4b9ab0dc213224d5866037828aa573153495c9272a9830a14a6047cf895e1aa43e755ffa1de508492655e58d5257fa9e6d5e522bd4d26178833d05261c349e693490861437619e829309ee13f428d814f21ba1cdaaf7d5ef22bd585e28895ec8503083c8a98280ac2b07843ea91e305c5584e296931492bf2244445903b104a257ab08c54f2c2153aea758812a5df436c3a992ef061d58462d0958c9bff214c6ff82daac1f0cb43e1560d84364c82af1c6252bc5582e31b949cac1317a439c492f925e0c5ab03c21d10f5581628d95f8aabb1aa42d4955ca7a710cc9e95603843a0cac99591b5061d4f4e2d493d327455806795860125e5437686e8316abff149cafc515ba2b609b2afec20b03d557ee0f09552abf30cec149870d08160544afa84ed1b8b17d42f88dc510f557de3838873207622744489336abeb0cec14981512a6143d687a91daab5b1c2c881889f2b5a2272ac6c6a908125632af9c5530ba638e271dce3b13651f3e3b3880510fe1f3a7a2c1bb25fe3d1415d4a07852208740dd8315140e0aea8f2c6a9081212bc3b391e4855316a430c86a9055157c613a93988553228444f95ef1aea20fc2b082a90dcd139681d882909c957be2d4854d0e121aa4450889f1aea20fcaae903aabdb189c39655eba1f220eaaf4c1510e1a4bc4a9887d52a7a13b2af3c3f52549579644e90db276d578e2dc866a8e0b06ec38255e1905655861ea9560abbf0a141ac55dd881620b2aedc60904b5576631290eea66f4cdc38e54cfa99a533c27b415982b20f7427f55d78c52096a8bcc54f22f149de2939276abab188c9565261895e1024408883f08f249846b155d3907e1aa42d092cf085a1b92774c0b11dd14cae195932aaba30a4495c9396ab9f186442e52eba1f24baaae6c16d02e602240af55cb867e5282ae4d34b02d1571e34385511e2e0b32ae2d05b1055570e0d786a0ab83227c39b55bfa896181cac94e718c260f6c1ee8e71005556f629b93c6ab771b5c350550dab165432adcc41f0a6e13faadbc61309f956d601c803705a556ce21887d4ab631a4c3a454938c92524a885c6d92215524e2dc949321dd56be2919140ab5b40ecad5d17112bd55de38690db2aed56a63229120a93718dca4d55a78b524e8c21c86e4ab4b43d489d55a3a2d245fa9e6c7d5113e4f329a4c5f326915686281871ca60b4c14aa3559f9dce06147ff559d8a4e49b2210c4a5094610841cf559b82b64b2aaccc6d70a6e1d12acbd0171dfe05f47d755958a36499aac9c537209d55deabb88729dfb02c42958efc9ee73dcc95f5591829e05b2ac7c64d0b1d56369998d6287170f1c1c5558b807600e42bd550daa1a097a250c6d7094156260c682e4ab0f09540b382caab0b0e4c4244f9b88123e6aac1c15b02dd560637284390abd1f3e6b187cf088155fe137825aaafb16e4026513da27a49caabdc50318810a7614e860b0d41226614986af11310a7614d829caaf31abc3838409259d55de2f9867d061d22662048898aaeb01dc20255738a3a47f2ab8c035006e05aaab7c50325d153ee28194faaadb1aeca76556b87721d82ab4c5690c611f3e2cc837121dd1dbe3e7876eaacf2af42cd8abeaacb1b442c7426b808200f41355563885a1ba2ab0c64710b9557e9ea8c30aabb) (ReplayFast.packedGroup 6 0xbf4ac44a118f7e0d8462b8a97142148163638113021e4d5c1844a97a5ee0d84398830b152e227486d88c305264bc45264a97867a4812508ca9706c20cf41498a11240a227c8f19309156a0a14b1c835d19ca0bb417181e116614c261b0833d0e620a4c185921905da0b9498488c32cfd4c26298966294230d8419e82930e1a284444f91e3107e4c2466e8ab50a9a1a9c142903b06ba0bb417182e5243a1ba437381db19ca11b42cc8ff719854c2619e873105260c2c90c82ed05ca230c1b0830b15761a9c08f94d3155148164de9120952f08741b0833d05261454508889d21b64edc18b814f152705b40898b6a9423471c28d966314211efe5498c2115261efc54b930906c2581c352964d065257bc44f883f14ee0a149025607867a1cc4149830b153a57bc142889f2c72478c655960705c60bb41aa560783c22c72984c7bf25ef0cf4149821d2bde4bdc44e4a93abca1efe54b836106160f6c6108361184a1a94b268a810f7e2a4c194889f050a20fc902c35d05da1b9c2cc804d16b92a4e3df889f23c60cf4398829306162a54a69921926122a4a54bca97240a0d8460e86a70a9a0a4c3868c252bde227c44e903b0ea649cc26f943f15e557be29391c6a40b579454bd5ef152e1a9c2a6836106160f6c19e873105261c3490287bf113e22748f1883f20761d4c93985051066382c90c82ed05ca1ba4373813308da0eec25a47bf8e620c2cab1833d2242471c9d885ef0a361efc37484ad0a8a1434631520586c20cf4149830b153a32c464d828529a60d74b3d8c9105da481444f4a9786c20c2c1ed95ef0e6232844618a96abdf0d845408c252bca2a045c9c36106160f6c6124a81865659321b0c33d05261c345c98a8122be228444f8d7506c21b0c28c913f246218bc6e58a7d22be227486d96069b9720fc6e543778526581a1b0d109067a2a048af889f107e22846ba8b9305261c34af78c1d0a9a1a9ca5e93a327b640ec17a8361081a0ddaac3c6a7067a457c44e90db114218dc30e9628950340ac8848a80a73f01340e785fd0b320f2437382ed05964e7cac354b98e1a1914110885c95030cf4b488a812d1e589ca5c93498a2e1cb2540c51721c257b439686c50c5e2d9c9a48a80ad23145caf68c44ad1f145caf68b7f2d131b1487056278d4e0a4c17881bb276e0c9cb1387d4abdf57945c94dcb8a9a1a9c6e5968897275a3caf7833d2d2244245c956918d4e4e64b2e94bc9727145c39690e10c5e1b1455693cd17255a3eaf7969120565a3ab48d5ef0a2e57b439690e10c5e1b145589349172d5a3e64b968d8a2e57b2b45c6ab292d58a6b149498ad134e8c9ed8371095a11729edc6a727b557be19e82930e1a40ac28591090e5657b439690e10a3614c42ff862f0d121a8c36291c721ba227c2f9821d107e40ecaf78a992d122a5aaf7c409154a57bc5515689a962295ab43c3c708c95a1603d8309014e073c12a5683829e43b2ad2d6250a465692b40c293062e214c10e8a4cacff047c554567d823e330ab31c5152cc559ee9d88c6aacf30dc4232567785fa4862b3ac2fd23d14bce31792f2ace31cc4185834e8e57142c39541bf834e06fab37c515082e12f494a48a5a37e22943ec8757081a147c39c85ed09d9129625286d91f8158268df88a50faa103428f96092075598e25e8544a54f2e3c9538b9aac9b1a942595195a2be44843218a8e837f1e543c981e3243a06fa505c0fd232924fe018893f0ac60134505564b97362ad49e68ce8ac4b190c2918738a68f190c2948738a137539433585c323d126f6322966289670a4c19e93472426592cb2644258a1a596490c43db896626f4b38833d2c4a1cc436e842b0a1a0f6cb3a84252cde0d74b2c851b238e227c41f909aaceb143439886a90c6e186c8af88a1113e215c41f909b04de19641fa854b095a1ba4ab1c2ed2431426e1ae82ed2a0a2d7a1edc50d0e621aa436e842b07b6486417682fd05f6596428d84f1238e227c41f95050dd212b42a5897b23d10f6e286833d05261c2435486dd08560f6cb3a82ed2cb20d4428d8e012136471c44f883f2ac640eab3ac731243159ce034810d2a1d0f6e21586dd0a1a0d7417696590a36471c450889f10ae20fca828293067a580c2158c2f0c3657bc1ed56718d52534e298833d05261cc428693d50a8a48640a784ad05da1ba4440887f21b6430ca695647acd60d724dec9bd2c8d59be14382850a1a4864b32c30900d2051ca875647ac8e30cab2cd669029615124dec33d09665964b278285050e0a24398834f1379593e298850d2c9e5992b36c5ff0c0e19aab35c07100de0c22b34c545290a151ab33c24b04a218524dec3570a62107c28681590a8a02ec7cb84c302e626f4893564f81ba151a4dec9112c9e26f2b32c5310a1a15142a384c30809598e3218b10acbf0b0c0b956598e62594e1a78358a9a7534c18b5589ab121b9a1aac34f06a912ce2598bc0a13344b41ae44b38966596484c54df81d6540284cc33d05261c243548b9b05e242646618409095e537c6748b310c8a283c39c889f23c6204441f92cf05c611e43758ce503b60e342cc96458c92164aa6fd15f264e591284ccb9b2ca633a49a48ab5118b1cc4461c34f2bbd22fe9d88c7a8967597c61f8c3b05260cf4b0187310d5248641a782ed05fa0bec80183592bbe598c13788c5117e))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c37485b30b6204cc0f184b510461e5a186d15f114235d419a87df1c161d3c1ee80330b3224fa006c36505260cf423f915f113a436c18b85e704320f6c3a988a110ae18dc9cb800d151e0c32006c0e70e1a0a4c19e847f22be227c44e90db062e17cc352903b081a104c20a960b09b6179c3a9939706ca089411385f5043250fc1ed88a110ae35d431b800d00664e8c2088a5f12311046495966f13b50036149833d22be227c8f183671142215c3fc8637118a00343a687950fe6206c1ee85b30b6216840f1839905c60bd43ae841109be2dc4b378c2a89bf297c5ad436585260cf423f915f113a436c18b821d044a089c2fa85f30bce50fc1ed80e70ea6227c38683650d4a582c9cb903b09b61054209840d09be294cb378a7889bf457c44f91e306ce22843fc8637117200343a6874b0f2a1fcc40d83dd0b6616c42d081e307320b8c17a8a890ea210461fc83ec87bb457c44f883f1142215c31b86530dca4cec1db82f509690d96149833d22be227486d8317043a17d48b88361153a0d9433b86ab09da298c28f966f15510d96149833d22be227486d8317043a0d8446e8225044e17cc188943f113e478c1b3883f0e1a40ec20a841306ca003417894970f2a552417185b303c50f6eaf280e686cb23741b24367808200fc175436591c24bd2186c0e7067a11fc8af889f05261c3418686a524ea582c1b284df2076153460e4365867a457c44e90db113e20fc4508d7505261c3418b85f32076104c2068c1d297a32a49d193db05ea271a186c0e708fe054419e915f113a436c14983170be6234c35494ee81cf0cf423f915f113a1d4c45091390c6e0d8439886dd0e1a0c2c1ed83650a2a039c352949b0c364e5c1b383dd0c5a10440a7830d02da044c087810b240a2d8420c84fd02420f4c42e8acb069e0d4c6b38de104de0b74133441186ca0f7423f836106160f6c07383670c360cf48af889d0ea64e5c86d88a110ae18dc149943f062e086452f8aca881f1b1c2328461070245da1eec47f06c20c2c1ed836501ce186c19e915f113a1d4c9cb8515081e053c0b6811307b9103e23f836106160f6c1b280e706ce186c19e915f113a1d4c9cb86a50a2a436c44f883f05261c3418b85f32076101c1ee86cb02264a540b6817326ae12b426484cd006a029c00e86e9226e01ec17681cb1ff90f765b1891d10690d9e30d833d22be22743a9939715021a9428a836707ba053c0b6811314a50f763638515067a457c44e90db113e20fc149870d062e17cc81d840714a6044c94a816d02e61194256803501120dfc37480a905da017ca3282ce86cf186c19e915f113a1d4c9cb8a810d4a145444f91e3114235d4149870d06ce1b2cb3781131b962a8c0b688c7119646ac0a7833d22be227486d889f107e0a4c386943f062e17cc11382252076101c94a84ad0822103c37486e5001a0bcc2d0879503c50d9e52e88ad1069039e1b28515067a11fc8af889f107e1ee41b0829306ce0f74363862d01ce053c0b680fd0aea0bc435595028aeb145454940e788fe0d941b383dd0c5a1b1c1b0830b07b60cf48af889d21b6227c41f91e30f72228442b863705261c3418b82190bce17cc46b82f10d56525c97d82e50dd216642d8846d01ce15d4081951a91af297c5b543dd8a2a0cf48af889f107e478c1b0829307ba053c0b6811316d60bc4a5882e519ba4f5408f8cc887bb145419e915f114235d444f836105261c34a1f83dd16d61b2c6e58b3687bb0cf48af943f113e20fca588b3686cf14543278361067a1cc436e830b06ce235c0a7816f02da044cb25841909fa17fc1ee92051f2e0d5246bc33d22be227486d968086cf0cf48af88a11aea227c31b8367043a4f34ac388792d062e921b3c83f05261c3455d94b11b961b2c531436586c20c2c1ed833d08fe457c44e875317261a94a4d861b2c164e5c28088d7142246541868c1b16ba17f4a94836506ce43728cac33d22be227486d88a110ae18dc149831704322a3e5ae8a5f809a4ed49d44a11972611fc19e836106160f6c60e89711069235e5c98a8106c20c2c1ed8a76906b1a94b05915f113e20fc4508d75273252f465493a327b6034417a82f3268620d428248d386c250fc58e48c5867a457c44f883f114235d4149870d0a9a1a9c9cc94bd19524e8c9ed903b01a20bd417983b3081a00123dfc4610aea03f4a8d447f918a2844b2683290d4a1efc19e82930e1a145423f88d316ce59bc089816d185e053c97c48d38a2a1cc418588d3022605b40a7943f0a2a044c0b980a7006a2cb4484939d099213341a7913726d601ea469d64d06522d9a23fc7bf1422231428a964d06522a04352833d05261c3452f966f02262a940b6814f08fe4be4558447f8a2a044c0b6814f2cde2a9446988d7273a2a3c8ca84ad0a52227c451811f2892478c408883f0efe0b940d0847f0dca0bd417980c1075e23d2738c25704b607140158e71011213f29abc46108ca13241c248c594221efc46286a52c9a0ca454093572ce2577a9abc515067a0a4c3868a532cde044c0b6814f287e291497cc40d0a3e5824a9892f7a5f213b2462ca110f7e59341948a810616231497b53098c862c2297bc6dd0a2a1cc418592f7069e48641ac82872cca044c9ce82fd02da05cc264814f006a473ca1f88a8a5ef296c52381132b2250fa54bc2ed05f6) (ReplayFast.packedGroup 6 0x203c44086e905e22eccb088bad0c9a1b5493393c10a364a9a3e7ce2d1c4e143429d9267104623123bcc74d06161c3414981590c5613c4354903b10e61d9cac691e50faa1f044408805005e03f4374844105da0bd417983b506ba0d5c165833706ce1de428687cf0a76499c41188c68f9f083480b88f5017a031c145824f1d051de60b9816d049e053cb40474d86161c3414981590c5613c407786a90e9a2e3c17886e9110221cc2a78e2d0f9e389a3a6c0ef06161c3414981590c5613c466786a90e9a1de42a78e2d0f9f333429d92668ef31aa443987671102201437486e508860bb42cc85a101fa3334165864d0daa08142c844f18d524d2428b85f90c5e38b487088730ece1a0c44088050e821ba422184f105da03f4a87835c8c57056407786a9052612b4257874d0c561aa438693490a2e52a431794af1c5a0cdc81d87d514f208749db831702a22e1a3a6c5750c571d34286862a8e9b1514299862b867624bc6614159801a03bc31581590c9e1aa4149870d0e9a4ae43f988b90f9e17cc2a785e10e3a22444458809107e43e422184410dd21b941da82f30b6a20dc17a87790202038c4ed47cf801a03bc3a686a90e1a0a4c95c87f3186a1c5c81d88910e3a312c47086170f9d1fce077800d095e30d23a6c159001a5a3462f41598e9a03bc354800d05260c2c0ac87f3112227bc2048cd10c365574960843119962aac5c8804d164e0d3c2cc863b2cad27be28686a905261c34716903a93db010c01f847c82b303bc00681590c57102461a41598e9a1434077800d052630d43158d0f02b2340471684af0d520034149870d207621cc3b391e50faa220440280fd2a0a11041788371177217f4563816d043a053c4edc33b062d18ae286862a906b0a4c19d8175062d1d3600680ef138e1aa4149870d0e9a4ae43f98891107e40ec2f08835198a337c2578d63117216645ce804d25822ada4e3c40b081233123a6c74d0d520034678840b10451d3600685170c5758c484a874d064e2a1a23fc62b2b1503be23f80ef0ea3564c303850d2895089662b85a9189103be077847f13b614043a886a9001a14c42a284ad0986131c1128b6d04bf0ca48dc4225801a0c2c51b8a39138e44dcb2940ef88fe276c077800d05261c3418585012cee1aa421586dd0a6243f411285450a8e4864a898de7095a130c20182ed05f61ba48ec88810a9a21cc219900b2146061477942258c4a1b2420f85310a1a08942a3921909ee53349a8965f04bd276e23f841f0a6214342a3901b09ee42e46f381851e05271e0068bb9158e0bc419d927d276d0df631192c0844b54a400e86250d92562c14295290bfa01340e7837d0b9608949b6493f8b7215da470c00d18be22e45b6475181de585c23f4159aaba317a077c33b08fe143487e85ff0a6203bc0a7934911c20554a66841f02b21aa400682930ea224fc30d924706522db249fc47f0a1a43f42ff9349001a317a495c06f08091d4630386130bfe11fc20f871308560034149870d18be580c49f89c7182e26b44d48c4b150e18e4738875104de24aa4e3c6a9001a0a4caae87f31672222c87c8852927f5454472950c91c3003462c48d78c6a194a27ec33915b511fe27e84df08fd234e0f0915b296911fe27e847f0dae0a4c38688d70a02234c29a92670e82151c31983f51876186c4708c38925710e4a8c48d389fa11fc46947a98c9a1644ac781db071a09b41f891c50f511d4635493d30ea123862d095d310d2194a469c6d70a6a1d148279267066e17e4319934911a5237693993e32969235e27e847f0dae1aa4149853524ce413c3a285f90c1218cc19b934911a6580c61d861b2aba1c7444988912376215c41f88d70b4257eca4b8b29148e297c56948d78c362abc66b843114be2e52469cce919ca31ec59880b12bf608840f0915a91971d6413648c78d520a4c38688c52572580c9988329118e186c38e8891107e40ec9678e2d155e27b44f78b95273e335a463c2930e1a2cb46708cd915622e5ca9c9660918b0a4c3868ce919ca2314598447f88161aa423f88ad8a06208a23fc6d7115a140429a87410a8e17e48c4934908fe368cb1a8e3288ff102c35482930e1a40ec3ea847f25e22c42462c5a12cc122e61788329244e1ba227ec4fd1172003462048b9801a22b42818c5e915b102c41ac6a910470cec497481b8526446a3f9c71d0c3631623cbc47f19151e565da8ba70ea3153499993da89fb0cec28b86a905261d44b188795081655dc44096050d5200343a682f109f91d4628b86a92c621e54b0287508f2b48c40068cdf156e589c87086c517391d4628b92310d520034149874d05e20c9c27e94f515791d365b685758a2e5a2227ec5170dd212b42a244df8a6a4f1a24bc221061d11fe20596368823152436b84a3077e10821eec3bb00090f6e0898a4886cb0d8c1c24361a1b645c497b43358d8e125a188c6370ca50c3630f8a7c844f220443f875321864cda112c2fd2d09039e0268c1c801b039c0a8800c83c71454876400d81ce0cf423f915f113a436c8b888a110ae18dc1b08293062e08642f385f506ca00340f186770d4e1aac276852318fa297c8f341e3801a0d94149833d08fe457c44e90db062e087411282270be6179c188943f07b6039c44f91e306ce20fc1b0870d20761054209840d061a0bc4a4b954905ca)) (q (ReplayFast.packedGroup 6 0x109466a8cc919761b243518cf70c8a0d2c9378ab9224222743a9910d2b36140c66b4cd581de1b246548bc2999b0d34acd4749869a3cac304874889ff1a2c344815b22ea184c27f4ccb8c964f022f0c6890d0614cc2f093c0884b1b242124cc98d922be2662c61b2aa64f8c38e4cbb8d921b146244caf8c86148c8814ca9869a4a5a273d17109cd328e450889f1aea20fcad34bb38c3216a45d94425884a2f0a64fc0ef17f131f63c887e097671954a8c8869087220fc9ed4bad81de2f025d2cca1195e16746534b95993e328a5c9d5f509d92e462d0859b19f92e3e26586bd0dfd2c9e35d864b0d9e2c9a5c5c2a923392e2629a904f0bf24d225b8c3c107412cde14295d6964f18942e3941913be15cc33491c30df92aeea369076955f023c0af4aa98996213a551d34b1dcd2a861e6941a953b3c1c0be8fb69527106428484f6951f132c2a54a81851e1adc43944678e72119c44e4411898a1042531c2070362079252ed32723b529263fc83f2935f07c44d74a118d721c9a4f7c1130d960b4a4f6c14f25b1278608986cb250d2556206851d227521268b7895524e508b608985fd109240641bf822c939f03843b1492f8aa257ca495c69d2b8d238630d946a918f188497f48c5879e4dba45cc6bd25c90afe0d782be915b1a9c91548498c5a044c2fe81cf04ba40641bf80a528c920e603885dc8e5f188497f81bb1e8d146628c862f0e5d20de2ce8cfa90470a4cb0a881a8fe714cc2fc85ff0f9f4f0434884f68f2f0d741428e408e9b14cc28695bf0e991e561ae866f05f659d23bcc50318751786286860709ed177e20588ac8b4f1b54ac7425f867622620acc2212a66206a095c14f02d103be386829301de109412f815905e217840954159895e1024354842b0dba177a095c25f081210940ac850101de1aa4215800d0dba0a4c3868b6d16d6140c5b0891d123214cc933966916ca2b2c03a812b2af25844b308339044219040f081eb0f4a16942d3960304ce273c7f4462baae23e122f0c25f02b2140491895ed269243842fc862f0d0618ac3a0851b0bc118ae12f84af08121094354800d05261c345438795064e0bc46fd954484bf03bc2128b5f04be03bc61980ef02b210945af82f10c5614043869349295e18bc19b8a79064e4edc6fd95b28c5700340778c3485030a1414045dfaa0a22044398deb1c4e052ca7f830888630c9c5634425884a056428080ef08561b7421885030bbe146c2998c290bc312bc20480ef0d520a4c386862a886310940ac850101de10ac36e84310a66177a218c6dd085603bc0ac85010aea1aa4149870d1866102425785df0a3657e4b3e85e0884b03bc354842b001a1b74149870d061610c4212851b186a1024257862b823e1782218c15908620034abd44318aea03bc354842b001a1b74149870d0616335420484af0862047c212851b0bc34c5440788731c4e4a846bc4431801a15d467886a90f2d056621884090bc203bc5af815901de10ac36e862b0ef2192c299850d278259a4b2c85450d061a4cb2847798c560564077842b0dba14cc286874d8a8e59a4390c077125518ae218840b081203bc61445e18bc210c433d86a90e1a0bc419487208be706c40f645e188621024205815901de10ac2f086dd0be6330c5c785330a1a0bc4b2c90808be7145c9a494a9212a18bc5c3832715411786077815908621024205842b0dba15d466185330a1a177eb2c85450a8e59a41ae83cb00de59cc142840489e3192ca72447d841a0d72218c6a909e210c423e85e10e3a22444048811107e552c22086e90dca0ed417a82f30bbe27b47138e2d0a8217ca2efc6a90bc21c74448883f0dd20bcc17a86e5076a153c0ac80ef1c4e38b429d854124ce368c70e89e1287511f635484f1086222e43868293257203bc81d88730ece1f54448880f1102201438e86e90dca110c22085e70bbe186c17a82f3076a0bb4149870d06ae0cdc18b80e302021ddc41c87ed0b6a0de41af884905ba078423e8af48be7368ca1d8e1c88631aa4386829309e24ae40ac80ef095e18ac2a785e10e3a224441f85f31c5a14343a684310c4a1de417886e3171616e471b47798c961b9c6f585990cd619a41a8853d218110c6077843117111d362a7870d05264ae46fd832b067624bc65e8cbb2afa2a822f9c6a909e20a4c0778159095e18ac2f0854f0e1a4ae4716850d0be61d341788823170d1d36354871d112220fc8f1815905261b9c2cc874d0c9a1b548e48591066e58ba3a6c0ef08622e2a2f9cda30bc21c7444590f9112220fc44991390bd217cc6fd832b0e9a1b9c176835d06ae09bc19b9163062e2c8c0bb93288e9b1664615804d14f118ae386903b10e62244440910d0e3a185c30d8c2f0c961d342cc86e705da18ac1ae474d8cd618ae1428a7889e31d340ac86a905261c343bc84f10fe621ca278c4f10e9a18ac07786a9101e220437482f1171e3e742958b7489e31d3427881590c561aa4149870d0ef21f3c3f9c54f1c5a14ec2869267104633923e7c6a910e61d9c44088050dd2110c17680fd06ba0b2c14282890072390429d944520a91de63a684f10c561aa4149870d1c4e405c81d88730ece1f5444088050dd2110c17680fd06ba0d5c14283372d02053c0bb8169267a3bfa3a6d68d09e318ac0ac80ef0d520a4c386830b09e21d343e788730ef2) (ReplayFast.packedGroup 6 0x27b43628c5702ba2a9c28089ed052a0c8c36286a3179626944d192fd113e227441f9171043e053ca918c14843f531496c821f04623e5c0b74aa7884a0c8c0ae8aad13da1b145538c56955b328c8ce4aa78a0227b4191815d084a15343628aa70c4230fc1a495c1186643f41e990cb16012a9e36289ed0d0a2a124f6c32302ba109435189ed152f187c2ce91af1142227c44e8d75107e1d4c544d58124e527b614a8689152e27b454b842506460d2439b86a302ba187c9568ca3052a1cc43448aa7155a2a2445e834e955b1a243418aad0c92556c5df897729652ab645e8be6954f0c8c39b889f107e20440ae84250d461c242a68aac952f0c8c0ae926d06921a8c212861f255a1cdc65188a1113e20fc54b8c391aea56042cc86830ef2260c4bf86990d0a087c0ed8a7b04de086c44d4a978692109419187370d46057430f92ad113e20fc408850124da0a5439887090a9a2a9c54b8aad88123e6c9639504954f4e4c5e04a978a022a5c9c9834e952f2a24acd8bbe951314c484e49ed917a2f122c7c6491fee163c0ed8aac917b14343a748bb8c86191456f47e78a021d3e0ad95b725b1137634486832755105632486292a5a426a14bd2bf19090a56006832282bb0c8c006815d154d088e324925e843f2a5c1ae415d8d961b146128d0d0d962bcc0ae868b24b610940ae926f066e1cdc44e8753242a45c4450889f298a053c1858645046a109430f87090a9a1b2c15286a318360cbc3ef896d12e2087c42e84dd07ae0f6481d8295052d087e2fa821f044613b420984150e9d057619184250c3e0c2c384854d0d960a94351815d148646441a58645114222743e191bb22e252d445d8a95065e1f7c3f38a890ff2558445e821913d922f61ea80b1254a13b495d840d08262ff245dc8bb117a52ca0aec68b1e8e0574280953e9e8f109430f87090a9a1b2c7a38af32322086c4509561180d3d1e3658c1a9d0718dc3228b189c6f1b143658c249a1b109436586a30c3e49cc956888b0696430c9d88b049993467499393da955b0e34a484aa78d962ef254dc7d30e710c8e35f8aa7064631724e8c5251d0521f619584b286470c8c35f86cb18450c8e43e842519922ab435f86cb15361f5c41588930646274493946858d921afc34486870d0a1a0c31482852a5a0d7416282fb05fa34348a991e9080219acaad85d893a314047ce899f133630f454187951ffa0d0c3038c13268e38da191ccc90d7e3dcc1918f470a062742191c6cb0d7e14341914ffd8a020c8e1918bc89ee70caca4c4f478d7e4ec463c4a9b90fa1afc4cd899f15362f24a598aff187a1914293910295371afc2128cc90c3e1c1c2a68a9b1826190c42e83d307aa30f428690fd18620d0c9a34a9b84422bfa4e8d5af182521f66648425113a1d4c90a92731ffa274435f8c3d113a1d4c2128cc924e6140455686bf0d961a2434386850d06267c4cd832317924cac541828510fa1e524e8c6bf0d96326455686bf0d9627344e88cc90d121a1c342868329662f841958a9b050a21f47a34c6984425582553caad0c96332435f86cb0d064f043d59055066e146c7b98aa718d231e45488503062638b45eb4aa79ee61a8c36586bf084a2ab4664868320aa146c3d5833709be187c2a6900b20ee2a9c71683d50e0e2f8453791fd2b8a2baa553c313153657dc55350778d7e2ab4341864b278230f2805c6bf155a1a0c32593c1187a3ff636586bf19923e762818c229ee71a8c36586bf084a2ab466486830c964f0482a851b187a3dcc60947958c521e527b9c64b0c3e382c7a3c62913a227343cac2850f293a0e8fe850323fd39c6a9884ec9c5b0d343d54d0d8c52454c3374ac3a9d6120255cc50d0a8d2ab636586bf18462b0c556852f15721afc61e8aad0d7e34347168afe9c6f43f46184e2da322227486d8e2d029e056c4298bc89c5b1434aaf4d0d95861094384854d0d7e1a8c7968409113e40ec4cd899f29660a4c5e44ac38d7e304a55cc6bf0d96308c55c8aad084a153435f86c50d16343464486191c5a300c5a386390e120d2c71b9523029e53148ba8ac3043209d42fb4e378eae228c9d84e2d8a464c12713c6370e71387610d827528a5382e205850327d137aeaf0955899ab047c3be4aad955a332636286bf18b52ab635f86cb155a308a65dc0dd08092ab655c86bf187a17845564ab9884a2a3435f955918252ab635f8c5c91af166c46b4a8d8a0644f243ec35d058a454a212c4250d921afc62344258d921b2c60e8cd5084a222c86187351991109666a84250d921a0c5468aad10fa2a3465d86c917864cac53e487d95f23034058852f2322227c408883f157221f45e14ab9930e262ca6394d10a6230ac20484af1ac658ac23c4aad99763354ace86c9186d2a3665d8cd50d921a2c546925b2b3a30da546c6a30d9232ec66a86cb151a2ab48868501064630da556cab915592a362819193221a2a326f0c3c3042217726e5c503186d359e10281cb29cd33f6331861499bf3dccaac4cd990561fe495d487d83b621f266bc51b09fd2ae63458cd8884b32ec66a959d19763354664864515720cdc890889d0ea6109436486a319be08d4886850119fa335cb068c7299fb1a2c0ae953e99bf1094364868b186e336692d8a7c852f0a5c3a74cd599aa1b246254ab9884a33249448ab903da07841a290589573))) (q (q (ReplayFast.packedGroup 6 0x2c47494899867a226266bc52b244932a619d92b698d314cca684bfd82ee3baa452c51f081a22941b08317113a17be2f787388ff746048b487fa9767047c8ef429d81ca1c4c20f85370dae0a74adc4bad88164992274c52509d12c2e2a695ce960f1abc1be4a898aa615442ec4a33a34a068a46ec7c3224219e49a2480d867a457a3d0c61b24251d3e2cb859106d2508a133c339103607846ee82668e93085c18446bf8422074a2f0c11f1f1113fe7c3817d1dad11e67cc817d1dcd110e1bf8464884b18fc8a74397881a147c867431d8c960c721bac08900550dce38995428647039401c803705a10b1e0e48f170353165c6f0859082bb18b490340e5854a1a8c212832303520b1c20484af02ba1c2c27f861f0a063ff495c88931122222c6ba8809102220fc41283750882110c37486e506e6039409b859d2ae61024290847914660e5a27fc323058e06a4257815d0d4613fc372887f101a58fa27fc4250646167427f415d9bd6302c0ae85e10d46109419182c7035212bc54486be8d8b3cfc21f908689ff1b1427f8c508d9314cc3a246bf82ba2eb461c41a98e9e06a4163815d0646109436486bf0d8a1a0c26f85350e921d0493387450bf218242e9833711ba194c2d480ef178a1e840f08a7120c229a680381ea91bb0b1c19180ef084a0c8c16381a90e9e057426f86830a6a1d2493389c30e8218cc3518bc511ba1734b2e8bb2938703bc5e3474f8e9e0c8c66b82c693833b7c7c8817d1ff106a6163815d06461a0c0d487ab138203bc1a68ae29383137c0ae41a983522bf24d7c0ef15c9194e0778bfe835306a4163815d06461b140778ca915d908de0778bea835306a4163815d06461a0c11b85330e9203bc56e4237964214d4077874915c906a635184250c320c8c2d482c71ffa224c6ba856110ae140c383854d054a26bc31c83d522c6194c42e823703f20fe488981a8935f05743418323058e10947fe88910a06102c35189af0e8214d458349af907e1c1c58592cf198a0b5c90e477d808226ba3b2c70d20150dd61ba85af0abd1b2e5e7895517b51a16206815109d90b1e3a7815d0d961a8c3418c690f56332c26f9055066e146c1638bcf160a318c83b8c60858f05743418c6920aa146c3d5833709be332c71b874f0646109436586a30eca2f7458a89c313823234110864701620a4c08f8cd90efa053c3428a9506560df48ef850103b605b434c82c7021a17048f7476587aa05743418c6920aa146c26f84251c6e187c383874f0a9a1b2c35190fd17fa191c5ed840d023e1a14534821b0eca13fc5e243d387a613b287ecae11626054485cc40d172531a63658af318d21b2c6034c698c8e05743a78323084a1b2c3418c69066e0cfc3a291c917be14d42998bc50b522f6c79b8bdc98d31d3c3658bbd0162191c0ae84251c6e187c38383230a9a1b2c1108c6924ce37ac66c900b8a4a2ff26f5c5e102b931a60ae84251c6e187c383854d0d96146c2998c1b17fb05441ea8c690fae20ac5fe92f099b3234c64a4bfd8cfe13b2544c3930c7e2ff2423c0b1023e53623c0c11f11791d3e654815c87a720bc3c081a082bb1b2c0ae83d3184d13763838dea884f02c4aab852519b106a60fc8237035206f21e9c4252016187c85c83230d460f4c41d887f11162a221e9c8470646057427f8c5322361094805861f21721b2c3518689227630d41e99273112220fc37284ad09ba0e342c0863f182d0f4e2988847135a26a438385010e9e109c87e8bcd182e0f4c31f91790b0608740ed94c7150d44ee8d48c16a237402c0ae84252af649cc445882518824436aac8c16a1bb0b2c0d68232a1731094191859d02ba13fc62950b78c524fca851c1e505f6426284dc50d21f9402e0ae86c518bd13fe0ae83230d9613fc5d68c27199b03bc5e64bad8d06193427f8323201633349e08bac999b402c66684ff084a140c7fe888b104a555c5dd81512b2a55ba83bc40d052657a2805c6cb0c9a1a0c80593c11835402e36584ff177a054436584ff177a1094666861f0e0e15345798c0718d21f5c4294cd781de2efa666c3230d961b1461284ff01de2f2a546c34d239113fe0ae86c509fe317c326868327cd13fe0ae86cb0d121a0c27f874f0c9a4f9a45ec0b11d411d3e2808c270e9e55ea27fc15d09fe22f46208a8d298a2a1c3658c27084a187c383854d1606086c6f58c16917b1a2445e4a8d89fe0574666814f09fe05743658c27084a2a340ae86cb184e548c60b4ccd82b6310227fc42509fe33341a690b70a3649cc445882519ae55ba666c34d09fe193419184250d0642dc28d927311224984acd8535185113fe36584ff199a306a7b9d55514ed13fe21286cb069a42dc28d92731116209427f8cd7829e4b2a27fc4e9043f0f54603415d9ee6402c1e9821f084a187c0ae851b0a5e15345788735114252e427f8bba843f335c191815d0a5e1b1410f500b82ba3dcc28d868922d5335e7b98cd702b93dce0ae85271ee53ff628192729ee705747a3c52f181534360068bf097fb16749e84aa78a06590c89049ed8a5e318a14ac24901920912111c5990445087e0068bd882bb087c14a815d25fa22748b8914113da1b1460a4295954e1b144f6829517952a9e0ae868b0d8a0c8c4f68aa6955b0d443384aa79602570461f8c330a6202448d18c14843f1094191815d155a) (ReplayFast.packedGroup 6 0x2b1c6d448378aa2154c67b8abf232a2eba27ec5fb0aa61a1c41b81e1158a03bc83c90d71bfa342c0dc8553065213f241bc5530aae07b46e741118aa6155c0f68dcf0d1e1a1c0dc85990dfa20dc2fd86030cd60a1455e927d0cd21a742a885530b1607845628cf7144224c40779627079626fc8a091cf02220b4227ecbaf022647ea25dcbc503c22bba0dcc1b91c72288c0dc86030c1a15442fd855309fa2d644b3866b106e341417f81e11ae636a412b84ba92cf2d6427e82ed0c1a1a742a9826f06a2434c5fc89671a0a30044f5c641067253824b3c21313d6052c184869d0c1a0d44869826f0d0e17ec86b81b905da180c2a88669050a0a2402e83cb239e476451c88e524ca259a5fcc21313d6052c0dc86030d3a15442fd85530d0e0bfcada88370cd20a241e591cf243247625acc4fd13d6052c0dc86030d3a17ec3438b5904262fe417f95b5106e19a414483cb122a01ea5fcc21313d6052c1848b450d0e17ec86b89eb0372180c334828900ba0f2c48a910496b313f42fd81b90c0619ac5a244fd8c9e2b0474382ff23ca155c2a8830503aa1a1c2fd90d709fa183434e855316b20d448698dfd065241045fc4b598c1a17ec12b91c316b20cb46e94b5984ea470a560c5510aa62cfc5a2859b167127ae0dc868f0d0e1bec4f58ac0958b34240f08b4893d72b142ab8551037217ec301866b050e0a140e9869d0c1a0d4486986870e5219a434786fb1b6e38e455e89bf1bfa090468f89eb158e0bf4a39845a958b1a740dc85fb0c0619ac14282870d0e1a3c37d869b0aa2155c5628463028e4d041844ac5837217ec3018a270cd12b0671c88379d0e15442a98c55106e3412513c5510aaa16324dcc9b91c71288e2a98557280d27ae64f8cfe937f15442a99207194926e66e7857f1c29162e51181e1122913f62a885532401116e71c8e090aba36da16fcd551c22362a0dcc1b9229e0bfc49185510aa626e490f858b0c1a17ec34390d704ae0b7c22d8dfc897733ec5608bb488b7154456242df80da077e306869d240906e64dc858b238a085c22d90bd229e0bfc4918db10aa2154c90f84bb079a0e9c37c86dd0aae07a4306869d0bf61a1c1a890d321ae26fc0ef8dc91b8e370c6d48dc11b2236fc021813d019e0b7c0dc8b4b0672301216fc4fd16b106e61948bf9037223d20efc6870bf6435c2a8855313d633dc6808ba703be186c35882de93d71a1c2fd90d713d61ad43568bb893d7186434385fb21ae27ac0ef82de93d71a7430690d30aa6342c5d78bc5065237c419c8b3e85bf010434385fb21ae07845a582df1c1a383c6cd813d28750b7e0f0869d0c1a434c16f8aef06522b6a16fc0411be20b7c6fa49bf8d0e17ec86b85510aa634145138cfb176a3e0c6878c010d6a0ca430f8dbf1be6077c6fa49b9a29e1be42fd8687137226fc1838289257126fe347869b0aa6011c0258a23094e26fc8d989eaa0f3078465649b9a29e173c37c85530aae085c0f490792582154c0238a23122a26e40f089eb1b92357c2398dc2a583453c18386030bf619bc20186872573435c9c54ac5958e36da539cac514e603bc54f514f8aa615442e98217229e17641e786030c1a1a742fd866f06a2434c2a58515199b309c6668c5ca32b231caf593b692cf25148ca8966a56f0f3c91252a7842e453a912c21515112af62a88553244a2af293ec5510aae4692563cd31158e2ee2698cd3124cb0cb41958b58871315442aa83888deb1bd46aa4d8992262454a2f4d599aee05d46c44d299ab234a40be8d7ea4bf081c0f3522f8aa6155c917525b86e2118a917c28703d113a61ea84e8a4571a3c34386fea44f199c1ae43a18aa6155424783a0a44b2b142ce8abea43b3b249cb8a72a433288c2ce8a34a40f32b42ce8cb6a40b517c8ba5201a9fa3402563cd0103762b1a8f2c5510aa647928fdc69d0d0e0b3a8f7c03103f623d2027c5570aaa013a8f3c63b0c6a2cfa8f2cba70b362eba6fbc13d11e937d66fa8df70e0e152c6cc8501019e04f4392943d112211ac96751db85220ca415a4dd99b6e376411e8d1ea3af082c0f351c58aa2154c03980710bad41e62a9855528553a1e2a99078809f013c74351c38aa2154cab34387878e0e1a83cd0790b52166c68450798aa2154c83c8cfea37319446ec51a5841a074a8d1cda1245e3652560c1bb1581465614886b5043a06ec4d99201056945e608480a522cd45de37f83cf228545ae1e785d6a2b70a3c171514f879a2a228a0cbb7174e16745d7513d996632dc2d48ca4a27714d43a2511b8796475a889c62d0b761dc287ec4bf0df5433e36793c08ba3173c2e8807aa15b46a45e25091a16242b41f28f06a1130e4c29590aca10f1b5c20f84aaa0ef47ec37450418b362f12805c3931789289632686d52ab51d462df9564841308240f243258ea2553c19244ab808e012c2554325864a1d445128f418a5a14bc6374a258a3628a45128f40a00f1424a074751864a30042978bd4864b0c945ea852b0ea22f9a192c34d200e146c1925007a00e56645f350078a562f527fec3d709d9067e1a5819e9f1303a496d4f87809650ca7a0c15b0ba909b68d5904104d933561498cd49e7f191c0f0914e9ac335842124ed7a1123d0421e9090858f07141634e378c82099a6f5c64511b93786109828a8e4f18bc115931d0e4d3776311960e99b3)) (q (ReplayFast.packedGroup 6 0x25fa228c34110f90fa601b803b0a2a117c25683e912ee26c436087bd056a18dc01c899b0d4a25a466485991be50fa636383e908a2144c4c343e9a0ee1af415a80370076117c6a084ad0d82266c3638cc9130d0ad6460803500720ad41f4899511de246c45a88f70682218a47bc96f1bca261c30f88ef006a00e4a50886390c6251a3a8c6490ea121f61108dea87d30ad401b803905960bfc8bc42b591820ad44ca896f1bca409c1f4890311d61ab443e43e99bca0fa246ec32b11b90fa64c383e9128d0ad631188c1056a241c49b83470c8a1ac4b0742b580d6004c0f2803900760ad48fb860511de246c4c3920d131d0ad601c803b127e266c48d8ec9051e0bc4196889111161ee441f90c3056a5a2c39a81bb0b3223dca438902927f1a94358893891e7189447948c191822652493c0370072388453548c1918223ba47fc0e521e123ce01c803b127d230646088f311fe43ec48d48ff918223cc48d86af006e00e4072917910fa43c44a348f38e6a01a403582a511fe0c24479899a91ff1cd444e87531d9223fc38b805c91ff18a445a48f3913e20fc357803700760bc437484ad0a1a3b72460c0350072460c4da895f11e623fc49389f50e6a003444e89510ea6218c76488c091e7464c479926d0d5e0d1c93a828f1ac926d68c186af120e27c48cf893692bf1b748c186af0e2e017430b897f0816140c38e888b21861cd4473828f00d6004c0f287091122257c9678ddf0a4626d44db91b3807618148fb89faa33f0d1c1479274a04f039481351838d5e43ec8bc862323060034191850313e9460e07286af006e00e4ada90f1051a23ac4a8834724e945e60728037006a00e48bc800d21e222bc435895ca2f300d401c8c5510d623628bbc28f1bbd1f4e8ce87d32c3d453e2628548a28318dc1a4949ca0ef00dc01a850d02e5410607292629d0f18dc32a4a118c4e28426dac039007636d2191c33d06560c8a4e7c03f139d38ee36885bf0df5235635e92de919f23548fb88ce9c4b0bc43744e1b8692457a708c6370c364952704c9a31beb145c52ec037006a05ca4d8c0370076105c25e846292ef00dc01d84190a1211924b4c0370076117c6a08465095a25dc20c86e514ba25fa360c7310d8226c2289c0370076117c28085090a2625fc4d1861f22e625a2424c1bb109137cea4389869be316844fd4de5807200ec36386250af5377e2a691d09b9306440c48f749b873b0c0c68e8e8e8314ec3a04dc18d061a442324dbf9f7e4c6c7b54db58d764a026d8c95308fe258a0dfc1f1037d28c630f86231191274e4e98a3101de25920dcc623037136262808a31006e00e451b86a50e3a224441f90769adb14543de4d698a2e43826b2c9210a46249a4ebc8c7064e38ea4d8c9d70a5226c26a0c037007612f422f49e98c36460a360c5270a4227a223fc6c108fd1ff628b9630877b50dc1f287fc86cb0ef41b2427b84c209ea113c6af044e1b9a698cb610a062d72696cd131b4934761e0839e9a2734b406380c11a26462468e4d2d81824d2c69c48a585262292692c5530aaa51625a2c3cd16892ee606681a2871338245dc83889a1f4c4ca0e4d0b8756469a684c3af234d34060838773282933fe2a885571a8a4c8c4664cfb94462eaa513c0e30ec50e267048a270a2a0e2267bc20103f207fc6da8d4b1bd127f62a885530b5216844fe4c9f875a23d2513ce09144e152a602c13d025e35b25fcc47300092eae02180411b852ea609d8de483cf07bc0f388cc82e3389496b8e12810f021c0478170973f154c5cf8bab09fa16a45d44bab8aa62eac5cf4be98c0615442fd85530ba648943374bb98aa215541e3838496b3386c1f28e1287d3188419583e8939f04b44e74b458aa2154c3339142893f15442aa93ba88ef2d3c5ba832b14a911c671c91b91c3d11be24f847708de11c46b444779c1e11dc6b64375808e03c41ba4b3f9f12129a1d0c3c107412ce661f815117952b1e347869b158b011c02584a695832f145f4839317ad0dd62ab8555006a0dd255fc0810192026a440c8810dc92af603f809a937f01040fb875c92cf044c5d849318d3a1a1c1678bb0922b0e9c9128e04907b090499248378c0617ec91791d70cd513f62ce859b18a910c6218817502ee3492088c11109fa162e19d834515dd13f608883370c1a1a7486944bb8d1e15442a9868722ee1bf2218cd5b031234b2191c293037308748da4111822212ec19181b90d3a1a1c27e8d6508623e24167443188622b6a27ec1b91bbe154c2ab82dd09f910c62a98557086213f60f68dbe886306e46ef82a50aa2155c16e8d650862048403a814103aa3502218c2a50372377c2a885530aae15540748d41124607546fc80790afe0e7c6f9432386460444133860d0d3a2d2c56d832915de36248ba43559a6230142188bb88647044448a835503721a7419181df15dd0d5634381b90d3a0b3427e927d06160d5227ec68703721a7416681b70c1a17ec27e825b0d3a0c8c343917889fb48a42a8855304de0a1459c8b4b168a2b0430f91e7107a45ba25dc55302222cfa133c5fb233d04462a9855703da373c08881e10aa628842c581de822304442a9855703da12ec6e7411183720c2c1aa86870bf6435c34781b909fa1bf437f83cf0222088418585530aae07b434e855104de450c142927d059a20dc32081e104ce) (q (ReplayFast.packedGroup 6 0x19043eb87d523be46ec6ef847522fd01b6148870d0d6a153408885850d42101c3b3406b994a01ac65b833b2c4d01ae19381bb0c421a4c146868b0b0a43e419d93b680cf0394166405d801e01ec8ea82150df900ee00780dd2202475437e40398c4a171c3b84037801e011c34640358d5e140c8ff94fa802b4a948be9522802703941a882cb059e08340d781d280231704334400f801e0394008828d2b69004600780111c12017430f801501ca37d4095803b0026274cada8a5d0d3e4b142568d88802700dc70480350656004a01ac067116a003c07295b50d2600d401c952d06a21d0c034c5f90c120972009c03700ba382490a888b21f201a4448883f00ce0bb4035801303ca1ab440d80b70dcd01a6008881b121500de03485011c12005400780e5006e00ecada869f08ca2534281907712a101a60348e0924e60172034c00f002a00444b088eb0256259403382ed00d6004c0f28e0900ba1ab430f854d0e0e039401b803b112622446ba91bb107e40eca5a8407178a54dc2cc855f0dd610bc25684631299019e8a8800e80bb00544a3800f025601a40338037006a004c01c803b00d601b4477805d0bfa4764a9681e5059621ac137833905da0bfca5d89ff2a6e18eca7089fa80bb22d42bb800f21f6382419588ef002601ac0f286c110ce11fc19c881b237e225c90986a500ba281223fc00f01ca04ac034806700d601b4327863b04ea1954289859923b22814a9b847e8d83436c40d45779c12003c01c803b0c2e4ddc51842658a021c8a02ec0390076003c07285790b324ddc3128e090cf21a9424b8c550fae16ec8dd82db14290056813800e802343ec007c6c1002201741328015001e23ba132c039007615e4a568576801f0174009806b0d8200448e481e904ca003a02ec6c10022472402e8013007601ac03685d70bb621f4a5b85f92ad9099684f826520c1005636080112392229c4c7859b130d003e0078067016a1ef401b80391d9a3a2c1598ee4802337d44d1801100d601a4360801506120d340078067016a1ef4455894b248a2582455c8a70c360044ae587bc802301ac03486c1002a0c243de828f002204841a68337114e003c03380b51bea243c4858ad711d6186c1788329248e10de76f81891f210ad635888aa802b1b04034801102420d3445382b5086e23bc6b6806d002a0e7c4c7800f00ce02d46fa88af1376279c0588393023e3a5a457c1e10c761ef414787070d62218c4a5894d129e1024ac248ab86525922453c05d132921f601c803b00d601b46da862d0bb615da43cc6b12c3d218e30d95ca8f7b239c095894300ce003c009806b016a248415a81e9126602c40f08ed4886f01b400a82b5073e01a40088535098a4fd215ac013002a01b415a9236816f04ac48985990b3a54dc482405d886e246c6fa805d0bf200d401c886b025602dc3de8a3711be4ff419389628f7b04ac493832d115e4ff447140b780d6004c0f291f70076181401a803910d637d405b890f11be28349058a1c816f0a3c035801303ca47dc6fa805d0bf200ec3028035007221ac327812b0e0e1ef447188a7119e23249fe81e1016e408c2ae90508f7b01ac00981e51bea01742fc803b0c0a04ac0348067006a00e4036886323b246cc48193fd03c2254c7369023047a1ef2431c03923e510de01a803910d637d40348011002601ac431893911b228b4196893f03ca0c241478437140a06ec0909202886f37d45168707121600dc01c803b1bca18944798577139a28642cc81e12cc2414421b8f2890c700d401c886b00d201ac43183091156239c6fa89410256250c01a803910f229ac48b834d068a39fa43cc06b00260794034801120ea414c16e81211f31218e035806910c60c2401b80350022003c83b835702d20d340af4863806a00e4435812b11c637d40958a37065a244c0348067002600e4035806d03ca0c241789033209206ec0f091d911e628823dec2211c6d11fe23f8df08d8304ac4d4447f8b52167450a42b5a4ce09a629a839c8257218c3fe88b511de09a4095847f0d82218c15a81bb0f791b0649b8275115511fe134812b00ce01ac1458035007211fc45590310d8239e223fc06704d201ac1458037007240c479782b320c90ad6033806b051611fc01c89ff119224b413a903120ca00dc01a82410566392a095c86325e6409c095826911de0ad41a3800d12ba22bcaf88db0825700dc431902725e643ec4778645006a23644b0821b025621e2431c2b513451b0612090648a2700e401d958b0af2185ca6d426984d2144c01a86c110c608f473e48638a2609a43dec6c1007240fa360c035007239aa134c6c104d21ef49f593ef00d201ac43e830910c521f601b8039055a0abc7934863806e00e481c82b31e7109a63de93ef11de144c10d86450e6a0d1c450913904d202c449047bd856a00dc01c87bd1282039416590f105fe258c0068a2c8f7b23bc15a85130d820c9c4b1834b0436191401b803502d2056c4fc85270e72228489c92bf13751b0615a89a30d82144c01b8039007611fc9f587291bf640fc7a1908b0d461b0c3de81bb12351ef6384892d140a271415882ab087a10dc99a46c1a7de23bc289821b0c8a0ad481393d712c5144e15a968d006a00e443588de88a31ae498143e98652114215ac8ef06960fa415a863712de1abca4e850320ee) (ReplayFast.packedGroup 6 0x28a614d81d2942714542a549458806100423f87010cce0d6a43dc2ff06ad0c0e2658a37141a4a542e8830328b91fbe1498ca902a21fba1fec1e10c820d14110829307fa21ea472c0bb0172008403881e48c5715f40f0929b1daa482405d80b91f96007c03781210c55211629a904e8fdf0d843e047278d4211741b883888b03212c41f92cf0b0211ac372447d83a60bec23e44518aea114494c8b6c8d731a9c3f7883f0ac21b9c0db82ed00cd114688484508a2308ac87944518a224a6462088450e4e1ae486b861708a24fac94c8a870a9a3164581821b04ea18ec58183450bee305a422d29918951c9e94c8c4b108a1534393862f0a224a6489f88e51882309c62c870b081616a443f48e5845657b4142931f02ca43ca393c5170e4e4a645434727a532312c3938845a5323172393c7272bda4a6462c85a9118e20ec385854d25325014613840b10891c9eaf68511253233ac9d08cee8a234a644a282a502b626a428890e31086585c393806500c6018447287d1142628a451a85dd061206ec2d482f1206d251694c815b13524c644a242d18422085c168433986720ad2652c2911bbd31a6b4384608c7b18f431b8fa0975b08a4a234b2780ce0a6c0f245e987060e14363846081c30384703430f86520c3a272c5ed0bd213923f2c7e5283d2b5e1068066957f2a0444e4aa18da216ec35d86fc95371ae42df91e127e2556c8a586fb0796052c01d4a978c7a1ce2535c70f0c92189c30a4a5d811602a251bc4cb11aa14543489294946353141158299203218b40e78f8e945b09d4a884a27869a4312510c34d25c24ff2123c61d048d277e36984c513bd274630f89d0943b1af426586cf0dfd28661e28a1581b610122a1c7210a852836201854a940f1b3c6654a058726335a4ffd1a922d23cb2447c63d072614a444749d78a5a047c8c289d693f7036414549f98a66433c4fac607152527c614792d290c31c1c205886123f90b86408840905c255e24f3c2ed0e010b861708480924f0d1c49349d78a5a440a4eac6f906b9274e17f835c93a31ab42b149cd8a1e258a123c02d0062091a4e2d13105661e443bb81008fef0e4c31f851d07aa10343fb83ec801f003c88d41df801e077a027c00f009d174600785d0853b003c14e49bb801e31a24dbc00f1f0d26d60078b268ce7003c3394795801e1e523cbc00f0f2d08b6007822c881f003c20749b1801e588a2eac00f0ba926a600796209347003ca67499b801e442a4cac00f29a10e6e007839a931f003ca874987801e532a4bfc00f296525de00791e892df003ca324969801e47524b2c00f2901258e007925092c3003c880495f801e4fb24aec00f2599254e0078e5292a3003c732494f801e39024a6c00f226d2136007884c9083003c4204889801e22224a5c00f239d12a600784a8928f003c8b34009801e00224a1c00f223100ae007802a80f7003c03d494191e629ea49fcafb15e223cc57b492783c2249a49cc23f047639a23b7c76f05f124de04b83de92671a6cb3c838890ff5a2c422887e925b1c44add4927884a45a49a341eb83d64a6c10587009243153435a828f10e51a5e34d86910d2e1a246be47a195361e8248dc00f0796470248bd165032a060c7bc49138676335220ac2850829234e32088d28f7b010c3de490f8e162eb2485c345256509ee061827a8647188c19142b585220ad23bec0310ef9241e35789d0920b1acc54b44118a6a1042481c6af1c15177e35785de91ef08744eb474f8c0e1d3a479c63f1e6d23be3528cc490470ce4411487d864e21f2475c6a729790406096810081c7038c70348e78532019a471c6d72275237e2098ffc91b3039494348cf81ca49e2084c0e502110b4e07282d2859f039416746cd81ca1b32346c4170d19232629b90868f531b543d448c18e1a53522fbc70b0bed22b607288ac916b0cfcaf448af81ca545a455c61929b9229e357927491271aaca5247a78c6a1e9a446c0e529ad1cbe35a872e90fb1ad4503486b8e16558242fc6252925211635593bc90371a9c9d3460f8d56529a305c60b0c1d204e07293ce8203038408047bd819e342a3cfc79f2006407c0cd8ec68f3f1e7c84e81831e0d1e7e0c381851dd90c3e3a990db05224e5c2f3830e8ee3003ca6280e50226055c87881c509511c8e206848125761fe440946eb9f663c0c0be901a8d8305dc74d4681882e12fc095441f8096011c20f86808d1b012c02384bf0d031b4c25345c3827a04ec3744585830605fc74e42d181ca0b422bbc48b2541050e0a18121024e127407a45138b8646da271c23f157d11fe007910488c7003c5504317881618dc19e94ef0d02217c44e91bf0e72138c18b437b86be0ea41bd442f876200cc067813b0eb90b3603980710bb5091635286af193106be35286b1111904ae35e84608223031ca0e40b787620ee4850406d8da61af487e406b994a06ec35a862105220874193806b118e3d14397883b108a04dc87c879f062a0a541248d0f269d01ae0358ca50c4208d465c830b13aa4874193821d052206ec35a8621112622444458d750f3a1ee487c90d5048a0a548ed82bb062a0ed40ff8137144d01ae2cc8327194a06ec152823500d644f490386270c9219ac14381d9207d01ae3878327043a0a443868ca50376188435c806b00da1b4c3688c93195a2c7c40d833920f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x940af45a385360b4a268cdbf122e370a128c2512ad1127e067849e825b04dc09a812d1ecd0e16a05815e824b16cc2d685a319e5041e7408abd1df5034e0228db08147062474240878226028c092804d010e0e140b94087824a044c051804d02e6029c0e58e3f038a390c0728107010e31a4069814b06b9041e0898125014601340b980a70396390c0b6810709a20d720e5c1cb05f60b2a043c045010e12a2721c113049e38fa1c2c0a502264a5422f841b083a06ac1c280651f7938fe07282d305961a7c0a58a5f88ca31a4a38807a947328e485983af214928e61dc83ab215d25bea0580a89293252406380cf1ce9252672d80cb1fdd078e0f18eb5017e396a376c6ed1292032c0628e3e9293397c05f8ebc8ddb031c06780c11c8904963768124918b3f1c76381891ef11bb60388113129d0496089812502e51afe0cb90128c673bec0be8fac8a3304ec0978f0e89a3488c2fe40d3808a034c03d449f81823bea224cfdf1e410726997932d1db10496089816d024a041cb3784c9099a4c3c0e4807b01b2034c2fe43db878a11220f1c0c70182390a092d2950d3e044c22f817302da0b4c04481c9024a01cc4a741c982264122092c41b095207241c240a38226028c09281730226039405381e30df20f3c26883db05964a2c108869f00f6119400e93ba83c7044c94a845f0d3e106c9b082d2824b028c08980e505fe43ac165869f053611942b786be81471664089864f01461464822849f095a4da446282ed203208b45188693144a556c4a486090c6605b40a78125122250fc51c41258c36297c434883f133e1a9437640a392de044c083864f05fa3c4434f841d082e0b4c09281e302e6394c05191cb0bf93c4682288c526d20bf410b811301ca11949ac811305a6263c788496f8c9e127a2fecedb1fe605f47c5449f8226039494582cb0d3e25ba083d65b05fe041a224c0db1f650e7e1e4836306ca16ec1cf4107893e3c6c224864f020e596c9b485fd088e1a7c08982d302e6028c4a74f1b8a2a041c3279044893f041cb2d821704de193c24f9369118a052c78d82bd0a2a3c4608980e508ca05cc1bf8f109e3714543278113020e03947a88464893f041cb2d826f0226193c962935905a60a641e494bb06fe085c868935902260d6417e8f1102d2127c1a74f118d263c4402f904a9e230f2485e940b2ab6454c0544e89a3921d0c2e985f929ed342678d8f1102fa3a224c3cfd71a1240524b7d35908c9159e388864d28da261a24fc711042e044c24f83c926b24344a5d82d3144a19342b3837f28da25ba828c5670c6104e609a8138814701cc02f80a32976072425440c381863af2825c0a312dd412602f894ea08b044c94a845f0d3e3d469ac82d29d2f176c512807a9a1305d47d641079a12044c152842b222e3a5c32881071e953a5e7a88107222d06ae02481aa807b00f474b455d847a1572821c0c3019238fa81fc01f015140ce1d789ce86d749241ce836b08c93f960668fe49a13145468450279f7205f47845023830a05f47da41ab92de00ac0d582d29ffb05f472a4139827204b47b84f13825e04f47894fe581863b1a7efcf1502fa3a327ded4c7014a12a27d9d40b28dd3426b2d8d090296044c0b980db02da10acb37930f1f66052c1e58009054a0bec083800f136e447c81090111ef23b1c1d780c3139d3eceb2d811302da34240a5966f261e14fc7908f4f03023c52684c11302e605b4044929508be1a7c20d83c528de40641c24bb980863422083c135020e44ac5dc4d01826a34023e6c3bb0f993e862908a44885f1dcc2174f8f893604a27c3c10902413d1631686bb21dd3cde019923293c711cc4f14f2981ca0b043504ee5849e3e5a76ecedd1dca08040f9904a9dcb3b7482181f720c53b760fa820303fe4112766c1ab22593ab630a84f515753a7609d91ee9d1705144db4e7f840655aa736c6d9094d39ae17881e105c523de17a82e502661ba2397c291064e23dc8c3872e9b933ae47de81891ed1370e7ac8fbf02fa3aa26dfcdbf031e05e40c58e8e9b7f36fc0bb81751d29349e3f28dc902ea05ec74e47e58fca37246e147e59d463d4c0cb8fc287cf065c7f2400b9a4e10f4003800b0fc90f8e84883e707c63be21f2ce8d07ca3d22734c2ff171d1f160f0852b07261f12733c1e11da13996206920f12a9394e06c8de0928b248444e4889928a1004201888908fe0a1c1ad4a9b8da22a6a452c1511149392e2a8862d0c29237610e88dc9c83087419593d694934b5439a47cf8c26182429987ce8f8b02c432391ab04da1f142fa8a48897304cc23984b8801f01140074e378d161a7c22e4e21803e02d26a9c02f1aa5382e2b7946326c1382606e866726a9381e38395d09beb0bc462a4dc982ee37226f9c0752c3137c635b95f69bd7102496e42a380420a8a6f2c1170f3205d40be8eac9b6b0a4c5a64db181aa01ea6c4cf811d9e05f47f142a3803e0a8a6bec3d5228d082e024820b00f535b61479660862f0a4c18b4d658406350609d8a3394660be2687c2410abb157453e4d0b80e601e41454b859f9a3f5c3288fde80d72e1454f806b17c533ae0198031005a399a577c34915dd335e8158c2099ab4ee445a4cc58b32279a227c44f071532e60118029046532b61478b4c946f0a3c5a843038a2a0c0a51ac6bf00cd12ce35883290965) (ReplayFast.packedGroup 6 0x154c2a885b720a611c4941860b12ce11c2034c0690e7a40fa034c24d0896116422b864f03d2408c38886a1099201a41808e8880d3408c126844b0e2211643508163280a115c32782530af201a481f86310e7e0e2a034d02300d21d0c180c3190545094e811824d08b2112c22b853f28121c4435082c11c7e3f7a0f4d023049a0584811920906da155c2a9824d204603ac0a484cb022a1b3c12985510d3a272418081e926fa1be42db83870c1527260728a350df90db6811824d01d60524265811505fe093481184cb0e221b3c791853f0a66094c39f80eb029204540728e972812193c37e859906da019c34f829907163a7c8288631282e16ec319853313913cf635795f69d7330546198c3f11e6314272eceb91cba0ef47fd49c9807a1bb44a089c108f227240e490451c860ec40fd8f651d9d27267f182411cc50db607280eb058208443508fd706da1bcc2b489c884a7093432782531ebe3cf46a584ba84a7408c791824d01d6052426581150c9e0bfc1294f6582fa395c1de8fa88ddf1bb47318ec7077a4042129c7110d9e134c299873f01d6052408a80e50dfa1bbc55d86f31d3e18b4350941704a609547b2859722851bbe36780e50dfa1bbc51893ad11cd3c8e126902301d60524265887b02293a5e0b190e288f311e47ff460b88b626e4621438b8d420c6455d4253858208449ad424da0964d2c811904b02ca193c12990370716176c36a864d1eb64c042998fb32046412c04487111fb6182c1268e4b07be1d3c499c0292259182e129838b0a3350941ae438b9266193c811903704a60f3c82580890e220e2c7cb90e7049a522c8e4864d0daa392c36384f50c1616b418c84548717193c81b89332046094c82580890a3202a403882cd0a66472436a838a8a3340dc12983cf2096193c05384cd28223a5a129d02320960594129438b8e220d341ae95cd1f2603949af42538a7e408c82580892812094c7cb8fde84a7408c825853f28123f7c1268253071614641e0438ba096408c04494090a6614fc83a90372c623f7c7728711207e1cfc7de838b1e461b3412980031eb61cf41a68351157a2aec0f2812d1a5a33fc7068da49f7b09347258fbd205d41d68118533207e1324266853f28120d34ae68019129a3f7a839cf9306b9419678c81c70885418e8139020a0a70f3c9205037a04614cc29f853b2096414c81b4a399472127c47a50378e221b3c26984d50112057c81b801906ba25344c7503780321be437b9036a0a7412c9a5902328120d346794fdf9fbe409c2fe86510c65412e29d81729c1b0e2447a8e43075238324a0ca7f14ea250453c4ecb82fa3b2a824c0c1018e3922822cef302fa3e9a379c4f329e11bbe36786f30e224d7c18c86ef2087532421442a381ee021c151503fa04640f6a048cf28f8b0d143e25037a6be017423846338c664052694cff91ef20b747f44431886234a281ac0cd20850726097813b1f21030e0e480c2a05f093caa8502d8aea58c481f8114a04b0bfc03350238a7605b4a09901302dd2e1620688b480bb036402e49879fbe2e140ba89871b6219447dc5019a0323f1c7bc818b2005407605d88c4a03340647ea817f1ec140660bc923ca0274d2c4624eed82ee3bb27f7cc33179657dc61f4e819836301c60c88f3183d37960a89246918b23146f28eb102fa3d826f2c17702ea3a823ccc0d500b91b067408de50d821e627efd1171fe537568118dd49fb702240544fd781da0b040e986a1005210a2514c2cf14520b2a07dc69d0d3603ea7e2cf77203a06347e24f0f9d6a23d48118f0e807b00fc01e4fbd878e542a7adc0791eb53ed6032806109ad3ece039806f09ad176e1e785db1eb701d426b4e819bca3d6a722ce451d0240b40fe90629f27052c1844ad1881a2b427b7c21501a53d961038b269ebf17ec306825c9ea3093412986149e7b17ec306825a8bff17fc9554f338bf2576a221c4a908852206355887311013c962d485a1188514669218f24825b146409643c187820e8a792c7112a6e169c80691228b0f40942c381b30d41110e363844300550e16a0683849e331b1c9c04ee19f26423c0cb8ee09cbf509c36381d499eb33d472f8f3d056240f267ace5f055e0ab47924b919722548467a47f796222c9459e87f71661397e81a8f33056641ca726c02f006600b472649499292397a01ec043007904b60968f0b02623c62722ce811c893c6e32785530ba6468a4a4c0cd1291397e4a480d10192397a782c3df1d3f008c9684dd59e0a060474f4dd39ba605d40bd8fb49ba73d7c0c08fda9b570e2412a8d191ba637546878daa9e2301e418440b7875602da787c3ab1ded24ce34389328b5b3e5c7729280846716b41194ed9883a1064ae640fb81f6251a75ec55522b93ad606783b911e9390e01980cf1c85072606681c88187030c0e44e8582ea05fc0c08fd28a3304d428c46bf9ede1afc75e40c381a2030a740c20103f207fc24c90369ceb509c014839c9c8b12647224e5ba8da00aa24cc1ef09323b72722c1fb040640ba721c3b111e90a8e151815e9c7f2ec410695c3284d370e024820700f536c66d88fcc9b7f43ac34992e29b633fcc0ba8f8a9a9b44bc67945a3840a168c8514cf3922e3bb4801817d1f450f9e75983e71ec9032e06580bf1df531a60178d4c8f9b080c3e640878a2a021a55ec0210b5b)) (q (ReplayFast.packedGroup 6 0x3bc63c4f55801a2a0a67cc00d182508de669823719212e465c88cf89ea703bc60c4f3b8d4a1b92798c8410df53c9662e80ef184d3c8e137963a9e3f01ec4a585129ac307846b048818522220278ec00d18613c4e0e791129e1f039467385c513a613544a64b81868e0f8a432c86517010b5eaa482d70b013c0639c8ef7913e2274ad5890e998b3314a8e47278d1e1c9a778c40926cd381e3588e069ddf0a4c81d4eeb88fe0d7275cc22f053e06d20c5c18b1d724002770c18d1f7e06647a942098412426276bc6ef02723c72071c02f250a038a760d049017e3b1a379c6870d36496c1c4420b87864ebc10540f981f21bca393c6870d3a1a6c3934233812a08ca0ffc0c903fe3b02762c5cb0b9201ea0d6c1ad23493b0611f876909c5062e75c818a9d7b117c1e292929d5f0ed41d490a697fb3abc0bc8bfc9d5f3f4c0c18eae9d733ae47428f5d030e3d620c6c18d03263daa332cfc71d8e063c801465f8cbe199275cc17902ea3e7a749c17702ea3a4a75bc0d91ea22972752c22b166d391e7308ffd1c8d3a6e7758f9f02fa400274bc28513a5173e08685cf12951b163628ed6946f0a4c51b4e918d624502744c28f255d1b16362843908763cea73bc133027e3d9a686c13b025e3e320c5cfc303163dd2332c665050a343272ec3492591396e20c812a907301cc41c47cd827e1f32726c0db1fb539160988f7096f71abc35686b116f538fe08f8c349c17058422f430d8c460c326eac0a701bd374e5e5800d18b5359e35292ac9acb0ca41958a528e3f1c7c3734d5996c60ca45e14d398c6e43d42764ca58e1a3292693c6bd24ad343606d8a5c9a130f548929624832b3b0c0ca8f7499eb00340778cb297d30e241b88db71b9e36b422d937e9747180c2fd8be90cd12e0e32594e287cf0f9c1da83a91ded2d067d48fb90afe3e12577cabd1d3e03c472d4a9d9eaa3a940be8fba95373a841308f8494d703340638e76947333b46868cf0946b0f3c1e58670945b0e241da83a91c2528a635586a91705272685590bb20b926c686c8cf2930f02c41fe49679ab236823ccc0450f3113fe76084ff1f6205f4780419183223aea18cd1cb05830c641608a9c92831a948b147a18c6e1e82452ceb71e611f960a78d268f530cf445242518cc6094225cc3ad09710dde19d83768c4f189c54d47438c3a28b213dc1f304f51bbe09a8f128d7f084470546318aa629aa305c1f128f90a76464829c8bf3073c6b345f78c8e1ea201dc3cb007509b61a2826c8b1f1b642c745db8c8e17da2ebc6d9136116de7f48f8502fa3b522bcc34b06862bba27fc181030a3a6a24cc4991c89114e35e86fc87cf3bc41d78eee816f3c9405b43e3a2be458474343c194f609d457b438ba72a1962180c6190c3a29f2126ca2903b107a60f48fc71ef2063480f41e9849a05d40bd8fb6816f2e8c623406980d202dc18081e9029259a40b1941307160f020f4c0b708a6193c03481e907830c0405b814907825214327806924ce176cb3481632826261a1e3c16104a50f0605b83010c9e0f041e5840500e2044c83943c180d202dc2298546860301a41e080b728260c0486c816304a50c061e0806906010f0603491ad0e2202dc301814906ba274ca1884cb02290ef60b088c4816f4a8405b438ba1b2094a180c64f0602151a160c18503023a8205bc0b705824d2c1c3c16511890b061c383cb00d202dc1609474870f01a42a342c181b6151a05bd2a1016d078e28a8546816f01a405b92670c9e0f041c381730a2a14342ed81690c9e0c0486c86ed007a078c679836d06320d341a882c103463a7c7488787242e393473f438780d2499c05b864f070a3ecc2ed80b9070e15047ef4387acd255d42a343858a2a05ca1b6cdd51d890c667bc901f032e3b1a180c3cb197507a62a384c9197504b66e98fc4816f02dc17f812c83c73eb485881971df504b603491ad0bf202dc07290d70d9e180c09692670782193c16782cb0dfa236414682110b320f3c2eb81cf0ade0d746f98cbb1ede2ae40f189411d720cac5e28bbf17761f1456e41e39d6e0c62096c711028a4e1a070d03503c502de0f48069235a17e493383c116821b3c36e87110c9e05a4a01830128f205cc2a086ed220e0d341a8910f025a0e1c7268e9106da3adc26984d50a1a068c55e83850f0a523cab68773228602dc6848cf501c235947d540b783461e1c01e80b71e1e39fc74e81f520510db6748812d1e623c7c35f836d055e08d41f18476870b0a0c13f8384870f0f1c934844f242e1aec75e436d8dda00f48028f312a4e3c7c1578d5303ea0f9a18ccee1200a1bb472e430182e615040b4920928060d7437c8fde858304d40978f14854704d409d8f3884a71f94693824d9ec206047ee41e980d22d040b486bd235a180c3678711069a05cc223850f05461a82092c4ff1fd901a6811824d02c207a429f9023049a05240348fb309ae0b248e583a70dda049468f8d391c3e0ef470a412583d2408c0348fb323965024092873d19e504968119409049a05240f4806905923ecc8e5853f01d6045426b83c7079e490c1d38253058233ac0728579007a3f7c31986ef06a2072451c8125204d0b0603482530e7e408c126814901d60454072871105821a849f386f284a7408c0f48fb3239640f2034d023241214cc12684570c9e07a429f80690aae) (ReplayFast.packedGroup 6 0x11c640185511a9636ac67b85fb0c0619b40bf84711f121bb66a7800b0aa230144b38da917422802237c2570a2a05a423786ed0c0617ec4a346ed9a7e353c00586030aa2154c2e9864f28f2539441b86ed1a5e49f402d49478cd21bd6005838906e21bd448fc42f125d11be237860d0bf6096c12c88038016180c2a885fb0aa612ee33785d2885f002c2a88553172a12ea12bc16702ca15442a9855704ae4c8c401933d123e4a0c697842e923f4cf42a88557264634fc6a78a231a5e0f461c480331b4a360c1e848038aa2155c99180d91a9e002c3018553014a53944a385d303ce497c69f8e211a5e3694218c38900660f4668988f484af15240ef800b0c0615442fd85530cde11bc1ac85d304ae4cf421893e50a6a0d3a12bc38906e218342fd80a5014e095c07d820f006e0f4424d93e48f3302dc622405b80b6363c0d1878910020ffc6d9405b871200cc02d88f510060ffc6ce44bb801615442a98ba488df002c30185510bf6154c33785d308e224ec62a41b9865606e216fc46f12f5044621c8e288033006410181f71b7900666f481f51b99003e68d81111b09002e16f85510aae003c34e800b00ce4c8c30684bb166e49f2005c7990016006448f84cb2a01247e16f8bb1001e1e646d6891e8f330b7c3478687001e1bf400583cf097613544a5400f80161be40078d4b0d0e052c16f868f098a134c3cc941313b2058421849d99ebe28b2007c2ff001d233601b835119e5003e4ec82df131e0b7c5d8800b0426052c7af80d9119a0f2c00780370a7e0b02466c00b05be084c5d88f5f01b21be451188cd1b4a344c0a589b719f60e2401984d31c1a00dc6af4a2d871215446fe8e391a3e343c6db49d9801615044ec82df176217ec00586f90c0619a451188cd1ca6248c689800b0df20e241b88e050066154c2aa84c516e233ec7068d47025e4a8469e49d985be2ec47af80d902ca002c16f821302961a3c34384d30a761e6401b8252927336946a38d548abb1a742a880671b56403c2ae89390ca2259a16fc2df0d1e1a1c6b586fd00160e2401985530aaa13145b88a2d19f6288c6a28da51a2623d409794131af50b7e16f800b1ad617ec301866b13b20f2c50a817285bf002c2a089d884b30b7c12c49d99ad61a3c34386fd13b20bfc6b949d988e2180c2fd866f0aa227646224d6b93aa002a6afc135025e34f26aecd4b04b1351e1c480331a8d356e95082c09a8f344c09a88f488b704d409d8d46885f0e246d28e1f1b6e35546c58ded03f610bc9d942598c1a17ec12c838906e2154422d49d9871227646db4baba4be2eaa491cf5f07121544753455d8712154468d8daf0aba37e22b8c49b024d0b7e1c483710bf6155c1078d6a82ff344c6ce80d11b29002e91582df0016051c17f817e801715c40b9800b0d1e1a1c37d8b450bf60b7c3068e4d04ae0bfc491457180161a3c2a885530d0e14f437d8571042e487c2018d2528b600dc237897b08fd0b7e34786870dfe002c16f81470d1e15442a986870df615c410b921f080625dc01b804508613436686838880171a3c343800b0dfd05fe0758695022a058c393400b801605fc68cc1630a9505fe6c8816f0a2a002c17f817e8973367c6ad84b91b3505fe6a58d4f0aa6155c8078d2d180a501c6e38da91b1e34641a88d5d02fe05d46c34d5d9aba07c46af4da9871200cc3ae88f516a636746bf942d1a29364600581670a95363e6c781f11b21360e6db81f11b9d34661c48033034623d43c28da916a634640888d828017002c2a5816505bf1b741c482df1c5130166028dd8975339dc5d48d9e9a9f0e241d883b31c3134fe6a78d3e80170e2471483b30dba0e247148e1f1aaa002c68f4ed797be2a641898c969d4f363c6cc8d151a1e368273bc13f027a365a6eccd9f0266356a6e3c041007e357a6d9cdc703e236ca6d4c1f903e636a222dc45b1bb229f2722c6030bf639143354a8980ca018c5444e45a54e19ba67ec65d19f91996098813b1ef116363258f66878b18949b2858d0ce107b614486090c02252c7628669078a57620d8c601036207b20c1c713223905e6332818302f23ac242dcf3304aa17fc42d81d4953b1894a764437886e2a72707c0771e21378e7ab817d1d4d374e338937b0cdd34361d483b31c1d13066e98c5e829b13040a64a5794ae34347228ff4977303bc5bf4b51a78a1ba2530c1f717711d264978dad173d1bbe8248ec11cc507b60f681e48a2718046f141ed8a2607b231ec4a706ca11721ccc35f075250041cc4589828e1d2209cc6ef0271123631e95a3230112162468484859b2d445cc413982723b5c0998f0a8417082c2c482cc94af04f473b4a5194a2295c0778a609fa70afc8ba4fc5873651fa658cb1d01de2bb2329c65319613ef657480ef16313eee1db80048e671cccad74fb181de2f125a8cb7901de2d427d5c0ef1929189e32486268e5f1cbc8ca4e258d5638923e9c6a50fa53e7e9188b629a73103469c4f8d9f1a148c28f8c6e9f1b31dc2948cbe9eeb215c3a14f718b323c627b7c21b07aa1c2cad2867b219258927b3c6250cdd3586352961e97b7188c82d4bcfa8d21c025dbc6a5176e1ac46884ae1991a03bc660472f866e1cba365cbdb179e2b846b086ca9e7f0e4c28e89551cca20ac25791bb1e7e2baa399c75711461cca7b2c59921593d861ea8bba9ebb))) (q (q (ReplayFast.packedGroup 6 0x3ab246ec00b14b9050e0058142919f002cb3348c1801624b21b9c00b06e522c60058aba9103002ca3640938016024a430c00b119d022e005808a908f002c9af42c580160b12046c00b011920de00593fa81eb002c07a48138016204a22ac00b08a903b600580ec8927002c24944838016120a30ac00b0c291a8600586a0903f186c18848038c462a1a17dc2fb05fa25da3ffc52512051cce29187328fd72b845f247998162088448947498e9232f46718b2b095e0d147744749801e2c846608b87068a0bc44f8400f801e45348d4463f98da31e45848c75095e0d140f090568abb0d348e4851b191a318c64a811f0c7e0e4c58a855d0f8912ae4278b7909562c52393cadf161e03bc58247238726109a37ad60d02fe52d455a8cdd14622e6a379c2db03c216644f382e28ddb325c7488b788d3b07842db469b848a2c5454a834b2ba91a5635286af196d1a3e14786879dee440a336c3510e0118361dc81f70009180e30086090cd117ee36a864d222a165c91c85a68bd70dfc0e9457980161b4c43a806d02860e7c253455d83c215522abc1e129e5155633f8ac28aa7330c63d8ce516622fc42a8c2930f8910be2178cec8a3b28fc57b831315b9139647288c489c7190c1a58f6e89773dec67944b9986630545808c5116d612ae14787c489335304142822b1fa60d7223ec6b10d5a2d8a238c00d178d11be5e6845ba2e62eea16bc6a52c3e224441f87070c6a168416b88ee8863149c8cc442f9806334c94f8b4687a348d427441ab8356531a1e5ccf517bd0e862a785a111010e26398857883274364462418d831606347708e851eb106460c38ee0831f06440c78193030e066c751418f83222ff47e1818f1d8506461c483a103223efa1d0c17b030a3aa21c4cbfd200105e619b817886eb147c69c417f851e05fa16fd63d111906c653181b0831b05ec0c6409981323b02133c29313b509661d98eae84af1a9451441ad849606b20ffc5172059079e234884683bf05c4ad6417f868e39aa0b8c5eb09c904de3578860822311f40eb40b78a3a1c8a02dc33b1181013e04b8f048067147473240198c462372007c52b1bd5002e007801902e214fc019804b008a1a6c34784ab00162a240238d771a6a384c8f88e308033002c0078a890c0617ec33480188067002c2a88553133e26442ce898a8033003c01980450096002c5448d3516b225aa007c267009e003c00c805b0bf6180c33580e30796252c0a4893124be05fa02dc00b006624ba027c137001f00642a985551a3a013c30185fb001e368433480338016154c2a880b7188a13f4626400f9a26013c007842b0c0617ec334838906e2381400585510aa638e470f80b700b5003e02786030bf619a40ef800b001e00cc497405b80160e242a8855307fe311462687ff09fa1fac9ba8e12809f006400586030aa217ec2a992b7097500ce00585510aa62e442178ba11b95003e007804e8033003c1c480330c0617ec2a985570a8a152c6928d0d0222283420081e70a6a07fca098d2d180a277402d866b2c364a0c49d8019234e207c21884b883ff003c2a58111141a180c4a7805b216d079e007854b009e1514692868f0d36079c59f853883cf003c2a5804f0a8a3494347869b0a72129c0b6837502e5044634a800f0e4e0e240ef81110016247a0efc00f1c5d016e005805a82e32b1c0058a890096012402385531c5235ec4dc89e31c29003e007804b008e002c347869b0a2a05c42558fb505bd05c6005800f1512012c02380650aa214ec29e8ba3158e077c4bd817113fa2e8450441df958e002c544804b008e15442a989e51406285c27e817082ff0e240198da51c72373c5f48d1308b60ed43c689be826f002c2a8855300b6174a07dc01f1f2d038e06e83cb12d1016e9539226808304dc071400f801e010402d8b450a82154c2ab816701f62ea494180191b4a34946868bab086103ee5a2817e8083003c02d85410aa2155c0208d251a1a2eac1438285106e074c69f83d080b7002c07d805b001615442a985d302ce35741ae40fb801e002c020805b9c8a0d72020c5410de61bd2007c603001e002c2a885fb0aa6010495b86691c722e843cc40418082180c007800b0c1a15442fd855326f2174c12d825906b901060b3800f0bf6180c005869d0aa2155c0209323256e0b4c3348749001e01042a8855726461a74169800b256e37f406c838906e22454109814b136e2eac6db86030bf619a400581e71aaa0acc6a38b9f1b41010600785fb0c0614ec005838906e215442a9855726f2174c702835d02ca010499e940719fe34bc49c404186ba002c2a985510ba60e241b88e05014a03ec78683a119fe33ec6a18d471b49003e6a7800b0aa2154c12b846f02c6003c02d817f0082367468a89231afe368493e8081016e08d4988404180b6344c020417f9a96276202dc00b244a0f0c5d585530aa2180c2e994e524fa20dc3278d4f1f1234b46028da91b1e344c02d40419752353c7c4925f0032371c6d4400f88de077c0b182570a2a145c0058551100611c40078d151b3235fc78d8d9503fe365a007cba90c1a17ec12d817f1a9e068c3c28b53001e12644958edd1b52010468b8dbb09c6360224ccba90bf6180c336860d04b605fc6a7800b07120dc42a885530aae1a1c80781d70932259c3768da917222e7c2ae83291161) (ReplayFast.packedGroup 6 0x1454613825f0a02145415a8037039a333462e869516060d142748b6d053210442a4851b182e138c58189ab134e200c543821b084e02c43238cdf09ba02448b6827104e634ac69983ab1bed13a658183450816143428b895705e20a3ca8e8c5309d20a14b1c857289d3200c543832d120e305a271ca310ae5104620082fb11b20d74113c10d129507362868c41006f0ad412f822708220a1475294c10ae60d740b2934b014e07345188e0f006e2312208c5150a1a140420884e915e629dc2718c0689d327b434d4411ab3a0d2428686af0a0228a438e888b218656a49849120844f097c15a8515082213a4142835d05da577c19b85011112089c67c840b2b49089e20588bb1186089c55395a5114e16641478bd2918756945eb48898a1a2f040068c3c88230ad428a841109d32ef40068c2288230ad428685012b3a1abc514871d1116430c97e852f09cd0ad612f850d0a2a1404274841124ba230c15a437d97ba0df454a42b58b1628a451b83390d5e2f0457b833d056a06e452d458b993a2adc5838bf286272f8c19d8312882313a412f834f082222242a444118a1a145428b85010a7a1042189cbe306262a7a208c34f07d6577c43d858b1c7651342df91f70da21a24182867103ca00840128abd1f2e10422c5c51b12ae162c516840b0d5e0d245118bc5062629fa516c38913fb29dc1898bbc8b17309c20586af0b1627f45814a298c4629ea274c25f0a1a279c2a485d109d214e44ef857315ee31046058c392c1a29ea4afcaad12bd173e17f8dbf13a6173c4af45d1a89a16fc368867106a217424f3c889080610043368eea89d3097c286851712ae140428d853d09d2102c357853913be201c36985730ba20cdc4f389fd1446303c53f84e38c46138a511ca972b4a227c98b8b5a93fb314c4ae8b6c93cf2c0c57d8e89159513a629e851b04be143428a85010a72277c40386d30ae6174419b84e9184e307c603960d14ed17461ac8357050e0a2418385d11e621a2c30190d28ae73a940b2849889d32c7c58b8b05159e2a5c44e91710ea613a44ad814f0932290a237c6bb0b7618b4aff4411811a05a212fc41104be19e219ccbdd162a0ce45bc425f8822097c2868c3a84bf104423784210a1a1454280825f0ae5270e5e089af81de0df455945738a2a143460d89f1178203bc61e44e79eba2f42255c9af165d097e30d8707109e12ac35784e704be2f0419c8b6084bf2c845698ae50652097a273c6cf069a4ff41ab929706b2472430482ed0df6060c2cc828d09ce30a40078c3889cf31b45848c7508125222255c84f162a32346318b7909560ce464a8a8d17b910462378411084215cc28685170a02102c4e18c5b186603bcb2085211796203c273831e93871b3c4278b6b09721adc32693e71fdd1d1e5928aed1be22b622b9c5150a2e3092208c46f082215cc28a8c550e8e270c610457388de15cc210c5350dae499c2a4872121fe0efca2c9133084115ce208846f0a0227c44fe86af1446499c28d89e702a215ca4f3c61b13cd288e50080ef18262bfc4c38c4e94032efc5dd8f3f178927f623789f10a2a140460c8bbd15e61034290929c8d971b2c5e249f1869a0c7c1ac92bd28f233ca2b9d2352add10462378515082215cc3a38c21185e3cf45e349dd8bbe2f123a3c34d01661d1a208c6cf0a6a499c2a484110e42048487f802728b115ce30d846f109e1454280857313ba27944f88521177d27c630d89e513cf240c5dd49e58d5e00d4afb8b5e93bb2ef45ae833915e515ce42786cf0a1a1454280834d063e4ff48e4874706b20d5c94b9289029e054c0ab86090c0e146c29e81830df600ac146869f0b324dcc1b790e90ae63a04974882b10521d5c89c889513ba278e53c895b16bd2776abc893f181e4b9c53f49d98a42149463045738d7618b437f8573060e11fc4a680a71baa49c412d46798a2e143461f446f8a2e14342378c3f08de143461d89d908de143428a85010cf2091428091408cf319e4379c6af228119e637683492282386c67386791142227c58a8c952376478c37949d988de1434620495d851e33146b647d38a4e1f4a237c5150a2e14044ae89d908de2f2caee8c2488df11bc5e395dd184111be30d89dd081620b423749dd977a0544218403582a21abc14883290e4a00d444585f525d527664ae85150a2e317c61385df179926de17f8dbf13a61c04086896092bb145428b850112ba26dc4ec840b06921ccc4ee927718a9277631b89db8a4e119a399c733182927667418527220622743a98c251846358461049b98a4a305a4dbc5010a2e14544ae8c2718be316434a961f1116209488645a382c6168a4aec5170a0225744db89b90a4e0d2420589d9081618dc4df868f8d1e2daa4eccafd16ce0a3c3228f00937f18dc23349b9936e257428a85170a0230945ae8e91184126de28b8515184e317c62c861b0ffe305a4b4cbcf06b92576286895d1b7e0bfc4e9810d0e02258429c854892cf3d5453343cb879631524a3cf53186124ee0778b689273102c10e80ef110e146c290904f186124c664081e1161d19b6704866c925f10bc2908cd286330c640f4418386a2434a005c00b0305196e005865a925b002c67e448580161212495c00b1d6d248e0058f288cbf002c32f491f80163d4248ac00b15dd161e00585868acf002c2b348ef8016)) (q (ReplayFast.packedGroup 6 0xfbc61685f5264104161a4873112f225ec4ba861b1c36228444e88570ea614645af84b310f23b245df850114f225fc614959d1832041461594a31862132c29c8544820b08ac31b862d0792096c9a5810502da14767c488c4820b0294316822b02a605842219065038e1664082425b8c6e0d240b7825b04ba3dec137835128f208141f18659138234a410182ef1d690f26363862d04564334944927b02a6055c221802b0792043c0b0837f06a6253412e93ff1cbe0f3c71b45198a322efc4bd808712fe3064ace8c288a331cc4185925d1e3913a62d4960105320cdc456915e89c725ec4da8069185d13760b7816d26963e2436044cf92ee252c33744c78a3e077a261c54f1de246a225cc5a111e5124e11081e1176510c61028b2687930a84349814702c2058c08a94570612216c4a684cf0eb60f2471b442f956201a455b40918986131c4a5400f8746003c26384c30a82252c33985132ca60d749a9821705324b6403d80912475109e0bb8f068747003c29d82730a2a3ecc950831886fb51e41ae43398a3219c2191cf8d29f10c4e357961e84e709cc12f84c50a1a064407b84d509a6132c29d8313254201a41918c27254201a42568707186a271c08f8c410a4258fc6b8880f15022db2191c2ff0532274ca28806702c608340698252862709cc12f84c50322132c256850122821abc60c8637228219dc4eb430d8a4214ac63b41918a1a09cc12f853b01ee4f8426584c5095a064464b8c8f19663a0c95489d68323316461784090a5a064415ac4092c7e275c40785ed24210646596864513ad03de286827304be132c262853b0a0203dc9338069031a064458c8bdf18ce261c65341918bbe27745748be70e462f520c6cbed197e31dc6708551165903de286827304be135426984cb098a14ec2808191031a03dc2c58bcd061a0cec15a430d8626148464942b58d5e0a4cafb81b9155503de9508501058207a40a78163155e10c407b90eb0de61bb20c6c50104e6097c26284cb0a1a134c26a81911cba06346008cb30bbe162a0c8c94d2ca506367c68ed70d5e2f1c2ef83231561062e0c58191031900ce1c9803284e7089c26a84d30a82252c4ea8672848b33b40778bf0844f003c0e6825f006e137c28685150a2e14044278c25044e091436a8e2d04e630fa122c25f006e15240e6884f001e137c28685170a020914716855304e724bc3548fee848b137c349873d111a26c41ac400f839a097c01b800f2392499c29e86d50a2a039442f84df0e221434278834d05be091482191150bf60a6c10495370b820e740118e9f2039091601281111025003e0e6825f006e003c113c53d20aa1a4c20082fb06ba089c167400f839a039412f8037001e0d3414c8f2b06ae0d6419c82fd03d9003e12f80370a9209c4007824509e2073428d85150a0209cc19b89fc84e713c4072864b0e2214343d5835706b21a4c17e814305124364139837c848b143428a82450569003e138803704be15240e6864b09be1404278800f061a38b41d18a01127229e21d1c6af2bee28021bec4d102c62af408882d286730c7c7958163035a0b4a007c03704be13c40e682710a92137c28685150a020c343d58e2d05be1fac27384ab01620ce4007835d21b2004c0b1837d095e3aac74c81751d7d0df635789af17dd003e1a886710b321abc4d7800f17890ce632586250b1a19a41a885c92caa2592186c4f101ca192c388850d0d261cf41ab835905fa050c14490d909a2058c1698273035a044418e8abc84e71894762866884e3097c13881cd84be00dc28685150a2e14040e6830d04e6499c28d86d509be38b421782571fde3092186c1cd04be00dca4a90c50a7a09cc2df895e84e7145c26f84b8839b097c01b81cd0a2a192c26f850104e60c341be93f724ce15244ec86cb23120ce40a88285216e0d742cc93e5114a0ca45be8dff159d0df6325851509be1434280851b0a7a13c419c834d063a472430086690b323a0219cc9fd068a2bca186c50d0a2a306a15ac5150a1a137c280853d09e215741be427389be143428a850104e60ad429e93f724ce177c50042b5835e137c2a484f10a360ce415a830d13ca2f0c5dd8cad0a9a04da19cc64b0c4a16349e4866904de1664312840b0bbe28041a6831f063a4a2494b814f043253b4ab7837110521d5c40488950882278c257893f18260d1466f427389be143428a850104e614f4201840127ee499c05c83a30fd6139c255852b1dfa02c42578ef50726338a139c1af09be13c413989c3056b192c1a6831d23920d641ab8601050e383c2ec866884e7192c312858d279219a486c910f0b3206bc4d78273069a28dc3f584e7178a1f1425542738e9218fa0e6c25f006e143428a8501292a14f44da8b7b218a0cdca4a851b09be289c4af84f10b3216fc18681cd13fa0ce20e6c30d0e0e0734205851d13ca2f146b68b4c839b28dc5e081b914f500de28b803718be00dc28a8517184a140428b80370e66140428b850d04be00dc13982b501ca28e4676871508220a645988549117e228444f91bb23c62044b098cc3092631ec37a81cd19c90ad661f840b0a4e2dac580828f1dee4642139c25f04e2097c01b85170a0209cc20582b513ce17442a487030a361a3a15ac40b105a2f2a139c0370cf109c64db85cf0a91073632486d91336168c2cb4037806e) (q (ReplayFast.packedGroup 6 0xb2c7c4812d2a6e085415290d913f611e44e085b705ba3a847c08e57048201fc04f41cf8af60d8c18140ed825a54dc36a864d0b2e0f0ca45821521b2073c163856913f61b5432692670e2208cc07286d50e22248c0768f8929920c0e2b388c4846703940b4888121ba23ba096c207086102ae43295fa809f0d3402786d5178a1b5c39e868306a20cdc055828505121ca45388c0315da2fac10d81e10c82047c18187a523c64c345ab82df063102ae1a6804f0daa2f14887873d06a20cdc11980ab2212174c09684fd08a62fd2096c12d06fa0db2055c26f18062bb45ff869d0b4202ac4414233809e1b5c341834d024e37cc9818bca809f013c7c482330a2e10da229c5a10b362fda21bd631131d08ce1a68bca84133dec0b640fb825203ec0b4404f869a2f241a6835108a62f1419b804f0412499c29a8517205658c46858df309ae32ec2a54209a4ce4364235853317e208245ab82f1138108263268209050609fc2fc8b270596165ca9b810d128508265ff926704de29c430e821b0a6a2fac08f8bd90162348c2ed404f869a0d442298bc521b211ac142804f041205360a688c4841356f45f5878117b105361438289050a19349338711157a3a7c1199237041254dc2dc8663125a17044a188ef0ace4034366810b0299013e9f79617009e2d341788436809f08cc027863088d72bb4575910915ce11ac14293ef147a455c56481bb05e23f847658f7c88d744245738aeb15d216a44e0906305e2085441c8ac925e60a2a229c34d0afa114c5768aeb22122b9c2ce968d0ba6436483144538afa443c86c869c81470d340238045009228940518bc50d3a23b2051c351069a0cdc051846a8263131403440a3944a019413780a302620ca41958453044211b450d893d11b647b462a90e70f4e0134504446d8092011402380ef092e0a14236869d1395125e0248045008e1a74468446d80be0124022804700c6019414590e708da1a7449a446d844201240268087142e280c0f0859d11a63f9c0bb8dfe88a7243447488a901de47b447c8087121104c602f806308da04c4488890d01de114c47c446d80be018c50d8a1f01de272c229c6c30e524c0c145413184420a4c0f0864106061e943d191e321b60bac87b8049008a04c2051c293144a012402291070146287c48881e10c82088418187a50f46478c86d82eb21ee04c641a81891d65028e194832b014623a4454884f23da2424043806911f223242ef890081470cac19486cf0dba0a4c022822108da27ac0f0864106061e943d191e31096436c175858321ee04c42cc820305f21bf422987c901ca1dccb0e954d02ea028a236c6cf144a007403188fd11a2039442791ed0dfa285c8b580872a5111ae023804508f10fbe2568f3a871f0e3c2d2886c87931c1c5ed430386ae0d7419b91f485b3011c47d42a988ea11ac7d74271a15211b47d4425b81ea04a20b8c1710d0d077e883810503be096c8158c2284b7096c66b93ef0e5257b4b0b945516ba1a8c2808c1b051e1034263425b84b6145c81596892c622d749d08a7684b7145c81592311839077e883810503be5704b468c5483bf041420491070c6e077c12d84af13ad096e2048709133e30f44d488431792311c19e82930a9a1acc81d889f22bd077e31b81050812441c384851f03be145c918944f188e45dc8aa41df8a3e102435484af233a332444f8811107e3e6c71286e905b2077c28096891f3d04160828c3304b62bd41528105186609c4b468c2e84e32d7c0d88c35020a30cc8838c312056442460c8c2b05521cd212dc57516bd06c60828c3325322efc8838c3120563d4a082c97b020a30d40d88bbf04b609c41958a7907920c0c61743c9820a30d412d81b1177e01a4043884f128d09c60d88bbf07de0f241388c310d4a530a1f7c1b1177e088457a43c984b6041461a897b0c36188c6178a790607192c3ca427184b6041461a884f04e2138c30f8c2a84e3041461a8c090d9e096c734884f183201a44838c2f140e30a212dc25b185e186c0d88bbf16be572c57a425b96be096c53c81b1177e087431183290d62530a12dc105186a192c0d88bbf16be0a441948af5067e125c27890b70fae0fd42cc87f92376302416d92a5185a30a40f5c6d5199506c60828c3503d630bc1a691c9185a302418e81b124e22bd405883451ccd07ae12d8105186a0d348e48c2d03d630c492c85cd15e907ae0828c35069a01a46048af50162041461a91c9185a25ec0f5834503c23b448c482710a95096e0828c350d4a1ac46188a2116bd0646352949a820b06445df82931e3a0414617834912f612cc5af83031832580c74b8a7883230f2453c819104de2bd410d8c0904770d2489a93b083230f2453c8105185e08ec57a8645043606441fa8661181214bc9d888850162583445081db185a1fe495a964483232bd43228105185e08ec3128c2b0d5a0f2453c8623069219c42cc8191186256a43e1832d16be0a6445641918b320414617834912f606442df8547185a146c43b423b879229e457a8105185e30249d888a1227235d4321852f0c460d2412d821b2c1a166444292bf185a076c8fb9639186230aca20823b22dd0f260828c2f050a18a4a6081b718122bd49d888a11aea46ec12d859905b645bc61696391855096e60493b111421fe405886430a5e19c433583f50c92) (ReplayFast.packedGroup 6 0x2ae6678d0316861f14642405b814614cc0d9864f2c9e01a2027c04f00b602ac32780a32c9e0e8a055c20921b202aa027c05b015a08241a6800b00b604240568233066e14047c481170526143c0d781b925de1f04114930d18aa0a14ade804e84670ca419582090a1e08a6528828517723152104cf892b7e0822056c0ad21b20b02056c10900b6002c1a6853721b202b423c8329171a2b543c08b72815b146c14288c5029e11e438b8329065602b423b879914b1042602d90d902121cfc32582c12c9e0b7a084c05b21b2564c16f80ab8a660b0202dc00b06a20d3419b805b04660ca4195822906520cac12e822104de43641328109010e02aa084c63b0c3624a45cc8b6f124a02c495f8edf1d8e1d6409d82f310de205475a865881570ca419582690c36436412e822104de0b340968109298e02ac07784e713ee27cc05892bf0eb221bc31d8edf1d8e3b5440a86590276077475a40ab8c36326463180b101563b7c76a8fab05ba499c91b8f8f1d4109a65598a5b01de021c54a422980160d441a687110c960a145598a5b01de08a454a4265844209bc63b8c55172e2ac495f80ef0f46325c86d811310a60b2c0a7824f02d109762558b1515a6291c0438285165908ce00580a3069a436438883371ffe3b9cacf847902ee425c7c492a31fa21cfc8df80f1122a225cae6861704c9082e0d992a109fd016e105805a84534a2c349801284170a14005815105261c34137833709be43641058329065608a411090f70fae1f5489c92bf14aa2a2c54882df023e10343528d79207508a60a88a411f42291452583d5081a1a945c9420b9fa23dec23c40ad86520cac51d405b8016054414980a306a20d3419b820b015a08cc62a86a504ba37ec7e8805b06fa2c8c29a822884bb0ca456a81130a2a0424ae642338c36054413790d90466149431c8515010e08a429a80690a960fd432c8867061e2b441b042338c362c3c35292470652021c56640ad80160544149826f066e088487b87d70faa44e442b91e3107e4afc119861b0c76514c13591590caa196405681db03ba07842cc83b92a6e263449886a511ee5422119cc550d4a08ca128c521170908ce19b800b044209bc149815121ee1f5c89c92bf01464364114851b0a6a22d42068c6e845306ccb318d5a84170544149826f0416088487b87d72272215c95f822918aa03bc63342298c3618ec8ac865503b607842cc953718ca03bc640420b84163ef462a420b8c361c9c292890315e503d607a90de813f08840a8840d013d0636336854a829b56f4b27409fa57e0f5441387a280270a2414280e50226004c31288b111ba05a2045c1310a6606ca005c0a306a20d34005808b013e05346f9818d01ee43640c984c50262049c5f38ae914da2d545ea811f065a33620c9c9690a9506360059107069a0cdc051808b029a37cc5ff8a710c3a2bb410d8aed04de43645ec818d026206ca0c6c0b10a6614d45f8812717d6176c08f8d22829b002c051828304fe2104113866d109903ee4338656813f002c36780a306a2039442786fd042a027c1418840813f002c1a886cf01ca1bf4427808b220e028c1a6826f066e51a45c7880700d22ba45ff8a6d17be2f5407b821b19be151c2998bec8117002c0518351050a0a241438841044e25a4426404f9ef603ea005c0a306a20d34027800b01162f1436a926721b21c5c299809f029903b636a864b0e2254dc2cb874f0b820e7465c892c8117002c144804f01460d3426f808b15c6047c0768319254206ca076c34d15c615f40518533013e2b7c0c983931d3e0e947d4408b8afa443c2a7800b050a192c02780a306a20d34388826f066e0784076853321b2022c2be910f050a0d440f0904d1cde3b542db82f101623e2448a8b4f0c4a004a045caeb14de2f5c5f7821b0c46176a005c04f06a20d34137800b221e2f14045818c8367089c2a2418d81da07845758ae90d4a168430d863522c6195428088690a8a20fc1f740ed9fd2417c0bd81851f960df476a408b869a002c5e2910f06a2028c027808b0a6a14cc1d1854b00d203b2045d4672312022c04fcf890a6a0e8c104408b978a14d429f94830116027a076cae917aa2f9c2ab818c813f2f145758ac117ae07840588ed28117270483186e31b71002e1a6835124ce436400585a72a6e42640128f8f01d9002e1a68351009e027c326926721b2022c6858df30366082c84c8a63004a0484462800b1579082e36a864d24ce165c2b881cf118906cea4586d50c9a499c38b856504a206cc2cb85710451073e2998e9f04d106ce36a92670e2242640d980250d42048446284f31579022e10a834d24ce4364141808b0c5a55044a19237004a0484076c8c50a662af2045c34d06a2027c326926721b21c44076820b0786073c119891f011640341b4959307bd08ce93382291f1250bc7c7422988f227042db82dd1f020ab45a641cf87861c444678535201903b607686d50c9a499c86c834d0e2248dc2cb80250452081430a825d046601dc0908387077a073a119c205045209743888615004a00840148283069a370ca4582330ad6542c2c3810f089a3b62119c5ad0d8e08cc27783de8467073ca80854a839f573427a816c81db0f3465d409f8daa193486c871101ca04b4a9b85970786522c07682cb1026019c7c4829b013e18b40e7409f81da))))) (q (q (q (ReplayFast.packedGroup 6 0x2660238ea10117058404c405f802e3bcc0248ed503e200c400380471d4204bc0258ef9000639248248241138a3a34b0e842b026a115c5fc8efe802f012476a81f1008e3a84097804b1df2000c1d480171c9241241208858802f005c0458e8c802f012476a80471d42018402f806300ca032a003c0491daa011c750806100be018c032818d1d1a001c82480cd00de005c76780cb938a08d44b74017802e3b92003c2a5008e3a840c68e8d02021ddc3f6876d0ee600bc09781591dbe012c77c80491daa00740018a611e12064c76782bd033a1d749b08ef306be001c2ac8378800f012476a81f300de056476f804b1df2006c03181d3264608d472480cb000e523437c8efe833b012c77c8061003a018c69d83a907560eb47798efb1dfe4d8c2b7935d08a9064e15280471d42063474681010eee1e44017812f00963be40248ed500c2018c00181f1034e20f40e087bd234e39242ac8efb075251cc779418d854a011c750812f02b23b7c0258ef900923b5400e80650586044c767818d01163924120877d07520e0c779418da092022e0b0808a82b301240238012826b0ea41d68ef308ae3bfa04cc1751d61001e0f7800703e63b7c03783cd01ba2332003c3ad1d8e04d404c802d000607d43ae878d000e10ac21e8ef3267e3b3c158937f0ab24efa003c00301323b1c09a802d0eba1fa45a991a70eee51dc3b18c691d9e001c1528211013608d435f81d91de615641bd410785660402047c3b7027e1d7a042c44b0d41020e20b8ebc80df3fcc0378db10bfa064c7c5818120e251ec835818d011e056401f81071bb6375c47a819d034606bc73c87850f122d4c40092ed013a0fec1ff861d010a020c40a863929d106be0fe81f720620814823419d80de4d2c2fe4193805e00b479781611cf106361db83ab076241b48349067090e49220a6c0f124420df2037c06f01d348841ae406f81e23f340bb8edb01d23cbc00f814d20da011c05a806f01ae41ac1db812708d21dec113906e829b15dc0a64159817a02d20a6c14520e205ec8978fcc820f04bc09a8f8b1f123cba065c0cb1c46041a07dc2a102a6486a07bc53b044d03b6333854a813f1314369809f0c221a24562870101da19c4200840308fd03b6262809f0e02084c36986110d122b14183822712ee152a055c5270339027e04f84df098a02ac01b854a8157027c26289e681471af42628515247d027e2df89df09be13141f5801d002e0b64346841f07be26b404f853d0cb6284410c89a50e1225cc4b589911316260c28195af0c86153c30f8d7c813f131420f84df135a011c369804b094e101c2a5850112d6260c1a495a48117011c462405b8da614e2027c43b096900ee32081e12a75004e76a82dd1d41002e1a88013143a004c883800b0526028c027803b140e433c045814d0c9a02aa01dc34d0146004c02786cf01ee433c29986070366151c27b84d50d1200ea027c013220e1b3c005829301460d441a6826f066e016c0a8809f04424bc43eb87d50fb244e43ab92bf01da03dc86c804f01f631844ec811f081a335207dc5032ade146c10540ed902231ac07684ad098a58fc63840ed8d9e1bfc11386a3009e57dc638409f8016016c0a8834d0146004c883809f163a2c44a91882f237e0ddc526828304fe21044278227009e1d1a04fc05b0026002c051834d01ee013c0c6806909aa134c4a58b231e7a2c6202dc337069a0d44051800b0026441c149805b16622c5435780f7009e2c84204809f00d21354269894b1659027e5849107166209bc42787010326152c5698599050a0fd41948b2d2aee178c31c80fa80b70d340518013220e016c13986cf044e1d04262864d0aa5016e0058221066e004c88386cf05261c34137805b21b231ec05892bf0f4a1e8c86d90f7029e05b47c487e50a3614d4661967d26724ee4691903a80b70cdc051800b00261cc4137804f00b601a426a84d31296253463b842f0656056202dc18d0025013e26285350a89004e0098b89009e0cdc1a680a30016016c009809f168e03b4658409f84de027c61f40ed8a6a12f40d9409f84420a4c97887d722724afc60a4015a3122312009c015002640ac7ad8fb32d1a4d24317828a8027005495090d90582005403484ad00b6013c005829301460d3438883370a361cfc39e8013050a02b411b811f267211ec40788170f8e32a40ed80ed0aa605441b0401399d22d0c62a80130ca5005602d81b90146089c2a583f50e7a1cfc027800b069a1c44119809f19da32245a38151002a004c65a409f80b606e405182270a9608cc28d804f00160a4c19b809f16622c44592815107aa047c206836109da1f0440795f505ca1b8423d409f866e09bc1a6800b009e016c0dc851b0146089c2a5823301de027c388873f0e7a0fd40d782930442004c6618c7b0162191c489826d0bee053c0ed946902de1d3c48f409f993608dc658809f18d506be0778293035e0822119d68d2c6208a66858cba841308dc6588c6b0f8a32aa0d7d02b0aa605440098b110fee2c9459e83d511e61b7c85c4013852609bc19b822125e21f5c0d79139010e004c14b41b9814606ca0d7c7d70faa44e48f192bf18e232245ba8109823e4c3202dc04f00160a4c05183510a6652a493381b300b605340558289050e04240a4850d0f2d04262998977157102b626684c91295) (ReplayFast.packedGroup 6 0x510c53b850106222ef4237826507ea307460d9177081a0414262854a8033307c524804b020e309460f87090c9e16642cd85a1183a308c35d801916ba1ac414781e1068e1cd4246889f23c64c5c17584750c22041200ccc1f0096166c60e8019177a18dc5188a77043609d40f0834722921cd200cc04b020e309430d8c1f0c6e0d041f4801916ba29dc09f85990b36039a09fca49183d041e60f804b220e308c2d08a488097041c8838c2318424fbc5ae81df183e04fc61384510c962ef419d82f115e6012c411832714ed04fe0839107184630849f78b5d03be307c1a4828f05e2442460e91bd15e5041e0ef8c1f020e308c579820b184e04fc39a834b113e478c00681e102fe2ef482c8b5d0be63caa09fc107184630941058c27066e077c60f8c07071e2bccad4889f107e22848dd87f922721904610896d12e202c410f852f020a04fc1fa9189254a3c1c2988c1a827f1a94111806f0ce2166438f86e523d604fc00280bd01a202e477d42238122003c2a5421f81621904296839323520fc41f9859907ea17d496186708417077c60f8af31842137c60c81e104160d345de82930f8a301a105cc2109be30640ef8c1f2182301c29994f31835041e6108107177a289c6138af31842027c60c81df183e249c6034107984a077c60f854f1842082c61382bd140e30745798c1b020e301a105c1df183e308404f8c190a5a0d0c54b889f23c60a4c4858af283d7140413241df984207ac1058c2703be2d7457982d5184611a435586490afa088c60e821f0b32301c1a586450a5e02c48c888a11aea1fe44638a7729ca0fd439d83f10bca0e642af42238b72087e2c78c068417137c0efc20b03be309c36a8c1916ba0b54611828f0f5638b419b8bbd15e6047c98687c121b621c49788c252c66306a105ca7703be309c36a8b5d05aa308c3d58e2d066e002c5de96392c4e30720efc1df184a30645ae8c0705aa308c35586490a52190c79688a1113a35d43a98ec914ee0a1485b96390b3230748b7871f055a4852008c0110c920da4038837a80231924200801083d730840f593ef184907ae16a8c2304162ef40f5800d184d07ae26f81ea841707ac36c820b1c5a309a105c6d901ca0a641b98c1b10c2101c105852725b23cac0a783370e6e22748b8821f09d907ae0f58c27072e306416a8c2304461a440068bbd07b6188c7b943db801a2ef41a4852d0d4a1f9c956422381ca217c60e861f183207ac613852d05aa308c006811f25fa2ef444f829910c2204435c8407044612020f5c1eb072f301c60d83d51832148416a8c230d4a1c1c1ed8c270a724ec41cb86431c66228444e917127f2053c0a88bbd25b2425c10c871b10b90f6e36a83d50a42103416a8c230d4a38b45de81512bea4fe216ac5bf0da2189c8fb8751184a0f6c61394951996027c60d8c19180e0f5416a8b5d01ca38ec29f9417126619c216ad0c5066e525428d82d5144e2ef216ac15105220ca416a93f887b747dc2df864903b642dc53b8af30436221460343c38ce2152c144828703e10ec61ae800b06ad06e629a86d703710eae29a9266874709a46e9439d8d563772064ca6b1fe20324730438b8b7e0e1e36888d487070dfc01540ad8a121512003c007015903de00380f68367001c0d9437d800e273200dc0070035003e003800e806f001c01b42fb800e0bea048c0070121073600381cc844f001c113425f800e097a1bdc007099d0de6003841086ef001c1d14273800e09ca071c00701c507b600381ec86d3001c78f4361800e3c3a1afc0072c350176003805c8633001c2214303800e1dc216cc00712350b360038462858f001c4dd42c3800e105215ec007136908b6003822c8563001c20742a9800e175214bc007134509c6003899482bb001c0ae426d800e25fa134c00712ed0996003896284bb001c4b04233800e254a105c00712a10826003894c83fb001c42641f1800e21020ecc0071295074e00384a883a3001c893402b800e00aa03dc00700f506e61a68744835f060475d419d8c6e0e2a003c96b000e23c20c9c12f027a3eba0c6c61911ad05c6154827082b3143404c413584ea01ba083c61f0ec9011628a8a8e800f0114058800681eb05bca6f8172819b14bc2928cf081974d348af404b852627ac02592d2813314cc27d84f90c0e1a449e0408b9ff23f3c0bd908280cb400c7768fd480c7105c31e40618d6e102c147817080bf03d424892a080a712fc034404b8b323c8a024c2992049011e8e684a6803b17c49fc401b8d8e00ac1bf8a9c802f152c2a384832849001e7738ec700963be400d8063000e005c76781d10fa208d42ac805f1c9241240308e8d003a3bcc1af805300963be477983a9046a011c750812f0006216200ec0491daa15bc78481f70039018601687d10ab2018c00d81d1046a011c750812f00963be40248ed50006587421580611de615bc22b8f091dfe07dc23983dc80c3012c77c961d026a10ac016800306be0dec3f480530eb9017e00380171d9e1f44031801b03a2012476a80471d42093c03781f3019a017c0458e8c80bf011c750804b1df2007477983a9139e231421f81651e0500760258ef9008e3a8400e80650ade0e0c784842b2065005e0238ea1025e012c77c80491daa0184031803103e2005c779805f01323a344e28107046a1ddc1ed87bd1df5)) (q (ReplayFast.packedGroup 6 0xd3a1fdc35109a10d6e01b835a87e3097c2a543ef969a1b7449d43eb80d6312a1f4c52d020907360e683d8878704f48ee4305813e0c1c18283c304d250941ec43df8e122afc88143c3860e09a41e143dda8f60b021edd3eb04e614eca4a8c5f013e132c2a082730a1a041499c84ad006e19c42cc85bf18a2223c60a43d9844e152a1ebc6db10c10ed620687ee8757150412f439d8b2e508c2c84399970614e21b7c36f00550e5e01b89d283130a4c110864103c20b6c6ff938d10a20624465438f806e0d74182830704d200dc1ae86cf20aa19c437c80f70a950dee01b835d0a020dec33886f90a950dee01b835d039b0c1c1828268806f00dc00590c4806f0a2414381cd006d0dce3868eee86d30d1424943178e160c5a009c0131dbd03b60a9834e806f07c401b80ed0e010736143828905fe0da40f881cd03f90da6183828704d10d2e0588b7686832b6c5a5832d149d0cfe7c082411cad0c9e19d834515b903ce0908127084603cc46042ab8a6a0aaa027cfff009e3e6423c817524123f420a6c01f0229013e7ff804f212e567c0bd814d1fa1013e0278f7b009e504c7ff8fd102ee5724773404f9f12122c24d908d1ffe0c9c7a19093075a3ffc09e8469009e03dc84a4327818e03045518e7c863f097c2a242bb987a140c62d42ab8dae465a14ac0290bd5013e40e804e84932d3410fc0870031077e55085bb05fe077a10ec7c5023e14ac1c985548413395c724817d1cc506ee0f8825f03f903fe37f84d504120d72040c33f07aa14940a887650cf619d433e8e7080d70064035834116da020407f855b01021ad43fe8c5f231a0d2c040c503010103fe0358b6d01fe0da440240ff8d6a1ff462f861f01fe158c1b4883a81ff1ff462f861f08161ad4222854d05660aac392890f112102761eb83d90e9502063fe8c5e80d70d045b686b50ab21534385837300d6102c4d589a7150e2f3431081bb05220c9c10e821f013a26cc14a8201010203fc15d87670f690276205809c8103087419381bb0c42102c3b0876b0102092404ecca50f350206040809c843f102c2d783bb076a167c2d58c5d043e314c62c85030c4e317a040c32701020f6418f437396da309c543845118be140c4ad888b06d320941a5d557182d0d0661383410c322db435a834b1076222c4638a870ffa568462f434b86960f5460b434b904a309c1a58bcd2a8e305a1a5c4d905d6317c41289b9218d00d62818034868714843424341803231641a08b6d18be140c4248a8706862f342818559298212640db814f182e45bc9e1952e86872db462f85030c3e00d21a0d68d18b10c7e205821d052221f418a87d70fb235d43ab90d5087e13aa12dc25b06034a847c4937085d740ac00c910722120bac62382eb220e1ff41a08c3d220e2a0c57f827508a2441c541854d22120c0457f834b0436176c60942eb88a20d0488487fd06020c7c27482eb0a4e16a48ce8b8b1142294c7ba8aca863f0d043fe910914fa0c7c13a8af8863f11443fe910914fa2be410d823b18190bae22883410ffa4424327834905d60c7c5948275043608ec639434186821144b4691090aea30ec384840b188a2d9c57e89210a4e22748c84341a0560062030c52700c1023e3f1808e864309d45c042eb88a20d2417542318462055c190431fa20e2acc53e8ab105d7457c4508d750c321a9c2d493990ac209bc0db8f7f07810b56ae6884702d90af62ce85a117e90a7635886a516d2021c62a4077a8264a8409481270d2e118422f802700ee4a42133c4c900f5028e20b8535014612849338fc084471b3c364421f8d66202c220420b9f1205a20d8d2e9003104fea95816e81cf1b4423740498e42152a00cc01901ce30942288bbd15e6309c02481b1180e02c4a5483ab18360ff460f40e795e6006461380490362301c058804b0e0e186c4718337069a2ef411083ab183e0ff443181e118362d743aa829d029e099a024c019184e0124612804b08d201a4073810786ee152a073cc070a562bcc0588019184e012c0248c250c36193c39091891e0e34dc2998c1b0eca2ef418f834d1a990126579801908a22ef411091071846309c14994a9183614842068887116a1404355968916b900665798019009216640838c23027e039c60e81df8d76171455086112a0e2fec18294211ce9039e02580e7184a186c09f8b5d07d22ef4358834b020e308c384828f0e6a582c450889f0a021fe46ef82651836103408284c50a96579c603413f8032041c61186d1009216648204107809601242cc85a9183a041c0268a77068e1cd445091392616301a083c049009616a460e80e7184a1a942d885b30c36166400c863716ba0d2c1ce915f14ee228444f88570f72478c986828f05e20b8c0ed81072702554434194210b29041e02581b70572273c603827907f21962073c0490096441c61185a922123072024c049177a08841a080e70032012c31b8709001a1cd4a1f8c231142227488382ff10ae1d4c61287430c36041c53b83e3036e3c4c1379025183a1a7c585927326da138460d404981ce0064025864f05321cd4450889f10ae1d0c53b8a31183a52ac35c8c23220e012461281b7020f012c30d86d1068e1cd41f188a104ea35d453b916f08de3072073c0190e12012c5ae88930e6a308c450889f113a1b4488388570ea630943a188790c36) (q (ReplayFast.packedGroup 6 0x4c4299831e81471024079405380a6028a079c70703fa006435e8223179a22e45548a1d15ba0c9c2cc8b4d195a0bb418392d301e62f1415585bb020a2f0c08f89212a3d088e0fe80190e0e088c082831d100e01b45e08b4d195a1ac45dd8523195e4abc44f8bc522ee16ec5e1422383fa00643838bbb0a523cb444f8811010e2d343589177262e2f0c9278bc483fb088c5e682c3098a07f2161c223179a193c161831f0a6207f65dd81fd02090b0e5e6861b1782140c22d42238d5e193c383813117762b7431c80b104462f04292916d07ea0fc2111c6cf25c62d3456e85330446499c19b895d178907f6357842b0c72186c38385291e5a07f492a88a1113e2f1436881df1786153481d8cad20820d842cc88ab14cd07f61c98529233a4abc8c782ff195902b60568607219e193c3a640ad8a660c3c05640838a2a152c2a28a0d0a72020c3cb407986ba0b0c14083a304d201ec1f78dd480e701e403981fd079a23520d7c2af1a01065e0cb81ae86c73e7461e435f86be0a144a74083882e05b49b8845f01060d8c91184a685cf0f3c0a5807a80931c1c1734033809200ca066c04901990d0602483408577012415d424580920912250c049176d126602484c0892f01246584237809208da12bc04904ad0d5602483548927012459c422580920892248c0491379123602488e0891701244ab44878092283a242c0491455120e0248a2e88ff012459e447980922b6223bc04917b111d60248b7488e7012462d446f80923222236c04919d911ae0248cc288cb012458e44638092341a230c049168d11660248d1088af012464144558092317a229c049182911460248c56889f0124580444d809230fa225c04916d5111e0248bca888b0124628444380922682220c049150910fe0248cdc886f01246244431809232aa105c0491921063e0248c6a8317063c9a5820b03150fbe9a590d91e6502fe03f80bf0ed2026a0f5d14103d62cba0f6cb6907de006207cc16f02e603e40f6442f817a02e49964429a312152a211c82b0ff24a941fa854a883f51ec2a5441580923ec4683441182ae486a207c06b174d010e021803f09010dce20486b306e5018e192806285d70a44abb41ff8e160b4a042d07f210210ec79c40498a2e01242a585170aea441c81580f5010a0364b2340858a2e1ff4207894e8093145cb18808505d65a24387968d205635a4341868b03fe393409f8173003e01220ffd02b2d1a145c0b6816f01b61c840ff440f829207fa202c6372721021628595ed0ffa02121edc07900e21012042d1070a165a24387902b1ad21cac1ed86830d1614c40aa804902e6253c726840e809354d40428048881f3ecc1f843ff8b36130a1edd0e12c5a1cb2164c5c707b60b220b5d30f282605aa1eec3db044d03360668c7b0a4e322a019c1e524ce0eac280827307e2453c2568069199e340c674803319090f5e5f6837981de306a158c1c7175a1a2c9c041e58a76097a00ec28f0d561c2c08f840d261a1f048b8801d10e501d612789fa804f049c0948075004e00940f2839c84a31aac148825084cf0cec29981628217074c158810f02161b1c01581d306fe11749ff8266863b14c428693d5063a14349ea853107ba2ae219dc5310a1a151c84d8de70a620b04327850d0a624f549c48543225d0c769c481b2861f12f403442d385260cec16942fd861e1f0498642d3881a37141a1840d2be90b4662a8a9901de29b2167c7c905f10a56127820d0cbe27ea0f6c0eb0119078e0588bd4835b0cac027416380d206ca00bc4c5036500461bc83d90022044c00b401186f20434289831d002e12f414c8671059e052c1cb81e30a2a004420c853880230a6416882d301ca0f5c232801105860a549b24017821a28d41cb829906f2144c8ba867101ca1c540b182cf0296005c1689209247601ea0b1c14902c6135c2418546821b07b408682fd03da0a64033828906f203940d6917523960dbe16c83d885fb0a240f6837905320d7c0c183510c064b2c1e78d1883db0a6407282cf05a6060c17e81ad83da06b201dc21b00750db628e816882f3084c56b406582f201921b2d3a524590c967c4928c8593073438042bf972e14945b941a98a06006207fc1a903660b14164832527be09541b2836d06de4d6c15f807901fd0dbe115871522ea1a844238447098a134c21480ff005212da1b6c6f706b90d96378835c864b0b140d981a9099603d2164c15b05510b164e981a884672e741788cee838b0c941914085aa02116404241a986ba08acaeb85111e664f7c12a871528ae0afc8ba9223082206a42e982c902ae05cc0d98f93038a0b1418182331f660ddc8e58b9106d90b2612a93df1e6608acaeb83ff28ae0afc8ba84110352488c36d82c906ca128c227817285930ffc12a93df1e6617fc11595d728ae0afc8ba841103521b6c34886830e2a03ec0ab81b31f2612140e2836e835308140d4840f0591104679a814706110b2636c81b302964c042c982c90a2a3702207d35906ca164a1ffcf33069a0ffa201cf8902e50ffead8927a87fb051ca9a43fb9ed239447b68f771a1e3d8a16cc09128260b640b1853b04a50b660489413050e052416c83fb19e60a141448fdb0a8e002c29c9583069d0fee0a481d90122504c14382d905120f3c3018007050a05bc054801f022a4b641fd83570762) (ReplayFast.packedGroup 6 0xa9eb1c85cb07450766113898e80f3076403c42a1a25a4e141a742779b923a4c6f1427599a214ac643426788ce006212fc6bd097a48fc20b85790a89092626f82458a6a12f418f42238c5a03ec28a91d306fe00ac0ab8ee283a753144738f3511fd06ae28a8113099a0e1494a80a50226106c20e81ab03a508762e18eb4843300341aa41f78a9a0dca0f5c4c5084106c630d87070b4218d4355915f0ff60f8c202933b019606c444f81f301a20bdc15385811f7506c638385a10d56457c4f4933b0196227c21682a7259d06b686c934b04a9068633d917a823305e408c8b6904de0684280826515fe11cc15d8c3d133a09dc13c8345051e186c35880ad18ba457c29388a1113e22746ba87b922e206b412a93df02de05cc0db8c47029e03f415c85610ac6237c17785ab1e6d06b657f81a10a02099423980ad18ba04645b486b106c630f415d934b035a3e241de41ad868a457c44f881111421fe46ba84730c3609e413b863b133a26640b6814f035a041425e845f251a304c1b886c7254a311c328855e835b149c08f90e52c7e10341e18480834311cc08c8b690d622bfc1a2960b033f02b462e419d89ba03dc07481e8823309bc0bc927f033a31749378337146204b48af889d0ea604642308b35010e555493981a9165d0676a6282c5269605840ce88d8823349fc9378337298a053c518851b023231748af889d22e21d4c0439555036211b49398cda823349fc08c8459010e5554abd8cb68233146c13c926f066e53140a782a50616457c44f88a323c61dfc0439555033e04643c287dd065e013a0cfc19f08de06a463c41198346046409d81a104c20ba20ced4c524460b020bcca83025b06b409682751692118431b8e4115ba013c1968b69010e2c6c0bc86af03d505e60d6812d04ea2d24230959d1c362c6c44e80870ea63b245b4414386a201ba096c06f21b2193c11a81ad044601bc0a1804f069e0d446f9812d118a04847c382a116d245d4196821908c2087422c412d8c9e08d4096806f1be644bc07b82c0825b06b41118235025a01bc0a1c3570c9e378406a966b1c061e7c67980e5028504b60d6834f009e088c11a861d0c9e01bc6f98351048a099409684850906118422c846d0436149c1f1889b033a07dc0ed8d2903923ad2096c2350c9e37cc1228d0b065a2da414c812d00ce05e403a80d3041227042db81f51a52004c0e4876f286d09167c4912f02d9088e1a483451691087611d846e835b0194005834d00de09d423081ad15b906e6037818d80160192095c2451835048e5f087ff17ad019647180650246482480c406591c6019205bc25f085102b60dc89f0806714ac20683d509da00cc21140a388c61184079846e80cb12ec0324053abfa443cb364045814e2cda01cc0451786014c5e28bbb004e2f3422380a3235e227c44e883f0ea602dc00c80390a2a1b1c5e4812b020a59bc5a680ad1d925a2c0db8f7114cd04ae5dd8053043a2f12056c4470d4a20fc3dc8b4d195a01241788e25080e282c15c4039816e00645dd80a300a62f140138bcd235e22743a988a110ae227c0228bc30c86111c35d8039178e186c0568501010e132c5a68049080e04ac22e81fd1f123f043698171020902de5dd80a300a62f140138bcd235e22848dd889f088e464c5e0831d020a0e4c1708424815b111c43c80b72c3d00e61bd860500720b242e38fc122222722022c053178a2eec0568cad04462f2405184470d5a009c5e691af255e228444e8d7510ae1d4c939837b178e4e6c0c6843307ea011400c40a3804e2f3429180a2844702b45a684470d5a014c5e28027179a2eec32182f10b3a27fc38f81050a460c745e040ad804e2f345dd8053178a02b45e38223020a249c56e4223804e2f34223809f063a59bc5e48bc10032148c48240ad804e2f34223859b010e27fc00c810523260cec5e040a3978214a418e810480a7009c5e68bbb088e2b741a38053178e457c4508857015a2f24111801923262f0418e80a30209088e3688027179a111c5e3861b1776190c0fec6bd09961bec9ee83f0816f1abc12440ad80a62f1c5dd80ad010e2eec0298bc7004e2f3456e8347088e457c44f883f0d4a582c0c880ad0a021ee45a68cad1126183c19682f11c4a16645e18a67095a0cd478c86c7070206dc15c80fd26e24a341b5924c815b111c0138bcd0032464c5e0831d2b820412029c649088e1c1c0298bc90b7e0e2c0ef8397013e42dc00c8b7b17862d34656810514ce10242a693bd065a1c12029c027179a2b741a38bbb2b52228444f881100a602b45e0831d020a14a484e80f72c26047c00c80771f4502b60138bcd068e38045dd84471ec20f24aef8a6680a70d3c013c0ad020a014c325811f03fa2f04206852117763d8410e8bc50daa472419b8add004e02c405b83d3071a053c2728596843b03cc56e41fd815a04142999267178a2b745dd80f383c2190410e4053978e014c1338bc080a72f1c0798501015a041408f80531792111c03485030032021c03b8b4d0a960bc439083db06123e42079c0531792111c35280ad020a587c16b888b178a209432686d527822eec4aa8bc080a7014c1c78bc6815b02b426f8bc6815b02b45e084470c9e186c29a8bbb063e1ffc1878018815b56f45e380ad2135014e22381fd178203cc205840d0032014c08241fd8c9e)))) (q (q (ReplayFast.packedGroup 6 0x1bbc14a849e807f0094a47403b805e000c3e68f090ade3bcc1d9843d18d1007e0428ec70276000c0098001041a013c11a8283049e1bbc72482051daa07d400f8ef91d163bfc7c48e8d055e354c0d78d5109620b3a00fc0850002081476a81f5049e39243778285046a3b1c09d804f003e3a341578d510f92000c6a982f9075e0ea436e8f0926b23bca00fcf89002700041a8803b003e05f486c8205002500ee7bc80010076093c72b80c7046a021433290d91d4201fc028809a8077436401f8f790076395c06380850cca0104028cb532829010601f8ea1007650dc72b403f80020814042803f03ea16dc042803f03ea080c8308dd10002083406a828b00b21974049403f803e0214000803f1e2e0b740ba85b728f23f2a01fc01f007e00ec0428665000208340208df31a160a2c06980bd01ba05f41048633005a068c33287870f1239fca1a90630ade3bca020c08500020a2416e8205017216da01dc01f000202141a88075269600ec10280130082256414a4041818205f400186651f0a07d47d693c90ab2193c0d18e430f0e3e9c3fa856f1f720ee42da8fc1168100ee8d280211dc9007e00083511d9a34a2000c08500160d440d6801f0076015402b80011cc601440208d29225a00847cb4051803e0d440058085035a00ec02a80570002398c06c8051009e3f8c15680311b4e405c16183b7075a4054808935105c2196c2444041810a007c1a88041001606b401d805500ae000473180d9074e369c0a2938900f60ba410a901507724082020c041003e0d440058085035a00ec02a80570002398c0b090128083007c1a8800b010a06b401d805500ae000473180d900a20e9c0278fe3055a00c4a09814100f6085481082c3075e123c80840019fc607ec02782ad048200043e482f90dba0acc1858219001a0b2c0898a728077007c1a8803b00ce0b2c14d90991f1234a201dc085003e0d4401d82b30616022a01dc03b009e007c7f182411cc6369c0d6800b06a24d2c76380c5202a0d3c18282071a5100ee005834f003e3f8c02782411cc6021415681fb035a002c19b826f2696000c763803b04ca01041a583408083013c7f182ad047207ec1208e630076090c0e4901b1b462b2c293873711461dfc44d90cb05ba1384055403b82ca059c7e380411e41007e042804f0276070c156817b003e51e4045830b05ee000c74e81c302f6022c1858085009e0ab409d803b05de0cc201dc1c3009e007ca3c81bd010a0ab403e817b03f604ec0d6800b01da056c15086dd007608ec8968233034a068c3c2878d038216bc0358121000e020a150cd41010900ee75c8085009e070c156807d003e056c0ab800b01da51e40de817b035a0cdc13786dd04760d04119803b175e0a8409086490546175c2078f7b085634042244121809e002c1a0826f1be62ed4090863b128211242818d008547578c2dc8f7b20c50a862cc85b10b5e2ed45d386990d0650e201dc5a5007508ee00f815b054608ea00fc00b0542007a151c7150386013c1218241037a0214156817b027606b400583370a4e56746b387371a02068c280889d1c9e3d3c3c1816d22e24d2c3f8814f01da237c22483051ef63e3c7a5846907ca0e547a4423b809e070c11c8085055a01f413781c995a608ec5b741bd810a013c0e182ad06a23e240de801f28f205842db8209107a1e3c009876b286d06f67c48085009e0ab4005912d05420d3c0d2947902c20c2c1048241065e31f40de407d86a2019c14c808a803f0c6c1b6801f035a3e5a00fc085038605ec005834f061601f40e4801f0636231438a81ad060a437c1ec41c9809e05a41518f890482072218dc00b069e0c2c0bd8085009e070c06a934b016a01f415182411cb205a40ba8f89067d05ee86c817a840f4d441038a63106e27ea0bdc6ef035a127c060817a860b4d447c482e9063644bc41b8df285d305b432f83aa82f751bc04488c51d623e240bd816d0a7a3c1a000c78d16a60ab412080010135070e86c8ecf067606b47c481c3271207620e1cecf02ee3f220d6c08506a208d413f828501160c2c0d6800305660ba409d80c10386013c18282af1e4e3e2419dc17d1f010c16060813b061608d402782f7865e0bbe3ee94148387013c01882ad03f60cbc3ef87cb0f1e1d8417c81bd03864c941d386dd0b5e06942ac85dd21324182174c04f1d9e0ab419787df0f1e06f499281a521323b52159c04f1fc60ab419787df0f1e06f499281a521323fa2151c2ad065e1f7c3f0878f0eda4c9404d8e728393395c0ba8e58837b0ab40fd81bc8117002c1a7408586a2072473d8ff90546022c9a58edf02ee3f3ca0483511ff2072473d804f28f2022476f81650182058479c80851a020acc772903881173fe4841808b030a0ba20e4c35103920a8e7c88ff9138205d4a3c8fce83930d440278ff9018e07240d1878516a60bbc1209039041a08d43c4802d00163e24126834f11b20814a479253209a008401290bf1dbe0a8c0c29082854704a46f78f8f092a127483d86a114c215b484241c985463e240e442ef9a92026c7e7807f05d351e476f4075841a01d2170c6130c12180449542d7a412062a164c4bd1c6d0b0e7fc90170f9a408213ac15123422f9a085cf4104e903864a4947b01c1029628a80a7014a042a03cc079021e020a0e6c30509960732155c2690a95) (ReplayFast.packedGroup 6 0x2c293845125fa22743a9889f107e478c3dc84690692009c38386dd0d4a019c1478ec91c4a5a2c9868df506ce0b8c1dd84b5023a208440c81030f260ae43058031034e06fc30f9177013a191420995250341019eb378b6680b3002c293804925fa227c8f1966f0a2a0d2408b8f890d0231549868b6680ab145402a8f89244605b202ac00b0a4e114402492fd113e20fc02a829d05da3154373966f23c612f420b84690692019c7368b6700b23134147857f05c5019e024966f00aa114414e82ed18aa11a41c680598016149c97e889f107e1ba437391e311421fe41a480271326265c5b392b118220a3c32183ed07e60b8c47b80af0c19015625e8515082e1b4c3408f89094e12f428a86bd247e0e7c03640498692002c293845125fa227c8f18811020a10343d4963f007212b402a805916ce04240248c55249e313202cc515022643b4116838502ae51bc1ec40558016149c97e889f10221144082963f095a103428a8707188a45dc5b3805506064a5202ac00b0a4e4bf444f883f114235d438a8515069211440728113053243b44f0825b2682053c4f782ed045e462c0db8f17009e1c6402a89d106e2117c25684cb0dd2315202ac9e10532044c6638183023e0e14599934b153601ba014c4cb0365002e61d800b06fa01f4014805500ce047c02c800b1cba114462a80270106300403f82fd254214fc5da8f791f5a033c68081131e29020e014847118a901fe033811f001611440148c5518020bf49ce8bb480fb0164005850900ee0154033811f02163eda033c02918aa01645f3800d19a1015602c800b0a66142404c805506024824160400b88a200a462a8059004e306c647800b07962f7c0328533066e499c6538fbd06d20624194832b0b3213f45bf82d1009a3282005c0270016306a014c029001630ea014c06718761b3c013802900aa2c62014c06718761b3c02c802700fa01fc63390cf01e600a203fcc3b13f2019a03ec02700aa323a033c07d023e397403f84cb00cd01fe0138bdf1966319c149807e80cf01f408f8e5d18761c4c02c84510d7a142472d8d2704b603f492480671802321c149808305ca1f043db8041176a1ac419482b68107047c1768b8f0da24f64682406780b2042c03e811f1cba019c5ea93b11142227c8dd91e31022020c17282ed171e466c3688f64810719fc7c1848119ce402a033c059021601f408f8e5d08a20a4c041808505da0bfc1728b730652019a042c0831cba2e3c8cd86d10b3231fc0c48b0c81070a4c03e811f1cba01fe9d8889f00eb478c03a407d987601640138451191e2f9c66885090996396c1498c6f01fa4ec444f87b900822e3401d86b106520bb415b40678f82478c86d889f0bde4512023c325008d015e013804a80ab14cc4fa93c08053193465340278052019c013807d18b100a601484510ef20154033802700ae00a41918c5908a201fc15a84ad0a7206ca03fc041172d0156033811f00ae114402a837700764f947ca4055804e3164030802908a2019c02a8bed023e102402b8323065a2ac407d837702522cb46b7864507bd00a6005802880fb570462a402980ae009c72e802917ce10240e28c5908a21abc38392fd113e2044b098c5500822d5498b9177178a493c5fa4029804e316402b80290f8222749d88c6f052601ee08f807585ca01ae176803a8053143402b8451020a00a47bd80359f1205b2014c2930d5e1c1c204811f1af221ca013c0ad004e019c01a805700d62cb416385330052499c1d28b3b21122c32035c06b029e056401a8c3a80d70884033803500d631dc18680b1122501ae0338057058e14cc014802124ce0e9405d8c11140a3132033c057020900d602b8451015a019c5f38035171a03bc0208c5480cf114435795f70a4202b420584510a06019419b805717aa555c1ea8add1052078c323811f102245b41e9827507ea12b4083403582a200d419482910bce179418a87db29f5015e02b845100b2567462c4059863a30ea01dc03b06b9015e29a926703d6315418e80ef085611440568fbd07ae2f145ea818d0a06555c1ea85250a9e20ac1e48137237629b41468f8305b6057415e405586522262020c9d3000221ea01bc1651c15007e20a84308027124439c4007850e001c0098040800f00041ab80070e6200dc14383d91f26043400f800f0931007e142898f003e0b62020c04104d1007e142933d003d001e000800728c20a1c048804104d2152c007845480a34d2c0b74007800e00dc000806506ae014429c965906ee1152028c00106ae0a14144850d01720d7c4c7840106dd01060008357050a051c0ec403f8802284a01dc00106ad007ea3c816e802700040718356800f00041438037000e004c7c983568027145414282870512253c08782aa800f00041ab800705f6284a005c26502b602cc1544001a1b200040098ecd010a013c00583510006007c01d8041069e00fc02f938904964c72020c0131f1206cc0098001008203dc2014041849e076201dc7150e26369c6e8813b018205dc0c281f51b1a38d4078815f281202247158d21007600b46ab94130936327c70b403f828a437c7c3803e80770abc01d81af096228ca01dc02f11e9007e042800100263b3476a81f51d8e04ec00f8d3b041a013c005835100823e241a7824d1d1a2364157948f0076009486f8efe8083)) (q (ReplayFast.packedGroup 6 0xb02030c1b30112052406c92a124ce02bc04c8253000e044c0308146811303640d99267015e026400381130076052c26b81470a2a01c4067894e807f14cc00380ed01b200fc0d9811309ae052c01d407daa4e391c0c081851c79018e11b80f308ed016624b846080a71b541ce403780b200da01fc06300ca1cf436a86cf0d261a0c20c8099000e401c28487f3007e2a4c2a287cf299a02240458053099a06ac0599357042203ac0da829680f30594b35803a80c702649e0406180e202e202cc12d00b23a540c28f6a806f065474d402f883a4a4a015c22b061608d407d802b054a53147958299000222bc0e98205009e01bc19787df0fc21dd43d8803b1e6a00bc9a585b7089209ec0808ea0805f08ac795800103a60b1407b965e805702b4115802b008a03ec1858235000e038c05c8205006e09b40278003007601bc07485b7019e3f949be8f93027207cc13e8449044e1ebc3d687b3005e1bac3b087dd10621e2c19981a30352066c80b84b10a09011e0bf8444806f00ac1be803b006e033c7c94037807e01e2015c26d015a00ac6208047029e018404180ad0056067c01b83d1182d011e01590cd0002067c07d8037033900ae030808300c60d2438380fb00fa49ec8d890cd251208c4345828d0d261a7c0a7802b2c16066c023810522be227c61e840d2a7a0dd203ec001023201ba031c06101060d248af889d0ea6587c2808265006d0186239809d011e1aac06180a50b52166406180bd013a09b40478063006e10dc030807d0031018e2d4859904da03ec21f828f069218b403e915f1836018c44f95c10822478c23582e30db2076c2ca82b10735030e178808e817b023c355809d05e202942d08444814b0d2499d409d815a1152047c44b16d202b4136803716da1f4c5b0407d8d8e4e0c1114037806e1a94355844a806f01f401b809d061608d4052844b123a2d8448c861b0a4e0bcc1a48e1101960f8c202832f01a2023a052c2f1006d01f601b807d0b3216a405e82f116c501f61788066806f027407d803713022d84226897d0692386c147949b11d64cec44f81b1186e16648f18c390c5a02f4171810900c6076c082841105623f1201bc09d014a16642d080370352006406e8445081618b4031927b24360cdc0a7807d08a5018e34586932bfd00de04e80a50b52166431b8501017a03745b183491c36149c5a8889f006e12b48f1868b0d26018c0848104817b03ec36380bd066a4e0c2088382817b027414f80c3089a112c17880bc81870a7c04e86370a020c2c11a861b018624745b089190446166405282f306922b2c3e180cb07c610141978279011d030e178869f051a1b1c31686370692386c99d8b51113e166425687b90f7d02f605285990445029631b85270e3d027628080ad045631045b68455094206a430d82f1013a312c31681ad16060a7c31d85cd0446314c2cc85bd27960294abf409d815a2db422a82f10c3631040d484a10a02122c2a685a910fe0d9426d840d06e200dc1648104806f02b4041861b0a0249ec90d8337029e027462081a9000206b462582f1003a16a440d810506ca06dc25e8371006e095204ed27b066e020c28087372946227c3dc91e3107e000404e81a9003230dc712828f05e218b421d951b297d027693d8001066e0644a51921b085606b44c48af9130a06c444981091c4a0a3c17882e3188616642d885b3020a23dc0ed86d9000a165490480bd013a030a0d6d27b0002486c20880fb0c5a4f7ca5f8161038e0c620cdc36308e506562c2819480bf039402f41879f120f1a0a6cf3304aa392c0ea412d80b2061c0cd8e8e818f0d3c06340c590ae19641dc913904d61e7410d824710aa387409681dd018a08746c98feb10ba0bd41f0950881b700ec18380f901b651bc0a6894e80ff1c54139825e808f12f428a8046801701fc005403f807e002a03cc079001506ae153800a802300440054007800e002a029c053001500ce3278032834f193c11440b78c9e02da0d2c64f03f90116022800a8343193c0f541998c9e28620cbc64f07b50626327831e83070f74005417b8c9e07920bbc1cd001505d61ad800a82cf193c1f84165871e002a0aec3990015056632783aa828f0e8c00541458c9e06ea04fc09f0015006e00d800a8283193c390400f801e002a018c031001504ee17d800a826f0f1400541298cb6002a025c04b00150486289800a823b575c0054117a16e002a089ca35001504363278a148217193c72941078c9e37ca081c64f1a1503c6506800a81db281c00540e3a982002a06ec64f0449036626f800a81ab3fdc00540cf8502002a063d5df00150306b1c800a816709a400540afa92a002a055c8370015027632784888137198400540998c96002a049c62500150246200800a811719bc00540898cd6002a042c6710015020e35286b116d101fe003835880fb148c684406d9ab210da033cd31089500fe264803e80b306640cb405789ea24da025c0070b19012610b82e68063001c19c40278e1a0e82005c04f00621144024832b0652009c0dc804b00ca0cdc005815109b2091402b82bf15aa2e34110891304c20ed202bc30b00161144383804100aa0a741698aa480ab044c0e5822d01ca14540d581731db2029c52f4049806202b401c403198b2015c02a8049006221d462a403180aa012425e805914ae) (q (ReplayFast.packedGroup 6 0x1d4c7648a7b003a2a0a021c0310052006201ec03100321b1c20b8515097a0c9491f84a5094500de2938f468063004c31b80310a36276c2978025181500c600680130d5e389c44e87532c3e14043d089bf04ca4e4c44f883f114210ac005800100622d841968a7b005608ac07d862d27be077c534934b01d21a7461c403180020034009861b0c6e1c240208a3114f60f041908143018900360188039002612cc0068b61067a022c021831d101a041444f811f00e900360188039002612cc006852316b5003601c800d0f520412006c039067a004c018808b114e0064259800d16d2471c45088570da6027c31b861b034900c601c800d067a004c02080310c6e457c30d80871c82227c44e801915061d4c9c782bb063a04140fb840913ae311c256803d009900c60208039001a0cf41498013000e0d74176813b07b204840428049008a259c19594990faa46fc8f18897006e006401891f9063a0aea01bd66f008d004e028803700a618dc02a8739113e478c009844e80ab00dc28d8025002e121a009c0370082112c14780530c6e014438480130b320154226803b05da4d4c8ad92d307b2062422283f50a3616ec2298739086e0f544508b0b04c61cea02ac0370082112c14780510e620c74286810504ca558c983401380d6004c01c82210082112c147805122b6078422283870032077c35b848d086e153418b844d063a011e98381048027010422580510e621c24136803b089a0bb48ad81e1088a0e1c00c81df019a004c2058945086d00de0288731093200ac220844f006e457c45091392616114a01bc7310932113c322826d089a00ac220847300a2001c008803b08960bb42939191113e478c084804722b6041406081db086e03542cc803680a7060c0bb803a80a300b41c44037918e1cbc41d8039218600b439c40359f12002c01781e902b6000407f80ad061600d4532832f14b61f84293876d019202847308e55025e0bda01acf89005e07a411f920900f900be9a58186803700ec00d9223005d006e80f81691fba4d2c213400b86b2002c01a802b04fe0a0c0f8801b028900d601a94790016014c6794035806a03dc0c54035806a0144268402d80aa00b40c48057066e00b416b803680af0cdc01693890315015619b800a80a7488c897810706a500b619b800b005a05ec015833706b200ec08382130206042c0698403122d00b619b835701ee0c1c19b802d10f60d6402981670036069a029c4d309961bdc378805d01e900b60bb81748037000493d803b0d161a4c183825d0df5000e37780030412565c831802d0776080400d9129017e064c763401b846a08f400d81d71b11013e0419212808700542868265007f001cb29403d804a05ec13285330a6200f400c854b02820f34a3a810d02d6035c3759597118a10ec0aa8449022a0104666403d803218dc01285990a62146c26c81052206228442b803f008600f440f40438b3218dc881889f107e358c20488110086228442b8d7508e6110c229850713fe20cc22285bb091a10dc1888e870d66157c2b083f707f210e40fc847b02361d8201fc0250a6204142cc86370a36440c44f883f1ac622743a988a110ae0c4c239845313fe11142dd848d007a0c42012c31d0a1a00941388021016a035c2a34025858209c4012907d24d500f61fa8166804f008c0568027007e00f40328053009e499c28d864d0daa0154aa3882924c208da02ac3d5066e082c1a1882923c62044149930703fe1b84b1f4053804e00f401f8023009e014c10584b90861014e013803f007a02b40a88023009e149402984af046d014e03490b51fb205ec20f8f7b2b2d013e077818e807f00f401186a5004e00fc07781ff18c100fe01180270d4a186c04087ff03fe2c4a013c023015a1c4401e815100ca211429a8189066e193401784ad00be095c013861b249607b2013c151007e012c0c78457004e11d2025c525072100fe232847f08f2009e2058026807b0de4011402f858248240f44023815a11cc30d8023108a0924326802f007a2cbc63c8ce3016218ac1d8403d8c36304c3ff8081163500be0918bee8047008c0828069165e02dc01d811f18f24f9445e4023820a01a4056802315ba02dc01d8bd705da079a011c17900d211cc056804f06522da41ec805505be02dc0ac81a90dd5007e01c8c0f10462bc200ac0ad00c203dc00f816d01b2504c00f800700460054042402382ca001c03080f701b2026401784292312239405c80bb0226012c038802300a61762017c0d92826231400fc06500c21cf407b80d9007e02643888e9f157a01e4078854b083e0244a148057003e00bca098161027e025444080ab023a024c09b80e10076044407c81d1085607bcacb803d00b240241f38259077605f47d2405980b233ac00288f5023e0fea02cc13d02660fea017c06101ee01e400f80f10132045c4a7401f80c201e401f8e9f01ee152c02b80d92852024455e80650e7a0264388812901360254458815f0d120394075802f0bd200e400c816503da48dc00f83290d89007e11b801f02560164051825100c501e6044806101ee01e40b9408b80720a446da407981120184032873d01ee00fc38882d501ca14fc0c6803f01b2057403c8fda811300fc0b080eb155e0634030853f010a037c024803a80c3036401f81b32542022403080eb155e) (ReplayFast.packedGroup 5 0x6000422a8005089a02b401c8493089e114c11080b10a4a244c0258535020900060008007002a001401c8009004e068409883d90282049c0828273085206cc020808b0d9e006435787110e0e00ec06d80f9014e04340cc82cd077e3d142d3800b065201b45ad83ff16c9002e13b83fd0d8900260038065002a00140c687110072021c1248515061e041403b816307b210a439e8197028200240118a1d117201cc1768599021a04fc0b78021012a025c0a781cf246e053449f8d65024a007c01983c080131b74184803a800f00e4001800716da01047928087007d001e003800f0d6200e41948003064e014c62e8f250012031c543400980060bc41489627276e312c3ea86c70f72478c15b930d01fa4a3c71f400780720a44358832900060c9c003831d020a38fc00580090032102417587c100f5002e00182fd18b9002601c8327000e143418e8077020a186c19484cb1a4e49246fd81711c0d001e001861b05221ac41948de51881001629980248003001400180ad001609b46208001001e00ec00882ed02ee59ac2508b6d0056253c1478a87100603f410d832d1bf60adc60b886b0f7500060568003000200140038135150d001e056800304da31040168707005601045b6803b0d620a3c176800700320fac20580e72a3a314a003c26d015a01fc29c8028800b000c0568b0280070014006800300a600aa001c005000e00340098731002e054c0ab801b001e00ec07481771c1e59ac05491cb129e0b041fe810f03a21624004820f010a3ae429f800300dd006e00680050021005e00980050e62003c0b7816d267a1472002c005001a00b4017801b0a36149c1f48c37002e00ac61e83c12731006e017800d001600040168013000a006c31b87150e12389c450889f113a46ec3a9961f0a02007400c8267186e4e4c651949f187a30e402086d100ce00ec03791770782101c204842d086a03ec0468105098a3d3200ec00d005a004c713889f107e228442b800500361e84017861b0c6e1cc40438031005600741968a83296229f2018c035005100be136800c80371abc10f847c800b00340168031003200341be80130036146c713889d0ea6227c41f91e31142215c3fc80310032021c30d8637001a1cc40058001005e00743588ec914f622cc51f88b7051e00d45418e2502125a2c2d885b311ee001453a842f254900d602d81a4803b0074529402f8a2a00ac0d686930349007656588a122724c2c5ad401b8062006436380870026186c0068715006e389c44e8753007a041428a8043009e002c00d825b000200bc0b7814f003a00d42f0401d801a00ac0098e27113a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34009 : (runProg 6 (evenMask 217) (s34009,get4 s34009 0) p34009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h38 h59 h64 h78 h87 h91 h94 h96 h102 h103 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R Z7458 u80 80),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z4679,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u112 Z2073 112),Z5583,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2741 117),(R (R Z6597 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3859,(R (R Z7729 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1221,(R (R Z5134 u38 38) u102 102),Z1221,Z1221⟩,⟨(R Z2215 u59 59),(R Z5744 u103 103),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R Z6873 u64 64) u128 128),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4224 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1435,(R (R (R Z5256 u38 38) u87 87) u102 102),Z1435,Z1435⟩,⟨Z2348,Z5862,Z2348,Z2348⟩,⟨(R Z3103 u128 128),Z7031,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4483 u38 38) u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1752,Z5379,Z1752,Z1752⟩,⟨(R Z2634 u59 59),Z6242,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3467,(R (R Z7214 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4706,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),(R (R Z5668 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2760 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3884,Z7801,(R (R Z254 u14 14) u38 38)⟩,⟨(R u121 Z1280 121),Z5157,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z5775,Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4270 u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),(R Z5277 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2414 15),(R (R Z6028 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3181 u64 64),(R (R (R Z7081 u64 64) u80 80) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4505 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,Z5404,Z1815,Z1815⟩,⟨Z2671,(R Z6342 u80 80),Z2671,Z2671⟩,⟨Z3536,Z7263,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z5062 u87 87) u103 103),Z1093,Z1093⟩,⟨Z2157,(R (R Z5686 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u53 Z2819 53),Z6718,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4158,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1322,Z5189,Z1322,Z1322⟩,⟨Z2272,Z5793,Z2272,Z2272⟩,⟨(R u121 Z2977 121),(R Z6942 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,(R Z5307 u87 87),Z1568,Z1568⟩,⟨(R u112 Z2491 112),Z6114,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R Z3258 u128 128),(R Z7133 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z888,Z4558,Z888,Z888⟩,⟨(R u68 Z1853 68),(R (R Z5524 u38 38) u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z6414,Z2698,Z2698⟩,⟨Z3574,(R Z7303 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,(R (R Z7632 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1135,Z5085,Z1135,Z1135⟩,⟨Z2185,(R Z5708 u103 103),Z2185,Z2185⟩,⟨Z2897,(R Z6790 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4183,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1355 27),(R Z5225 u87 87),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2304,Z5828,Z2304,Z2304⟩,⟨Z3068,(R Z6995 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z683 78),Z4410,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1668 1),(R (R Z5355 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,Z6184,Z2582,Z2582⟩,⟨Z3353,(R (R Z7187 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z935 27),Z4603,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1981,Z5548,Z1981,Z1981⟩,⟨(R u53 Z2722 53),Z6497,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3602,(R Z7400 u80 80),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R Z7466 u80 80),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z4684,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2745 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R Z7744 u94 94),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R Z5138 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,(R Z5750 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2933 121),Z6895,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4240 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1444 u91 91),(R (R Z5260 u87 87) u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 Z2375 112),Z5867,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4491 u38 38) u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u102 102),Z5384,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2649,Z6286,Z2649,Z2649⟩,⟨Z3472,Z7235,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,Z7499,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z4720,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2131,(R (R Z5672 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u117 Z2783 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4124 u87 87),(R (R Z7826 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1290,Z5163,Z1290,Z1290⟩,⟨Z2240,Z5780,Z2240,Z2240⟩,⟨(R u57 Z2949 57),Z6923,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4283,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,(R Z5286 u87 87),Z1507,Z1507⟩,⟨Z2418,Z6038,Z2418,Z2418⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7097 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4510 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),Z5408,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z6350,Z2677,Z2677⟩,⟨Z3542,(R (R Z7277 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R Z7578 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z5069 u87 87),Z1101,Z1101⟩,⟨Z2164,(R (R Z5696 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u117 Z2833 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4166,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1334,(R Z5194 u87 87),Z1334,Z1334⟩,⟨(R u112 Z2279 112),Z5805,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 Z2981 121),Z6946,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4376 u38 38) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z5311 u87 87),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z6130 u94 94),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3263,(R (R Z7157 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z899,Z4570,Z899,Z899⟩,⟨(R u68 Z1860 68),(R (R Z5529 u38 38) u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z6430,Z2704,Z2704⟩,⟨Z3582,(R (R Z7319 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R (R Z7672 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1153,Z5105,Z1153,Z1153⟩,⟨Z2189,(R Z5714 u103 103),Z2189,Z2189⟩,⟨(R Z2906 u128 128),Z6800,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4192 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u27 Z1366 27) u59 59),(R Z5231 u87 87),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,⟨Z2319,Z5833,Z2319,Z2319⟩,⟨(R (R Z3075 u59 59) u64 64),Z7004,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R Z4470 u38 38) u102 102) u103 103),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5360 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z6206,Z2599,Z2599⟩,⟨Z3373,(R (R Z7192 u80 80) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R Z967 u91 91),Z4618,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1990,Z5556,Z1990,Z1990⟩,⟨(R u53 Z2726 53),Z6526,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4690,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2099 57),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2750 117),Z6642,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R Z7759 u94 94),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5145 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z5759,Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z6906,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z482,(R Z4248 u87 87),Z482,Z482⟩,⟨Z1470,(R (R Z5266 u87 87) u103 103),Z1470,Z1470⟩,⟨(R u78 Z2384 78),Z5872,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7047,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4496 u38 38) u102 102),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1777,Z5389,Z1777,Z1777⟩,⟨Z2661,(R Z6298 u80 80),Z2661,Z2661⟩,⟨Z3493,(R (R Z7247 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3743,(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4726,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2140,(R (R Z5677 u38 38) u102 102),Z2140,Z2140⟩,⟨(R Z2805 u102 102),Z6702,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u15 Z301 15),Z4135,(R (R Z7841 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1302,Z5168,Z1302,Z1302⟩,⟨Z2256,Z5784,Z2256,Z2256⟩,⟨(R u57 Z2953 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4292,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5290 u87 87),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u112 Z2428 112),Z6052,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3211,Z7120,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4522 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z5412,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,Z6370,Z2683,Z2683⟩,⟨Z3548,Z7287,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,(R Z7589 u94 94),(R u4 Z147 4)⟩,⟨Z1115,Z5074,Z1115,Z1115⟩,⟨Z2174,(R (R Z5700 u38 38) u102 102),Z2174,Z2174⟩,⟨Z2878,(R Z6749 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),Z4172,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,(R Z5199 u87 87),Z1338,Z1338⟩,⟨Z2284,Z5813,Z2284,Z2284⟩,⟨(R u121 Z3027 121),Z6962,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4390,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1637 96),Z5332,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6158,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3325,(R (R Z7172 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z911,Z4580,Z911,Z911⟩,⟨Z1865,(R Z5534 u103 103),Z1865,Z1865⟩,⟨Z2710,(R (R Z6448 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3589,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R (R Z7686 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1183,Z5113,Z1183,Z1183⟩,⟨Z2196,(R Z5723 u103 103),Z2196,Z2196⟩,⟨(R Z2910 u128 128),Z6810,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4208 u38 38) u87 87) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z5247 u38 38) u87 87) u102 102) u103 103),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z5837,Z2325,Z2325⟩,⟨Z3088,Z7014,Z3088,Z3088⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4475 u38 38) u102 102),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1712,(R Z5367 u103 103),Z1712,Z1712⟩,⟨Z2606,Z6221,Z2606,Z2606⟩,⟨Z3380,(R Z7197 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z973 4),Z4634,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2002,Z5564,Z2002,Z2002⟩,⟨(R u53 Z2731 53),(R Z6534 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3642,(R Z7431 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R Z7483 u80 80),(R u65 Z25 65)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R (R Z5663 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2754 53),Z6654,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3880,(R (R Z7786 u64 64) u128 128),Z228⟩,⟨(R u121 Z1268 121),Z5153,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z5765,Z2232,Z2232⟩,⟨(R u121 Z2941 121),Z6912,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 (R u15 Z499 15) 27),(R (R Z4265 u38 38) u102 102),(R u27 (R u15 Z499 15) 27),(R u27 (R u15 Z499 15) 27)⟩,⟨Z1485,(R Z5273 u87 87),Z1485,Z1485⟩,⟨(R u78 Z2393 78),Z5982,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3177,(R Z7071 u80 80),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4501 u38 38) u102 102),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1789,Z5394,Z1789,Z1789⟩,⟨Z2666,(R (R Z6310 u80 80) u94 94),Z2666,Z2666⟩,⟨Z3527,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R (R Z7521 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1081,Z4732,Z1081,Z1081⟩,⟨Z2147,(R (R Z5682 u38 38) u102 102),Z2147,Z2147⟩,⟨(R u53 Z2809 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4149,(R (R Z7850 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1312,Z5178,Z1312,Z1312⟩,⟨(R Z2267 u48 48),Z5788,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2973 121),(R (R Z6936 u80 80) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4302,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1564 27),(R Z5302 u87 87),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6098 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3235 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z879,(R Z4543 u103 103),Z879,Z879⟩,⟨(R u4 Z1837 4),Z5417,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,(R (R Z6400 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3566,(R (R Z7292 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R (R Z7604 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1125,Z5079,Z1125,Z1125⟩,⟨Z2178,(R (R Z5704 u38 38) u102 102),Z2178,Z2178⟩,⟨(R Z2883 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4178,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1344 27),(R Z5206 u87 87),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z6976,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4404,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5339,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2560,Z6170,Z2560,Z2560⟩,⟨Z3339,Z7179,Z3339,Z3339⟩⟩,⟨⟨Z916,Z4592,Z916,Z916⟩,⟨(R u53 Z1891 53),(R Z5540 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2716,(R (R Z6490 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3595,(R (R Z7391 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3840,Z7708,(R u68 Z173 68)⟩,⟨Z1192,(R (R Z5129 u38 38) u102 102),Z1192,Z1192⟩,⟨(R Z2210 u59 59),(R Z5729 u103 103),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u57 Z2918 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4216 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R (R (R Z5252 u38 38) u87 87) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2344,Z5858,Z2344,Z2344⟩,⟨Z3098,(R (R Z7021 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4479 u38 38) u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1735 u38 38),Z5374,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2610,(R (R Z6229 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3418,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z982 4),Z4642,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2040,Z5576,Z2040,Z2040⟩,⟨(R u117 Z2737 117),(R Z6562 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3684,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4680,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u112 Z2076 112),Z5584,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2742 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3860,(R (R Z7731 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u96 Z1222 96),(R (R Z5135 u38 38) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,(R Z5745 u103 103),Z2216,Z2216⟩,⟨(R u121 Z2930 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4230 u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1436,(R (R (R Z5257 u38 38) u87 87) u102 102),Z1436,Z1436⟩,⟨Z2354,Z5864,Z2354,Z2354⟩,⟨(R Z3104 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4484 u38 38) u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1760 u102 102),Z5380,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2635 u59 59),Z6246,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3469,Z7218,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R Z7491 u94 94),(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),Z4708,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2125 121),(R (R Z5669 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2762 53),Z6678,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3885,(R (R Z7816 u64 64) u128 128),(R u78 Z256 78)⟩,⟨(R Z1282 u91 91),Z5159,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2237,Z5776,Z2237,Z2237⟩,⟨Z2946,(R Z6917 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z541 u79 79),Z4275,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1498 u94 94),(R Z5281 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2415,Z6033,Z2415,Z2415⟩,⟨(R Z3182 u64 64),Z7087,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4506 u38 38) u102 102),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1816 u103 103),Z5405,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2673,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2673,Z2673⟩,⟨Z3538,(R (R Z7264 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,Z7567,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1094,(R Z5063 u87 87),Z1094,Z1094⟩,⟨Z2159,(R (R Z5693 u38 38) u102 102),Z2159,Z2159⟩,⟨(R u53 Z2820 53),Z6719,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4159,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1328,Z5190,Z1328,Z1328⟩,⟨(R u112 Z2273 112),Z5794,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z2978 121),(R Z6943 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4310,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),(R Z5308 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6118,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨(R Z3259 u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z890,Z4560,Z890,Z890⟩,⟨(R u68 Z1854 68),(R (R Z5526 u38 38) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,Z6422,Z2699,Z2699⟩,⟨Z3575,(R Z7304 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,Z7641,(R u68 Z162 68)⟩,⟨Z1141,Z5086,Z1141,Z1141⟩,⟨Z2186,(R Z5709 u103 103),Z2186,Z2186⟩,⟨Z2898,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4186,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z5226 u87 87),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2310,Z5829,Z2310,Z2310⟩,⟨Z3072,(R Z6998 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z685 78),Z4414,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R (R Z5357 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6188,Z2585,Z2585⟩,⟨Z3355,(R Z7188 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z940,Z4604,Z940,Z940⟩,⟨Z1982,Z5550,Z1982,Z1982⟩,⟨(R u53 Z2723 53),Z6508,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3603,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4685,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2089 57),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2747 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z207 65)⟩,⟨(R Z1231 u87 87),(R Z5139 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2222,(R Z5752 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z6899,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4242 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1447,(R (R Z5263 u87 87) u103 103),Z1447,Z1447⟩,⟨(R u112 Z2377 112),Z5868,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7038 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4492 u38 38) u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1764 u102 102),Z5385,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2658,(R (R Z6290 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3473,(R (R Z7237 u64 64) u128 128),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R (R Z7500 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z4721,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2136,(R (R Z5674 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u117 Z2784 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z4126,(R (R Z7829 u64 64) u128 128),Z281⟩,⟨Z1296,Z5164,Z1296,Z1296⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨(R u57 Z2950 57),Z6927,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,Z4289,Z546,Z546⟩,⟨Z1509,(R Z5287 u87 87),Z1509,Z1509⟩,⟨(R u15 Z2419 15),(R Z6041 u80 80),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7098,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4511 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5409,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z6354,Z2678,Z2678⟩,⟨Z3543,Z7281,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,Z7586,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R Z5070 u87 87),Z1103,Z1103⟩,⟨Z2166,(R (R Z5697 u38 38) u102 102),Z2166,Z2166⟩,⟨(R u117 Z2834 117),Z6736,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4167,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1335 u94 94),(R (R (R Z5196 u38 38) u87 87) u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 Z2280 112),Z5806,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u121 Z2982 121),Z6948,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4378 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1573 15),(R Z5312 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6142,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3317,(R (R Z7162 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z901,Z4572,Z901,Z901⟩,⟨(R u68 Z1862 68),(R (R Z5530 u38 38) u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,Z6440,Z2705,Z2705⟩,⟨Z3583,(R (R Z7331 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R (R Z7677 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1154,Z5109,Z1154,Z1154⟩,⟨Z2191,(R Z5715 u103 103),Z2191,Z2191⟩,⟨(R Z2907 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4198 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5232 u87 87),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2320,Z5834,Z2320,Z2320⟩,⟨(R Z3076 u59 59),Z7006,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z4472 u38 38) u102 102) u103 103),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5361 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2600,Z6208,Z2600,Z2600⟩,⟨Z3375,(R Z7193 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4620,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1995,Z5557,Z1995,Z1995⟩,⟨(R u53 Z2727 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3635,(R Z7423 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R Z7476 u80 80),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4692,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2100 57),(R (R (R Z5660 u38 38) u102 102) u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u65 Z214 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5148,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2226,Z5760,Z2226,Z2226⟩,⟨(R u121 Z2938 121),(R Z6907 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4250 u87 87),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1471,(R Z5268 u87 87),Z1471,Z1471⟩,⟨(R u112 Z2386 112),Z5954,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7048,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4497 u38 38) u102 102),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1782,Z5391,Z1782,Z1782⟩,⟨Z2662,(R Z6301 u80 80),Z2662,Z2662⟩,⟨Z3495,(R Z7251 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3745,(R Z7512 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u87 87),Z4727,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2141,(R (R Z5678 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2806,(R (R Z6705 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4141 u38 38) u102 102),(R (R Z7842 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1305,Z5169,Z1305,Z1305⟩,⟨Z2258,Z5785,Z2258,Z2258⟩,⟨(R u57 Z2954 57),(R Z6933 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4294,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5299 u87 87),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u112 Z2430 112),Z6081,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7122,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4530 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z5413,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,Z6378,Z2684,Z2684⟩,⟨Z3550,(R (R Z7289 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3795,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z153 4)⟩,⟨Z1118,(R (R Z5076 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2175,(R (R Z5701 u38 38) u102 102),Z2175,Z2175⟩,⟨(R Z2880 u64 64),Z6751,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4173,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u94 94),(R Z5200 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2285 112),Z5814,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3028 121),Z6964,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4398,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5334,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6162,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R Z7173 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z913,Z4586,Z913,Z913⟩,⟨Z1871,(R Z5536 u103 103),Z1871,Z1871⟩,⟨Z2713,(R Z6454 u94 94),Z2713,Z2713⟩,⟨Z3591,Z7367,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R Z7691 u94 94),(R u68 Z170 68)⟩,⟨Z1185,Z5114,Z1185,Z1185⟩,⟨Z2198,(R Z5726 u103 103),Z2198,Z2198⟩,⟨(R Z2911 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4210 u87 87) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z5248 u38 38) u87 87) u102 102),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2334,Z5854,Z2334,Z2334⟩,⟨Z3092,(R (R Z7015 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z4476 u38 38) u102 102),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1720,(R Z5369 u103 103),Z1720,Z1720⟩,⟨Z2607,Z6222,Z2607,Z2607⟩,⟨Z3413,(R Z7198 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z976 4),Z4637,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2003,Z5565,Z2003,Z2003⟩,⟨(R u53 Z2732 53),(R Z6542 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3644,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),Z4700,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2117 121),(R (R Z5664 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2755 53),Z6666,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3881,(R (R Z7793 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),Z5154,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5766,Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z6913,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4266 u38 38) u102 102),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1487,(R Z5274 u87 87),Z1487,Z1487⟩,⟨Z2401,(R Z5990 u94 94),Z2401,Z2401⟩,⟨Z3178,(R Z7076 u80 80),Z3178,Z3178⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4502 u38 38) u102 102),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1805,Z5395,Z1805,Z1805⟩,⟨Z2667,(R Z6322 u80 80),Z2667,Z2667⟩,⟨Z3530,Z7258,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R Z7522 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z5057 u87 87),Z1087,Z1087⟩,⟨Z2149,(R (R Z5683 u38 38) u102 102),Z2149,Z2149⟩,⟨(R u53 Z2810 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4150,(R (R Z7851 u64 64) u128 128),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1313,Z5181,Z1313,Z1313⟩,⟨(R Z2268 u48 48),Z5790,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z2974 121),(R Z6937 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4303,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R Z5303 u87 87),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨(R u112 Z2481 112),(R (R Z6100 u64 64) u128 128),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3237 u59 59),(R Z7129 u94 94),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z882,(R Z4546 u103 103),Z882,Z882⟩,⟨(R u4 Z1838 4),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,Z6402,Z2694,Z2694⟩,⟨Z3568,(R Z7296 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R (R Z7626 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),Z5080,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2182,(R (R Z5705 u38 38) u102 102),Z2182,Z2182⟩,⟨Z2891,(R Z6781 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z373 68),Z4180,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1346 27),(R Z5207 u87 87),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2296,Z5825,Z2296,Z2296⟩,⟨(R Z3050 u91 91),(R (R Z6981 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z635 78),Z4405,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R (R Z5352 u38 38) u102 102) u103 103),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2572,(R Z6174 u80 80),Z2572,Z2572⟩,⟨Z3341,Z7184,Z3341,Z3341⟩⟩,⟨⟨Z917,Z4597,Z917,Z917⟩,⟨(R u117 Z1914 117),Z5542,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2717,(R (R Z6491 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3596,Z7395,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3841,(R (R Z7717 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R (R Z5130 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u59 59),(R Z5730 u103 103),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u57 Z2926 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,(R Z4218 u87 87),Z436,Z436⟩,⟨(R u96 Z1431 96),(R (R (R Z5253 u38 38) u87 87) u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨(R Z3099 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4480 u38 38) u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1736,Z5376,Z1736,Z1736⟩,⟨Z2611,(R (R Z6230 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3420,Z7202,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5577,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u117 Z2738 117),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3686,(R (R Z7446 u80 80) u94 94),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R Z7461 u80 80),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z4682,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2079 u102 102) u103 103),Z5586,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2743 117),Z6606,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3861,(R (R Z7732 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u96 Z1223 96),(R (R Z5136 u38 38) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2217,(R Z5748 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2931 121),(R Z6886 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z464,(R Z4234 u87 87),Z464,Z464⟩,⟨(R u96 Z1438 96),(R (R Z5258 u87 87) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),Z5865,(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,⟨Z3105,Z7034,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4489 u38 38) u102 102),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1761 u102 102),Z5381,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2639 u59 59),(R Z6254 u94 94),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3470,(R (R Z7226 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7492,(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z4718,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2126 121),(R (R Z5670 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2780 117),Z6682,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3886,(R (R Z7822 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1288,Z5161,Z1288,Z1288⟩,⟨Z2238,Z5778,Z2238,Z2238⟩,⟨(R u57 Z2947 57),Z6921,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4281,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,(R Z5283 u87 87),Z1499,Z1499⟩,⟨(R u15 Z2416 15),Z6034,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3183,Z7089,Z3183,Z3183⟩⟩,⟨⟨Z811,(R (R Z4508 u38 38) u102 102),Z811,Z811⟩,⟨(R Z1817 u103 103),Z5406,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2674,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2674,Z2674⟩,⟨Z3539,Z7270,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3783,Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R Z5064 u87 87),Z1098,Z1098⟩,⟨Z2161,(R (R Z5694 u38 38) u102 102),Z2161,Z2161⟩,⟨(R u53 Z2821 53),Z6725,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4160,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1329,Z5191,Z1329,Z1329⟩,⟨(R u112 Z2274 112),Z5795,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z2979 121),(R Z6944 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4312,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 (R u15 Z1570 15) 27),(R Z5309 u87 87),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6122,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨(R Z3260 u128 128),Z7145,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z895,Z4566,Z895,Z895⟩,⟨(R u68 Z1857 68),(R (R Z5527 u38 38) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,Z6424,Z2700,Z2700⟩,⟨Z3577,(R Z7305 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z163 68)⟩,⟨Z1146,Z5087,Z1146,Z1146⟩,⟨Z2187,(R Z5712 u103 103),Z2187,Z2187⟩,⟨Z2901,Z6793,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z395 1),Z4188,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z5227 u87 87),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2316,Z5830,Z2316,Z2316⟩,⟨(R (R Z3073 u59 59) u64 64),(R Z6999 u94 94),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4418,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),(R (R Z5358 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2597,(R Z6194 u94 94),Z2597,Z2597⟩,⟨Z3357,(R Z7189 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4608,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1984,Z5551,Z1984,Z1984⟩,⟨(R u53 Z2724 53),Z6514,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3613,(R Z7420 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7468 u80 80),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4686,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R (R (R Z5657 u38 38) u102 102) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2748 117),Z6630,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u65 Z208 65)⟩,⟨Z1235,(R Z5142 u103 103),Z1235,Z1235⟩,⟨Z2223,Z5753,Z2223,Z2223⟩,⟨(R u121 Z2935 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4244 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1455,(R (R Z5264 u87 87) u103 103),Z1455,Z1455⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5869,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7040,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4493 u38 38) u102 102),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨Z2659,(R (R Z6292 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,Z7501,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4722,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2137,(R (R Z5675 u38 38) u102 102),Z2137,Z2137⟩,⟨(R u117 Z2786 117),(R (R Z6697 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4127,(R (R Z7831 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1299,Z5166,Z1299,Z1299⟩,⟨Z2242,Z5782,Z2242,Z2242⟩,⟨(R u57 Z2951 57),Z6928,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,(R Z5288 u87 87),Z1518,Z1518⟩,⟨(R u15 Z2420 15),(R Z6042 u80 80),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7099,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4512 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5410,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z6358,Z2679,Z2679⟩,⟨Z3546,(R (R Z7282 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R (R Z7587 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1105,(R Z5071 u87 87),Z1105,Z1105⟩,⟨Z2167,(R (R Z5698 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u117 Z2843 117),Z6740,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4168,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1336 u94 94),(R (R Z5197 u87 87) u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2281 112),Z5809,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z2998,Z6957,Z2998,Z2998⟩⟩,⟨⟨(R Z595 u80 80),Z4382,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1583 96),(R (R Z5328 u38 38) u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6146,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R (R Z7166 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z903,Z4578,Z903,Z903⟩,⟨(R u68 Z1863 68),(R (R Z5531 u38 38) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,Z6442,Z2706,Z2706⟩,⟨Z3585,(R (R Z7342 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R (R Z7681 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1155,Z5111,Z1155,Z1155⟩,⟨Z2193,(R Z5717 u103 103),Z2193,Z2193⟩,⟨Z2908,(R Z6808 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),(R Z4200 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5233 u87 87),Z1394,Z1394⟩,⟨Z2321,Z5835,Z2321,Z2321⟩,⟨(R Z3078 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z4473 u38 38) u102 102),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5362 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2601,Z6214,Z2601,Z2601⟩,⟨Z3376,(R Z7194 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4630,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1998,Z5562,Z1998,Z1998⟩,⟨(R u53 Z2728 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3637,(R (R Z7424 u80 80) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4694,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2102 57),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2752 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u65 Z218 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5149,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2228,Z5763,Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z6908,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z490,(R Z4252 u87 87),Z490,Z490⟩,⟨Z1472,(R Z5269 u87 87),Z1472,Z1472⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z5970 u80 80),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4498 u38 38) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1787,Z5392,Z1787,Z1787⟩,⟨Z2663,(R Z6302 u80 80),Z2663,Z2663⟩,⟨Z3505,(R Z7253 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3746,Z7516,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z4728,Z1076,Z1076⟩,⟨Z2143,(R (R Z5679 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u53 Z2807 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4142 u38 38) u102 102),(R (R Z7847 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1310,Z5170,Z1310,Z1310⟩,⟨(R Z2264 u48 48),Z5786,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z2955 57),(R Z6934 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4296,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5300 u87 87),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u112 Z2433 112),Z6094,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7123,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z859,(R Z4538 u103 103),Z859,Z859⟩,⟨(R u4 Z1834 4),Z5414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,Z6394,Z2689,Z2689⟩,⟨Z3563,Z7290,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,Z7597,(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),(R Z5077 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2176,(R (R Z5702 u38 38) u102 102),Z2176,Z2176⟩,⟨(R Z2881 u64 64),Z6761,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4174,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1340 u94 94),(R Z5204 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2287 112),Z5816,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3036 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4400,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5336,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,Z7177,Z3335,Z3335⟩⟩,⟨⟨Z914,Z4587,Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z5538 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2714,Z6486,Z2714,Z2714⟩,⟨Z3593,(R (R Z7369 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 Z171 68)⟩,⟨Z1186,(R (R (R Z5127 u38 38) u102 102) u103 103),Z1186,Z1186⟩,⟨Z2204,(R Z5727 u103 103),Z2204,Z2204⟩,⟨(R u57 Z2916 57),Z6823,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4212 u87 87) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1404 27),(R (R (R Z5249 u38 38) u87 87) u102 102),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2336,Z5855,Z2336,Z2336⟩,⟨Z3093,Z7019,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4477 u38 38) u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1726,(R Z5371 u103 103),Z1726,Z1726⟩,⟨Z2608,Z6224,Z2608,Z2608⟩,⟨Z3415,(R Z7199 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z978 4),Z4638,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨(R u53 Z2735 53),(R Z6546 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3645,(R Z7439 u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R Z7486 u80 80),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z4702,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2119 121),(R (R Z5666 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2757 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3882,(R (R Z7795 u64 64) u128 128),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1271 121),Z5155,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5767,Z2234,Z2234⟩,⟨(R u121 Z2943 121),Z6914,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),(R (R Z4267 u38 38) u102 102),(R u27 (R u15 Z505 15) 27),(R u27 (R u15 Z505 15) 27)⟩,⟨(R Z1495 u94 94),(R Z5275 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2412,Z6006,Z2412,Z2412⟩,⟨(R Z3179 u64 64),(R Z7077 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4503 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u103 103),Z5396,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,(R Z6326 u80 80),Z2668,Z2668⟩,⟨Z3531,Z7259,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R Z7525 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z5059 u87 87),Z1088,Z1088⟩,⟨Z2151,(R (R Z5684 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u53 Z2817 53),Z6714,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,⟨Z1316,Z5182,Z1316,Z1316⟩,⟨(R u112 Z2269 112),Z5791,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u121 Z2975 121),(R Z6940 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4304,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1566 27),(R Z5305 u87 87),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 Z2482 112),Z6102,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3256,(R Z7131 u94 94),Z3256,Z3256⟩⟩,⟨⟨Z885,(R Z4548 u103 103),Z885,Z885⟩,⟨(R u68 Z1848 68),(R (R Z5522 u38 38) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,Z6406,Z2696,Z2696⟩,⟨Z3570,(R (R Z7297 u80 80) u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,(R (R Z7629 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1127 u94 94),Z5082,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,(R (R Z5706 u38 38) u102 102),Z2183,Z2183⟩,⟨Z2892,(R (R Z6783 u80 80) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),Z4181,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1349 27),(R (R (R Z5223 u38 38) u87 87) u102 102),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2300,Z5826,Z2300,Z2300⟩,⟨Z3052,Z6989,Z3052,Z3052⟩⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z5353 u38 38) u102 102),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨(R u27 Z922 27),Z4599,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u117 Z1917 117),Z5543,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2718,(R (R Z6492 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3599,(R (R Z7396 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z175,Z3854,Z7723,Z175⟩,⟨(R Z1208 u32 32),(R (R Z5132 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2213 u59 59),(R Z5741 u103 103),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u57 Z2927 57),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,(R Z4220 u87 87),Z440,Z440⟩,⟨(R u96 Z1432 96),(R (R (R Z5254 u38 38) u87 87) u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2346,Z5860,Z2346,Z2346⟩,⟨(R Z3100 u128 128),Z7028,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4481 u38 38) u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1741,Z5377,Z1741,Z1741⟩,⟨Z2613,(R (R Z6232 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3462,Z7204,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z986 4),Z4676,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2055 u48 48),Z5581,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2739 117),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3690,(R (R Z7450 u80 80) u94 94),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R Z7462 u80 80),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4683,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R (R (R Z5653 u38 38) u102 102) u103 103),Z2083,Z2083⟩,⟨(R u117 Z2744 117),Z6622,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R Z7743 u94 94),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z5137 u38 38) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,(R Z5749 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2932 121),Z6888,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4238 u87 87),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1439 96),(R (R Z5259 u87 87) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2372 u14 14) u38 38) u48 48),Z5866,(R (R (R Z2372 u14 14) u38 38) u48 48),(R (R (R Z2372 u14 14) u38 38) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7035 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4490 u38 38) u102 102),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1762,Z5382,Z1762,Z1762⟩,⟨Z2648,Z6258,Z2648,Z2648⟩,⟨Z3471,(R Z7228 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7494,(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z4719,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2128 121),(R (R Z5671 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2781 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4122 u87 87),Z7825,(R u78 Z268 78)⟩,⟨Z1289,Z5162,Z1289,Z1289⟩,⟨Z2239,Z5779,Z2239,Z2239⟩,⟨(R u57 Z2948 57),(R Z6922 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4282,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1505,(R Z5284 u87 87),Z1505,Z1505⟩,⟨(R u15 Z2417 15),Z6036,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3205 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4509 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5407,Z1818,Z1818⟩,⟨Z2675,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2675,Z2675⟩,⟨Z3540,(R (R Z7271 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,(R Z5065 u87 87),Z1099,Z1099⟩,⟨Z2163,(R (R Z5695 u38 38) u102 102),Z2163,Z2163⟩,⟨(R u53 Z2822 53),Z6728,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4165,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1330,Z5192,Z1330,Z1330⟩,⟨(R u112 Z2275 112),Z5803,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z2980 121),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4374 u38 38) u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1571 27),(R Z5310 u87 87),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6126,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨(R Z3261 u128 128),Z7150,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z897,Z4567,Z897,Z897⟩,⟨(R u68 Z1859 68),(R (R Z5528 u38 38) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2703,Z6426,Z2703,Z2703⟩,⟨Z3579,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R (R Z7666 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1151,(R (R Z5103 u38 38) u102 102),Z1151,Z1151⟩,⟨Z2188,(R Z5713 u103 103),Z2188,Z2188⟩,⟨Z2904,Z6798,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z402 1),(R Z4190 u87 87),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u27 Z1365 27) u59 59),(R Z5229 u87 87),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨Z2318,Z5832,Z2318,Z2318⟩,⟨(R (R Z3074 u59 59) u64 64),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4420,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),(R (R Z5359 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z6197,Z2598,Z2598⟩,⟨Z3359,(R Z7191 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z966 u87 87),Z4614,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1986,Z5555,Z1986,Z1986⟩,⟨(R u53 Z2725 53),Z6524,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,(R Z7421 u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7472 u80 80),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4688,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2097 57),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R Z7756 u94 94),(R u65 Z212 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5144 u103 103),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2224,Z5757,Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R Z6902 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4246 u87 87),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1469,(R (R Z5265 u87 87) u103 103),Z1469,Z1469⟩,⟨(R u78 Z2381 78),Z5871,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7042,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4494 u38 38) u102 102),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1771,Z5388,Z1771,Z1771⟩,⟨Z2660,(R Z6294 u80 80),Z2660,Z2660⟩,⟨Z3491,Z7245,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,Z7510,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4723,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2138,(R (R Z5676 u38 38) u102 102),Z2138,Z2138⟩,⟨(R u117 Z2788 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4134,(R (R Z7832 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1300,Z5167,Z1300,Z1300⟩,⟨Z2245,Z5783,Z2245,Z2245⟩,⟨(R u57 Z2952 57),Z6929,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4291,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5289 u87 87),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u15 Z2421 15),Z6050,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3209 u94 94),(R (R Z7117 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4520 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z5411,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R Z6362 u94 94),Z2680,Z2680⟩,⟨Z3547,(R (R Z7286 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3791,(R Z7588 u94 94),(R u4 Z146 4)⟩,⟨Z1114,(R Z5072 u87 87),Z1114,Z1114⟩,⟨Z2173,(R (R Z5699 u38 38) u102 102),Z2173,Z2173⟩,⟨Z2859,(R (R Z6747 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1337 u94 94),(R Z5198 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2282,Z5812,Z2282,Z2282⟩,⟨(R u121 Z3026 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,Z4386,Z599,Z599⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5329 u103 103),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6150,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R (R Z7171 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z908,Z4579,Z908,Z908⟩,⟨(R u68 Z1864 68),(R Z5532 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2709,(R (R Z6446 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3586,(R (R Z7352 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,(R (R Z7684 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1182,Z5112,Z1182,Z1182⟩,⟨Z2194,(R Z5721 u103 103),Z2194,Z2194⟩,⟨(R Z2909 u128 128),Z6809,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4206 u38 38) u87 87) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1397 27),(R Z5234 u87 87),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2323,Z5836,Z2323,Z2323⟩,⟨Z3086,Z7009,Z3086,Z3086⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z4474 u38 38) u102 102),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1706,(R Z5365 u103 103),Z1706,Z1706⟩,⟨Z2602,Z6217,Z2602,Z2602⟩,⟨Z3378,(R Z7196 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z970,Z4632,Z970,Z970⟩,⟨Z2001,Z5563,Z2001,Z2001⟩,⟨(R u53 Z2729 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R Z7428 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4696,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2112 121),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2753,(R (R Z6652 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5151,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2230,Z5764,Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z6910,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1473,(R Z5272 u87 87),Z1473,Z1473⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5978,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3158,(R Z7069 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4499 u38 38) u102 102),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1788,Z5393,Z1788,Z1788⟩,⟨Z2665,(R Z6306 u80 80),Z2665,Z2665⟩,⟨Z3506,(R Z7254 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,Z7520,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,Z4730,Z1077,Z1077⟩,⟨Z2145,(R (R Z5681 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u53 Z2808 53),(R (R Z6709 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4143 u38 38) u102 102),(R (R Z7848 u64 64) u128 128),(R (R Z330 u87 87) u103 103)⟩,⟨Z1311,Z5171,Z1311,Z1311⟩,⟨Z2266,Z5787,Z2266,Z2266⟩,⟨(R u57 Z2956 57),(R Z6935 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4298,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R Z5301 u87 87),Z1553,Z1553⟩,⟨Z2439,(R (R Z6097 u64 64) u128 128),Z2439,Z2439⟩,⟨(R (R Z3234 u59 59) u64 64),Z7124,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z864,(R Z4542 u103 103),Z864,Z864⟩,⟨(R u4 Z1836 4),Z5416,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,(R (R Z6398 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3564,(R (R Z7291 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,Z7600,(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),Z5078,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R (R Z5703 u38 38) u102 102),Z2177,Z2177⟩,⟨Z2882,(R (R Z6763 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z367 68),Z4175,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1343 27),(R Z5205 u87 87),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2292,Z5823,Z2292,Z2292⟩,⟨(R u121 Z3037 121),(R Z6972 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4402,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5338,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6168 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7178 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z915,Z4590,Z915,Z915⟩,⟨(R u53 Z1888 53),(R Z5539 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2715,(R (R Z6489 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3594,(R (R Z7387 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,Z7707,(R u68 Z172 68)⟩,⟨Z1189,(R (R Z5128 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2207,(R Z5728 u103 103),Z2207,Z2207⟩,⟨(R u57 Z2917 57),Z6826,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1410,(R (R (R Z5250 u38 38) u87 87) u102 102),Z1410,Z1410⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨Z3094,Z7020,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4478 u38 38) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1734 u38 38),(R Z5372 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2609,Z6226,Z2609,Z2609⟩,⟨Z3417,(R Z7200 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z980 4),Z4639,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2036,Z5574,Z2036,Z2036⟩,⟨(R u53 Z2736 53),(R Z6550 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3683,(R Z7441 u80 80),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),Z4704,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2121 121),(R (R Z5667 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2758 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3883,(R (R Z7796 u64 64) u128 128),(R (R Z253 u14 14) u38 38)⟩,⟨(R u121 Z1279 121),Z5156,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5774,Z2235,Z2235⟩,⟨(R u121 Z2944 121),Z6915,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R (R Z4268 u38 38) u102 102),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R Z1496 u94 94),(R Z5276 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2413,(R (R Z6026 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3180 u64 64),(R Z7079 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4504 u38 38) u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1814 u103 103),Z5403,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2669,(R Z6330 u80 80),Z2669,Z2669⟩,⟨Z3534,Z7262,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R (R Z5061 u38 38) u87 87) u102 102),Z1090,Z1090⟩,⟨Z2154,(R (R Z5685 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u53 Z2818 53),(R Z6716 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4157,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨Z2271,Z5792,Z2271,Z2271⟩,⟨(R u121 Z2976 121),(R Z6941 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4305,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1567 15),(R Z5306 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2485 112),(R Z6110 u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3257,(R Z7132 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z887,(R Z4552 u103 103),Z887,Z887⟩,⟨(R u68 Z1851 68),(R (R Z5523 u38 38) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,(R Z6410 u94 94),Z2697,Z2697⟩,⟨Z3572,(R Z7298 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,(R (R Z7631 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),Z5084,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2184,(R (R Z5707 u38 38) u102 102),Z2184,Z2184⟩,⟨Z2895,(R Z6787 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R Z384 u80 80),Z4182,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u27 Z1352 27),(R (R Z5224 u87 87) u103 103),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2302,Z5827,Z2302,Z2302⟩,⟨Z3066,(R (R Z6991 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z651 u79 79),Z4407,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5354 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6182,Z2581,Z2581⟩,⟨Z3352,Z7186,Z3352,Z3352⟩⟩,⟨⟨(R u27 Z926 27),Z4602,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5547,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2721 53),(R Z6494 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3601,(R (R Z7397 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3858,(R (R Z7726 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1219 96),(R (R Z5133 u38 38) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2214 u59 59),(R Z5743 u103 103),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u57 Z2928 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z456,(R Z4222 u87 87),Z456,Z456⟩,⟨(R u96 Z1433 96),(R (R (R Z5255 u38 38) u87 87) u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2347,Z5861,Z2347,Z2347⟩,⟨(R Z3101 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4482 u38 38) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1746,Z5378,Z1746,Z1746⟩,⟨Z2623,(R Z6234 u80 80),Z2623,Z2623⟩,⟨Z3465,(R Z7205 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5582,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u117 Z2740 117),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3691,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34009 ok34009)
