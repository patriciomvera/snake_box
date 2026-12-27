import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34560 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359035) (lf 7674638252865355120666) (lf 90119)) (node (lf 8486322021408760414342) (lf 1135043454599921784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 8855365009061525962828) (lf 6107537483) (lf 6107537483)) (node (lf 1117024664285675688) (lf 5903651734897633214476) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1812045835) (lf 3285391) (lf 8191201135623248773156) (lf 1812045835)) (node (lf 132503030849705) (lf 837768490630152236) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609439695047) (lf 136354743648356) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 5903633721598635327502) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 125351036813317) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 8043699246124900122670) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1022401787874983958) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 720658405899026452) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214764557) (lf 1135009369605242938) (lf 2214764557) (lf 2214764557)) (node (lf 1548465) (lf 8855464075059188760628) (lf 1548465) (lf 1548465)) (node (lf 69825364451359) (lf 1130525564072607792) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 6493947550754970746902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8191327230915257237530) (lf 1597579)) (node (lf 1384613) (lf 1026916379263352862) (lf 1384613) (lf 1384613)) (node (lf 51132458688525) (lf 9298194953222417596492) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941707) (lf 7231844329804901122060) (lf 1941707) (lf 1941707))) (node (node (lf 5167489035) (lf 3506557) (lf 7674737344151785357360) (lf 5167489035)) (node (lf 12148170899) (lf 1026922976333217836) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226405969936) (lf 138001326563388) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919390896) (lf 6936669404126758780942) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 819738705199775878) (lf 11677319173) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 125356003328046) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1022418280818081818) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 972862187813158932) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165847) (lf 1080977169327194190) (lf 52229017165847) (lf 52229017165847)) (node (lf 14161600707) (lf 112162400469046) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 999902478013808700) (lf 827491) (lf 827491)) (node (lf 3440925) (lf 7969714098252183502870) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3211609) (lf 8191147090228696973344) (lf 581639)) (node (lf 33538393350157) (lf 1144016568389681182) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 139651802185806) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 6789194529629104635916) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 100064484048926) (lf 8191246184813662093372) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 1135026961187029036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586579) (lf 1130524462145044492) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 6125057700878335901710) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 12080701492) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 9371765743541136310324) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 1022418281220735008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000063164) (lf 936838887815544852) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 5682236762817187397644) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 7231970436092025864214) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3424613) (lf 8191291205416773091360) (lf 1253511)) (node (lf 97318524510351) (lf 16912449566) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 9372081014206750490710) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 8191237151226128269324) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 98965106622508) (lf 5436088337) (lf 5436088337)) (node (lf 11437512781245968695318) (lf 8486313017503677579310) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14765670596) (lf 1130525561790906382) (lf 14765670596) (lf 14765670596)) (node (lf 8121147495) (lf 7674674275065304383502) (lf 8121147495) (lf 8121147495))) (node (node (lf 102264984453258) (lf 1026920779524898870) (lf 102264984453258) (lf 102264984453258)) (node (lf 11658900734477227950124) (lf 9371864822732938641460) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1810525) (lf 1022424878559035428) (lf 1810525) (lf 1810525)) (node (lf 211114689233008) (lf 891816085010481172) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 1026913085091496068) (lf 17046741118) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 9150566947541339553850) (lf 5973286983) (lf 5973286983)) (node (lf 16175128777) (lf 882782497342128140) (lf 16175128777) (lf 16175128777)) (node (lf 3244337) (lf 6936696432321592819738) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 8191183115727181119514) (lf 286739)) (node (lf 2751782949) (lf 98959536521246) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 119860458373196) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 6789095450437302304780) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3424627) (lf 6936804525309719674918) (lf 9597722763)) (node (lf 16174686377) (lf 981883680853491756) (lf 16174686377) (lf 16174686377)) (node (lf 131405532684431) (lf 136354877866086) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 6789077437138304417806) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 131950321729580) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 9298077843139431333934) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976631447) (lf 846759199962005526) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 882787994900283412) (lf 2039929) (lf 2039929))) (node (node (lf 6241394701) (lf 13691297868) (lf 6241394701) (lf 6241394701)) (node (lf 1450145) (lf 9371981916323250487348) (lf 1450145) (lf 1450145)) (node (lf 69825364353055) (lf 1022424879901212728) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293455) (lf 7305604289999667413014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 6936714450018637217824) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 837768490630152222) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 117661569302606) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 8117288045344570212364) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 7674692312553558081592) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 927853678659469356) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 1022405085738827788) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 8191048001141289992206) (lf 958515) (lf 958515))) (node (node (lf 963870385950048390) (lf 1080959577141149742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622825) (lf 138550143057966) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 1022424877887946778) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 747685501624123412) (lf 2089211) (lf 2089211))) (node (node (lf 52228882915343) (lf 1080981567373705302) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953832472922519257092) (lf 117659958689846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 1022438074846249028) (lf 1876195) (lf 1876195)) (node (lf 3473695) (lf 6936714444521079078934) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1630343) (lf 3342681) (lf 8117396142730743578656) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1135020364117164062) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 119861129461846) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 8191147079233580695564) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 245765) (lf 8191327249606954909756) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 16643981356) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 1022401787338113038) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7231862345302922264590) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 1135006071204577332) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 8043618184630142189620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350219) (lf 1022425977802244128) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 936839987327189012) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 16107044869) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 8412634134196832010298) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 6493893502061884063756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 8117414151631694954518) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3359079) (lf 6936723459416915230756) (lf 1253509)) (node (lf 11745452199) (lf 1135033558256893982) (lf 11745452199) (lf 11745452199)) (node (lf 52232104501263) (lf 136354072559706) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 8191327223218675843084) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 102263507337260) (lf 11879456911) (lf 11879456911)) (node (lf 12416639143) (lf 6863008546213539004462) (lf 12416639143) (lf 12416639143)) (node (lf 52232775720983) (lf 124805710135316) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7969840194643703595022) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983751221386) (lf 1135007170716205110) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091061) (lf 9298086853637220974644) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1130504672680280102) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 999902477677985812) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 1117018060839911524) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 131953878499386) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 999876089398591500) (lf 16712081637) (lf 16712081637)) (node (lf 3424565) (lf 7969714100451206758426) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8117414153830718210074) (lf 1335429)) (node (lf 3825541157) (lf 360478) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 9298140910026889052236) (lf 14698537163) (lf 14698537163)) (node (lf 909355) (lf 7969687071156861091852) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3449251) (lf 8191201136722760400934) (lf 10403045515)) (node (lf 3691421747) (lf 837769590141796396) (lf 3691421747) (lf 3691421747)) (node (lf 8781587041621250719886) (lf 138554572243056) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7583965233) (lf 7674521152677973508110) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 138547525812268) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8855364992568851546158) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1022425977131155478) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 999881586956746772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6241624085) (lf 1117004866700378188) (lf 6241624085) (lf 6241624085)) (node (lf 12416589985) (lf 7896044233139708969014) (lf 12416589985) (lf 12416589985)) (node (lf 140202699612367) (lf 891816086956720188) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293461) (lf 8191048005539336503318) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3211601) (lf 6789149504627947126816) (lf 303109)) (node (lf 11745452195) (lf 1135006070465789982) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114897932) (lf 119860592590926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056395) (lf 6936714439023520940044) (lf 2056395) (lf 2056395))) (node (node (lf 112159649513604) (lf 3539327) (lf 8117504242315940200504) (lf 112159649513604)) (node (lf 33538661834789) (lf 1080976068271767596) (lf 33538661834789) (lf 33538661834789)) (node (lf 941365585509941392) (lf 1022418279878557708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007667) (lf 6789122473134578204686) (lf 1007667) (lf 1007667))) (node (node (lf 3825410071) (lf 819754097153851444) (lf 3825410071) (lf 3825410071)) (node (lf 11585104750433446281258) (lf 9298239972726016966702) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 136903762043033) (lf 1022438072027676698) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566573) (lf 936836688792256532) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960966121102983182) (lf 14630469637) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 125907840311491) (lf 9298140897932261146678) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598021) (lf 3473755) (lf 7969840204539308245024) (lf 598021)) (node (lf 1433647) (lf 14630469662) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 125358687682646) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 8117396131735627300876) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 131950321729566) (lf 8191291225207982391364) (lf 1140973581)) (node (lf 101167217918116) (lf 1135033558256893996) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698569923) (lf 1022407284896333838) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 6789149494732342476814) (lf 8389599349) (lf 8389599349))) (node (node (lf 3959676955) (lf 837769595174993974) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860085) (lf 9150422829054728552500) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733373595) (lf 1130524463487221792) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114718431) (lf 936845484885409812) (lf 17114718431) (lf 17114718431))) (node (node (lf 1351717) (lf 16643981317) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 8855364999165921312826) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 675616911396077580) (lf 16577781959) (lf 16577781959)) (node (lf 3522861) (lf 8191246163922941165590) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3506535) (lf 7674638258362913259556) (lf 1384593)) (node (lf 8781442908838841073806) (lf 819750793317302316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945547) (lf 9371972930014716657754) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 720654007852498958) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 117656670355500) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 8412535048407959912494) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 124807186710548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7674728318260832927758) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911067) (lf 12482723845) (lf 4093911067) (lf 4093911067)) (node (lf 2089147) (lf 8855419039062914973748) (lf 2089147) (lf 2089147)) (node (lf 16980353229) (lf 1022424878693253158) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 999907975236206612) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1144039658738401380) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 9150611983537613340730) (lf 14027399365) (lf 14027399365)) (node (lf 16711983273) (lf 6493929530858903093260) (lf 16711983273) (lf 16711983273)) (node (lf 3473719) (lf 6936714446720102334490) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 7674737332057157451802) (lf 1335431)) (node (lf 12416524455) (lf 918829986595848222) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 136353133035596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133264657432618) (lf 6125039685380314759180) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 3391869) (lf 8117396151526836600880) (lf 13624369291)) (node (lf 3959840787) (lf 927843783054671916) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 139654889193596) (lf 1712209) (lf 1712209)) (node (lf 16175177937) (lf 5903651735997144842254) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517438318590189256710) (lf 819750798618968110) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 9298122879135705120814) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 1022405086678351898) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16711884985) (lf 828746997589819412) (lf 16711884985) (lf 16711884985))) (node (node (lf 18144022454295) (lf 1144026464598868044) (lf 18144022454295) (lf 18144022454295)) (node (lf 5033746499) (lf 9297996782744185028662) (lf 5033746499) (lf 5033746499)) (node (lf 139652943790294) (lf 1130517868296405052) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277079) (lf 6936696430122569564182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3424599) (lf 6936768493214165762080) (lf 1613957)) (node (lf 12550758539) (lf 12482723870) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 126457662455886) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 100064484048903) (lf 7969876248729490063420) (lf 43433863667727)) (node (lf 33538930286613) (lf 1135020364117164076) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823225868432) (lf 1022424876948422668) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 7674566188674247294990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 981883680853491717) (lf 5972893717) (lf 5972893717)) (node (lf 11585104749883086422042) (lf 8043600170231632674868) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1130525562596212762) (lf 1794139) (lf 1794139)) (node (lf 8389500989) (lf 747687700647411732) (lf 8389500989) (lf 8389500989))) (node (node (lf 2214846489) (lf 1026940570868416602) (lf 2214846489) (lf 2214846489)) (node (lf 8412634141899923931268) (lf 136351656640566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1022439175700070488) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 7674638250666331865110) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3318163) (lf 7674728328156437577760) (lf 598057)) (node (lf 11142328842871013457958) (lf 15301640222) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854109071898132620) (lf 139652339056726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 7674692288364302270476) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 139647037456414) (lf 8191327260602071187536) (lf 2214731789)) (node (lf 31339772796967) (lf 6715425586424339398702) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832836805) (lf 1130506870092955662) (lf 14832836805) (lf 14832836805)) (node (lf 8389566517) (lf 6936768483318561112078) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673615371) (lf 963870384741597238) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094074925) (lf 8043699249423435006004) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 1022418281489170468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523817073) (lf 936849882931986452) (lf 8523817073) (lf 8523817073))) (node (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 8855401027962940342330) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175128805) (lf 747674506507747340) (lf 16175128805) (lf 16175128805)) (node (lf 3457327) (lf 8191345243114743496726) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3441003) (lf 7674674287159932289060) (lf 1646761)) (node (lf 11216124826914795126800) (lf 11677319212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858267791) (lf 9298276025712291807322) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 846754799297921038) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252850316) (lf 360453) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 8412553062806469427246) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 124809065988116) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 8191291195521168441358) (lf 16712130743) (lf 16712130743))) (node (node (lf 6241345557) (lf 1026922978682372154) (lf 6241345557) (lf 6241345557)) (node (lf 17114292407) (lf 131953475846196) (lf 17114292407) (lf 17114292407)) (node (lf 69825364451415) (lf 846773493613166640) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 999920069864292372) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553286) (lf 1135033558995271782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712329) (lf 9298276008120105762874) (lf 1712329) (lf 1712329)) (node (lf 1117024664420122792) (lf 7674521151578461880332) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3211577) (lf 8191102050933888303130) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 8117360110635189665818) (lf 155659)) (node (lf 8486322024707362447494) (lf 1144050653720461432) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107553867) (lf 117661435084876) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 6051225687487578062860) (lf 909421) (lf 909421))) (node (node (lf 5033271307) (lf 3482023) (lf 8191246171619522560036) (lf 5033271307)) (node (lf 11879702673) (lf 918833285130780716) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 138553766936676) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 6051207674188580175886) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 125353251864620) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 792716001010696212) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093911061) (lf 1135009369739460666) (lf 4093911061) (lf 4093911061)) (node (lf 1548449) (lf 9298185932829023305780) (lf 1548449) (lf 1548449)) (node (lf 69825364418639) (lf 846777891659677752) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 6789095455934860443670) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3342663) (lf 8191345245313766752282) (lf 1335443)) (node (lf 1450153) (lf 1035923578652311582) (lf 1450153) (lf 1450153)) (node (lf 51132727140421) (lf 9372026965513663807564) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 7305631306099873546252) (lf 1941675) (lf 1941675))) (node (node (lf 42334217674763) (lf 3539325) (lf 8117504237917893689392) (lf 42334217674763)) (node (lf 12550856883) (lf 1116994970222805036) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595533) (lf 124803965157388) (lf 132505178595533) (lf 132505178595533)) (node (lf 974965) (lf 7231817309306648477710) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 11678031918) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 126455514972206) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854838808) (lf 846761398985261082) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007707) (lf 990876586591076372) (lf 1007707) (lf 1007707))) (node (node (lf 52229017165839) (lf 1135020364855738446) (lf 52229017165839) (lf 52229017165839)) (node (lf 8338874188302428700867) (lf 9298077847537477845046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1022425980218163268) (lf 843875) (lf 843875)) (node (lf 3473693) (lf 8117288050842128351254) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171591) (lf 3227993) (lf 6936804522011184791584) (lf 1171591)) (node (lf 33538124849165) (lf 13690830878) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 9298239990318203011150) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 6936768482219049484300) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 102263507337246) (lf 8117504244514963456060) (lf 113811198697611)) (node (lf 93091568025196665124454420) (lf 15301640236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761491) (lf 1022439170599796748) (lf 1761491) (lf 1761491)) (node (lf 2056419) (lf 6493992582353198022670) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1035926879268028468) (lf 12416393367) (lf 12416393367)) (node (lf 12550824107) (lf 7527109350565335220276) (lf 12550824107) (lf 12550824107)) (node (lf 104576584816600607743361050) (lf 846764697520144416) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139104999932092) (lf 990882084149297172) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 9372062982216054931510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219142) (lf 5903597691702104670220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260711) (lf 7305757412386998288406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3457381) (lf 8191327234213792120864) (lf 1384583)) (node (lf 11879702695) (lf 17046683678) (lf 11879702695) (lf 11879702695)) (node (lf 44535523106831) (lf 125358956118106) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 8191246158425383026700) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 100064484048940) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 8855247898978539700270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14765719748) (lf 124804904730644) (lf 14765719748) (lf 14765719748)) (node (lf 8121147479) (lf 8191183109130111352846) (lf 8121147479) (lf 8121147479))) (node (node (lf 119857170497674) (lf 1035927978779656246) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685107381) (lf 7896134304032744914996) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605901) (lf 1022439172210409508) (lf 68725718605901) (lf 68725718605901)) (node (lf 211114555015280) (lf 936852081955274772) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 8412526037914533249156) (lf 17046757502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 9371927876426256826426) (lf 5436416069) (lf 5436416069)) (node (lf 16175128745) (lf 936825693675880460) (lf 16175128745) (lf 16175128745)) (node (lf 3260721) (lf 7231844337501482516506) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7305757414586021543962) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 102258474057758) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 8412697194487219961932) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 6936669403027247153164) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3506547) (lf 7674674288259443916838) (lf 10403029131)) (node (lf 16174686353) (lf 12080021548) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491791) (lf 138553901154406) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210993) (lf 6936651389728249266190) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161240211) (lf 136348368306220) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 9371864819434403758126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118211661586583) (lf 1022420479572934678) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147449) (lf 891795194289242132) (lf 8121147449) (lf 8121147449))) (node (node (lf 6241624097) (lf 13691314252) (lf 6241624097) (lf 6241624097)) (node (lf 12685090993) (lf 9298239976024551850036) (lf 12685090993) (lf 12685090993)) (node (lf 12913148743045081579550) (lf 1130525564609478712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195157) (lf 7674539171474529533974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3457357) (lf 7674584212968361459744) (lf 1089541)) (node (lf 3959791659) (lf 918833285130780702) (lf 3959791659) (lf 3959791659)) (node (lf 100344237589254090412032012) (lf 8855401038958056620110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958059) (lf 8191075021639542636556) (lf 1958059) (lf 1958059))) (node (node (lf 112709673787531) (lf 3441023) (lf 8117414170323392626744) (lf 112709673787531)) (node (lf 12550824083) (lf 963882476215304236) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 1022407284762116108) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 6051252710184853962766) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1135002772535476270) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 139649654702126) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1022431474957811738) (lf 16711885015) (lf 16711885015)) (node (lf 2056411) (lf 792721498568917012) (lf 2056411) (lf 2056411))) (node (node (lf 52228882882575) (lf 1135024762768031830) (lf 52228882882575) (lf 52228882882575)) (node (lf 97926681079912863791333380) (lf 8486466144289054965814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1022439174357893188) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 6789149499130388987926) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204807) (lf 3359067) (lf 8191183119025716002848) (lf 204807)) (node (lf 90673421238059478307651596) (lf 14362001438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 8412697199984778100822) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 6936804511016068513804) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190414786694) (lf 1089566) (lf 8191345264005464424508) (lf 927837190414786694)) (node (lf 103916265447589) (lf 16912449580) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 1130488178395004942) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7305649321597894688782) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 102266661453876) (lf 1548349) (lf 1548349)) (node (lf 122610379350171) (lf 1022431475360464928) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523735135) (lf 828759092217905172) (lf 8523735135) (lf 8523735135))) (node (node (lf 12013854883) (lf 16107217008) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 8855355991966666555450) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577847527) (lf 6936615359831718608908) (lf 16577847527) (lf 16577847527)) (node (lf 3440941) (lf 8191201127926667378710) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3408231) (lf 6789194542823244169252) (lf 1384581)) (node (lf 11745452175) (lf 1135039055815114782) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929432590) (lf 138553095848026) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 8191345237617185357836) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 102263641554988) (lf 14026940559) (lf 14026940559)) (node (lf 12416639127) (lf 7527091332868290822190) (lf 12416639127) (lf 12416639127)) (node (lf 48934106488855) (lf 124806381305876) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 8117414147233648443406) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 1144014369836744758) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198964) (lf 117659824472116) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832853197) (lf 846767996055027750) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 936856480001851412) (lf 3260675) (lf 3260675))) (node (node (lf 56628003282983) (lf 1135032459349426276) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 136351925076026) (lf 14027399367) (lf 14027399367)) (node (lf 16175112393) (lf 5682272791614206427148) (lf 16175112393) (lf 16175112393)) (node (lf 3473717) (lf 8117288053041151606810) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8191201130125690634266) (lf 1597573)) (node (lf 3825606697) (lf 131948911886366) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 125358016593996) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 8117261023746805940236) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 3187075) (lf 8117504232420335550502) (lf 11476787339)) (node (lf 3959857203) (lf 12214255660) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297806) (lf 139654083887216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 7969669057857863204878) (lf 16175194321) (lf 16175194321))) (node (node (lf 47830836387863) (lf 139646903238700) (lf 47830836387863) (lf 47830836387863)) (node (lf 136901614297269) (lf 8043744282121173909550) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116066455) (lf 1022435872735952918) (lf 135804116066455) (lf 135804116066455)) (node (lf 8120901689) (lf 720660604922314772) (lf 8120901689) (lf 8120901689))) (node (node (lf 6241624077) (lf 1135019265209892940) (lf 6241624077) (lf 6241624077)) (node (lf 103366442483872) (lf 8043618185729653817398) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202699579599) (lf 1130512370738184252) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 6125039690877872898070) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3244369) (lf 7674593220167616217120) (lf 565253)) (node (lf 12550791339) (lf 1144013269854748702) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 8412697195586731589710) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 7231862344203410636812) (lf 2056363) (lf 2056363))) (node (node (lf 112159850864772) (lf 3178881) (lf 8191291218610912624696) (lf 112159850864772)) (node (lf 33538661834773) (lf 1135019264605519916) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855378520966094717072) (lf 846753702403866636) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 6936696425724523053070) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 5972893719) (lf 5972893719)) (node (lf 11585104750433446281242) (lf 9372062977818008420398) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16711885001) (lf 1130524463084568602) (lf 16711885001) (lf 16711885001)) (node (lf 8389566557) (lf 972865486348091412) (lf 8389566557) (lf 8389566557))) (node (node (lf 10551960966121102950414) (lf 14630821978) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 15369543875) (lf 125356540198966) (lf 15369543875) (lf 15369543875)) (node (lf 13134604257418382426180) (lf 1022439174492110918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277089) (lf 7674593214670058078230) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3490139) (lf 8117414157129253093408) (lf 598033)) (node (lf 26941189349391) (lf 1080983764853276702) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 131955757547606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 8191183108030599725068) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 138547391594526) (lf 8191345268403510935620) (lf 2214731791)) (node (lf 103366241173668) (lf 1144040757645852716) (lf 103366241173668) (lf 103366241173668)) (node (lf 14698569875) (lf 1130494775464869902) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 6936723447322287325198) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107160603) (lf 918834388467810358) (lf 6107160603) (lf 6107160603)) (node (lf 4094124077) (lf 9371783757939645825076) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 1022439171941974048) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678942) (lf 990888681219162132) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 9298086856935755857978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 693631310173995020) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8117504223624242528278) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646737) (lf 3539303) (lf 8117360116132747804708) (lf 1646737)) (node (lf 1450033) (lf 837765192095219756) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9298194960918998990938) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 738668406630416398) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 119852807585797) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 9297978763947629002798) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 138001326243860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114800375) (lf 8191237152325639897102) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241394715) (lf 12483338298) (lf 6241394715) (lf 6241394715)) (node (lf 1499311) (lf 9298140896832749518900) (lf 1499311) (lf 1499311)) (node (lf 138553297944780) (lf 1022425978204897318) (lf 138553297944780) (lf 138553297944780)) (node (lf 3383707) (lf 990906273405468692) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 1080990363332509798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 9298185936127558189114) (lf 14564270277) (lf 14564270277)) (node (lf 16712081609) (lf 6936651388628737638412) (lf 16712081609) (lf 16712081609)) (node (lf 3506487) (lf 8191093043734633545754) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 8191246166121964421146) (lf 1597575)) (node (lf 1384615) (lf 927837185984806942) (lf 1384615) (lf 1384615)) (node (lf 1679437) (lf 138552156323916) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 6493974566855176880140) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7674692308155511570480) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 963872580610506796) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 9371981942711529554020) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177905) (lf 6125012664882062114830) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517546404981246148614) (lf 819750798753185838) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297257) (lf 119858445107246) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076770979996205891734) (lf 1130491477735243802) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708208312) (lf 846761396367736852) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18144022454287) (lf 981897977524863054) (lf 18144022454287) (lf 18144022454287)) (node (lf 13356277955) (lf 9371783759039157452854) (lf 13356277955) (lf 13356277955)) (node (lf 139652943790286) (lf 972880880249536572) (lf 139652943790286) (lf 139652943790286)) (node (lf 3293463) (lf 7231844335302459260950) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3473751) (lf 7305703374689027883040) (lf 122887)) (node (lf 837765199679471754) (lf 1080966172666970142) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 131955220676686) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 6936723446222775697420) (lf 7584194661) (lf 7584194661))) (node (node (lf 81604190059559036492267526) (lf 8925839390) (lf 8191237177614407335996) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 14362001452) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1022431474018287628) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7969714093854136991758) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 981883683739484212) (lf 3825475609) (lf 3825475609)) (node (lf 12685107379) (lf 100067638165556) (lf 12685107379) (lf 12685107379)) (node (lf 52232909905995) (lf 1022407286104293408) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852565098911132447113276) (lf 792723697592205332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214846481) (lf 1080983766262743130) (lf 2214846481) (lf 2214846481)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130525567025397852) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 8191147084731138834454) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 7674737335355692335136) (lf 79791760605869320014184452)) (node (lf 11142328842871013457934) (lf 15435874334) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854107422429315212) (lf 8855473100950141190230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 7969840193544191967244) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3288473613) (lf 95666437472300) (lf 8191345275000580702288) (lf 3288473613)) (node (lf 31339772796951) (lf 6862999539014284247086) (lf 31339772796951) (lf 31339772796951)) (node (lf 120960776290500) (lf 882783598934523918) (lf 120960776290500) (lf 120960776290500)) (node (lf 7852564533) (lf 7674638246268285353998) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738740763) (lf 981884783251111990) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 112162266251316) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 846766896543399972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389599345) (lf 972878680487821332) (lf 8389599345) (lf 8389599345))) (node (node (lf 88255274414891845003001860) (lf 16912523388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 16711999717) (lf 792710503452540940) (lf 16711999717) (lf 16711999717)) (node (lf 3506479) (lf 6125039693076896153626) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 8117396144929766834212) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1080959575597105196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131406606508239) (lf 9372081016405773746266) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718439) (lf 936826793187508238) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 1089580) (lf 1204243) (lf 1204243)) (node (lf 12282290327) (lf 9297996778346138517550) (lf 12282290327) (lf 12282290327)) (node (lf 122610110881991) (lf 124809334456340) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 8191327224318187470862) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093861901) (lf 1035930177802911802) (lf 4093861901) (lf 4093861901)) (node (lf 17114292399) (lf 136351522422836) (lf 17114292399) (lf 17114292399)) (node (lf 52232909938719) (lf 1022420481317765168) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293449) (lf 5903651740395191353366) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 1144040758115811430) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777865) (lf 9372080998813587701818) (lf 1777865) (lf 1777865)) (node (lf 1080990369708572840) (lf 7969669056758351577100) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3227961) (lf 6789194537325686030362) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 286731) (lf 3440955) (lf 8191147086930162090010) (lf 286731)) (node (lf 8486322024707295297670) (lf 1144052852743716988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8412679180088710447180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893027) (lf 6125012663782550487052) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 3359091) (lf 8191291207615796346916) (lf 1812062219)) (node (lf 16174686383) (lf 927840484519739436) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 139653278580836) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 6124994650483552600078) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 126452763508780) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8412634127599762243630) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1022407285433204758) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 828744798566531092) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241394709) (lf 981896874993221637) (lf 6241394709) (lf 6241394709)) (node (lf 1515697) (lf 9371972909123995729972) (lf 1515697) (lf 1515697)) (node (lf 52232641437727) (lf 1022420481854636088) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244303) (lf 6936669408524805292054) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3244363) (lf 6125057710773940551712) (lf 1597587)) (node (lf 1515689) (lf 1080959575597105182) (lf 1515689) (lf 1515689)) (node (lf 44535388872717) (lf 9298276018015710412876) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 7674566187574735667212) (lf 1958115) (lf 1958115))) (node (node (lf 5167521805) (lf 3359103) (lf 8191291214212866113584) (lf 5167521805)) (node (lf 12282388643) (lf 1135009369000722476) (lf 12282388643) (lf 12282388643)) (node (lf 114912858316945) (lf 693631315072991244) (lf 114912858316945) (lf 114912858316945)) (node (lf 958563) (lf 7674539167076483022862) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 11678048302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614280873) (lf 131953073193006) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601495359512) (lf 1022420479841370138) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 999883785980035092) (lf 1007675) (lf 1007675))) (node (node (lf 17044242358287) (lf 14362386518) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 113261912113206) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 1022431477776384068) (lf 811075) (lf 811075)) (node (lf 3490077) (lf 8191075027137100775446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3277145) (lf 7674674284960909033504) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 13825064990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960662733) (lf 9372026966613175435342) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 7674638245168773726220) (lf 7315693645) (lf 7315693645))) (node (node (lf 783705509597364358) (lf 113258757996574) (lf 8191291220809935880252) (lf 783705509597364358)) (node (lf 103916265447603) (lf 15435874348) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794259) (lf 1130525561656688652) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 6789140487533087719438) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1080962875541815348) (lf 14563877015) (lf 14563877015)) (node (lf 12550824091) (lf 7600896326860307644468) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825607806998102042) (lf 1022420480244023328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548160517701820) (lf 999889283538255892) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476967587) (lf 15436128358) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 7896125300132025040954) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 6051171644292049518604) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309863) (lf 7674692293861860409366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3506533) (lf 8191345248612301635616) (lf 1646727)) (node (lf 11879702671) (lf 1080989262411497502) (lf 11879702671) (lf 11879702671)) (node (lf 52232238784527) (lf 126458467762266) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210991) (lf 8117504218126684389388) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 100064618266668) (lf 9731956877) (lf 9731956877)) (node (lf 12416639155) (lf 9297969756748374245422) (lf 12416639155) (lf 12416639155)) (node (lf 1761367) (lf 124805307432980) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 7305757407988951777294) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250946194) (lf 1116992772072472630) (lf 119859250946194) (lf 119859250946194)) (node (lf 16980091067) (lf 113261777895476) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1130525563267301412) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 972880879511109652) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682161262724) (lf 1035953267547095140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286981) (lf 125356808634426) (lf 5973286981) (lf 5973286981)) (node (lf 16711999689) (lf 972854491231715340) (lf 16711999689) (lf 16711999689)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3326269) (lf 7674692296060883664922) (lf 1138821)) (node (lf 3825541159) (lf 112155286667294) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 8486484170782192386124) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 7305604284502109274124) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3539315) (lf 7674692302657953431590) (lf 11476770955)) (node (lf 1080961229026295952) (lf 1080962874132037676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781650092566125297862) (lf 139653412798566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856716849) (lf 7231799294908138962958) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 945853788618670227) (lf 136348502523948) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289750265880) (lf 113261375242286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804653068487) (lf 1130506870629826582) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131097) (lf 936831191234035732) (lf 8121131097) (lf 8121131097))) (node (node (lf 4093812749) (lf 1026932874152804428) (lf 4093812749) (lf 4093812749)) (node (lf 12685090977) (lf 9372080995515052818484) (lf 12685090977) (lf 12685090977)) (node (lf 122610245099727) (lf 882808887701962812) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227925) (lf 7969687076654419230742) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3490125) (lf 8191093047033168429088) (lf 106501)) (node (lf 3959808043) (lf 12080021534) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947084) (lf 9150548944137946316878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 6125057699778824273932) (lf 1859787) (lf 1859787))) (node (node (lf 79174300680324) (lf 3473791) (lf 8191201146618365050936) (lf 79174300680324)) (node (lf 6863008549520194945170) (lf 13690830892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 1022408384273760268) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 6125039686479826386958) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1135002772669693998) (lf 1677910037) (lf 1677910037)) (node (lf 9150418326558640242840) (lf 8855464071760653877294) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384921) (lf 1130517866014703642) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 828750296124751892) (lf 2056379) (lf 2056379))) (node (node (lf 10551681742394114621454) (lf 1135024762902249558) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 11953940559313576148996) (lf 119858981978166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859779) (lf 1130525565414785092) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 6936723451720333836310) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598023) (lf 3391835) (lf 7231970441589584003104) (lf 598023)) (node (lf 90673421238057828838834188) (lf 1080981565829988382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 8855419057754612645974) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 7674674273965792755724) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190347636870) (lf 1105950) (lf 7674737355146901635140) (lf 927837190347636870)) (node (lf 846777897163571364) (lf 17046683692) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134467) (lf 1022405085873045518) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 7674584203072756809742) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320454294) (lf 1144013269854748679) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 33539064504365) (lf 8412553066105004310580) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439179) (lf 1022435873407041568) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902529118) (lf 846773490995822612) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013887651) (lf 16107044871) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 113262180548666) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911047) (lf 7674485122781442850828) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3424615) (lf 6936768495413189017636) (lf 1646725)) (node (lf 11745419407) (lf 1144046255204073502) (lf 11745419407) (lf 11745419407)) (node (lf 100949364644899552838074382) (lf 139652607492186) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 675618010907705358) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 112159112134700) (lf 10805715085) (lf 10805715085)) (node (lf 16577405111) (lf 8043600166933097791534) (lf 16577405111) (lf 16577405111)) (node (lf 52232641470535) (lf 124806918242324) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 8191201123528620867598) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813717) (lf 918836587491065914) (lf 2214813717) (lf 2214813717)) (node (lf 1532087) (lf 119858847760436) (lf 1532087) (lf 1532087)) (node (lf 16980353243) (lf 1022420480646676518) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 999906875724562452) (lf 3416479) (lf 3416479))) (node (node (lf 30239724199971) (lf 1135032459483644004) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 138550948364346) (lf 14564270279) (lf 14564270279)) (node (lf 16175112361) (lf 5903633720499123699724) (lf 16175112361) (lf 16175112361)) (node (lf 3408183) (lf 8191075029336124031002) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 7674728324857902694426) (lf 1138823)) (node (lf 11342766245) (lf 138546786959390) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 8191048000041778364428) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 3219847) (lf 8191291208715307974694) (lf 13624270987)) (node (lf 3959873587) (lf 1135007169977434156) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 138555109113976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194289) (lf 8117243010447808053262) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447049751) (lf 139647037456428) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 117659421818926) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1022439171270885398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 747682203089190932) (lf 16712130777) (lf 16712130777))) (node (node (lf 10478164998020239933452) (lf 1135019265344110668) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1597507) (lf 102266795671606) (lf 1597507) (lf 1597507)) (node (lf 1144036915530088654) (lf 936852083230507068) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211543) (lf 6493974572352735019030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3260753) (lf 7969741125347505913888) (lf 1155205)) (node (lf 11745452171) (lf 12214255646) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 9298140911126400680014) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 7674584201973245181964) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3277185) (lf 8191345261806441168952) (lf 1171471)) (node (lf 29140480991253) (lf 1144026463994478636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080978823360118928) (lf 1022420478901846028) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811059) (lf 7231844330904412749838) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 837768495797583924) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446215706) (lf 9372080992216517935150) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16711884953) (lf 999883786316136474) (lf 16711884953) (lf 16711884953)) (node (lf 8389566525) (lf 990879885126008852) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960965571011592206) (lf 14630838362) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758963909) (lf 126456051843126) (lf 13758963909) (lf 13758963909)) (node (lf 13134604257418382426148) (lf 1130525565549002822) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178789) (lf 7969741119849947774998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3539291) (lf 8191201133424225517600) (lf 335897)) (node (lf 26941189316623) (lf 1117012562409111582) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 136353804124246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 7231970430594467725324) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 138547525812254) (lf 8191327255104513048646) (lf 3288473615)) (node (lf 103366442524836) (lf 1135039055815114796) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832836819) (lf 846754801915494414) (lf 14832836819) (lf 14832836819)) (node (lf 8121131061) (lf 7305658328797149446158) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107389979) (lf 927841587722567734) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 7600977391653600460852) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523849849) (lf 999895880608120852) (lf 8523849849) (lf 8523849849))) (node (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 117660227125306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 720652908340871180) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 8191291199919214952470) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384601) (lf 3359083) (lf 8191147092427720228900) (lf 1384601)) (node (lf 62125695688749) (lf 963865983540641836) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945543) (lf 9298239996915272777818) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114734831) (lf 747675606019375118) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 119855693643820) (lf 14027071633) (lf 14027071633)) (node (lf 12282388647) (lf 7896044228741662457902) (lf 12282388647) (lf 12282388647)) (node (lf 122610110882003) (lf 124807723646996) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 8191246159524894654478) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111373) (lf 12483354682) (lf 1812111373) (lf 1812111373)) (node (lf 2089143) (lf 125356405981236) (lf 2089143) (lf 2089143)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 999913472794427412) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1080990363466727526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 9371972912422530613306) (lf 1646789) (lf 1646789)) (node (lf 16712081577) (lf 7231799293808627335180) (lf 16712081577) (lf 16712081577)) (node (lf 3522871) (lf 6936723453919357091866) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 8117504225823265783834) (lf 1204363)) (node (lf 11879653541) (lf 963865983540641822) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 139651667968076) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 6789122472035066576908) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3441021) (lf 8117414165925346115632) (lf 1155085)) (node (lf 12550840499) (lf 981886979388424236) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 9372063008604333998182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507057660081) (lf 6493947546356924235790) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782161559) (lf 837765197128482862) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 8412697177994545545262) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076798002144061472918) (lf 1022407285701640218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 891797393312530452) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165851) (lf 13825515598) (lf 52229017165851) (lf 52229017165851)) (node (lf 13624713411) (lf 7600977392753112088630) (lf 13624713411) (lf 13624713411)) (node (lf 139652943757518) (lf 1130522266342981692) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3490135) (lf 7674638256163890004000) (lf 188423)) (node (lf 33538393350181) (lf 1116994970222805022) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849485) (lf 136353267253326) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 7674593209172499939340) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370651179753903570950) (lf 95666437472286) (lf 7674737350748855124028) (lf 81605370651179753903570950)) (node (lf 33538661720085) (lf 1135024762163740716) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 1022435872064864268) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8117288046444081840142) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 12080021509) (lf 5972959257) (lf 5972959257)) (node (lf 12685107371) (lf 9150404814656219037748) (lf 12685107371) (lf 12685107371)) (node (lf 104576584825608357357961290) (lf 1022408385615937568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104127525053) (lf 846766893925957652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297054836638023696) (lf 1135026961925505114) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 56630687948871) (lf 139650191573046) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 639588114242846732) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 6936804516513626652694) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1106053) (lf 3375461) (lf 8191246169420499304480) (lf 1106053)) (node (lf 11142328842871013425166) (lf 16107044894) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854109071898083468) (lf 9298239994716249522262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8117414146134136815628) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 98959536521221) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 7527082325669036064814) (lf 31339772698647) (lf 31339772698647)) (node (lf 14765719762) (lf 1022424877082640398) (lf 14765719762) (lf 14765719762)) (node (lf 2023543) (lf 8191147080333092323342) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107765) (lf 8486421107193269551156) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 1022420480512458788) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1729451534465302640) (lf 990893079265738772) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 125906229436579) (lf 16912449543) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 119859250413626) (lf 4899528773) (lf 4899528773)) (node (lf 15504023753) (lf 828739301008375820) (lf 15504023753) (lf 15504023753)) (node (lf 3522863) (lf 6493974574551758274586) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3506539) (lf 7674692301558441803812) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1135002771930857516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609573945487) (lf 126459138850916) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 999877188910219278) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 360455) (lf 1543675923) (lf 1543675923)) (node (lf 16577388711) (lf 9371783754641110941742) (lf 16577388711) (lf 16577388711)) (node (lf 135804653084887) (lf 124809468690452) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 8191345238716696985614) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241345549) (lf 1080966174076698682) (lf 6241345549) (lf 6241345549)) (node (lf 139650460467374) (lf 138550545711156) (lf 139650460467374) (lf 139650460467374)) (node (lf 69825364451407) (lf 1130506872374657072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 6051225692985136201750) (lf 3326217) (lf 3326217))) (node (node (lf 6715398561535624495238) (lf 1135039056419192944) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 113263388508236) (lf 1663051) (lf 1663051)) (node (lf 1117019166727536808) (lf 8117243009348296425484) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3277113) (lf 6936768489915630878746) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548875) (lf 3473723) (lf 6936804518712649908250) (lf 548875)) (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8855401037858544992332) (lf 13893214411) (lf 13893214411)) (node (lf 1007725) (lf 6493947545257412608012) (lf 1007725) (lf 1007725))) (node (node (lf 5033287691) (lf 3391859) (lf 8191345250811324891172) (lf 5033287691)) (node (lf 132503030849681) (lf 963869282075574316) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609439662223) (lf 131956831289446) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 6493929531958414721038) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 126450682658823) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 8855355985369596788782) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631495) (lf 1130494776001740822) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 846759197344448532) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 4093911053) (lf 981896877879017548) (lf 4093911053) (lf 4093911053)) (node (lf 1515681) (lf 9298194940028278063156) (lf 1515681) (lf 1515681)) (node (lf 69825364418591) (lf 1130506872911527992) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 7231817313704694988822) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3375437) (lf 6789140497428692369440) (lf 1597603)) (node (lf 1400875) (lf 1144009971319816222) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9372081008709192351820) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 7969714092754625363980) (lf 2056431) (lf 2056431))) (node (node (lf 5167751181) (lf 3383707) (lf 8191345257408394657840) (lf 5167751181)) (node (lf 12282388627) (lf 1144016568389681196) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 1022401787203895308) (lf 132505178595529) (lf 132505178595529)) (node (lf 958547) (lf 8117261024846317568014) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 1026916381478387758) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 136901614280857) (lf 136351119769646) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549304248486395928) (lf 1130506870898262042) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2072827) (lf 738678302235164692) (lf 2072827) (lf 2072827))) (node (node (lf 52228882915351) (lf 14362402902) (lf 52228882915351) (lf 52228882915351)) (node (lf 55530505183301) (lf 8043744286519220420662) (lf 55530505183301) (lf 55530505183301)) (node (lf 811043) (lf 1022435875822960708) (lf 811043) (lf 811043)) (node (lf 3408159) (lf 6125057705276382412822) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1368199) (lf 3293529) (lf 7969822190140798730272) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1080977167783411742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 9372081009808703979598) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 8117360102938608271372) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 119855827861534) (lf 8117540273311982485564) (lf 927820697673220230)) (node (lf 101716973740197) (lf 16107044908) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728707) (lf 1022399588314824718) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 6936714440123032567822) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 1116991672560844852) (lf 12416458905) (lf 12416458905)) (node (lf 12550758555) (lf 7896044232040197341236) (lf 12550758555) (lf 12550758555)) (node (lf 122610379350227) (lf 1022424878290599968) (lf 122610379350227) (lf 122610379350227)) (node (lf 1139548160517701820) (lf 846767993437601812) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013838499) (lf 15436144742) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 112162668904506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208364209366475784230) (lf 6124958620587021942796) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3326247) (lf 7969840199041750106134) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187973) (lf 3539301) (lf 6789149506826970382372) (lf 1187973)) (node (lf 131403519221903) (lf 1080990361923141662) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534087) (lf 131956025983066) (lf 52232104534087) (lf 52232104534087)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 102258474057733) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 9371756733043346669614) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 124805575901204) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 7674692289463813898254) (lf 8523800679) (lf 8523800679))) (node (node (lf 119859250946186) (lf 1135007170581987382) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021045) (lf 8855364995867386429492) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369947) (lf 1130500274633703462) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 990895278289027092) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682362613892) (lf 1080989263820882020) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 126456320278586) (lf 5973352521) (lf 5973352521)) (node (lf 16711999657) (lf 990868890009632780) (lf 16711999657) (lf 16711999657)) (node (lf 3375413) (lf 7674566195271317061658) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7969840201240773361690) (lf 1204357)) (node (lf 3288670245) (lf 119852807585822) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 9150566957436944203852) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 7674539165976971395084) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3252619) (lf 8117414160427787976742) (lf 13624254603)) (node (lf 1466419) (lf 1144013269854748716) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 136355548954736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194609) (lf 7305586271203111387150) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182836929063844724740) (lf 138547391594540) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 8486430111093989425198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976533143) (lf 1022424877619511318) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131065) (lf 990874387567788052) (lf 8121131065) (lf 8121131065))) (node (node (lf 6241296397) (lf 1080976069681348684) (lf 6241296397) (lf 6241296397)) (node (lf 12685025441) (lf 7527109351664846848054) (lf 12685025441) (lf 12685025441)) (node (lf 140202699612375) (lf 1022424880169648188) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 8117261029244364079126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3457359) (lf 6494001599448057430048) (lf 172037)) (node (lf 3959775243) (lf 1080962874132037662) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 9298122896727891165262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 6493992581253686394892) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 3506559) (lf 8191237175415384080440) (lf 918813498284261508)) (node (lf 1482805) (lf 1035940071326973996) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 1130494775330652172) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 974899) (lf 6493974567954688507918) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1144009971790233646) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1130522264061280282) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 846764694902669332) (lf 2072701) (lf 2072701))) (node (node (lf 10551960966121102983190) (lf 1144031962157006934) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 13758931139) (lf 8412697182392592056374) (lf 13758931139) (lf 13758931139)) (node (lf 1859747) (lf 1022431477910601798) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 7231871356900223533078) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204805) (lf 3440987) (lf 7674692299359418548256) (lf 204805)) (node (lf 90673421238059478307602444) (lf 1135024762163740702) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 9298140915524447191126) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 7969822179145682452492) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 126452763508766) (lf 8191246189211708604484) (lf 1187857)) (node (lf 103366442524850) (lf 1135032458745249836) (lf 103366442524850) (lf 103366442524850)) (node (lf 14430134419) (lf 1130491476929937422) (lf 14430134419) (lf 14430134419)) (node (lf 1126035161941164210) (lf 8191093037137563779086) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1269787) (lf 1144013270459334708) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 8855274923874838855732) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1022438072430329888) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114783967) (lf 891809487940616212) (lf 17114783967) (lf 17114783967))) (node (node (lf 8338730055520019054755) (lf 16107233392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 8412643141396086767674) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911015) (lf 8190993956846249820172) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 7674737329858134196246) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253521) (lf 3457383) (lf 7231916400593078714404) (lf 1253521)) (node (lf 16040452239) (lf 810743593928343596) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300615) (lf 8486529214475047567450) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 693632409685622798) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 113254932512775) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 100067235512366) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 103360737280020) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7305793436785970806798) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813709) (lf 981886982274367546) (lf 2214813709) (lf 2214813709)) (node (lf 1532079) (lf 8412697181293080428596) (lf 1532079) (lf 1532079)) (node (lf 139103053766861) (lf 1130506871703568422) (lf 139103053766861) (lf 139103053766861)) (node (lf 3514795) (lf 936857579513495572) (lf 3514795) (lf 3514795))) (node (node (lf 56628540137507) (lf 1144039658604183652) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646791) (lf 139650460008506) (lf 1646791) (lf 1646791)) (node (lf 16711983305) (lf 6124994649384040972300) (lf 16711983305) (lf 16711983305)) (node (lf 3424567) (lf 6493992588950267789338) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 8191237158922709663770) (lf 1204359)) (node (lf 11879653543) (lf 837765192095219742) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 131955086458956) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 6051252709085342334988) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 3375485) (lf 6936804530807277813808) (lf 11476885643)) (node (lf 3959840803) (lf 918836583665713196) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092016033906830) (lf 139654620758136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 8191029986742780477454) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 810743599364210734) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 8855401021365870575662) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130745) (lf 792718200033984532) (lf 16712130745) (lf 16712130745))) (node (node (lf 10478164998019837231116) (lf 1144026464464650316) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4765294659) (lf 8412553067204515938358) (lf 4765294659) (lf 4765294659)) (node (lf 122610177982670) (lf 1022431477239513148) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227927) (lf 6789122477532624715798) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3408215) (lf 8191102054232423186464) (lf 1351813)) (node (lf 12550758563) (lf 1026920777309929502) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 125358150811726) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 8191093036038052151308) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43432789794827) (lf 3342721) (lf 7674728343549600366652) (lf 43432789794827)) (node (lf 33538930286629) (lf 13825065004) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360086160) (lf 1130506869958737932) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 679987) (lf 7305631307199385174030) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 918833285130780677) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 6863008549512073887796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117012018962432152) (lf 1022439171539320858) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389501021) (lf 999887084514967572) (lf 8389501021) (lf 8389501021))) (node (node (lf 1318945) (lf 1026940570734198874) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 131953610063926) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 1022439175163199568) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 6936768487716607623190) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3162463) (lf 7305793446681575456800) (lf 598041)) (node (lf 61026184060943) (lf 1144034160575987742) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707800064226900869260) (lf 138552827412566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 7305757406889440149516) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 139646903238686) (lf 8191345269503022563398) (lf 5435957263)) (node (lf 1499191) (lf 1144052852273938476) (lf 1499191) (lf 1499191)) (node (lf 14564352197) (lf 1022420479036063758) (lf 14564352197) (lf 14564352197)) (node (lf 8389566565) (lf 7674593210272011567118) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673615379) (lf 927841587856785462) (lf 32437673615379) (lf 32437673615379)) (node (lf 8389107771) (lf 7896125296833490157620) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 1022413883442593828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523849841) (lf 846777889042399252) (lf 8523849841) (lf 8523849841))) (node (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 8412679170193105797178) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 738667307118788620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 8191327228716233981974) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646745) (lf 3391851) (lf 6936804524210208047140) (lf 1646745)) (node (lf 11215841098488869093392) (lf 981880382318559276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967751) (lf 9372026973210245202010) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 792711602964168718) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 119852807585799) (lf 14027202705) (lf 14027202705)) (node (lf 12282388631) (lf 102266258800686) (lf 12282388631) (lf 12282388631)) (node (lf 119311441748167) (lf 124808529051668) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 8117504219226196017166) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093861909) (lf 1026922978548154426) (lf 4093861909) (lf 4093861909)) (node (lf 2089135) (lf 126455917625396) (lf 2089135) (lf 2089135)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 999917870841004052) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 1135033558861054054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 9298239979323086733370) (lf 14564335817) (lf 14564335817)) (node (lf 1117024664420122824) (lf 7305586270103599759372) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3178809) (lf 7674593216869081333786) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 8191291202118238208026) (lf 1335435)) (node (lf 12416524453) (lf 11677319198) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 9371972922318135263308) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 6936696424625011425292) (lf 2056429) (lf 2056429))) (node (node (lf 1140957195) (lf 3473789) (lf 8191201142220318539824) (lf 1140957195)) (node (lf 12148170915) (lf 12482723884) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540187664) (lf 9372081023002843512934) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16174948529) (lf 6789095451536813932558) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782145171) (lf 963865986829303854) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 9298140893534214635566) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1022408385213284378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 936833390257324052) (lf 1024123) (lf 1024123))) (node (node (lf 18144022421519) (lf 13825531982) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 8043699250522946633782) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 990895278759051324) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3375389) (lf 7674566193072293806102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3178841) (lf 8117360113933724549152) (lf 319495)) (node (lf 26941055082509) (lf 1135009369000722462) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 138552290541646) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 7969741114352389636108) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723237347941498886) (lf 98964972404766) (lf 8117459208518689669180) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 14630469676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586627) (lf 1022438071088152588) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 8191075022739054264334) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 12080685108) (lf 5973155865) (lf 5973155865)) (node (lf 12685107355) (lf 9297978767246163886132) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357961242) (lf 1022413883174158368) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105000063196) (lf 882795691481792532) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10805772432) (lf 15301640197) (lf 10805772432) (lf 10805772432)) (node (lf 98530627489893313900199942) (lf 8855464076158700388406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 5534662810227242549260) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211559) (lf 8191183113528157863958) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3391845) (lf 8117504229121800667168) (lf 1187975)) (node (lf 11142328842320922066958) (lf 16643981342) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1695823) (lf 9372026971011221946454) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 8191201122429109239820) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 98964972404780) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695334) (lf 98967723868206) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14497235140) (lf 1022439170734014478) (lf 14497235140) (lf 14497235140)) (node (lf 8523817079) (lf 6936804512115580141582) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868939) (lf 12214919222) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 8855355988668131672116) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 1130506871569350692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 211114689265776) (lf 999900278654697492) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 810740302977712260) (lf 16912539772) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 8855419042361449857082) (lf 5436416071) (lf 5436416071)) (node (lf 16712081639) (lf 846753699786293260) (lf 16712081639) (lf 16712081639)) (node (lf 3211569) (lf 6789122479731647971354) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006739467) (lf 3539307) (lf 8117414159328276348964) (lf 1006739467)) (node (lf 11879702697) (lf 819754091852234796) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 131956697071716) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 5682272792713718054926) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1105964) (lf 1812111379) (lf 1812111379)) (node (lf 16577388695) (lf 7600977388355065577518) (lf 16577388695) (lf 16577388695)) (node (lf 122610110881943) (lf 138003608223764) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783927) (lf 693636807732150292) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241624091) (lf 1116994971095728186) (lf 6241624091) (lf 6241624091)) (node (lf 1548473) (lf 139650057355316) (lf 1548473) (lf 1548473)) (node (lf 52232909873183) (lf 1022424879364341808) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195149) (lf 6125012669280108625942) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 1135043454465704056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 8486430127586663841868) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664419893416) (lf 8191029985643268849676) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3309881) (lf 7305703371390492999706) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p34560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae2623c8930f011ec644787b0985f1cac3948c2f18f6311c2bb8c60985f47946178c4ea3cb15e42c18c34959f2b3c8f251798dce199c28d91790a3147a63738667092612448bcc57507761d348bc85c2a3cb1aec1c2871a97e7471c4034acf8e522b3c64c477f912a1dfa567c72b18d61c642ef85f319162b3c298814518ae15e437386670e5a2fb4139871d0d8e1aec1428acb165208ac8b381e903e20c0c5dd4acf93be4752550c35506a2237a4bcc5e90be617d44bc838512f22b3c313872d0d42320c8f5832317e62a845a64bf386a22fca4f6c0f500f525e635d85f50be61c6c8f4897923da2b3c2fa85f30c4e1a848f989ec99e706dc1c949ed93d627b4679807a92f347b456785f50be625e41a791f692f3189c396897912ee47948fa807aa3ef1b1c1678bf2a3eb1a84679c0f507252fce1ab8b82959f17a48f68acf06561b1c1678b7500d201d439681e717e60d44550c35b15412fce36382cf1b0e33cc6af82bb16e92b3e8f6806900ea1b1c3968bf306560b3c5c18acf03ce0d346af8d87057633ca8f9c5f30bea47ae39491eb190947c62958594a3df010c24851ed86fe17a46418729190a1aec2f985f50e360d2c31391e90d4214d48f5c72b0e5a2f944e089c318c601ec25484ad186e304c2be84030c92158c897815b14b147a629a828b23cf27044e1807aa3cb25e44bb91d4a3c743dc3f647798a4e016c3bc8844a3bf477c3bb51e187ce04f429384a18942210e42191df911e20ca8eec7850f73223c3dc49f193de27c403d51db81d601ea8ecc3810d41475e395872d02c9214e295851882cf1ba42bc84bd0a7e214c42d8809115e0cd4308874c82cb059c00e8164985f15f461751d585160a2403d51d384560d5419a51d1866a47342a251cf8e460a540ad91030a7e4736405881110a946ee37891baa2c31cac8b04839912220e22fcc4c50bf144a639281550aca44a28e5c811101547263f891c7910621ba8b2c61922ca201a8e2d115112d470e14a91c18e4a0cc28dfd1770c6d46f631686c90ab946ee08a82e2a3730ef42e151b78ca21d028dac4a3092146ce2038452a3630fd403d50e3881613142b5855ca1c31cb4870834921c60aa41559182a35f1de402d50e18e5a18d411b823921c146b644787faa35708842ff47ff90b21ffa8d4c4bd09e11dce3b987c8a34f19e4350487b90f618628d2c6750ea5464e2089192a2ff0ef477a48998e5a1b3415482ab22fe157a3b6c76d1131468e1198636a3430edc229519f8d9a1372425c8a7109546763379122a2271cb40af84172226466e396823902be0d228ccc07300ee06fa86ec3d121b9456602d9159061d465e0818128a32b131c26480288a3b0aac36745178a3a1afc28b51938cee18da8c8c413081e00a22e4c5a30b91463e2d5867d07a21c042eb518d8dfa1d4a8bac65122e9462e2d585af03fd46263b988750c31461e39d8619112e229c43a50eda1da448a3b7c76f10a5461644d884ca307105c8bf5181813205748bfc415005145f62068409005145ee0128162a2f345b445551778b5a16bc014482b910620aa8bac72d06ca1d023eec6570c6d1dc63b887dca2e7191c30c51718b8a45be3eb916d912221b28b5c22d04b145a6114827504b143ae8758618a2cf1d348ae8258a2cb220c43d51118e4608b40aa91110e99458e1168295067145862b6873e904f14f4216884b114e209a8afc84b114e225a3ecc8830fb145763ec88831159456e186805b22b31ff43bcc8810ef1455e1cd83d4815b19e405980ad0ca6023c11a8636a1bb1c0c86e51558d821b3428a515389ea13f43675151808e086c03d853505fa174c38351418baa0fbc8a0514f838607821cfc049073e101c1e950598b5216b41dc5057a0ae0f7c1ee9058a0af416c1f19056a29b195c32985faa29735241ef8d4a890312041cf83d2a29319f42038636a283011c8a0514782c2058c1a391458aaa18da8a1c40b0c6d4506100802707ad44fe28685070d9d44f61f58475096d44ee02483ef00f544e608584c502c544de2d587290df61b3a89ac33f02c144ce01a80ac8f6f22543db4263842a011c0e18200842f098c02382170405206e449881aa2630ce40da880311361e9a897c71f225a1504199884b0d521dcc44b873aa25b1c7c40088090ee61dbc44b88530a7e150435386090e7544ae05c81b0a2530cdc35b8542a24f1c9c32a8740a24b0ca4195807aa2471c84375874ca243447c39d88970ee6200444283310c2a1ae288fc6050c161ae4198911d91122244402511b8e42441c87c874c90531f2c41490f50c2e10ba88cc0a71ccd445e265872b21de157c20a83d4a22b229c40044b58e5613142ab44af895e01cc25a51138d9a157a86fd0df0abd43d632690f4a22343e419a50f18b421b6c32390f0a21f0a74169510d8f2e223c3c2510b8e0a1b3a884c72b081615723a3c7270cb21d1a883c72102a20d4c1158334a20b0c8c167510382b60ce2880c115035d43fe39584cb0b1a10442ab50fd8e56132c2c684110abd43ee2d483b70b7d43e645490f79136200a87ac0a7049943ce1498330a1e307542db50ef8822132c2af50ed8c3222a4875c89b10ed43a614a8336a1cf1c8c0ad8334a1cb229c45250e38aba1b341a450e18aba437e26884d3005143762d5867f03f6175a2fcc56d0aad17de2fb80790bf1) (ReplayFast.packedGroup 6 0x3e9c7608e2d035609048b348a5845219bc11e824322ce37bc0d58dc690eb0d7446f41eb8bd22704035801100ba01a41b681fd0bbe003c09088fb127e0034033805d018a00dc0ea81eb1b1627140f8892283d700d401b88bd119e07c48348f391c5a0e0c0c09024805700dc1b8894b001e01a402e8121001a019c062806b002207f438f802b002600e40368961117224c448c88e31182258c32186d70cde0d6c11481d50dce362c0f588750cee25541ea80b91d8e3b247418ecb1ce60e0c1bf812d07ba25e48ad8ec490eb00dc6c08875114e341466888a503561d3243ac5a11b02229c43a88a50c321d341fe85750b0e16042c4863712b2256c4aa834721dd252e007806900ba04840068067018a01ac00881fd006e24bc4a589ef12d6235c48989fb06b607540f88d8ba0d23e9c7608383033e40926c3cd071e351fbe40288910fde0b826c0c5a110ba16d26bed0771f520b7483447cd91061f326bac1751a3135be7ee8f2b02ea386a6b4c22d21e5359e7ed8e1902ea3ca26a8c27304b1345e25e85790a7d20be441882e995f32bc1498972995f25cc65789229a0f336470f81751fc133660b681811c1513de27b86ce92af00dc4ab4cd3855a1b3a660c725195f08b41984863857e1fae43188830fd531ee43088910f9530be2e28bf30661309e31586a0970f1f644034b73a23a1ae2567c037110f0a6c443425d8cd61bbc0f8917104b91f4e45387d292f325e401a80371b8a03647554979806a00dc4bc49af914e2004198497981a6034470b491f83aa41a238ec7210e99094e1298035007225e4318891f08b615844ed88fb0c8600dc363871d12af0c8c168491f9312247c4ed49358a56145248fc645006e00e436386c509c2137c2b0871905a223ec38ec6d70b421c7449f835b03aa1cec12b85b491c3220c431488786320b42436c6670b851dde447877700b514ee24f91df00b5095e43088911139094e4bc825704a614ec31386a10be61aec14591d5224a1fee29a871a8f27224c3c9453b8c4e1a841c0853a8f17226c44386b88a7718c402186270092124402380450bea16c436386bb070a0c0c29d8d991b0e33646b78d931a1a0b7423189568a770064363872d03c20b34436425392f2095c2f986bb0e5a1a7c129871b0a761fec191837f0f1621b643688eb06b624d2436c35106aa23823c5c6c5008a1aec024851b0c4e011c319804304e2367466c8d6f1afa364c3c58d0c8ff71aec892871a8f631ec43cb478b84aa13ac48f4789912a1e2a29dc5f312f2095c12980f101ea12b4362853b0f03158426e453b8dae190c2d0871d0d8a14ec26d8d5119820e942d98861112222740c3873a8a771cac2b942db86a22a7a129c69f0bbe17d42d886890e121c6412980f101ea03ac25484ad0a56033c02f872b0e5216541ec8781198a362c6c08db51aaa3384016807f0426010409d82db1a2e067c3c4825104aa14ec6ba478984f602ec3f288590f1114ee020820303fe0b5c013915b07720f746d642db80be0b6c12882551aea0bec10142db8426033c037805f04f61f8444787fb061a0b5c09342538e321a7c2ef85f50dae190c2d087290e3a1b1c35d86330c4e14ac29a807b008a010c0238acf04e20c0c492895f138e19ac37781f10b8a334c6b48d671a0e21ac436825305b6226c4488877110e22ac30c86b9097a14ec3a689ae95af158c4c54acf8e5626d2459c0fd02311e0639487811007200c620857718b1200e2bc857d18511e0639587290ebb31b461885831891095e2ef85f512f217cc3138acf0d42200c35d871b0c4e18cc394872b13be1b14318872d04ae0dcc45982710402009c00f80230f020f540b5859b0eba2b460a2812091671aec459871a94d309ec1868a4fa35a1f8212bc6bb0e36277c5948257116703ac29a807a84af1aec38d87290e56277c4598257149e14d403d84a914d209548f88d8094d31cac39491f119c1293e35d871b11661ca4363872d0a5630bc254807b028a0c0c1be48b38e561ca436286bb0c62189c396820305f607fc013801f004605ac3c0859b07aa1d763ae851f185d1e06254807b0a6216641eb84968ebb1cac39486c50d76166c1ea8ce11a2e34e428f8db5034a293c53483bd1491095e35d871b0e52277c34487091ad2359c669821304ae094c06a87810eba22d444087e304fa14d403d80f1095a32bc0538c268f031cac635871d0d121c2464580d50076168437385c510d621b444d889110ee22ac3a685810afa1d8c45988b5112622043c087e3017a09f4043917290071c643138acf0d42177c2fa89790be60c8c19583190b62079c401872d130624448f68948900716c40f385a10e521c7436286bb00f603c42548c7b07b22dcc401811115a247945c69179170d2b46568917915ad2dce395872916e647945608ad70afa2ae28f2d1ed23d52dce3958729171a2dcc2be8b6898f71b1435d8c7b0222200c2ba8515185d200e18287290e3a1cb48f291eb23da2e345c386e7100547b61a681d506fe357a8f5c72d17d9200e8f5822b0e521c745dd82e10fda1fd444d8811100622c4198834d171a199c3a651eb85260a5459f51e5954a2b4454a8ad70dd60a54333874d05c222ac6b2c8910fdd31ee39587290d8a1aec63d851b0b2a35946c08cc5047e2b2a63dc6c50d7615d428c8c2e98c31b6c444c8911112)) (q (ReplayFast.packedGroup 6 0x1d4a88bc0e90195440e1148860891f18a424750e987360f5a86fc13b22b5360636d8d809d971c848bc4ec98e4247a2755c3fb22a136b60208ec89b3b01047654d698e4a4742413c723104d345e392913099b31c7c890497980863aaa4aac4012251059e3928166815b00d405648b78e56437a303c607223d09762d1825c916703848f048a78dda46e244dc049222d22563929102912710d46d648918b46367218ec7210639223e3958954911b06144bc488b83063362442c7251ad1220e01e88b290db168c43648818e42345a43fc72523a521f6332916890f7022c89a4869811644e22e3c5a30b8d0cd639283348b6716842d945c38b46170a0ecc03103b1076e01881da83af00c40eb43ab80660eaa1d4c03307510eb601983ac815300b4054411b807a046a08cc03d0231045e01e8116821f00bc08740bb807602ea05fc03b017d02f601d80bc83eb00fc0fa41f7807e07da0f9c03f03e507e601f81f890bf1c9487443c180820f021e1c04107850efe02083be878f01041e343c580820f122e2c5a30b89216e44d885e904b229c4124835914e21a2005c88100151f0e44087c28fc722043f1478791021e1a40fc88110692046440881e8ed3223c3b447c1911e1f023cbc88f0f2d1e36447878c8feb20443fa47d190221f423d6c8110f5920f642d883c905b216c41647ab90b61eaa3d2c85b0f492186441887a8fd322443f4481991222182407c80f10312126407884890b3203c45b4823901e208a3f2c8590fc91f1642c87c48f7721643dd4767912a1d9a40ac89510291d96449876490af224c42b47bd91261ef235cc88d0d7121e644586b8904b221435c461990fe18623bec87d0c311dee43c8618880b2094202405b8efa016a3bac77b00b51dae3ba805a80171dac00547698ed2002a3b3c7670015444633791109017202c40888b10e3921362c0815b06661adc39083350c2e1abc308871d1152226c426854486731c9419c43338e4a0cca19bc725066d1cee38f873a8a831c8c2a045458e46151229ec7230a7914fe391853e8a871c8c2a145b58b4216d22dbc5a10b6d364e0218d9295a3011456849598946256243bc65310ed094e3938252a2cf1c9c8db515d8e5246928abc7292319453e0779132a28301248ab511d808a465a240c049090143ce10a914ea1df086c8a041fd808e07f20ffc04703fd08060238200840b011c10243d780920f5a1eac04907a90f4e02483d287b301241ec47538e521d4a101c0470405078601b81e08ab71cac2ad45598e5615622afc72b0abd155e39585568abb1cac2ae45f98e5617e23a3c56f0e8d1d0e3938742816300d405841cf8b5e073a1d1c5ad0745032602180c8819b010c06645d78b56175a091c045024504960228124825301140944127808a049a065c0430195031602180c4818f010c06340af806a02ba059c03501650486022812083bf00dc0ef41e7806e079a0f1c03703c5079601b81e4877300e41dc43498e5a0d222dfc5a90b7d1d1639387448e831c9c3a0473f8e4e1cfa6ccc0431b31438e39590e2a0b31cac8de502d808e462a7cdc03920b13ce60ad912d21cd3ca61b881648ecb1d940054ec981c63b2a762cec503e23b22765c3df0a753b26533811518b53b1658b811514493ad60f88c869d57031404980950c6d3a0e2a581649c5b37b478081751ef536d6367810d1b69385e3178239046e1b3c26684cf005136d6317862d013645da6d6c4710961367633385c49b3303ac2398d93812a031a6c5c043008e09c2682c66f0b1202e4891915d04bd32be32381d5048d26be635858114c11d364d780490a2d0c7633586e70e990c6e18e831a985f1bdc295871a938b14ac28b49af8dee145c28c83a107a925ee26184de92f305b40c08e1292b705140a1871a92b319dc203849292ab1314367431b863601ea4a5c94b030a06246f4494b9ef206047354943a05a3cdc15d904a92633dd473e84631ee1245e74c8dc302ea39c2482ceb51f3606947f148cf9d5239f40ba8dce917b3fac7d181a51d79229600a801702c521de33b84a30d410cc633b84a90d4100ae01b89db00560dbc198834b117a21be19182d4866300ac4ed85e90662255c14786cd11f6270432586d7100208ac38f886f0e7626bc44b486f8072233a400c36f12e50cc601589db0bd223ec4e0836f0dae192c38f8973127e08ac0ea8293135e3602015c9db0bd200dc129802b114a0c8c4ab8acf05aa0a3c366834b0bbe1c7c01c88df0c9621dc11583311002201c4538883112e21bc48b8905124d245e48b896113ca22fe2d188be922f1c7c01c89058dae1cec467c56109c122fe33586ef117d21de325871f006a00e44bb891d12a225ec2d086d7045207c433586ef0b8a21a443588a71136217444b8877119e16ca46fc90511c6236c47485a30cd61bbc0f8822d185d233e39d86190ac20ff420e845b12d9229612989db005622f445248c18b4607c4377866b100e220c43785c4917f07c42e248bd954224cc1ad88e8914b00ac47d88a5127d22e609b915a914b17a44e081d50c961b6438f8caf10eb20044538d808ee71dcc40041eb86ea2572015c02b053a255a02ed16f04b100ae02e806b002201a41b681fd0bbe00dc01a871f0bd2019c007800d0e120dc40628121129600ac37581eb10ea0d6c48b88bf128619bc11481f1114a) (ReplayFast.packedGroup 6 0x4ac607280b28a3b147463352af8cde1c72956c367053a4aae3a0862306914aa66499285187510be200842ea53346bc94c52a796f231fc0ea8ac6a533211429252798df249e28b9c10302450f261e4920297b30a441704bcb822a0b82558c22d21cd2a3615186ce909b07441d285be8a3b2f6428e92a70a7215842cc857102a621348b992990a821ab4307840117962ac41a9880a909b21548e58c93151a0d2c4268be8951b21548e584c30e4e1d0430e8be924c22edc38286cf05364aa48838a8ca5530d3c42652a7a54e15842b881530a82100460b5173a2e6308a953c76f115e0db45db8c93224619bc952c36f16494a861fd86008b6b075436d85b4a52f185c19c451d97b2147294ac31124df0a6c167526386a22212603c6f924dd147629c851d0b32324493b927297b34a5416b85390ac2498c1b892a52542164c5ec815b0ae2301a5ecc56117b212f494b52a18e5e054c95052a58e4621548e592a3052a056c8b1889504560ddc53d52a386e22fa2950c561180e15042b8840318854a7e3708888a53b0da43a0529b845a225294ac375176d49e6189871aa4ef0c6461752718c161cea937c3190e35301e60385410b2649c2933c3410d9d498614a92788a3b1474648525d83e246ea918c7e1235a0c3a28ec51d18cd385e1ab815524cd147652e851d176e15840a9926f17d12cbe70b83488a3b2cbc8f28bb7165e1d2493185610ae6147490b92310db22de2918c71f16f2314c1488153097a183429f521786c60a7488251e58eaa323a597cbb7165e29b42b0925ca39f1c043674ec58cfa48c2597cb2f19251476396921709861bdc617852b0e9a146419585ab0a3a04825a7c6d90c9649da597cbb7165e0dc45a74c5b8c92305a5a7c3770ac2054c5a792608e9b30bc29592070e992cbe9318ec506ee0dc49168bb723ca316c94a871f0ac24a6442a91cb17d2056c8b191cf0da22cba94cc561252f054c29f5295897a314a8f2d22d0e5247948ab86fd237a18941b89295098614643678515020a048403b914109bd4a565db84d50a5a14a4367829f05420814090851f07aa0084066816b02a63aa47fc8f91033e0b747f6838720113b1639492630de60ddc9418323245a1d4c3128371176e30bc26a85350d9e049c14f820502a605947c88ec51ff14a4e05c825ca5231bd42eb528f852a0d5c925416782aa059a946c6f524f94a2e37b927c901f1b64407528986ae44b44265287a2464a143378b10a50b19b489152838de649f2940c6490e7549fe324915ea4fb0c8c38d4c5b8dde1bc462d5263a4c6297293dc29d0691498e9318c90a4f321543b791cb115e22543089122a4eb22bc891526398ce498c2cc92750b351836375884f0ede2224457860d2245472637781f1117e472416f527786b61cea93ac573242f485c939cc8f0eaa324a90bcc2f242e0c8c1bf872d02ca054c5c58d26a42f130c617852b242e47dc9039202a20719c48814c078a8214fc20084bd180d49c62018401180149be14a835724cd470e1158355238549b605c867104b5473e0ad8295239d498e9318bb70ac229ac529925d86e228ec1bb8a250e3e05541ab925ca41b0e6c26f483d907a13c2679c30519e5473e8e7853f0c2a4832935c1150de246a2931d26318cd49a614a8332a4c31c8c9305267a25a0cca932c145024d498e2b083710e462edc1bb815324be49866488b2524ba2fa292fcc9106ae2fa25fbc0ed08ad2e2e5a78b8b069e2fda5a7c35d06ae2d3a92ed12d22c5496e25e822d239d49662038596a4af01c403a81bea4ab49541ae835915a949565c5835f1519494e0a381bf00e20cb2928c1cd005146fe0af815d068e46fa927c4c309b909f6527827ca49b01bc25c524b82a20cca924c29d059d491e19f81649faf3f5c0cf8efaa48b0504090524384560cd2920c29d0d9d48fe04980cca47b08dc91dc239232948e60469132a46f051c03d52358aca1502919c7a5032948c61e8848ca45f17e43109160a45b1bec33d8752a457007c15652178dea16ac1e884c3185e14ac90b5229898a136a913c1c703bd48961dd85d6a4470e6c1e952218ad6131443cc3b709c120f641e8878a43f19ec37d85d70436180290ec4c309b5486e10d81fca433072c0fe52178d9e146c0829168a42b4844440480f86ba1cea1d4c3a9101e016a909c6550e7d481e2979206a4231dbc457871ca41f15b43a1520d8ede21e2905c09101894826299871aa40f0fd44bd518787fe461a902c10322d3050c090474d8dee1d340a1812122d200941ea5203844a17ea900c839109d1dd63f287749017202c42651ff85260cca8fec109055a007c0b051fb83aa36028fcc091019947de1db84dea3eb1dd43f2827aa2bf457c39d51f3898a15ac1db84da8f071d9c3c1479386ee167208dc11b0f261daa8f8c6f70a621c6a8d0c657234147b604880c68d071a0c8f5c6f30ea547a62b584b4a3cb1a0c8ab456f8cb215bc39f51df845a477a8f0c365224d477e1ab873b238a0cd28e9c0eb0195474632c8740a37b1a048ab51b989f614da8dbc6590ae21cfa8d2c4bd0ac6100429e51878e3e08b41ab9186a32f084c8ad518d843a079a8c5c2230bf545e60818120a2e7054c2008540a2e31dd43f2827ca2d3145c28a84cf02414546321873aa26b03cc0df5131845a0ce2894c2230bfd4486379911f8d02))) (q (q (ReplayFast.packedGroup 6 0x524244541785420b3a2e7c5cf03fe19e42ff54158b7a17f2a09c01d226550460a5871906594e8e2ea82008f634e8c3d881bca81f2124291540d87de0f5aa05c3fb0a6d5026076844d015d501e07680aea80b03b48995403888612c2a00ca6327ff29843aa8a5ea7fb089403d53fb898a15723c9c79301954fe69928122a7ef0bdc17f86cea7eb0fb41e953f3888602ba9f8c2ed05ca1b3a9f7c22122752366262855891af236446b807aa7db0fdc29b53eb801e005c03d53e9838e0ab29f3c00d002a01ea9f2c2c70d9d4f8e037807326714f8699293caa71b11c49c6439d873a0ee29efc3f708ea13ec1e953dd8dee1bd41eb43a980820e5c1d453db844a17f29ecc08d011e18da9ebc4ff27a14f562de83b8a6f708549bd53d3834a095405d52c5834a4b129e8c14522e546f6261851e891300d4076807a88e711cc23f86368907164c8de42678906122431b426184c2099c31b53cf89d604629e6c0f1086e023c057424f847e02a2122c2450c16093a179c3f505e54f2e0a284ff02454f26284810702454f1e0818ad0a78b07fc00f80c4a78708240e081daa783130c29584dea77f0fa424392229117222c6e981711bbd4ef69d98d591b0a0af467653bb8d924ee61d284dea76f039404480c4a76b15c41dc53b3a76633c415b8ce6a7670ae415d8d5ca7634ec40c1817119c54ec6678816d1a494eb69d68cb5030233c29d6c18327594ebe00a805f015d4eb60c38ca2a7330fb49cc53ab8f3204629d4cd4702da34a2695cd4b02da34aa9d3c861100e0cda3f3d1150fcd4e9600e80aea74704bc08c53a181be45c29cfc337273b185c2a1539b8b5216bc0f24f9ba36e3e6a9ccc5ab0b5a13ec1eb5397887e0fc41dc539587e203c422184b8a72722a487b8332a72316a42d5806500c617ea65fccbf030a0624651538fa71e353c65fccbf030233ea9c7d38f19520614651538f8312063c672530781e24c1a9c6c0f109614e2e2c18a44a713162461453879a8234ec15d8ce49b7336cc6dc84eb1a294e162318daca70701dc03a85faa70321548e58332a6ff0fe434f80f7096d4df62bc8bd4824b051428181248a271044249450b8a16144c3674219843208029bdc1c303bd4de66918cb302ea33ba9bbd21b0bad4dd611085bea6e73fc471881751e794dc672f9081047e427a9b7c0ef01ee115a5fbc0f517ed4db632984ad01da11629b5c0e7241522663668898a6d318d411b8239116d20d641a873a9d8b101c2518ec4a6cf102c2ab53658a564a2a9b1c5ab0e0249fa9b0c4df089a13729afc65106ce1d0293fc4c30d9d46968d2856324fd229e2d188a6a6bb0504091535b8286049a41ac835112d22662af841711314d662658514a6af0f443808514951b1be454651498b564522546c72d15194d5633a9156a6a746243e453518442079a9a7c3690e854d36263934b87ea0ee29a4c6a90d461a9c6b2883905c213c418285210e354d1e39486ff268b0a6c3675343845647029a0c65925394cfe0e181fca4771b343ff923b06914cf6205841507714cee1fc84b6a673130c29b45f18cae114c22d80f10be217bc03d5337882212d299ac8bf03e21fd643987f505c548662f392190bad4cce996814502462b4427c82f726514cc62fa802b00f54cbe25784b901d6125a996c105020e4ca2995c0f5037d4ca638a86cea56f0f5c1e9839f256d4c9e0929325820e04143675323811203948995321828a140c091531f81fa043a948c61b0c52115a22ec5fb2522180222ac45d0c42115298ec451087a18da3ffc2a9046e0d223c8c7ff0f214c6e2dc844107714c662e6848907a94c5e2e8850107ad4c561fc84b926271a643498636a5eb1c641fd85fd25ea16fa988c3f50ca64bb297ac71925ea4bae32785fc892b208c3ce448f891e12523dad2eb0f694c3e2ff930d80ea14da985c0f709714c260378536a60f111c25c530581e212da981d2f309714c0608b800903e54bfe1f783d8a3d3102c8f452fd8d7e137297dc61b0c52116297cc1490a6d4bde03c8071096d4bd638c85fea5e710dc2248636a5e314dc37a86cea5df135c36752ed8b720ee2975c7bd03e94ba608486cea5cf071c0f142f38b7a1802173c2f305ce1b3a972c4750a1e0f4a971c44325c3022c05752df812e058a96ec2dd038207da96dc75718b14b6604480e5018d4b5e36586bd06054b5604680f1015d4b4e8c892b6a36300e48d852d189961462967cf4d1e7a08fc6ef52cda32a137a965c57918c54b2612b85b2a58f0354069903ca58b021405e52c381c2035c7574f3f805e00cc0188f3ea58315c422c52a985d6049a874c6c10d9a146212dc22d04b53ad61f490e883af07040eb4d0583e2341228ec51d0ada3ad2952c2ab06913ad675a8c90a50f1be44474eb586e23ad495d851d0a96158462986e9250e0d8c5bc8ac7169e225c87292af25494a1e374836f164a4abc45688a90f9a1db493985610ad6305c324880f16f20a741918349059a089c0e88ac706be43d275ac51d06e215842c68eb506c632445bc8ac7169e225c87292a906da2eda75ad2bb0a3a152c1b68bb70b1a0dbc94388a90eda1cb42b08c911396273c61d8b250ad6305c324880f16f20a741a48b2f044e1c0475a8d04a57f03b405952bd8282049a95dc37119254ae607380caa56f19f431b52b58116058a959c1d121e9) (ReplayFast.packedGroup 6 0x10542ab548780520124a385485a1ee0ce2a41d47d0ffd01760f8805d117d4e9e39293a6a90319142d081d504520d648c487c921e951fe1f783d2836319bc2c480b903621c72a3ec01f0046058aa3dc7250802055443085410cba15d43a954798e4219bc1168861100e214419c86b70a854d4e13a822926a6092a912c0a706b238c2235c82f0fb2199405c926d04be1a440f4922508d551de149834f24954d0e149834d268521d636d8874a60703c498153318be64cc2978c5ab25e14b4e2d592d2965f1cb459751bf8e5a46fa765c5a31d953b262d18ec8a5d34e6497443a987ba0ea290cc6c124311836390860c904f10044134101834a04029e9c08527a51eb62c387aca6fb4df45ee51018b0e440297ac22525e94c3e1fd930ea66b1bbc99a52c18cb24b0270bc5671c2d202e2c0880aa8eb0a549a154718cf651c24f6c04513d9093e06d824ea86f16a49a245cf8436173a9e7c133279d4e3620a9436886f10dc9c6451d8aea1472930c58124c147963ab91e4a82b0884a0a547388fa474aa2ac3ef28a94f3611093cc88ef0fbc23b42f384420bcaa08c22528214f561fa93d4a747086c9d141d78412075a453c669114d4b961f592e4a58f035c96352c381c64b0a954c14325514a162c4928491231b9c4484883825a220a436c6e710d9458e3929162a67f085499f522387d2488a129c61f04a545061f49140a1e700dc87954718df64ddaa37c19f03423b8aa2cc2a128b151b60c08f56a8d71bcc8ae54698afa1502a33d1cd066d48469088540a8cb111c3505461843a077aa2fc2230c01517607880b2a82b0fd4a0a545ba1c6166aa2ac5d507a947b6075847d23d9514e3108492a7e71a1424853cd8b7a078a98dc0ef21b14b8e074920a9f8318ac31a849680b3022c971404d809a3e1402c8fc107ca3f1c1f18fc5263605247838f9928a606146f992d51f914c6e98d804d1f0a4f3486c8df2a79b4c6ca2981bf1f314c6e02c8fc107c63f1407a80f1262f3e64a298df2a5c703c489952d581e2111c9704fc382924caa026c04d1e0d1e3e636875518d5014e38c8392809b01340a780591f820f8c7e280f501e2341a026c04d02da3e62026c0591f820f747e183e31f8a0f6c0bc8fc9009a3a2c23c84b1088e0142026c0591f820f947e383dd1f860124026941b00a305d46f9404d81fe01647e083dd1f86015c11082250436088c7d48fbd1f5a3edc15d81c10f1e0214028804d0f861e1c005839500a534360a481be80b334347c280591f860f847e38f0709b205e47e4521fa43e17da686c0591f860f7c7e283e11f8e343426c8f071f92063c9e68df29a1b01647e183df1f8a0f847e384d91e0e3f246868071031e4b8c6f94d0d80b23f0c1f08fc71e0e13647e483df1f8a3434685931b076e16e498b86930c6e063c96a8df2a62f01647e183df1f8a4e5498b531b80b23f0c1f08fc71e0e13647e483df1f8a0f6c98d8535262e00e4078844300f6006c1dc531b87b601647e183df1f8a343468585fd0c0219cc34c86372636110c96a531b80b23f0c1f0945aa62f063c6f944338dee147a02cc3db0736016498d84771a1a342c2198df301e24f649f94433a8c210cc78352b78132025c31b4433a56e10cc02c839b009200e41ed8d0d1a1611dc98b931b0c6e025c014823702c14f7607b82230d3e0a32237c0f5097110ce02c839b07b610cc23780992446517c20c84c30aa2137298bc059256e37cc98b843f28b911de2e6847707a94c5e95b8df300b251547d4839b00920f6c6868d0b0772042c2e8931727ba3f1ca328fb7047e06047cc80f5097217b48d8814715921c4c7de54658d3e44a295bc0590116494607893f280b3494402c92b71be64c6604580b0a56f3f141f38fc709b251947e440599f8a0f9c7e384d91f920164783525187360f6c7e283e71f8e4c5c01c8d0d1a16519c26c843b089e3f2497783b71e0e4944085805982f23e12029c05300b20f6c12a808503ea02fc2e0845f07a949460249319256e023492852b78c6e4adc2e6852b09f60f544ac85f6a8cf3f141f3945ba8be3f1a98cc049263218dc0e680930051516614f8028a8ab0e6c1ed8d0d1a165154a2c8fc4a8ab515421f8fc928b637cca32c18f1e0d518e11081e0a8c33e140ba8f06a8bf3c1c6f984d928bb063c7e4545b87360f6ca2d8fc508864f52a2dc39b07b63434685945987ce3f1c2de8221262e4bbc0e381e0a8af009c0f0545587b60e6c9ea545383023c1aa28c0eb0961513e33b8407289b194c31b544b916e057401449ed828227b2a24c29505c6478c8e052418e5a4902a23c653080e2564130c261258b03a44bc510d8d7e1c6a080d2c502024432984c0732611511632a8744a887156c2ae84cb0b3951063ac8c908f5b44043d688b1224550fe2698556a87345dc1cd86cf055200a20d8d439036150f607391eca877132c2c78556a8731eac45754378042009426881610ab950d61a78332a86703b486cc08b2265435677d90d908c64352a18c14305d60482292c7130a4950be92b8392a85b034472150fb8cae43ea3c7c78f021d50ae97980aea85300cc1f191aea84f0fb403d54258a963a0ca11c3710b314ba61f6814909f64ba2a10c149283f03b40df541d88f2031aa0dc3fb28314ba697883d68217042c97452cd803a005c0078023259944368868116a833)) (q (ReplayFast.packedGroup 6 0x1d2c2c088830f361e543dd876703b208bc3229494aa23158435986e528ea202443a876f2a224a7c60985d9182a199c4058a42a53f055411587250802193494f5511a8ea201c6318c092b56197433b957b1861184e14a8a8b16da46dc0aa822b28ea2d6c4048565080219343b78613274d4a7ea4a86138e961502303c7590dca0a543038c67236e0554ae28c168c0f0a5437283692b9619448db873f0ac2181c55f8aad02aa5722303c6e506960a54303872528ea5574402880911124a7c3b786132b9a1764a888c64ab9b544463155cb96da46dc0aa95c516b5572620094df0a85571e0aa94b2ab8b537ca59c5652965570e1b48759069657045638b7928ea21d42b6921318fd5706328916090eb0754323887496cf19b45b355bf8cda15f438e55bd8cda160c38e55b7845656dcac455bbab720e4a919d233101156e6038806f065956de3b994d4ab6b1dcc12555b3872656c6142837cab5f0d64114827529a92f661838bd8aa9b5534a9855ad845a0d4c053827523821dcca4e55abab1208ac053864d100e20ac3e694d521ea09cc0e886a10b7e12641d28430ab53029c72a51bf8aaa46faad3c4110aad5696116959ea39f16ac8e755a3a22a2212ad0c15514a1539633b9446a4030a54391815b2ae2539490054b78b221044a5b9534ab3f566c8e0559d86aa470cacdd1c50e7556664f1875513bd565e3148270ab2b186c97d845b07e212daac9c31f03c15646037828cab1f0c8418f91d500f612b4350460d8c1a14fa1e5c3cb07455106abe9441193156360f88924ab17051c0df51cf8996473aac4c35328e9561e0118160ab0b132c2c6957921f9526699281289077526441d539da73a2fb2938d0f70eda49c48e055839182458aac0c15114c134161148d04aaff0fe4258557d8e121d6c939539d8eaa2fba900d39d067146a608a857b02a646a4900853eaaf71c941158fa187fe3e82abcc70107a24d5cabbd3c70a3d55d610d8202aae707c43704b738c2e184c5b98894aae30a540ad94deaadf0a1443b556da56e05a2a6bc35304561904a6b4caf8c7609d42da8c7b195d55ae0459406aad30da4893556783aa16d43f5c7eb05854e4e33681510b124e4c38e47e7852608ac0ea83370fce0b0aab2c1d506b23cf28d3c285234d558e95b8160aac322bc957555f8c8e55769a181d510e9556e3288744aab3445442e54e382b61c9494d94df100a538c2a255038ce20ffc8c447698806540a202c7690809555e36694f1082a157aaaac5791495554e0ad912d1561554607380c6aa9f306c61f849b1921552eaa58b5aa9e30a94a78554d8c525502aa5cb7909362d92aa4d45d295a1a829aac58f26a9551e37e86ceaa8b194439f554385921b3aaa0c4cb0b1e157aa1dd43b0c5254c2a9fd0e50f9154f601b82d2aa7708ec31b4b2f8e022cba9c5c58718914e269c4858727154e269c48a4aaa7354e4a9d85890b0230c2a9dcc6d0afe3102a9cca6314a215f452251a38cf2468a054c07f01a202a2a9bc3ef0a2d511ea238876aa6b164488f5533a89e165aa98c58f22ad536e32984a329b554be5228593149554b6251952b880e115aa6cd2b729b154a60c68e00aa4f19542df5525807200dc2df55238aea14f2a90c6fd0a29547e2058458823f047c267810ca53f168c94f551d8d8a1b24a27551ba7b202c2a8cc0710bf9545e24c842caa2b460ca89c62d0d9d535ea6b8336a3070a7c8c1551182aa150aa87d4590d9d5436208855aaa17195c22b550982ea38a25e5c6f11795541e1ff8860aa0b069477e51878c9219c48c355038ce22182a80c0470092175a3ccc1f30f861e62a7fc1f110f953f60e181fe8dc3197c37085c4a9f7065c16187e90f414e9603793a499a700940138cd2a9f3191c2d954f78dc2170aa7ac5a30cd22182a79c4cb0d9d0ec601383b1293553c61538028a9df185c19a54ed8d0a104431b54eb82de222a0fdc70303f60c0a9cfc84b222a4e7aa74c6850919539e03b80750c015396402854329c7184c4444a5782aa295aa70cb8724d9537e392884f10aa22248e58615067135a60ad8d68a9bb00840128160a9b7101c22c416b804a05aaa6cc10b02d5535e35a8860a287194c8a154d5814e193412554d39ece39740c09052a9a341047ee81a71f293e8632688609d773e840d58ebaa99f3acc7cc81ab20a953360819430a99706340c79052a99311846d64ebd9d7a3e8c0d59064a98f530c7e594c583463a2aa61c1a1033e3bb2a37d46f20963e5c0d58eb0a8df51bc7df81a31d1140be16e902ea9833f7c82581a71f2d52fe6f6818d297b3c0479b81ab1ce137b67158dc3035637b2a5dc1771fbd3a1e0d18e86a9734da444c8348a96f1afc2af444f9ea6400c0ba8e46887710ec2278636a96b1bdc28c54b38802150aa58d3d9015d52be0c181871bb952b607780b2a9570fd430054a9a95252ac0c294ac9f933bac829819f1f9145ee010917aa95b52ac0bc8fdca9573c5c0b98f2aa95340fc7a9816d20050f3e02483cf0051529e0a28122a94b02640458458a9474554568851ea9434dd42ff549f843607faa4ec6410495526e2df937503bd52668e385c8a92f32cc98c8d22a92b100430c8861239621444aa54938ede1502a48c22d052a07c4a47c2df04b252363ec87f0a917024c1a452a9a5520b3a8c1c6cd0542460c2af548989a2) (q (ReplayFast.packedGroup 6 0x3062b05c3b309c155860a79561192a0d948db8c190aca10042a0876f115e459c647866106da582c38e55619592192c1af85672c3e225c39d86a70d4614fc1b7876f2ac22c9ab0fc84b21ca150429f860f0d5b1ab438e561da8fa0792a34c40328d1586e59388bf191158662b48649101d585e8f29610ac2b022c01456138b02297ab08c371192d583e1168357289158361b792af164d582e3758bb8ac1315842a084010ae23062a79c72b29e5581e11591c106960d548b38c94ac0b162438e56038cd2168c3bd916d114d580601b82d0abf71c94afd55ff8d6e14faafec4bd02b615128efc1510ad2477aafdc57f0ed3056c2018769100e214494d86b70a894da61a39368abf319cc9bb51038b42440aafbc40b0ca61a8422b95f5811a453aaf9c22902a20d4c19a55f1838a08eaaf7c151066d51963158653011a453ca3241bb86c60d22052c1bb014a0652af6c6770919440e3239102abd70d5c5f5508fa13a3bac12a908eabd308a48754769845a1da2a6fd4df0a891e8e41587a2aaf30d5cabc483b907613caaf0c37106ee0dd45f58b272bc22ee2af3d53518d120f63928295022a1bc441e55e5822a345a8c3c569230d578e1e69376abc3056c8b155df8b22576aaeec6792285576e208855eabb31a6c31b55d781ce031290ac57924295756340848caba71234ae8c3ed07ad573e20885910aad5736048816089b70e9426d55cb8a56165a9fec3f927f953b637c871aa60308c4a764853a5f620be26c92908f83130c429446d905e11b23cbc7970f824c02ae4c12702421bdc99255c59c3a063c7964829814e193441455c3880e128c22955bf81624c6411c8348ab7b0d64431442f8aca10baadbc3a509c156ce2008860857f082415f51a38e5a468aa65c18129950ec632b83b0a9db1caca7651438e56450a9e9c0d527a54b0631692c0ab571ba4ade51cf8e56473aa96c6532a5916d632385b4ab37194494e5439809250e2a1ac31f28695606038860090c7191c2da81d510c555e6acd9268aae70d3c1a98a8e9297252c8328f37031e38aa5f9ca5317e655caa92c115185554461fb84b0a9c308b4a7092628c2b213c42a88892396185419b5507845a5384529543584420b52959c64b2b394a7e10e8392a52f4f648a752618caa5492925c77321e9473603784b0a2ab08ac1a992b29f430a549254ec58ee2097a559c7290dfa1b3c28f9155028a4c940904a53852a33024d7c5f911fb18843a2485787360ee23d7d0f7230a1eba426c677092118fe31f8ab28f6b19b47d047b382aa50d23d7d2970a891e6e32495068f1f18a422d46d38b022962309c84d21e90c26392822b0c8221820ecc15114a506f61f984e0837307643aa87490dca51040dc8c6b02aa1b4c3098309100e472c30391c71162315cadf871d187e15d40de46d383b21d540dc8c6b02aa306c2008565135e162c53041b983b21d543a494410dca06e48f485750c261c7445490f70611184e329866f0cda2ca461f84a3234d06e60ec875503720c26ac48aca85831b2c16741b983b21d542628749288206e43728805101235943d287ab0c2630fc60d8acb014e29840a88a6106a610443a48295065e0b5c160911b0cce322cac28c5706124402160c295065e0b5c2ba85570ac206540db81a10581184e8e588b103b21d549428a608b1749842a04309822a06dc160c2e1060a56ca117c581202507660dc916703b21d641a98ac683b31d640dc81d905824a748b38659158e319c60b9475239a08ba160c75903720b048b38ac6858306e4893875928ea0b0443a916718fd0b068b38b7883b3483c0dcc1d906961d24372875528822b2ca3a88071012471c3b78613187e06e463581550c0e315c1178c1b0ca6128c8d38b29037a15d488841bd8946101c33b8ec5091a322c1dd886c837307643aa8613187e0d2c1608acb28ea472c45888090f4a20146b28807238e1f34470822b13ba276415787590dca0a5416b8539098a06e427290ff0b1a43f4ac085610ad6306cadb90f5014e19341078197032a04d406f81bd2af2322c33388bf223647d413d81a10fc20b8417187b90e1e4f0c1d385b2837b037c0de87af0f66215c3f1858b255e09ea0dcc1d90eaa184c61f834b159651d48e588b110121eac4028d65100e23844ee89d90e9251043ac86e5052a315c36985750e3a2984301866f0cce054408a9101037606e45948c8b05c20a142ec83090e1e21dc6418c1b0b6656dc1d391f48da730fc20884c50cee2b2ca3a8807105647a42ab855f1836158498c95b7014e193413986d309be0e9421884990d42123498883cd1d691b4e62b82d714c24f1c2c381151bfd184e1a5875503b22b2ca3a91cb1162201c115874928821b94392866d2b7e1c743c7857523d2306c7d085a10b46320c2ec8c8a8c0f472c45888090ede12f42bc871d0c1e1512260c5190e02450225fc67904e10b7e8a084de85830764197836a857f07043da81da845f15940aa8401253e1acc2a141d98eb20d2c1b481d90d4a1b4c36a822f0ada184a117d2130e7e19445c041d98eb20d2cae186070d6607646338ac728ea46dc4048c170ede159494f41d986960da4ae186070d66184c18386e5052a1c9432891b70e7e1584a888abf11fa23e455684c1097e12f40aa84010666201440487e91aca1dbc16082bf05c20b7c2a081c10412) (ReplayFast.packedGroup 6 0x1f4e0d88beb09e632540d9876f14be056c2bf96090e7d1f3e0d88beb0e4a120c62a84bd11121bc4235477d89e6325420096208ed313cc64a81b30ede16842d186b319023224909922d0ac2548a398c1b30ede06c45f586a70e62571c60c473189e646dc64a44f3959213cc235856703622fac0aa84f306aa08ac42f8807225a471c2ba922d06ee586a279c5670ab6323c64b81b117d60d540d9876f09e651a461e87310c1e100460c887704e60a14593887f100e44b43ec857504b602d44ac47318c960d5411585430d4e1adcacf46a38d661a9435586b519b117860d9876f2c261502233c483187910c61168334885710c4304842a880b16ac2d485fc8533545c8d34297897a538a0fdc587187a43fc62a40838ab6323c43b8c3d0106320432185a10ca6325c4eb89d3052e19cc2f085e32b1e1a84256807b053256ac62a81fb17724a1452f41fb987a06c45f58725053604748e78a5f03f631a4a9c8769164d0a660418c81187a190c2d081b117d61c9445688a910c243dc201833518d2053c87142978dae190c2d081b117d61c946448297066a053c14c88ad1152471c430876d114e0ff4201873b18aa31a42b084cb0ab90a6664486e72c0a297a14bc6e7100e472c8e388611162170c233871c8107325c2ad8c8f03622fac39282970532101404186a30d4a1aa439891c1100e472c87d87cd238e21844588ac903a2176438e8247191209cc2e1887708ce30f2202c1b12bd50a660d88beb04562b2214bc6670bb23222041c41b0ab6323c564864b21f607442ec8c8901061cec2b3922118d1020e64b86e70b46192c0d88beb0e4a27544e8889f112e1f348e3886121ca445412685c30e3a4704041839908ce0a6414b877d08091ea647085b48ab71d5c64b41b38f9e32542ad91e5192e06cc235c375177106ce0d88beb0fa62c9c116855b0f9e32548f28c97220e0d2c5978c8f10e21fcc3ed8809117e322437d867b245a15d452f95e118d2579c2c78c3d18aa02e4235926d0de204543d4827305c233cc0d947d38ab61f3c64a91e50fa5441e3e78c950ab6479464b910722ab0ddc5935107965e20240d88cc117d51f3e3e7880903622fac8aa9107159256245dc5155901206c45f58b7b28ee297a883c1b117d60da414d831126820b34564915518312cbe0d88beb052a2ee45978375192d2cbe0d88beb05262dec357855b191e22bc330871d23ca15d464a929d0efa18842fc8c6891430d54325822b101222842b381550e761aa419b487d8ac61cea3e9c377192d156e564855b101206c45f58377192e441c52f455b901206c45f58b270ab62ee48b1815114bd156e457880903622fac1ba8c970cde156c634877d09e644c23bec6af2c261c722adc1b117d60dd464b866f045a22bc40488a10e4a2b249a1960716f61aa435a86af2b361c7464a85750c960d5443f877d0e76053c1fe85610ab513ce0d8815517d5096652981f1170e09620d8d61106de2c9c1b68bb90362322433788bf22da22ac3e944f1844a0cb20d8c1b110fa0db45dc86eb06de2c9c3378721159208a43ff89d713a6525c64085a10c8e1f4c52f88ad115623844308d6510720ff4a818b7b053a2cbc1a48c550c56161c27993770d7e297c0d8887d06da2ee408a829d069208e45648c810c8e1ffc4eb89d328c60b3418282e10d6e1aa427885b30a420e941d192cd005113ce52f81b110fa0db45dc950316f60a744e989d7165e315408a858706de2c9c33787d3115620e46b286eb077613cc35b82e1060a4922a81c36f164e19bc3e988ad11c22b24a4b85b51901525e2ec887d2c2e449c64a487d86de525c44b90e510fa5842a4bc36316f60d9464a81b1159258645a78c190ace438c634487d964e19bc3e9c1b106da297c5dc9285224630f42c3858118aa43f4634424990a214f20d8c33f068e558463489d313ae05740af917715921cb41b8836d06de325c5dc86eb04921f4c0538c19292e2c9c52f814f187a47e42c480b903623bb40c4854b1dd51f4e1b78b2706da2ee41b88c97068a55846348a5f159221f43e98c3d1a0a473c64447d3aac231a40af815d067e58940e8836d06de4cfc1b88c970e4209243e9834713a6275c8bb872d292f513cb148c8e90fb5584634815f02ba0cfcb1281d106da0dbc99f8371192e1c8412487d3164e2ee41a389d313ae45dc52f8ac90e5a315488e8587022a3f2c6f9859d2636513c7db8275191d1f4e5648b2704522ee40a78c192632525c32690f51c7658ac3e481f11c96540c64482dd187a37ccac2911c84932b241b78b2704520dc464b836d17721bacb1281d12ac231a452f835f06b2589c64a8b7b1832566c32680a7191e09d412487c921ca1f4cb06928510fa161c61e81f118aa56146445625868a0cfcab08c6902ba057c564962518324c64053836d06de2ee4b17835916f658b4166562f977258ac7258e3105aa377c15d8b7aac5750c41c3962aac5b5584634815d28622b2460c80a726320cfc0af836f070e58ac1af920f192958ae52f8e1f1be604540d0819f18aa397c6e5858d019958961a3956118d2274c4eb815d02be45dc52f8ac90e5a0dc41b6836f192e2ee4593962b191e450ca2786732c4a30f2b15d56118d20cfc1b88c972c531d5c3a38c94ac4f0d7c2b78c94ac4b341464456239dbe067c7de5561ac22584cab05621a36e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e229cbc5ab0b5e0e2c1028381071235b469e818319d14e1e1c58c9d84a20df25e1c6ef0cd65242599cc9d178607c45994d758d921372673c5a90b5a4e5a10cc5ab0b5e08625bdd55f15991a7e34f8305071616a430e832306fe1d046428bbd16fe326456682910db60d6c431469f8b5616a42fb8225192e189430e8d7487172dec34f916719ce089418c8c970715339e5bd869f2b362dfc5bd869f22ce0e0cacd85af0b5207949c38acd190a0dcc5bd869f22ce0d2c2d785a92b3607941b686472abe07542da8afd19ce219c114818121bf1f441264a339466437a9b3c0ef25474f9c899527387f635da6accd5923b706040b78ce29b2f089464b4d778446101234fc69f044a2dec312861d0632325c6bac3850d410e2e312861d07161a826aed361077134066548d3f047e34ea664cd011992067c68c4d599aea339234fc69f07121a7c5bd86250c3a1a8407a91db196305040df469fa46a1b2c168869e970b35dc6ac823f196128ce10882131aad1a7e34f836d06d52536312861d0d411a7e91a86cb059a1a7c9de8a8e8d3f2dec1c9828506da48d49de92350d960b345bd82d70b522e345c2894d16a62b9c519864b0dae0d546ae8d451b0a1a7c108813b1b2e0c2c07087fd285257ccaac85b28efb100c3be525d8d7a1c6a91ac5a90b5e518a690c44307712dee5bd82af246a324c9cd8373277a0d2c2d48c85165632bc5664b7b96f648d43658ceb8b5216bca3182d096f716ac2d485f71a42324c30e8b8d06da2a3c5a98b7b0e8208ac1a58373070628cc57395f304ea201c6758d3f0f9a0604a4e52438c3a1d0291ac5ab0b520c642fb4d21a46a476c91986bd0d9616a42d5871b07f60db42fd82210a562fbc53193d102a20b4468e8d2119c60aec5bf52358e5e0c6464752338e5e323a8edd2d706e640b226dc56109b540b610d902ca36b16a42d5915580e601c42fd510b8d92441e1f984dca1cf351c65c816f1a51435e1b9902ca0ff0fec2fd4cf385720aec83f4cd987ee12da657c229195d325e1fc8404992b15ac871840b0ca6114c22d84ad21b1323ea20808299130fdc8ed4c698c36514a62ad4f1221530f62f985f500f530ae86d8efd08c6435a60cc4cb26cd2b2637e84cb15910ce6208833897d719dc0248043080e46d25dcc67b0df654025bdc3190df248248c54b2f8c9657a2593c03727dd002609b830f0ff21e243db810f0012076a534cc530af2319a52fd2a314be324c2ba8a69082217e46484a6994ba162461d4a5f97d24a8c52f8a6895930114024851e94bf297464985750b1230ec87e815f02ba272c52f927294d34a8c6498c530b0e29722c1ca690b0e160c5234a69949a16246154a5f89961cac37b852b278250e49ac49d58d82528a3c1c7830179274e95790f922612746024942690e3101c221839b09210f2e20383af0795217e1a980a72466181a3fac4450c6d097e8dd948d04bd1fce14a95e48fcf02e468b47b9842629a23d9c2930f65181e1a992428b931ea4456456fa9de44ba2adc401246913ce3fa85c884b319ac12c446b84560d4c39195c70c9a1acca4a44678c960d7c39d43398d02125a0d9c579097a181c3d78339115206c6308871c8107020c64a846718d215bc0418c950362323c328846722c231a20d8cc19010632542338c69159206c45bd856d269d06c605381b117d60d4c1158083192a06cc4169343100e1f34a4e90f50d2207440ea8c810caa16fc90983a50ac210aa0cac3eb07ad0296262855e81072b2452f81b117d605441ab81b30f4a08ac325887f100e472c3e691c7114622c42358c970ab647940418b27050a06545dc9285187a21dc60c85692c3243d4a6a80a50e76083c36b827b19021f842ec87b919124f0c448419581060dcc593408388d6325c0d88beb14be054443f91cb116219bc0ca8bb9010631540fdc6e90b0e1c72041cc970cde47940d88beb02a221fc8e588b11146201c3ec846718d21314325822b06ae06cc3d5870503f615842b4873321fe306461e96050b1249b489586e704e6061464485d91902020c3f38b7a83f706c45f5835708ce31a4395873b101e1b5c5bd9437190106562358c970cde06c45f58a5f02a221fc8e588b106ae119c63481b30f4a0b5c94286eb224607ec61e85870ac215ac62a8c192b0a029c644819503e20684b07446b83622fac52f815110fe472c45188051aca201c3e6846718d21314325822b06ae11ac60c85692c32535439d8b7b0d521b5c64085a9268e2ee41bb8b2704ea323c9aa85d918aa4974644446b88ce31a42b5915503622fac0a884f308d51f6e08a94488fa71cac31684172a1d1cc639595130abd178639584cb0b1e1bf4a8a954089e706c45f5822d08ce31a40d987ab22c6201c8e587d9116207ec64b84f3187a02e4338825f03e2322491685750b1e06d408a8c5483f7119c634866f250a07ec89145458dce1c72279d5cf0d7e579a233c4f3192a58842008467192e06c45f581550aca1782233c4f3192a06c45f581b30ede1cc432c8c1908ce1f3c62a446788ce13cc64a87310cb230642008655190216840d88beb159208ac3288c8f03661dbc331957b100e297c0ad857f0a8a1adc19c47cf897a571a3bec57f0a811da6116926d170e439a398cac90e6213cc64a81b117d608ac94e8b7b05260d343be87690fa630f43e788052381) (ReplayFast.packedGroup 6 0xf7c8d74cb98432149c26c81e3197e4c6c419c2190a4e136441981e28a4f078c10c85a90b5a35d467383f50772106c2268cb9044632ec2938cf9030232f265cc21907ea35d467385a90b5632e44a69202997308646ba8ce707ea32e265dccbb030233da65cc6bd197133363898082916749742024843844a46c2419c8331a6205b467d483382e60614671477787ce127442185228a4f16a42d584050bf61c2434488b28943010401f8d7283c7078c10c8777199a12844198ce4894318b42d4861d0b5a0fd41dc84a109b24c8c22c44a18b5216b41fa83b9083632b43848f9b1a96010c35e86250c3a16ac6a6871b07ce480c34486a101d235d4998844d025632a429380dd09411dde10c86bd0c4a16a430e85ab0eee33441fa8cad0e36480c1c886a099bb0dbc0b247778eee136466e4ce98eae2eea3bbc5a90b5a0fcc3bb83b899a308646738cdc96d30d5439d4a85968a2da41aa8a84998f1b242d485ad220e0ee265ac6a10bed078e10c81e3196a34646638cd11a9e05e46724cd189b23342663cd59195132d60f18ce9198e0e0c676817702ea32d2676cca302f633c2663cca719c606346634cdd81ea3372674c2190b5216b4674844d23320ee2674c0ed19bb34346ba4cd79862159c61f4cc78706349265cc71b195b18942d4861d0b5617dc6bb86a08aaf16a42d683f11a41078e0f185572866086431686c90b5218742d68cad22160ee426e8fc308b132b605a82190c4a18b42d58ce7092645046568c9f993e36dc2318db2995b086426c85ab22821b2435e8515195630a46dc8cad09ce13a46884cad9b6213bc6894cab828245ca2abc1e3016a086435e86250c5a1b242d58d5319ca20cc2498d4b228211946a4855709b2353428a84e71851155e2d5914119ca354c31686c90aae353c0c78cab195132060228c8099571af43648cab133e147c640c103190120ce2d485ad07e2339c1dc8d4f088620ca0f1c2190d9216a42d681e307e2339c1dc84dd08863f0c6728d4f1067063c65441e384321b242d485ab0b5a078c419914107d23ad49cc83b90b264d8496086bd07120e1c43b871b191d20ce05a86250c5a1b242d485ad092246641dc88330eee0504081812109ba152c74183790b3520ce35e86c90b5216b48cc83b90eee146c26e854b0b2d1dde316861d09b2052465c41e38076086431685a90c3a16b46728d4b01ae32b41f984d927324f5c1dc914b1a92340c20d8459294a118c09680fd229e34fc0f188330939078e01785a90b5e1e343bb810f040e083c15781e31a7532b667280b50432189431686c90b5216b4663849107d20ee426e93611d0632a40c68cac998f08646638cd18d9216a42d683f51ab9331e6a585ab043245046a4846319ca16a42d68ca9031a063c6a783f5276a30dc61f86430dae4b2439d4cb9a83e1162656c33f1a8932ae6148c310af6291264fc46508d236ba10cc21919e92cf689984568f87159c2b28c1a83e704c416e81f3061a1f0c3fe4b35888e517243dc61d0e7d1ec607381be871f03b4ac54219966a351c0c18d8f030a36a41c78d7f01be08646c493a9195632e409b833f10f63a0c07d81031b56343c0d08b3d0f612cd66558cb901da08646c486bd0d9616a42d79257037e327c1c18141029235c41678d0f25ae369c38d81e305ba1c4c59a4cab830206346a383831b1d327e2d585af21ae08021c7cc9f197206040c6838f1a8d327e1c4931b275132062d785ad006a585224fc26525c50f6e36492d509c108661c38d4707b608640c0818519724b546d443db9a524ea40bb8c9e843300bc10c8d71007e32041c28d7f04160e1c6a381351956094412a8cdd276e0f6c1c390e687b70e146bf82191ae200bc01f8c8104160e1c6a381351b4a0f6c655825519ba09443488777106647e422f849e9957369434883db23e9327e1c68d8e9903369407180d701ba35fc66e8ad319710f6e1ed8c8084330ba410c4c818b5216ac6d283e71b4e1c649ed4bfb81c61a4413d4b3d89ca16ac2d684e909de369cae88da2966b358418286cb19ea0b4415d8b3c871f0e3c6c74ad38112453a0f9c20d05ba07ca34fc69f2059216663f875919011a7e1b98b3487172fec0cc819b198d0b061c58bbd15a648d41b7885905821a7c64dc6cb05a20daa5fdcd03034a33325fac36f06d5295e0a88a5695a72b4c5954b8d8456567a42cc2c106d22e323afc8590ebd2e36160836505822dfc148834b07020e0c2d785a903ca0e2c312862f06fa2cd41389323159a16a46808b8d17ea1b6c32381d52ace06046554b8d8b52557c6424b358b5616bc573c21b04010b06160869f0d960b3c5bf82af0d3e36149cd93b285830b04569924315ce0dbc599cb33171a0d5c5a94b3386ba0d3c5fd4ae7966a0d7457342c18d3e0b02569c5ab0b5e0e2c12882050d3e18bc365938716662b4c64d8d6d07260d24a198cad031a33a264dc33f0706347c69e816d19d12b4e59993870b5216ac2d781f11936327c19f836307062e240f28ad303aa355c69d8d1d04aa05bc66893231955327e2d582510d3e18bc365861d0e820e4c1a48c9f26d633b46bd825519ad33b62d58d4096674e1c128869f07161af431786cb0c3a16ac9cb81f107020e243a08349193e33b416e93c316661c6c9e38d0b1a830d7c5694ced9b0a35040c18ceca78716ac34f83072492)) (q (ReplayFast.packedGroup 6 0xa4470b42978af60a5a489c85d139523ee25e920091eb1d6c04148f1a9c64d24402485d90ba22ee1b8879890bb217441e836a90bb217449f883d0056194c2f4841f11e222ec47a8a05121e0dc41a6898091eb107c437835b11d20dc448948f1806a00dc20f8375122627bc6a48996917720f401586530bd220042ef88bb12ce2464471896112a6258c38f82290cd6107245dc06b100200440fe85df0bd200dc41e88bb1256243c4f589f703e2247a45dc2911002177c20f871f1176244c1b888de917701ac400801103fa17a420f806900ce00d401b806d117627c44d2892706e207c44bb8e3b20d208fc12c48bb806e01ac400801103fa075436c829100d2003c0908d7d060a218a42ec037107a107c4008069001e0044035885d1406251c48589ff06ea0d6c0fe832d12ca353c4f481d5024235f242ec93f006e20f44008069001e004403588bb06ea07f41968d4f06e221740908977130223a44a8835b03aa35f245dc41f122622ec1b6841f006a00dc489883d140a0d6c007800d0072353c4f781d5244a4dcc4cb8c9502d122ee41e841f140a0d6c400892f00d2019c008803700d601b40fe896b065a0c1c83b908903aa07c44f885d913f52176400801106ea01a4007812100d607f44ae800d1002019c062883d060e217448788db11760d44b1190891dbe348412a8389212d217601a8037069a35f47258f57047e425c1c48181208520f642e893f107a459c035926100da352c300485d855e019c41e9167100201ac146892310ba272a476c1bf072520f61b4883c918706040b68e0684b308b412c4875806a35ba41ec34b0f32003c008837110ea1bcc1bf83750e360ab449f897300d6019c930806900da479c14987250a421e6439388010b421b6caaf88df11c622ec2d5922d226e454c2ba84bb107a23c243ac34b1aae158449f800f0f320dc40068d3f02d234c48db88750e5e00d401b8ce312da25bc47481d5014e230c70148758f32498401a8293127621d44c68903136e19340538155194a23ea43ac93b0f3221d447a8933130d21d649d829302aa0cdc4a2887511d925162d0864511f524ee400822d0456236a47dc155066e201c404876f28f51e6620f89e088c31e647788ef308c23bba44ec723292911ae32886a0883f11ac20f89da88d7227423588fa92670d4c0ea924b268511ae930893308d62702499d1b7131111ae32385a11a7e2644114866f0e422a8449d840110c2214423589bb128a45d449949bbab3627944be493b9376566c49d4aa1a36e34fc114866f0e420754a40835921ea10043e495a31ad926464008922913b2004491889d0d1235da44ec89d132221724f3c2952b5926463ac8d4b06d227949a0890b2a7a25fc4c8828f2b592276344880100ce01ac146485d91f649843448067006a00dc01c806d04ea270449f81d51c5e41bc8db84b913121094838461982de3c5a210c2bd0576392a20fcd7513ce107c3978d5d1a9e1924034806700d601b456788fb12ba479c4f283230dae25cc68e85612b39107e4f388011a9e248c49f88fb0cde1c8411489c1083b0d6c32485a103aa1084878841d169e227c3e6841f10c1107620e842921be1862210c35b0c922174433881923121f4444e824d08422d3a20fc41f0499279e3978d5d0e5e35dc0158653131121be01b834b10de2a824f2c03706c6443a4d2c5e90bbe27924c7c9e7131e209601b80390cae16fa400c3731ac2351c41288fb0e5e192c1af8d7712ba17a401589c10ca61b5c4c485690e76225c88a91c3100120966b0882513b6352c49f482591f600e46b08d47006a00dc1578359104a131469f84e11aee15ac34489931ae6029c0ea8bf51c61209647d89db06e6257401c8d61278220944d284bd136535b601a8037130e25bc1b29224904b0a446a386eb1ada191c0ea86db0b421c844128d809a7700d469d8d071e5e00d4a754d7793b635d63ab89ca9a9700dc6a54d7393d617a44fe411b807a046a6b8c3d10bf935866b88d611a8e357469f80831a8e00d4007800d006e1d644c489b31396459cacd88fb06ca24fc053897302d207540aa8e029ae3351c6ae8d6da4c227026b0cd47236e3576041875513b5355e034803900da138c99c84e09a9f00dc01c8d4d8c9e16fa69fc4c5007234fa6a5c36910dd31862d08c609a9307549124d4786ee27826a0c24120e934c6034803900da34c269fc56d09c134f67998e2702ea3fa269dc0351b0d34c635f86fd0a6e137a694c1a9034a3e92692cebf034e3a02690c0371e5a347e81382bd2085347601c96011a271b342704d118d7e1382687c6cd09bd342e0ad8d03a70214fa67dc1152691230e0aa8153118533e679a95091fd533d60a8885e99e3377c797816f1e3533b609d8f5a99cf1bf49684ce392ee49844c04cd18c86192c4814cc78c962e324cdc705053653ca463c29b06225802462c8c50b0216244cd48c5918a15f4463485784360fbc2ea85fa87d30fa442b4cbf812a033265cc25504ed253688f922d07b120ce06b94288f331e648688463219d1e6623484652199086610c81e28aaf078c1d286c91a1a137a10cc3a504310f6e0f183a507b5149e9dd81e284331b2427041178f32045a0f1c1e30432149c26c85570c3a086429384d9198e18b422c894d236a4364419494d997225322abc557197d32f6111807a9977) (q (ReplayFast.packedGroup 6 0x1c7c59741b38dd206ca485c6cd13a92426374921492071b6cade48638de2218a419c03b106522ce1fc88b291d3192c5b444cd8af649aa209c0eb283900de20980368797163c6734339899a0f2a153c5910671047e153811e918b130c46248e38b1e2b2246fc72529ad236e320935291a74adc8a348c78c525652431c4bd2351017632f805c8f6b1c843da44ef8db6218a1d4c03307510c760708cba800f06ac09680fd09de001c9d5401b8086012400d848f063a166420884910cee231c4e748d182a210c2463c01b13c60c740248043091e1664408916111771d5c4ef487583363a5218ec875003643fc4f18043009220442478575136a262c46889cf0cee124418e8563118d0c7645d89c7080223344698925063a22a48c281530a81234e31a82851b152346021804910221d5c463c73f13bd22ee380950090eb006c4f18beb0986231443a486f8eb2020a412c4c30a561372408c61b0c42124200dc01b13c51dd610587751971006e412899f10221674265886f0036270c46288bb0105231602480450a561bdc28d48bb8eaa484c4ef401b803601942d883b9245214ac0418759139e1d54ae089de90df132c4cf866d119a1624024804510de146c38286f70e02257c04189c70372448c45691c7117e25d41b7892490df14ac437887581061d644e7486f8816438c408872b002e00543298453074a078c8a9834502c12046466858900c2017c408886f037e20f2437c589008621bc77c91e91316109c9d78dce8867012402284cb086521be0248045033e21767e884631fa920f6024804320c23afc231905c904b166c4f188c5119a278c030805f0032018c03289b5133e204441e89df269e484c41288ff03c225048f381d5210920f60248043008a1d543ab8ad713ae273c32985df234e27144e38925134e02e48bf482580c2017c02480190086018c032934f242623fc0f0894123ce075484184631d9d204602480431855200625184070cee16b42d581e3281a0e9424893232a5903a600688770446128c33b840712b21234a2380e907de44ec36486bd080a14c44ad851889170bdc36744858916121431b479989fe4992173c14327920b9c09081270a224c923c3c45b08b20fc407584b6849f0a6c12740898112501a30cc00d22490efe6cc80cb018e12dc25880930cf251321b3c00d27f9093e382927e817b466429b4011802231e42b28c24802315a400840078f0e204405e8007077d091e1cb83dd0759075e212824e82d7022c2a58162824b130c37b893482331cb414e9362819301cc03885fe818700348868225246d01b62b48c9880d719041148275048d01a6010816a80cf075c8ee93d2807304cc08c4037846a030c04d403589362f32015c367221d004e0068cbc8023159c607400f845656d4529400d81920034147960106fe54f2006c0c9118e004c00686d70c862004007801100562464116959f0192231c015800f00260d54471402b8022003c009800d0dae190c0158355171900ae008800f0026003436b8643100200ac39d8897222a294c46d402b801e0d5c00940118ac2355c00780c9006e0c8c16a893b0696255c1478013001a1b5c32181252b3d003e45d8972801b22ec064880100ce00d40088037007201ac006891d12ee231c2df88250c9e07f44a8896d11d20a344be8275001e25fc2ed8be7014e07c471c400f9176003401c8977006e16fc327897d0eb6004a006c06900ce00dc01c806b00da00342df91e6801b004c00689030c9e2424007875b1215003e06488c711c60a5445d80130e3e200443785db11bd0036006801311ea270432789ca801b032400983550056264445d800f001a00dc191895705aa0a3c0b083810706330440387cd238e1e640648acf00260d544c8822d006a20f445f89a5131e09d412588751186186241ec961104a254a3ccc99100260d540648957051e330440391c7159e1e6445f895c8f33106c4c8883d134a196c2ed95ad13e504962b08d1c8057004c01b80390c7216fc66840138192279441e890f107a26040158069001e0484469800d1002019c0628013132600d4092838302c2029c0a88e01083f37ac0f5c19f1b81049609280c9001e003401b82d5070e058469d4125907a26041a9890e8057231c0644013819200dc0098381070a0b52009c035007220f4412812513fa54b4329841f140a19d44008011002601ac036837500561a842fe86fb2bf248b41e9850727be137a092c83d100224ac0928275121d0496344806b00da1804344880100ce01ac146883d01922b3c4b3841f140a1bcc3448801001e0034008806b00da17ec33d937713ca4a0c4c081250ea613ec4698161135604540a88f808193200449180c91312019c036891f10ba12dc49f81eb05221e641b88913107a00d401c84550ac2276c49f863d12e6232e36c88ca83d707ac3cc48cb86a25692064c0c9123e2672064c0c913211e6e08a8fd4896702e408a8e908193019c036885d123e106c259800d1002032449f80370f36232c7668e7b057a0aec773837f1dc1232e05c88ca8f37217424d879b017223423cdc85d107a126c4fe8649127e1b6438f8671001a019c400891f019200e445d897d05260d4411692632b3e201c2118cdb0f35249e31a8456923f107c4f08913127e20f44ed837111ea1bcc1ba91212a6a15d44ae89731366) (ReplayFast.packedGroup 6 0x2d4a0e0c1c103e50a66277828f2b364d448b383652a8a1c9c14c8c0706ea0e04358831b15b62be457e95c124ee13540ea859926fa358c994431b8532459c1c084ef051e459c1b28c0712ea0dd437c95450e4e135418d82c126511ac68b3836512ea0dd437c8a7306362a9a14cc4ef22ce0d94acd829915020a44548429989de1ac48b383650bbe2f9c2d1959b05320a4456d8b4d0cd622fc11495c1236e191c43590eb169210045a14299a2ce0d942ef8be72a8a1584acd8651166e2ba4ae091b70cd62e4c5c78401053113be8b383650bbe2f9c1a5959b13aa301c43688910e360c1445989d123922cdc2778b9693a32b6c2778af891672a448e48a729123275460385df10da459c1b28be72b361bcc37b95c117de4df42a288ad11c2471c44888b313a216d454888bf14e5274656d81f1166d22ce5cb88bf15f121b64ea85f522ce19443938679234e0dfc38d88b30dee275c1bb82850cf2459c1b285df17ce168cacd95c1236e16645f7937d0a8a22b447091c7112221b40f483bb04e2089c7e089d1114e2a6c3da8bc493af09ac6cc863693ab2754142916706ca25d42ef8be72b361944ae0852b0a6a275c4d2937d0662151445688e1238e27444538a9b17ae16d45a349d5a2ce0d944ba85f313aa14d44b3916706ca25d429a89a50a5657042ef8be72b3619444eb937d0a8a0cc445688e1238e27444538b91117e2bd24ebd16706ca25d438a86512b8214ac29a89a506622fbc2cb915c93ab459c1b289750e2a0dd41c08bef22ce0d9457b831ba2ce0d942ef8be70b46566c32895c1236e49dc18d937d0a8a22b447091c713a2229c54d8bc504521ed24e8ca99168a16d45e742998c9a029c2f48b970b6a52044328ae9105a0a62440c5b518f643d23c5c8a9230a22b44708723158646dc5568881153e0db454986eb13a252cc3c5814f255a2a2a4e8c4bb097a2aec3cb93b90b652206200808302aa571ca3488810a8212ec55b8abb0aea1e5c617935707920492400c357153d03a6074880129c9272e2a88162938b105420b8028937f0a7c0f049ab882a1f4a49cc92116f62fba3bdc92117de0d34149822b0cbe168c320877b10322274636856d242616d4642477b8e4a20143bd833707fa10040a78c6d098a15b42ae492186e2248449c8b7e9243248414e8365224e520c4d5910f136f078418f929e936337c40cf8dc89357495c1c381e1059924e61b29127127126167b482bb210125c68628f75057a421249ec18d1c3924e6490837118da0dc45668365127216848e89167055e24841b881d506de520c0f28c93183a0d643918401244a029c98c88db126e289a49cc371190924de0a983591fe124861b2920e91f30d6420d9029257e4892479c07724992376110822505a11f0e254828701820ad640886a085670f941d642b185660ac415a8f6885673d141599080837b06f426e47978a56020a3c2d3d92855170e3e18c09083615a44d54117824a0eec2e140bb8b521b3a002c20b0f2e1e1405d8003000a045a464c4010aca14f2414c6eb0dee14ac61784c3060a0b840888eca836305540d8460782aa181a3f4cb2d233a2efa3e5d1270e4e0c8c93e84d50d9e0b5414f9462836322bc40483330d6e06c23d1c8770ae5151633385448363340c19a86af03610c6e2f98331134a0c6c3fd4215842a53f2309c48d07f24cba2e9c3f90971098e2e982628857029c41587cd0c2610aa3d0c64f0d411a9e39195b28b6f10241d1442f8046077a161c9570745095e161834b085e0d8c4ec82570b6e26fc2f489c88b6f00c449e88f9169e227c3e6806b06de2482217c2c30696276447c842f045625c2217c64b005a00c412687c90f9a445444f873b0d5225c4af788c885870d2c016803106d20d948db82c30e7e484c31c85b712e208ac12687cb103200cc49e90f1137d0b0e1a5856d12e200b4019802f058624e449b88dd02aa19340cb87a3085d0b0e149802d006200bc16189b711e50b0e0168031006600bc16187a11052065c0aa898485870a4c018802f0fd20b0c35389b093871bcc38d49c183ba4cf24ddc08b02c1095e3218257124526de0aa86a729f52406077828c91cf0ef42c28ef48fd71864617479f84aa39ca2dbc031005e237448088e70db60a4c3f5803100661b6c2db46a78d521a9c016802f02aa065c9cf879e936b54fc38e425784ae00c401986d70b6d26ce2c8912093571f0c635400d801a32224d2c00d1879178600685e08fa700343e9499d801a27424cbc00d18a9264e006936893230034a5c498f801a46fa4c6c00d29e126260069556879f00341e74987801a460a4c0c00d290d25fe00689ec92fb0034a2c4977801a512a4b9c00d247925be006923a8be300342f84899801a22624b6c00d25a525ae0068db48637003418d4967801a47524b2c00d21c1258e006919092c300348c0495d801a45f24abc00d2329254e0069176916f003445b4951801a3aaa4a3c00d227500a6006802880f7003403d49458cde242249fc6c10e3524ee1c18387220a0b5414f85e928c524d61058213211524ce1209170925f090411e8dc49257090411e8e3492471b5c8a8491f8e52551a3c5c5a10db60a443c5491d8d921afc3629498923318acafb48db8cca236a18ec041063902f60a480bc922708ac499441d8e3e1072465c293119507ce10681f2921f)))) (q (q (ReplayFast.packedGroup 6 0x55947f8937302da4afc81446698f96474432fc11716b50ac632f82b1029e1f2c3a1856102ce22745bc86690cc224242958b6a913b197c3e58b6c8cbf197c158852b11ed197e44e82b10e86474498c814f0f9615848938167022e14ac32f84010a82214442a88e12396240c47693430b6a2f944648c5091db2aec3d98a9f119324843308908913b1f2c893961c8cbf2afc63181d52c3a48920e3c1c703c905a6915816885630ac42ba865f0e8615840a791d11192045c20085410ede22bc89387cb113a0ca40f38305180e4c640b389030cd223b4330871c92072b1c953922491db1abc3758bb312062a4a464c65f056215d43a187cb180e053c2b091d102ce19a45ad8b791676100433088278dd64842334c92102c9197e3e58b6d224e1f2c44e832903ce474498c8117157e352463145c79256171a2e4c6650cc6197c58743c987a20f22158c5c905621d0430d91270f96227419481e70e86474498c86390c42158446484990cd20e1c476849707d2137c25d87b5125e241c5418827151124be3da89071c6e0af46f44907831a061c79b4669a3a2449c3cd88f68b930ac489387cb113a0ca40f391d12632059c2e494cd0cd223de0b2860d124123b60758cdd241523263a086210c36449c8e8848d09260fa4048913909bd1e6e9e083e9024919a628b953707a2480a306c60d27162942306c5812aa917261c2823da6e2172411e82431c9117266a08e3685631d0430d91eb113a0cac603861d0e861c9cae48669224e47442e483e90e8218743938c07113a0cacae487cb0652079c0a793c102ce474425787410c3647ac3e587430ac2449c158860c8b931d0430d91eb0e8218743938c07113a0cacae491270f960ca40f3814f0a2e1d740b391d1180e1f2c2e4860d895e552c59d8b6b0f3628b22e4c75d02ce47442578c070e86158489382b1822e25c415885c90eba30dc6188c41174a30a436d84bd0c19172624d8ac718fe2edc52e8c930b924a12453cb2509362c3244ed10d113a0fd426f489d82ce449c38d86f5270617ec8c5807111d91f2e3a0861d0e860c8c3e586c1059d225614a822b1129200e2d082988f83126c55b47b59cbe3da40c090548d632b0c1ac8b808d3f01cc03c828c8cd315b43ae86078dee1f022fccbe9006b00d45e345c7a0fa08fc72c44ef925e3b1c11f8dca87fb198414cc3530531074e0198031005a38ca08bc11711520ff487b934303a50ff61fe8aac894316a418443fd822e22b447085b5178e0d948938c128613484c32a872706110e9e37987270b521954893921306fe0c2638d84d509b24ca40f9d49b038e16fa08bc11712422ab40b38c17178e3074320834d26860ddc88a8b03074e09d41ba8c1504b22e8208bcaad02ce07cc9a18807222a471c60b86410cc20e9c60a85a30a8a0c241fe857502ce305c33085f90aea1b9c6048579022e300a1d3d1fb0bb6304a0f9c167182e2f1c33083650e860db45d086eb0e3a15b460485811485059eacd81f309de181c0b38b5b2abe2ab20e9d4771419059e0e984ef03e655148b385df02ce0e9c1bf871b0de612842d0834b2b362ddc2b6866705322db2250d59b16fd0e9e2e38167a2ce0c6c8b3837f03a6570438d86f322ce0d2c0f984ef2abe55142b083a7157e059c55d43a7927213ba0e9c4ef03e60e9caaf81d3019e23221d3c1d3019e27420e9d16707060e0438a84ef0b62566c9a885f30bbe1944aa2860706fe26e40f987250e12158412b834b0e4e074c2e3822b0cd230bc26a83d916ca1ac440391c1051e0a54367862503c61a7c2509549074e34045198b848d63191c2d083ff0f6a53d48818b8906ee2b82334c4ef0b8e191c0f9822b1372181c392959b0bbe2d545ae8669100e53d420195c116b119a6acd860722ce07cc1a5833502a228aa2e3d59b1515074e8b38383070213bc2d8959b26a2177caa2860706fe26e40f9856104ae0d9434486db2abe171c401886b115257046178669100e445447088ef0c8a36042d981d3074e2adc453837706e61d742cf86b102ca250c44e8a5727424012453c3ff158a1c9445394f5045a29d2477caa9155e229c5554803a1ee19a60f984ef2abe57043d99477141d171eaaf8041007e23bc48386690b8e21ac87b87b32b8223da3aec8030eb926e646084a91372274629a959b128226924dcc4ef03e6557c464c53511fe2692460c65122ce19dc8ec457d8afa2ada3bac3dd0ee922ce3759110913b227409b813b07063cda44ecf5f070604d4825489182b63fb4436cf91033e3aa2358c66d0e3a56ac2a286eb175513be2f484ee8c0f15c4aa244ef958607ccaa2856122ce570435881550c0e20243b784ef28d615d41bf853f0a8212f420091b7185e3012277c4ef19091ac62778ac303e6566c2ef8c7118de2dbc1ba837726862ebc4608b1c89df2b0c0f995450bbe13bc35885712b82302a358c5df03e62b0c8b384ef04560d2cacd86512b8226e46378b6f0b46199c9a1880723961f34abd88b129aa30cc2a282730be64b2c62883310fd513be63e9167069655142d18667053215c460942998456193444e41f38bd2459c1b285df17ce55142b0959b09de1adc14c837706e607cc8db95c10d62151445688a911c2461443688910a7a10045e485b5168522465a48291172521b654b88c915391ac69be831b86fe30ba0f9cb9b0522) (ReplayFast.packedGroup 6 0xaec18787fd02da3e1c73f88331f15184e7ca8f011d023e7c7c982bb04aa1a4457145b1826e04ec78043fd82ca1c24416830984223e047bd8f871dfe3e2406f82bb00820f748ac41b3845e0d940b2868d0b3218340d9882d022e1a341178f9106fe499403486ae83671a343068117036646dc32f8599045e0d940b28167105a0dfc1c190091fda0c2469a85b11d52067c52e8a5114720ff450845b1a56209b470a8ff9014e0b74549453d82aa28ea216ca571481092672984252165045e11783690df201a43908375022e15848db8319094210b41b98a2d0a7a09242d08b748a7b1a3411783690696059c3918add16ae2d640a9894484931a341ba822f06d209245448a8f0b622a1a124c68d06ea18342b0822f06d20d2c0b3864d16fe09243098b710a7a2b8a216c68d045e0da437c80690e420dd418c84a1085a0d940b285990c1a20b48048f2505763fca08bc6f9045e0da48db831900d21c84250842d06ca059460385330d1a059c393873f0c36187431087ef09c21b34181838107060dd41b988570b32183499781170f96250c3f49023202e108c80f47e982e605b47bc47cb845e0d940b2868d0c1a16641b481670d6252a495887e90f962b7a3f4ca091512224454047cb84ea2de208bc22f06d2059c08b8aad29522b7413a8b5e8e47308c5858ab516c232bc60f47218ada0cca2d8c6e915861c84117836906ca12f45458a9f0b620a4c630884e8c271c8c11587cb16ea314414984bd0c251f2e33088028e47318caaf8b6c84931a34117836526fa2f74346822f06d20d942008b4b17aa2f942b284bd0f5209222bec56d00d20cce26284e0861346dc1998c1c836746dc32f8333045e0da41b2816703662bdc5a58b9517d22a7c332857c836746dc32f8333045e0da41a581b306122a4c55f88b314f10c26117834b045647048e588b1100e1f341b4816721ea074418492a70e4656b40ea8ade8613195418485be8e471fa4ad68b20866708bc1b48365066632145bf8bef12262b32369c56d22c218849fd46afa21a137a356c37f045d184e0aa94672b8d16c6ae38abe873b2d6c5b688f716f10ac614982b083671abc1a58293052a2b645a09111167101a68db822f06d20d943938309269a01a418c87170d5901a611791b706124d2c1b280690ada4e32034d1b70f961a3432f8599045e46dc184934b004202c41b2806906d2059c393934d10ca1ab437a83f50b621e2c1f483830dba1f2c1ce868d03661b4c4a1882d03023c920d9d1b70e46184c32e8685036521962d8822f06ca46dc184934b00d21f2c01080b10d1a301c26c85990d611f2e8db8309269a08bc1b483650e4e1f2a2d8d1b706124d34117836906ca1c9c2d887cb8de60dd435645b18d1a1832184c22f06fe16c4346865522c20e940f1822f06d20c243bdc6f30c1916c6117837f0caa45842d8822f06d21e2c1d281e30d1a0d9438483090de605942cc87ca866746dc32f85db045e0da40b38b7f159a32343bd8c92836706cc5668c8d18da2fbc2d1829883671c7445687cd03662d2c5f48a9f2b5e2bda0d9c71d115243dc1a5833305264d0c0d9465f845e0da432f47cb8f9620b641595a1147120ae0a8815317b918363068a6318b215ec63647ef8a6a4cb409147d1807e1de23e5cf2520123fcc004c211057600223c5c5bd26a11c8e257834b16fe1c8c5a185f922322a02391c72306672cec14a86eb0e3a22a487b95890666055454447238cc22d9a369cde91ca60aec71b46b18d6239ac6f481791c291ac63589023031e3c92358c17502fa3de20d9cabf02aa06cc55d46ad874a4d2c0f18cd28d4f0a5437587ef24d11a3618d822e8cd3101c33e84908c73073411d8579803a0ab2216c22f06d24d421e4c85110aa20ac3e691cb085a535434688de85630a445ca4245808e086c03d422f8e8615b4117912718c60f2446481d5045e19a415887cb224e47440b38359122615e45ef82450c2e22022bcc7ff03ca22721e4cabf045f0f244908579045e1604508422f82ce0f24490836f0af21a9c464822f0db60db431c46a78cc219bc53d46398c721c743758a928c731d0431c87430ac2449c0b387090f1515e611782b107921f2c89387ff03ca23240ea89370af114f6200866f04521a9c42888ad0d5a14f22bcc3c90cd208bc1b7892108021c8c4648a1f0cde5202117c3c905620db449088c90cd21f2c3a18561224e059c561822f0da62484330836f0af2288451b857dab5e1bac4da4579924219841b784010e460d6405381531a46150446d876f24ea2bc2117c6b114ca054c28e822e87930f242bc88c90cd2449c0b38be508022fa4122c0a706b207543a086390e8615842da886510ce20b43e8842d0d2209122bcc8c90cd21d0431c87430ac2449c0b3834d2686201c41587cd2abe08ac20080a729aa10b43488c7e87931d0c2b088c90cd210044768a9f079206c60aa834f292606c21e4c5790aea449c0b3857d157604941e48c2e91db2a7c5668669080223243a0861b23d615d43a1856111da05542a048ed90aa472c3d948c98f962a2c3e58b6d0cd21f2c893816711922de447688f788021c8c5ba8b7f169616841bb80a706a6236c56f48ed8cc22dd44018b4a919319a43e587410c72449c0b3892106da0dbc5bc84010e4619845ba8b3b15be28b42d082290b0243b244ec35903aa)) (q (ReplayFast.packedGroup 6 0x307e2a5857292a71b2c3648952982705dc7f54c0f82f23f9a602c97d059d0ae65a982bd057241aa5facee7218a42f47e280071ec52f96521849b1489001616e800493db00f44f64bd7853e0b425e7c041007a3e725e2c5b11f1d2efe72281811ea12aae55581a103324012476c88d1e4605bc6f348df828a2d72445c88b11be23b4a948f129757230c78b4b9b9c12060478c4b8d9fba3f8c7ef8b8d1fc92e4e7108e231c3a386c5c6c21307512e260c181871bc52e1603c930c9703356465491db194605b46534b7b831205cc7054b71830e384a5b7ce2902f63faa5b4cdfd03023c3a5b3ce25031e417a419d39910652d866f181891ee52d5681f8b551e552d7e7a0902b030238d25aec7290246499437f932494e73d8c0b6900c83272d7c5398b5d1baa064c79a4b5f96be061c0c1818b1bcd2d7ea6981850312377a5aec191299638a2539ce1f29963cba097c12f14e52d66394810b2ac50f661f683d896af4bbc22a43f387e60ee25aac18f1c352d4e836909705763d3251bd001146e3b6a5a6c1c727d202ea1d0c3a115b51dd63ba8e7a968f282c1a88a1485870b0c0144a9d953a3c9c79682b71e5d2d0e5a38b431ec60aec83e4b45968a3cc25a4d0611d7211a482d4b4796860ae415b8f408c7f18f4320863e968b411415d902a968741e47ac82bd21512d06020803f00763b5259cc3fb23552bf60178033005a378206cc0d915f927b602089ec95b3033c56c8a0c965f0f7c1f18fcc94e729cc78081311e592cb6344954a961f0fec300921f00ea2ba2585c3d72ba9036606f80d895fb036407180db1c492be60178031005a375a57ac1cb05ea0ab2578c09109252ba61f691b895c713ec2eb4ae1948629442b18a60946728cc75c4add95b60f524a9c10d12a52b6e2d68cd295b311f425b4ab7956e06640ce8fd4954300f45504ad79d46067c7c34acf834639fa564c5ff0bee0884a934abb8926103e247840f07ad2ade80f81a11f152a9e01e8aa6956b3f3c0cc9018944f037c5134aaf93e6289a555cf81033a3eea554cfbf033a3e0a097c135025d27ce07189f2838f071c0f285af0d9d2a9e020803f1f612a8601f803b1d0907ae0cc81ea953b347c15c82bb20512a6e15c82bb1f512a666e48df1034a381a54bc57d03322812520c8f5165127de52089f6951f213c6764a8991ea298253ac61b0c4e4f942df4a73826e04d40968f96936326c470d4a6587c60eb2520ca41033606647364a419e0206947384a37834a3ee206cca3701b203847224a379c36037481e4a0d941a3abc0688e1a81a7034c51b80dd01ae370a51bce2501a23ae2069c0d901c2034c6e64a339f3e06ac8304a2b833e068476e412f827604bc7824a27a58e4b0c76d4a219eaa39dc2348f4e941f3abc7ca81ab2081283606c80d31b912816781816d1f29280e1fa839b07d2176c1ea458b957e28445498acd153e2ab4200858a879f0a7c150897d079e0e8a4ffc8dd226e17fa4fecf311e1a067c73d49fba9624f6402f897c8cb716e432d49f79cde3c4c0cf8efe84ef48c413b48a78d12229c58149f381aa3ae24f8cea513df067c7c549ed80763a3a4f5c0d501b6370a4f4d22307a627961d084e093c3068c0cf8f1093ab067c6ff47f189721fc44ea49db81e212e24ecd307272a27561fb84de93a31a2464749b98ca6570a4dac3ed0a0625c60a28536929b1cac318861f0e4e15cc26c8bf692871ca43958598927318743168456926f24dc84c820f20f524de108821320e524be284891c892b111447943c589d64f3c24a83c492570aac485488b91be061c44549098e02146a481c4011ad123de7598fe1034a3e62476c17702f6375246fcd0719e1001612a8004891713e4245465f9192197c0cc819d1d2d001e234800691b709ac91f48c99192197c69248c99d323dec0d58fec9167372473b81751d3913be2778ed91b92090c761489d9c823d2c0ba8ffa91234fecae547759ede3dac3ba8f48910340547fb87752031019e7a48f511e82378c73d8f1f1e1a08fc0334867875e00a2236c1f10b0a0ef423648658bee0fbc8a094a08fe30fc425c47038b561c0c9a24367828e03d41b3453f897a15ec29f461780d2020a236c0b90ce246ec12f87f10c2e11b2006c04300190996132911690af07140ef484f827204f409f8f2c906718b431284909007007406247ef8b7a515c9ea47cb889a4b82391c0f107e2500a356cbb70d1b0c1c041465f833634a231cc0752b2115f674e8fdd033e3e022bcc023003a08ea250c6cf0c7218da1ced47721f207ea0d9c6e90b0e446a0b3c01f0af1045e0e5820080d315f403481b30de60ddc3a4822f06ca059408b91b70d1a0da40b386ad09424d441c0882d0c26197c3908647073a0754aae8fef15ee09d45f447219526045455d465f976604546284613945a28e4508955f14b116c608888bd0332067c75343fd8d2247d21d3ca5b187215fc63243099d7240cc12a903c80d306cc379822f06ca059434683690e121c9c1fe91eb07020dfc1c183a70c4a482438d9351266601a44a68613105a16c479f83091ef9184e0b2861287fb06cc3798377022e1a34117836906ca059c2cb838106fe0e0c1d387fb00d2049c0b283fd0c2720b47c143fda6a205941fe882d1ef90ff62d893511e7e059438483fd090e11d442b86130cbe20b477f465f8422) (q (ReplayFast.packedGroup 6 0x9d4508488d808a499403d8221110d112629a822f21c6165c02984a5037e1a0439483710bce222c223844904324f6489945e7a36e0daa121c06715b1084615d8e0281a7223447681730312374a033c0df13d5014e29a8533045e438c2cb84070d02019c029832301a6441416a839304220a7ca3183b70cae4dba069c74f045e438c2cb806706ea014c1bb85350a66101c34087290d120e0406993b7106612442f382430d9e135449a424385420a7c16490fb0485179e03885e713e244ca121c9470bf602ac1e6898081a708bc871859700ce0dd4932805307020c8c097874f06ee106c3948939053e486c069848701b2227426c8c370d22230c7958b9302ea3f72069c45f01a5014e1b883770a6a14cc2038681236e0dac44593b709220124009805284230b541108b2723de01ea0fcc4d908ad019e29a85330e121d3c11790e30b2e101c340841b0e521a240df925707120e1c5118375070603b40738939092243bc4f785c10bb626fc9738a1903f21a445a1806683f33cec7818f4b1e9a376c1218211056e04c40fc4a199432289c348900d031a383a513cffd031a381a50cc17502ee390c3488e5893f7063c0c88e0a93df45344f749f397da0554635482f905e231a3c7c61b0f1d1e7e5138aae86130c246528a2713e507e618787f70ff21ef43bf8789263e27ec16e92dd03f21e7c79d49fb9cea02a46ec48818c52186c07a80ed110127be8aa83b717ed22066128bf68fa70c8c16646639102198c0cd89ee8cc73a940cc8e908c7f3a4477082dd1dad12ce76c8ffd034a3eda240c8f5177510be1bb828c845f10bc11793090c7e02cc445442f817a08be21784d50ac218fc2998535045e15cc2c884b30902222a259c6f30e5206fc92b80f301da039c50c8b5d0d9e0a3c34484af045e0ddc331837106ea1f4c46f89db09660544707818d1e3d12ce5e98afb173212cc5ed49db86ae2f345ea8b9509662bda46fcfc51dce069480647d3806a1a440a88a991e2e06347fe4663845e0ddc1b88a610b8f1c7c31e8a45148628e450f866307fe0d5c351822d22ca3302217c42f0c7e1ca498485c727f6416405e86210c5252c40c945c78c7e1d0c21780bd0b864c240598a96885f14d4299863f085e064c240c9db00a510be1bb85350a661bcc31f87430e521a2456b8591098a4fec82c888f037e495c2578629082a120446f838906e20e1c1ba92b900be033c07687d3243210bc10189fb165a28dc5a185c715152cb601a8b2d0d220d3c5a949fb8d1212bc5f28a4313f62d0c2b48b7c95af18fc2e181bf071203d40768ab598461a446374935a9521a44459c8b312692a5e5b88b6f20a527ee63090a2802703bc00949f18042574231fc38113e218fc26c8729170a1a2450c89fb0e7a1354587930f0b7e1bec89b8a05aa86489a4fdc9f10c7e2e14984868913f615cc2c880bd140a2a243c988ee93e30e044f84a2386ea499250ec5c311d927ee1fb88f30a6d27c6344863f2612286c05e80b3113924164828ad70336066474649db81de4ebc00948ef8afa27ec47789db13e122ce4598c0f1e61286e1fb84b894331a242d585a920fd28169e5814507f64faa459c8b3126927ee348857c885f2d34110842e93b7066c0cc86911d2123be34888808afb15f454b8a05034a3aba44ed4a911231a4461b463f870214cc31f94b700d20e0c2b989da81a7034c61b8691020304bc08088c3113a40bc71648758b6227dc0c7818502f2380231fc3810d1218fc43a83770b5616a48aa80ca90eb1bcc2cb888f051e18fc96c80b50d1212bc1a58377019603340738021003e4fd443a837506c651c461b85c98b92229c01a8cc1100e1f64348825a90eb1b4c1b8836a8eeb1f04477463f8b2e1b4c34485330c7e16ac2d486cb0bf60dc446e836a8c7f1bcc2cb84c50da60ddc1c1863f0e121ca444788df06e20dac1ba83232a860a7c90d8751112213645e280b30162033c01093f524322a840978689095e21d4652830904ea1dd44408ab516462c541de8b0c91033e7c75c81a51fcd1dd650b8a1b14322874511872504560ffcb014309994a3cfc18488810ee9224646f86f30b2e223c3948891271a18844fd8bc58d1212bc43a8c36968b12f468549db8d12170c65c893513b623b64768cf8926b40747b9816d20bd22f66958cf6916706140b98f1e861324d48228309168a09da43acbe5006a05446574101918622cc7ca81011fb916c65e285b110ea22f265cc691295132be348857c994f091403d845d2722550c2df4881968204d40b688811d4932968008f5102da40f2651cf731cca05d480e4c89898a576a63dd02303323f6249ccb5709aa136449c86ce95e306140c581731e35258ea3e88a502c6258c5784c79880e46825bdcc7916f6376c0c38f4c98f340e470d818d1e5531c626295ce98df391c84e817b200531867e990b121263bdc002c13100092dee0c081831c85249e3118926881b103404d4b7196e22dec72e816f20212dc60b8818b16e130ce6c9855e97574e341dc4b5596aa30cc0c481851bb5230e5d588c302de376a62ad09f207206847db4c3d8bae51c40e59136986f30dc61e8de302de3c7a61ec16d0302383a61bcfe71c4a05d47984c339c8e06047a94c2b937e0b3a612c4d925f5219e4ae886705852d5e10c8b56937f26fc16a4c238b864074861817b1cc9) (ReplayFast.packedGroup 6 0x271660d8757183926c6316862509250fb61f683d492d71cb4933494b959a09d459548bb9176278a49cc75714c5240e2cc859d08224fea214d05520ca064479b42118422436c735842521a5109e899807103c1108e2d685ab0c5a1894ae94173a64605ca108c2111cc2108c7334211884e10a48684173920608440b981891c2908467f6817d1c55062e6e982111c1105fe49c817f1fda062c811417f82e205fc8324939a0aa404c0b990ca911b24e4446894b1e6a05c4791494b95e205fc789488d927222340c18c12927324e47978af11ecd24e6446905302da40423f4c9390fd23fb40bc8f368fd31fa40c28f249273408c7bc816d20c9240e735902302de4192476c34506f9233698d8192856f3d9c7ae82b71e85231e4e293fa9173438c25740d391da034c45c8e01031e3c4a45cc17d02f23752453c8a716ce3cc2453cb6103020614732489d805e22e2417c35314291e3e61581e68f0f05e44fd47758eea31ec0ce81a11f1d1dd67f58fa3034e41922e4c0eb2415171e1fd94a10bed10be1aa8258806b0c8c1c94007944600d4003868901de088c217446186ee4eda029c3fb2251001e2e38053224200d437991eb0c4a1ca434487750612001c26a810b12721b3a184c447095d001e0299121006a1bcc96c85c90eea47ac3128629245a0f64341872909aa14d429984d90d9e157c1d1806906e215cc20d806911de1e7c4f687090e3204bc1c98a45000e118450f88cd0f0e091403d820704420ea43c78ca504ea0c223c7c6911ffe05b45104787815625f41b5477580a647ac3149121006a172434483710eea24d41fb93048eeb022c0b2943f02c11726a1080348b8f1a24029922d261d00d6029922d006a1a24987441f8302107a117c22f141d019e0338a0c88d311a4a5f94ce88d311a40c3818313c236f2234d4c3298a1ed2003d05716921a44003422f94563a1c7dd41eb929607ac75e81a116d107ae0f581a30342061473641eb9bda063ca5e4007a08240ec7578f2b000e3e520b5cb9b02de05b46ee406b986e1a44364403580a647ac916912107b21bcc39486890a6a00d48f4806b03d60a740b2816b0d9a18a4315861b08d2136422b83a319b2003411744698c5218ac30d845b118e1e1c1d7822f80be10344be41eb80a600d439486f323d601ac344912102d614cc91685fb244e43ea0b5c07125ee20ba035c62525de1e3a01ac5330a6a014c8f58625245a44841ec86830de61ca434484af1206053c9e8810b13d247e44b5856109aa1364367934724820a3c0b2829f02c248bc90d8015064605ac16a943503a201ec067803500d61a242578b8903d6171c2348a4901e62d220f5c689095e276c117835303d511a634484af146a22742e3863f214a42842348a4880d742f45fa83dd216d00d601a88a72262201c3e691c70eea0d4c035416ba4821a24257834b07060e042e489b1113a27f4519818102d526c65df903c8b932f9434885c9141e26c40c089e093d3014c48186f323d61894394810b12d61354367834502c20dd40b3496ba3d618a425a8f289207014c8f5890309aa18a42af896a937f2aaca68490380a647ac30d873f11b2240c0c9805323d6186c39f88d90b86448434484af0a6a06fc0798ab492070e0c50e424384862d4a220c8570c6d05ae6fc819f1b99014e0b5805306e21a243a7875106ee0dd40b294dd0aa616449fa8c3d261d05ae029816b0de61a24220478f8d9e13543c744418ea20dc40b28e830aa6164410c84e1095e11045ac48d38a96491a0e0c22d120505ae0e086f300a61ca434488d3011605ac89991b50215234e37980530e52086408581c111a6223c49cc3451375234e37980530e52086408592b503831c641fd86f30e12014c9eb87290d121d44469837706e20dd44df886312720a3c0b285910a9627a48d092190bf6462c10d822116aa27ac13a869116be08fc71e8df9038239324f5cb5503d622724dfc37100d21d441fd86f300a6307c0b294dd0432154c5ac92ed09c1234e3a8853507f61bcc02987290d12509410c810b137e2d5c22a837706ea3ca42c889e92432234a4dfc053284a26fc2ed837102ca53742a9934b09c126fe02994251e521bcc394821902161d4429a86890aa61384469c1bf11a616e48aa4981855200a21a0c08b068205824b5c0690ae5230e5d280b915dd22360c88af102f23f8243ac1c903f9218e20592588e4328c4504835514511b264618d6e8573101c9f9424385723d2c15b8f3a845f2f9c57d8b9917b6045499a41eb8e422a4c53c93351589014e0299309045e438c2cb86810e521a240f583f70486014c5c293090d1210bc029822f21c6165c0f5847d017a0dd41bb83f70a6e051487191b70a4223d45448481148221d42be82750ac22b044318abc87171b2c364896a83d707ac029822f21c6165c3409323261220cc394838b089348e498e438b80a608bc87185970d1231e458741eb80a608bc8718597080e1a2458783b72a1504061c58cc880a714d4299822f21c6165c340845f0e521a24029847508fa12940df8449111a0ddc0f58101048748e42238219260507ae19193dd072504063a785350a660c8c0df83770d120e0412185350a660914097841b0e521a24080889d10ea27dc21f844509aa329c4828207075226040c081eb1bed26060978e2d122e06945c6489d943e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2843b24543845653543e4884b222a25521e4c641045605543e785650802029c1e4429988020a641a985429a6b0554200856528f2150e35285429a63222c61b869107021b22695c6bf09bd34a6192871a85c70a5493491e305c518563b387f88a871acc35586b50c2a150a351c3570ad21a8a692c34f110934868db83b909bd347e8db8ba0920f195c4834d1d91ea2fa2483c3b729351856392861490b71cac262870289b71b5c42d876d0b66136c39d416b82d6241a685d2b72a75341e91c8d01816644cc607931d0876194c04784528d471a8c8c34cf9a76235124c4c22b083922164c4888499ef1d5c5f44277842609da2f8c3b70be115de2bb8c3a9987354c67e8181198526164c290ac920f3cb470e81751fbd1ed648387b48397072c90d4907920e38ac0c18de8839f08dc15481ce99e347a497080af011e02920fcd36d0ca607e2676c2951c2d33a636792ef09aa116a002c0d50009339e8028e4902ea3d52671ce49031e429a670c6270c62124a4d7c56d135d23f62b688fc99bb392c7ab8175200d336e2b48c1693cb574475a89e499b31cac3108629081652c2669ceb303523f82668d3452931333e11c809a988300bc0168dde968f01dc03784b68843377c2108e309267407c86281771ee91a7610989328bdb17b42f5807a8d2f1ffc1a18239021a00a2130cd990d3a1a5c130440f988219dc24985df081d1c865a3872099971be49a24cc9826604e409f8f04997b427c77682552121316e31e8c5a99771c5c3674cb9820a0bdc0944ca5833606647454b47968e0d341ad8a3e8853278473e417f8e8605fc3068c6f02fe4cdc612417f98de05fc6378ca50852432a657ca610ace2942652c19301163294657948312ae1372657ccaf18de47a2657cbf50b85275671589d51b9d32966378ca5195e1834a868c24995f3294637817e994f261c1674ca597ea0592620c3ef091d30969c48c5914c616146204a8b984a0d741af8a8a900332941af8800994b2b2c1a98bec98f70d5c1ae8b4a955b2cac3aa8b288f832ab43e08ac698f32f1c60e81b9174131be5fa859898c301b460e4c2595960d645be4c2396fa2dfc3ab8b789827308c16dcc1306b60b6a611cb7d16960d545454c1395960d345f64c0f81e2517491c92f291fb23f49fd44298852060c7bc4bf78cb2547a5fac4c509b92f6e07892e093d301ccac0445d93d211725e2ce4f1bf60b7471f4bbf8d3e4c2a5cdd27d0d824412476c64b11d92e4e31b93d92be12a0e1a8835515052e363118270971308fc8144b7188ea16725b7c49b19252d9e3aa8082864b0c9c1924b61895a12ac03d4b5f80ee47322acc9030ab128c65188bec96bb0cc41224a2b8cee128c515887696af4c8c058945d011e124a5a9c61f252253625a6c4ad01f12d262b984d92a592d0e13291d30d412cb697986a0961f4e743aa8a3194623262578cc1d0aca31b256ccc1d014e2b3256bc7012bf12b3e6498be903722eda55acab51e6e38ac0ba8fec958319dc2354abd9cce3dd40ba901e956b2ad4792816f1bd12ad60c0816d1c292abe15d823f15052aae5dd830716f92a5e1fd85fc951f56dc87843bf81d60efa546cfd92a0a408a524cf831d3e067c7ef4a37920a2e341d48eb7034a3e72519c677092d28c60dc8bba940b194c5024a2b84c21242143c0430092123a140c281050e01ea510c6210c521a82507c6530d41282621a86a0940b4a443504325864a01ea4fdc9231585262687c92ae926b331cacf88ed8c862b0a3d4c01f2b0d1cfe3d4889e8833059c20c41f3870207ca294c5290a5a4f9a2e3cc410eae30fa245cebd141e3f640cf8efc83e71a2439f81f309b218742d5852b0b8d07ce1c1873f03e60fec29586890a5a13648eb92470ada122c06485ff0b8e0914031861b0c460cfca9894dd06d62374504824f012209c4476448b8e7e07cc2a5852b0915187e30f863108ad122e91689d083e71a241fd873f126a14ac26c8989256207cc27e85050e02197c5648a8883e71a241fd873f126a4c1c26c84c30a56122c4fd81f32b01262639f868907f624d4983852b0ae2122a334c3d10cd1122e54489d109164c8c477493580d614ac39f89350d12288426c84c307f612e425780c909061c044c449358d12288426c85710ad6195c87d89d10b8e4dd437e8483126a48b24c4c9d103e71c9c39e836903e61b3a1cbc39707ba0f0a464c417131121b640d83c28cbf197c464886d03422b3a20fc16d083d25ae4b58d551a3606a4667496b92d634e40d18cca92d7066c0ce8ce0926b13d42cd8729140a247a39fc6890e7e16ac2d4852b0bed1cfe1c1852b0d1224d439f89d10dfa25ac2fb8b0f245925ae261921313a225ac514d43b02c91cfe26183fb0d12484c8db873f0c0217dc30d821b0e0228a42eb49358a5624d426186891442484c4e8848310f212ba514c3e909c1289e08192b49447132c8844a218bee4a8497b821b231d122e37e8729028a4c942458120943b531ca674a19826a2a3a32fc14f0cbd24ae151892a8f8719e43e1420984124b724d8c12d263d0d060848340906720cc4d844c7898e582a3f7c2210fdd178647185e08937310424d8c1c942b33a45de4a0f8342068c74a4a0d951a5722504c07b12fa23724fdd1b7016527c601080b093df2ca43ab8b2a93d7196431b49e98442073a4edc0f5096d) (ReplayFast.packedGroup 6 0x223407780b326462cd422886690e521d446d8890919f119a62cd85990cd235f464749098e82304a2f3c01102ca179c32ac3891bad179e008828b016648e4899811f051216fc68086c5128614a629493608b7f49cc293401180220dfc008865502ca0e1c445411f8cea19dc2cd40118caa05940088b4d12120dac08f83830e4e01c40b580d317020dd43a883770e9e1cf406489e90bce16fc257847108ea368c31b45bf887e10d43ee85be8bcf179c364411f8caa00445a68909070616642cd865500222d34484836b0e4e01c40b280d317021cf408f847b08e218dc42b89e915ea13642df490982ca0e4c66e80f513d2449c647837512112d36008807100e619545ae836b0e4e194419885970b361bf41bb83750cea2d0c1c18405169a130c56d891f083212825aec0110caa0e4c5ae80f50fe21d445074a1ba27e20423f8c0f51442039c03880730b361664198884d0c9e35c2008c6550022495c8cc87f11b660e0c50d91270c0136ce3f880110caa0e0c5aed167143705946fb490982ca304c6a58db31af51fc60088d0d0caa0e0c8db8165039b3374609811b999a361a008c0110caa05941c9816b01a61b241b583750ea20ddc3a7873d023607346668d3d1436179e6d98c36839b05ac5c080d30e5211ac1fc8893094213546a3411b8bce0e4a008c59b0b32046c92b91991962343400889090bfd004632a859b023634346e0816506d6304c66e8d87191e1c4c43b80110ae62f0208dc5990b3619540b2839306d6047c08d91b709861fc208dc59b02ca19542cc839306d6034c08f847b0e4e2e0439e84710c6e11f4033847502d61b2410984e5094e2bd427f915309b214b409781cd15fa526c5ae8a730c2627dc482841f122e38b407e82dd023606941ee8d7695eb351c0b5411f8e4e2e04069816b1582373c08f80830e2634f41fd915315ea463c26c8ac89beb1e646a34a3793ee107c51b43a98bc60ea478481811be9351e6668d3c94ab255c8fb4a0382aa295232acd4706d6280c39483750ea21d3c6fd80b301625174039802102ce11ac8da93d90e7a195436783b927c6138a6fdc5e71a8f280c0b28d47071e1ca444683750ea256e491c80b3263a33e48e88c129a8f1ca41c9875101da48e495f8d0d1bf608646a34dfb8a4e4c726fcd239080a34026d9c6910d5a2de2544ca8914b9280e2cd8db3257e21dc5018c8e9b67166c6d9836b1bf2179c9d780b30162007c00e808d1bf6484c4f44dfb86d61c9c2cd873d12da03226fccac110ee51726d9c5990b3605941c98db3224e223459a8ac10bee463c1748de09b67166c0b2888d0ae621dc64747dd90ae1f740f34cdd9b663372484c4c3121137de2b985c318262f02484c3d1121137c628d870506f9146637b85170a320124a9b80c2933b130c8de899d0a31280e8db92be824b4f0450181249bd70dfc0c94d6980d235a49e04de786fe222a556caad0105378e8db957e9bc308943008077065937769b085729bb7394c80481751ebd35f689385f69ac735f46b14dd98d420fbc33983d491f321bc9538b79158e23e460b48bb9176273a6ebc38111153756261920d0a2d374e648856718cd35de7068f1d03023f9269ecd771a79373e3648c370d22373656780828f2f2ca459587550f2d372637b910d0a3537162968518856337146bf808305624e74518870f198d37166bf868d1525370e25883f109bd37061c191668a1b14340fe4c278c46309a6dcc755155536de33b8c690d4136d6acc808295bb55fc51045e39e1605b47c4450d8bc60812002ce2d000a245a283c50d0a0e2b726d8c0ef1b6136ce6d9817b031a3c626d9cddd02ee38226d8c449296136be26184e09b5701bca0949559eae392c0c790aa927b3de40c68e6a8f0b03c43c2489b92aa52bc49e45018dbe1bac28047018996145c28c8701113535f66be8183297524f649e90429b53083c109820b20cd369e09f81371ec9369606a80e31dcd359e09b8d669b4721d42eb4d6782623c1a539ca731acd356626782ab02192f0672e8d59202114063738bc089ef08648a94189830a06246e841d78a0213da000c03f007a00047d38def1f66075c7d74d779aee37940b78f209aef06040b68e1094e729cc6ec816f1e2929ce0c0816d1c0928666bb8fdc909f35b4539413b9432213c09d4031805e00c479e4d8b87ce362a09dd047026e04ec7994d8f805e00cc7b64d8b87ca42da6b9cd7320a1362601e803b1d15361e8078e5b02ea3d926c2c3e707c642e26c0c03f00763b4a539ca73209d35fe0418b7f167606e45a540519e0e01447c24d6fa1523f1484d8d6f1dcd24f649e8f2c9713387c5c490389afb3c640b88f2c9af740347b181751cb135de0bb8f2a9aeb08840ef4d739eca060472d4d6f800a42326b6cd6d02e2060c78f4d6d9fce05dc7984d69889a15ca16fc4c305be54826b1d0071eae05b48214d619cf205b47504add87de2b726aed0131ed205d472f444981de11226acc1751ecd10e626e843909bd355e21f84de9a9f04e47834d4b9e9a390c0ba8ffc88834d4411086570881351e21d84e28c8f0754323824c9a8347144914d3f831a4322519c043009228ca69dcf5f1ca6063c85a4ce399c63d525abcb571eba41240c08e5096af57140c281891bb92556725946d2085212e33b932312b22d5a3e7c56912451f2632984588c83)) (q (ReplayFast.packedGroup 6 0x25c2238c6770c6e11c4350443781062aac3aa8bbd060e2dfa1c7c01106ca0db41b7833b06fe0e0c1c0838f086e13f23d1d0e30f451f2603b83d48f47020c55587130eaa2ef456c8bc48d2729243498eb1034a3e5a349c19b03323a2227ec7a30b3510de0f1816b155a004439685470d9e351c0f1816b0d92084ca0086890f3213f4097859d2612117c26c843708fa121c06c8951154e196661b8afd1b3a14ec6bb8b2f0332415a21bc6c913ee107c7168917034a09544a88fda871f078c0694315a75a32a46a2818d19c9078e0088315067e18743a08011062a078c1d2838f06e2152c2cd8c8f2a5a1a4a1c7c315271e466418bd25708090c5618a9199071e152c8bd831700221cb41b7942506e20d141a3936b0b361c2c64791e1276a1f2432c8407086e115a3e4c74108de286a21bc4370fe90c560088317071e1c2c2a5872d06de0dc41a2859b0b320c5424f8c8f23a21d0489f8bbf10210c56008838f0e160dc464791e10a9616641a2836d22f61cb426191530f920c5469047c9862e0e4a385c54b0d261cb41b88347289e166a349d175183d0e3e18b8011071e1a4c385474581ea44f2385d257036e0dc464791e112421d140f3865911f11a4e18b955b00220e3c396838706da0e241b88345151625543ef8693144221643e4870a90b333348634693a65601841a3872d0d261a644c7863708e2166a3efd19922a64be2385c0831b72318222cc371191d0e3e0c98317867e00420e6ca430ad2298208dd6232085004608d83890022046c0e682b1062e438ca564317823600440e682e5a6360ac6445854b032507361c0811b823607341c781cd0236004415882e52b72438c059431580ee01e419642ed9ac23aca172c11b062e0c5415881cd00221cac1bf837505da0bac172888d0a8e11644468b350e1601cc65686ce8e8f3e140cf8ea08e1702cc951894710ee0fec28d859c8d5b0e940f187df26110ac60e6811b05620dd438542b18022073415886ad191e1d1c98c42b1839a26ec00b80110aa6537408d872b05621c2eadc90d88563022c18a83170e16436498c807310ee32b4158470b96c22f6a356c37f023511ae8718dc288b323f464741cd82360e1c0e642b1932e16720e6c1cd1bce046a0e6c11b0022152c1c38dea82371ab40e6846b0022046c2c791990b225014010801f07a6466492b837506ee11620e6c01102361ab48cc858f25f20ac41c188fd039911ae356919924ae004408d867508d603b43958df888d7004408d82b10d5a163c8cc92f90cea16441c1870b08d60732385c70b26551ab600882b121c6046c1c98751002235c442c86ad0e560dac05980b10e7a46d49ec46ad802235c4158811b0b220dd445c8c370d9205ac34886ad21c6552a43ac6ad145d2166158801120b2046c2c7872b0ea2034c9fd862110c6546a3c3ca5d182e32442b485b08ba7086c43a455da612438ca8842b18022046c15891990b1e4be45b744f7a5d61a82158c3930f5200442a5855502361cac158808b0ea20ddc1b580b1047621ec4f542b1856200442a5811b0b2213dc1b58bf706ea2d545ab88a70d221ab4aa544f7856200442a585d306d51166a3885fe85631ea4008854b0aaa046c395867506ee0dac328887b1a15046e15880110da6046c64742b1856250cc42c443788f6276a158c0110aa6152ca6e811b10b246643958be5086e323ca2282b0886f21640088be50aa6152ca6e91990e560dac90982b197ee0ee426e919925f2344c27b411b90b2004422c811b01da32c468682b1086e151c95f94050042194c43b91a71bb237c42ce4437a0b23364a21855d016648e4a8e42b181da466421b8b352886128c059411b8022570408d413f8e2604fc3dc411b88b22164008872b169a3374609893702fa2f042a485470562039c686811a8563304c6a58d7b01c633741098c410d121e1c158803b1b4e361c1f391f504a20df416b871322b50ac6609817d1782466497c8d0d09fe13ec26c84fd00be0e8c1c582b08f0f39e46e581751d410ac6609817d19ba309c04d8997056105f63c38ddf02fa3c6a49bcb4d08b22164609932b02921e5e6c38ccd19b91c2e8718b5e88b32164a1980110a96154c42c8a1908b2039c68684dc88b3216492b87a903be2f9453d80110a96556c6098c4112aa154c2aa94dd029e46642ba8d671b624c4422c91a70d4213741be85cf25f213ec38283030f2e24dc1478083273a318438589d29b6300442a58da38aa6138249bc689126e3bac84e90c3270a42fa5f2c8591f8600445b7c5530a9613725aec6a10ce617f25a6c38310b3004442c858d169a53742a5855316ba2dbc6478be517ee323c90994e72696502c26f4be580222d342a58b6f191e174e90989e9236e174a5b7c011169a152c5ae8be503252d760088b4d0aa6152c42c858d21b24c2426e4a7b97ca004242cc0110aea2d342a58b5d16aa35c4647921313d24cec64788a717ee1a445b7954b0bf2020c6e688590dbe34941b9955f14f535c6008839317cb57041b54b5d80222d341c983410a96167439584f6969b0e4c00886d306d513de27b924e94334f5c26e47df89fa4bba0b8c7df143205c40c18f168fbf40e47a6816d1ff900060e980d904f647d43ef877f0001280e109820f20ed24265f28a5c8cd3280c51e45e783e6001a008c5e7002205941c483810caa) (q (ReplayFast.packedGroup 6 0x114e6cb86a088a3004400086250d9618741c086a111ba325a000c383000110ee99f8bd703f9109e2058adc87fb288442643418a22142492042fd8d2a57620f1d1530a6d001633a87a0800300441a0800105fa1ca400283690ea24c74a8d8573016602c42a3858f261200840f1865b09bd0d061c083fd29520bf43948001068222e4991800500220da43a7875106ea10ec60788b30d2236bc54487290022218c9fd8dd30b6224bc66843fd85fa1ca4000801106c626ec3a7810a86830bf4000932300220da498c94ad016602c4a2e94a900de0074459834106ea04843488786868302c400f802128ba52b400886750d42193c988946306fe344c16842fd87020bf2185c9430fe90bf61bf8001000a00441b1836905fa2cd41858451191e13f443b91a70b3a266c1be430ba6462cd42b980b30162008400e8c8f00de3a0c008830b21fa266c1be812104a219e413891a7025e515432793110bc643cc79f879f280215f43498663120a084c1f183fc8617151c39587f52612186c0f142fd80220da417e8c8f061621dc42c430b991e500499180b128ba023c9fd85990b36170c426850f0b610bf6008836301161ea498c834102ca0b44910842683c7152431b931109bd0006008836303c63a0c2b0836906fe05ac0008c8f06ea072404187130e1e34f42f38ac719224acc5f440018702078c008836900021ca413dc72b09f90006008836303c63a0c1bf816b000a0da413d80010ea20ddc24286530ae6163c2c887932612351a000c27b0d1200441b181e31d060dfc0b58381000a0da4a0084fd05fa0df4128826d1bea29cc2a3816b0d92084c00882af025e114c2ce846b01b230dc1858ccd05ba34f48a984fb09b20b24597800088d70efc07583f708d5114e01f86c90426117c23e848701b2333469e84d90cb10bf627e854700220a6c4cd870305a21fd4327865311ba1fbc54b84de84f70e041bf801106c6078c741800506d209ec3a882fd0bc215cc1d4c653141218da17ec1e3000a00441b482fd2a6615ca17ec01106d20d8c00281e306fe0e0413d8e830e9e05ac1ba83a906ee1d443648213055e151c2c891430d9e0a7c90d8a7305fa020c3878a1f1472291452186a314c10bf622987910fe109ee03386891d0605ac364821300220abca0084fd0a8e152417e82510cf209c413d86370fc2193c8d6878d21e60b441508453279621ea229c9f7083e26c471641e380220d8c002836903c6034c0b285530aaa475c647858f0ea218dc5fa84e1170a16e495041e381a605942a9855523ae537400881e30b1e266c1be86790c6e4c4427041e381a6475c0b294dd08a64c440f186750fe9114e0698da302c9001600280110a1a001431586330c46546c229801106d2519464744538aba001400884530a1b18ac311863327b218d41b1837f06ee2e4c28644538c4618ac3198c0f0c6a546c229923900be4c8c9ec801110b21244438897d227e4fec2cc455d800a48e431586330c46546c607863500220d8c741834102ca114c3568bf4800b00441b183690c5e23f474186330e9e0dd41bf838106ee05ac1d48005012657c4286cbd704750ea69f08d46800b3a0c0b58005151227dc20f8e2d0ba629cc16e81c989022eda002ce83184e07245398af5025e019c74186c902d6084c31980110a1a245c14f823b00424f7c2ae85e10ae6106c21f8937146a001416e83a8926f04bc03386c902d6084c51b455d8aba165a48bc6cf22a6151c2cb450d8b222d220e4c1c90a1923f6315862301a61d3c5ac430b842609ec527830a8fbf13fc3ef48f98ffa236e3f1827a8c5f00441b1862f1d060da4647837f070213f4613854711f211f446d48f9a80205ac3648213191e1a243198011055e019c17e825106e609a413d8a730fc246b43f8879910f734f409d8713061d1fc60b5812f13ee0c2c20f82dd1c590bf6a00837d155a4d1417e93f714e627dc12a841f122d18be069801106c618ac3118633256e058408582a10f520dfc16894630b7a344221bd15312f50e3e36381092ad9078e39591448023078c1c786cb0c5e004421b83490b5616a486c807100e617f221bc01106ca00441b8838f03c60e04312861d04322cd43508c8e82e31a440b8438f8fe20e3c0f1801106da474421b47f1871e0d940084437a57e02cca5695ba871f1fc464780110e5a10dc0f1838f10f6516a463c6530e5a303c350443783c60e3c0089323086d22e633a8653181e4a5c35048a789f6213243dc6530cee4a5c43b48598b36288c2ce4437a57e02cc058806f003a50041b695b9024210dc34948118d42194c98c438f83c650cc00881e306da0cfc98d95bb21b1078e1c786cb03c60044317834907062e0222cc86f12410e3e008837108b20e3c92b80112332323c8f0860088b30e3c0f1801111160d9422c465b8896196a242c637090a32fa1c7c38f0fe30dc400847a38c9e526a1c7c859071e204400881e324ae0db48cc83890fe2459c3d147f192fe050461392a502411e8e0f1801106de0e2443d836d0ffe495c0ef81fd1ab21fc43d1487b83c6166c27e88770b862a2c5e047f1a4ae343427d805f0fe2231c56b84d91a9a2a5a42cc38f22ce20442cc81e3071e00443ff925706da4af48cc92f906de07f43d1d2530f463372408c38f03c6222a3fac599232616722f1c041007a178c5e747df87f6) (ReplayFast.packedGroup 6 0x1264215453d82a614f213dc2990d1609ea466d35b08c12326a5b8483245a0ddc1b8920b118e0f5c15348c7a9ba155213ec21304fa0c32211c4230e2651ba137d1d304de1e1a45ec10322f245a48f848b9867e0e4a459c15b225d223e81087132011004e009931285fb004c17e478580261e121c7c013071d0ea600983a88fbb004c3ee430b80260c2a250c013094106f600981bc815b004c0564471802611c2220c0130881075e00981d68893004c224487b80263402438c01319d121b60098cba90c7004c9fb42618026098242dc013199520ee00993009067004caee4811802628aa3fac013181d1fc60098b528fc3004c9a247df8026558a3e8c01316591e8600993f88f3f004ca8d479380264c9a3c8c01314e91e3600995428f0f004c4eb424f8026093a1dfc013077d1dae009891e8e63004c4cd470f80264a1a385c0132b911c0e00994d88d9f004c55946cb8026468a361c013256d1af600992c48d5b004c8a146a38026513a331c0132481196e00993d888e7004c239410b8026042a133c01304cd196600993f08a17004c2854637802649fa317c013264918b600993468c4b004c999461d80264c522f1c0132639174e00993288b7f004c4bc45b98026223a2d7c01322a516b600986368b57004c36745a9a48e1ed22bec6f71a51157600984c30e5a30bc30381431419155e05c822d0fe50a660aa82988aab00840138415116d0f6e1ed87308a870f9c3e8452f98ee15ec62f4529882253a2293d27d06461b04288c7ef05a114361b1924886831adc1a0446b86be11aa284c22d0452282a27ec88b25620bb2242c33f1dd911ae1ab8a0a88c334f4389816a88a70a6c181445182a2054c5f0442d82a610b2226c1512af110a621494bc886f0e14477442388463aec0d181a11d25108e7eb9062880b0d8c01a43cfa5620f3c32f43db9192157a1e7c127274a04a2173c01305cd0f261a983c8878b32e4954438b8a5e54da0f2c9b703c90d06376883a867323344464169821205a218bc3e107890866436876a8027004c10c42c18a962292009c01308a20b02163c25515590b0616382c101e60c5a160c61d06821d0416043178aae0b1a160c3410d9616bc2d4946305a6004c2d585f7062e1af4312875308a60ce4160434187060b1a19cd3bd01061d545be42c787160ce41638339079e0d9459a856d06810f3e0098339192e08840388d97079e326c19f8b80879f0c5c2238cf10ae50c5e18b838b802616fa18bc3170c3a1d0418b80130a4e1af436183fb0fbe32b42028b3500e2378c23e88d307150c5e29383cf07f6004c18b43cf879e149c00985a90b560fec9ed8392879f004c29383fb080a1b2c46e87df0c5a32b4469895306d62cd41b79473199d0d060b28b808673004c31285a90c3a16ac65a431586aa331a080c06100be06fa009c5270026052499585270026052489a86250c3a1a8400985270b5216ac92b907e8027004c08082c7862a0f6c1634101843201a419c810119862e04293852b002618948f5860d0c4a47ac16085ab0b5a149c29595d107ee18b43659389092e010c075834106d60c94675410182020ce659a80138a4e189400991eb05820ce4661852b08464e2219cc5270c4a004c8f582c10a5616ac2d695d108464b649c48cdf1aa633f464f816d1a6e291464083388027004c18a938f0203234c5c040138a4e1c646178527043214d4009856b0b2e166423088328027149c1fd86250c3a4ebc958801310661a848da92e1015e22f400e8909279604021a0c62d0b5e16b40af89768673067c68a42c799f24ec468c817719c909ee1a9854283c7019402f84b8815b000400881bd015a078c13d834106f244720f1c011000202b40de81e304f7222c33a872905ce0b3c93782a1024201bc68341e383c63a0c0c941bd8002004423580ad0cea078c0de829d069256fc046914f118d06f623580ad0cea1ca40de80ef0166194c94b41bd88d602b40f180110002459c33a8729090a09ec2c786fd098649fc4468573087a4c74226808d037a54041e7427b84f602b433a8a0f067209ec056846b2646078c00091670cea02cc039807109ee0ddc0588021003e486ca3883d30b2215cc2e185b110020b1a19cc37501590b1e8478a1e84f702b4235800103c62cd444641e38cea1ca498d8c0f102106f621b897b058e4bd2056c1bd08d6000400880ad0e5a0a741a493232b7e18ac31a90e3181e16642cd913f109902b623581e3015a09ec393872b128615cc36280ef051214a48a7427b815a06f423580ef295a48e4a27945a815b078c056872704f50ae6010940c815b0044284824f0002459c235932303c606f41be8b35015a017c286859b0ae602ac15c833909f91436127837d015a01c4991867922ce158487180b1003e08d41388201239e0a3c4008083273a28c458786d1198e2b32284c01108d64c8c0f181bd0b3216742a490e30cee02cc03980f1109a1424059807326460df40588021046a0f5c2ea82708a13216c4f883d683c7000444681bd83c611ac0008011221e4924396829d011644e40de854b0b3210dc08c941483c711ac04580010022475c741816502c253742a98017054230140dec4dd037a052c0f144fd92fa44fa242c001072511ae000888b03261c2c74144538c4a1874229445180ca018c2024001800216a42d584510bed)))) (q (q (ReplayFast.packedGroup 6 0xe041b883890e521d0c22481651115085e10b837524ca0ddc88b805306e20e240b285970cbd085e029859701060dd41bb9117070a0e24211812700de01dc094801d004644743eb922d0e5223342e080af0cea29548c5405386ee0e0402e81c90236014c2ba858f0b22085a14bc115122d085e9078b29187e315c11680b902a21fca029c24b0236072402e87d7070a0e041bb837506e20e24916821701ee020c02989af0ada322c5948c9118262fca07bc68101ed092e1bb849f296e445a10bc38122ba459c3608371070a0e2410b837526aa19d4394911d0b81046e47a829706ea046c125943b123a499426e424b852e0d8408d837118f61a345bc83750e5219d49aa844904951a362b0811100ba072414a86d924e21fb448b80828497447432a411b852e01743eb838507020ddc1c4811b124a445c1ab8a1c82370d8414b81c900ba0e141c0837706e20e242c78591222e15d41398693029e092c08d868d16ca541c56f424b8e5e0d441aa824b150a155c54346938e5e1a4c609869f022a1a6ca838b148d3f3e146528f988d372d8c1838c2c86c30a5c0e4805d0fae0e141c0837706ea0dc41c4827306c2445c1ab856d143a02b461d9507164915b61e282cf2a6255342c782a1121619ec8bc94dd0f91014e029842286c31a042c888c881ef0a9c07b8512852f01741ab82970ada0dc441683608adb23d4633429780ba07241bb856d0d361a7c14a808311ea1b943688c53052e2c9234fc273090623d461d876916491a6e1ab805c8b8b1bc447d456d8e5e0dc4400805d02b60d8633a838507020ddc1ba83890e52020c1b08f291fc2401c750899b0e26067c809900f0f323e121b0c69b0d79092e1a8835514dd07261b081c90ada01741bb837504e617145d68083146a2bbc549815b0da208b41aa864b10fe1da440391cb174a1f34451824b11d202742b0856329b62e822e2c3610ada1cbc2e246658c5e2b421b0c1c90ada01743eb838506ee0dd41b08bb704e62eb451a8aef0cca0d5454946658ed22e94241869e84b70e1461741c98ada01741c2837706ea096c0e4946b22422edc4068c2f000d072612d856d0e5e1f5c1c2838106ee0dd41c48925039248b488b8bb5146a2bbc0418ba9174a230c2c28ee30e261992492c681119352dc20889530926125c07bc0f707d623220e4d3550391096e2b6872f00ba0ddc1ba858f0b22096c5db8007039220361399283146a2bbc5d294e11675096e3a787d7070a28341bb8591222e163c2b6805d070a0e041ba838904e628d4577808315262e94461867106aa096c7598edf0faa1c4c87b8ee910fe4994652466588be02e41de91171df60f6477a456d870215b48b38375177515b61ba8bb700ba0e041bb8aef177619943a18d1f0ac215b45498299175917161ba81c880bb0dd41b88b95070a0dc402e85c517d21dc6617869f8de61a7a3afc37117d91a7e003871a8bef48b433d8ae28b8b1f5c02e838506c31bcc506405d86e20e2402e836117ce02b4916450986e228e21b0c38507020ddc1b883890dde2bdc1b08a9e84bb108c0414217943a0b3c609405d80ba0dc468e405d87020ddc1b8827304ba1bec5f38217147e285c8b38a3b0a12017210bc37104ba1bec5f386dd070a0e041bb8389042e459c5528afb06c308a42e2421786e2097437d8be706ea085c1c2838106ee0e243a485f71afa09cc5fc836115f517de12e86fd06ee0dd431c812684bb0dc412e922d0ea6186c88f8377070209cc3a08be715f628fc9498bd284bb09743a8837506e21ca42e08e83145244722e0c3810712223432a8449889252b212ec37106ee0e0412e8bed0d3e449ca2f425d87120dc412e8be7037a48b212ec37706e22bdc1ba85c1042e0e041b8838903e21d7c5fc8a3d224e2fc412e85f72b361dc4551918d16a2075481245f78b8217da3b8cbf12b362a8c8c68b5103aa3e9c0cf8ec084bb09cc12e475f8cd607c41c2838106e20e243af88bf10e61dc428489ea8ebf0dd42e08217070a0e041b883890e9209cc1b0c36104bb02d412e43618cd607c42e08273124a0c1c389825d117e21cc3b889eb04520d8481a80530d362a9494e8a8086c3067c7d68fb506c2014c40686890ebd24968188ed1033e3eaa3ebc37112ea0e141c0837706ea0e24492895f17720d5c02f806314321f5c507892c9433017c03189f9141f459c14647d7845a1bbc2e2c1f10cd627ac3eb916d0b8924965dc837704e6283c4928259138d283e1ba895e941b1fec9048966941745ac5c392629413256c3d049f180020292233c6d10ad2119a4f5cd510725275e261876a9233203cb0f88969023128c35186530816177c07488111232163475a48a1800e4a0a19bc357225a08ac45083370ede57fa3edc293045657ba04ad23f012a0332376c6f70c6d1b860f886e122de53fa250c22d0dda07c43ed4419ab820dd41b886fd0906130c33a8729236e566c32885ab15b6106425049b78d9a0b3a297ca690a5e29b213dc56504f514c637b927d0a6226924cdc1a319a5265e4cb8f371ce206a47894997932e39f40cd8f24932f068c0ce8e6e885b295c2168be2931f309c13849798cee124a4b8c513091e19f4ae84953893e0e4a297c52f0b02161c6264951a7ea175a49bc2150605247e32486431815245e3728bd8920b0b9c38d4095812a16b247ec6a10857) (ReplayFast.packedGroup 6 0xd9495545b1812228722d4c0bd111d15b67f6901303063c922b2c5810ab50b7e2b282df2ad20da492b83871855159616f835306e205941b4888b2ad2566c8db89e9016512567f0849520250b7e1b882df2332495c008922d0706459c2ff44fda48a4af437e862e85bf07348db837506a6059400880830e4e13f428482df079e233216fd22d09060b7a284c6650a0a499227ec377245a1c9c32f9323001e034c445837f0e7a118426c83fb159219d45a183310b7d12560d184fc86a7142491741cd839a12541a945098002483a24ac37503a91076295800683ab07340ea835394c61d5c3ac861714c107563a4835314c207544908a3883ab0d4c53081d5039a01a400091b7241e290c508827b14a10d4e1b88a3906ae073447a8377143e1bcc3948a3503aa15d4197829514a6385c4038a51238e163c2c888bf000e296c941867b0bca13142dc8adb07a648620eac1cd045229841a98a3906ae107450f8495146a294c40391c70eae298c45f81d4892b08a453081cd0eae0dd4531441d845229840e6837712710d4e1a9837114c50d4e1148a610eae0732114c1cd00d2020c114875914c50a662b28298845307341b88375236e284451c8a3506ee290c4f38a1e83ab48b452d41cd83a2298c1bb8a1f0a1229740e88a6306ea28d4508849514a6472c4518807238e238414a832f117e296c91685750bb22964309959b14c21b5c70b88e929f229440e683a5192907463a48a5d03a250040ea9175147107460348a5d03a207541b78a3883a329840e885a9143e19bc50881d103aa28e43a4855d14961ba41a9889721ca0db4114871c86a72d3c90b8a2c845328d42ae8a11143e08a41af84cd184a47a4644884b1486029c1a9933f0bd2296420e8a2d0a430d8c14e87d286a7177c52d81f1067e38ea0e8c5c11422125403481d514721cb43a48639113e23843e685b5145a0d8c14e832306de0b343768a1f03a2193411490f514850756508874906a614842b681d50b62296431c8897222a562451a82530c951936129859910221672325c73f24ee28b42cc84c510b518e65308749124615840e68caf04a62044412859c83ab15b4508852114c20d4c0ea8a3528ea472c45185a9124617062f48a588b5307348f48cae83ab15b40ea85b10b52221a2d8c5e90ad916a62b6831305361be4879830324fa094c31241d58ada1484197836b03aa0c642f4918d285e079a0eaca2d065e14841b5856d142229841a9822b0bd229640ea90811abe16a452186d905261d2407489352a7230942b08c188b531d2c4c4456da7fe14868db80690ca21c9c8b08a11148619340538083037228d41a9832f0e9205944168a510aca0a6469a865d0cda199c50f879f148a296c70590dd0002183470a44cd8aea157430644af80520ecc3d1449586b20d7c516959b14c111ee081924488d70504217d4170241108e1fc806f1126004c5a3849508f616b21e4c47d077d09161fc82448743110cab5436188ea488a148c027279909ce1128946823b04743828dc4839304540e4425990ba3a5a0e4c2912669046e2d8833f1f9103de329867710ee196c8a7409d8b522ad202ec6850cfe4502029cfd521660b7484a400f80a6072402e838106ee0dc4007809d01ee48b4139916706c103de9168273023601a41b0409d801e48b402981c900ba0ddc1b880f722ae186c94e809c849704844ce409d84e6027207bc0f7001e014c0e4805d06ee48b4139811b00d24a0c0038a2514ce284c2178a6a823748b40418a5d143e28443708a5a81ef003c9168053039201741c0837706e209cc8b3809d849611ac417400f8fae0e141c4874f001e2834056400f8e9e1d44007805300ba072414a838507020ddc1ba83710e5209cc04e811b144a2934523822d0ce21bc407b825910ea2f0ca478a6703d2175c1f783a107a509665178a470ce21ca4034871b14d6165c1a88a0b098a09640f48adb12a2299a07bc11b144a09cc2cb80f7241e29ac1118a1306aa096453385db1855046e003871b01ef165c9078a88813b014c1c28c2f15120e241b8838100a61d4452e800f0e521d0c8db8e83089212bc698400f81ee0ddc31c8377070a1f5c02e81c900a6046c1c0916704e60a540418a61143e284436883550c960c540078561013a31c4a6d8ae086c31c84125ca1f04b2296a07bc0f7070a1f5c02e81c900a6046c1c48381052a259c253824b015a1ca40749167010629845088ae10da20c52125c6810496164428940f780a61f5c52e83610496164407b436180a629443eb838500ba014c08d845f06c2447c54491b72a5e290c1e48a1086c30ddc02e81c900a61bec0aa8a5b2b06287a08dc4830de628344e1800714b9014e0e4805d0fae0e141bb80530de601a46178a0d13861484003811b224254d42ba8361158e314c8e18805107213346334361852a2b5462e8b3118ea22543788115097a23c208dc06904e632445928c3b02362b1a10bc6290a9247aa08dc3552a0d014e08d805307020dc4394874102ca186c2e0411b82360ddc02e81c900a6085c594827309060d8411682952536201c3ec926d187d0d8614a8b1f186a08b493683610fa9085e029811b042e31ac10b811b00ba07241bb8c5702b60a5437881150af612f43d787ed106e0b842668083097a15ec38894e316510d8687b81512261085e10b868100a6)) (q (ReplayFast.packedGroup 6 0xb3cac9802a8e87054c2ad40c1883212a406087c321de263a356c6ad00ee106232cc09721c5146e26187428a0f165c261852b185e19642ef82e70a3649f4283474390c6181a143c15f050d1cfe1a791fe8e7b05dc82a41918322287239ac10b13751c8633e95e28e231c143f0470786ce309a287c50f16e11bbe315862301d616fa373c28b08311a6e1a6888481331caca4488d9096a13142d58099002b005434d4665802a1992370c015141912be00a84ae8a63005429846db802a231a369c0150fd50f6e00a83da8aab00542aa46bd802a329a2bec0150af91ab600a8d2886cf00541b34697802a29522f8c0150be1186600a86968bdb00542f64325802a0c920bfc01502fd159600a8b608503005414044b9802a3012161c0150585122600a8866890b005442140c3802a030a219c0152831106600a89a486f700544d54337802a264a196c01513210c4e00a898c858300544c3428d802a25f2143c01512ed096600a848883c70054a0d41d5802a25ca0b1c01512dd055600a8898815f00548d8407b802a25b2032c01512c9018e00a896080c300544ae405f802a255a024c015116d00a600a8028808b005403d4043802a186200dc401180500662dc8572802b00540e6401782aa0cda00ac01706e2005200bc01500be0064031801706de0a3200bc01500c2017c0df80af0032010c02280170036147447782c1015d005e00c86ee802b0064024801500d222ea00acbb9002e00540b0806100be06fc0b140498092006416f86e0809302bc0088001002e00540b0804300be0064024806511764a748e8861b0c4212e424884190b39061e20c859882c70dd41bb832c8203034c19f8192815f02bc143801900c2017c0218045037e078c32f91e9114902be0248045015e145c08089a70b0a267a080c05f00ca006425b8049008a02bc28b89a70202267a08dd01f0d224012080c0af0092005c00a8043008a435412c84eb022a3bd405c81a5203605841b6836f123502be05791e900c2017c00b8015008601140b181bf0cbd02be08d801900c2017c0248043008a0194080865f114a12e429b848f11c602ba08dc0190236078c143411b808a010c080865f114a10cc00b801502c200640578bb9083a0dec4fa89a912521ab44d040af80be0114021865f002a02bc189856513c5011e1c18d5c8033018402f81bf002a005c02381630236061c2b084b50032061c2b4840b1315061e0e6811b03aa011c02f8043008a122c2a88a330aca33c400b801502c2017c0248043008a01944ea856b0962267c12c883d033e061c24245658b12267a189c017002a058419f87b4837b198c1b6870682371af400c8045037a046c2b4898b17d623142ce411b808e152c0ea80190d12005c00a8043008a05840e888ff06be046a0eac6bd13c5011e35e89e30626257c02180450626075432f85750032017c0238015037a177c4e38545115243dc3b6928f12ea1b4c057898b2c3223fc4a0835f014e0dbc1b185651c751b4e18981d5008a010c32f86bd17d6516a189c36d039a1b4c1898043008a000432f431380321cbc189836a8da70184445806500be018c95146bd86ea018402f81cd037e2ee400b801506ee0dc40b0832d92ea05441968565938e56344af432d808e010c022832d1efe067c74d439d8cbe0732196c04700860114390418b8cea16b200cc01922ea00641b88db51222017c00a9133008600641b7892d00c2011c02285df06e20db44fc8a0712d21af446a8d0513462fac4ca80a71b8e37bc0cf81bf1c3100660c58069130600640a888d4803300640c58069125a177c4fc866b13060cb450386e711aa281c496898306fa0c4c4a4834f110a0e744058575135a10cc4de418b8032062c4c1892d11aa05446da832d97720dd44fc958312d1062e00b801502c2062a114c76f02a615920c5c22900c2017c0218045037e06f432f401986ee0dcc0c5801912e9062e48a891111ca01a43884019802e00540b0805f22660dcc1bb80610032018c39a8a070da601a4acd8151129e077c196818b014e1b6a39ac73500d2277a39ac06100be06fc0218017002a05841b98045037a1cd432f82288e6b25a44c181b914011c867c98ead034a3f6a388c8eb03722432189c6f906251bbe02f8065097246dc45d46e1939e23d44ef46dba36e266235ec6bd12591b4e030805f00c6019446b46bd93f207c44b446ad8172012402188e68d3f158c4594313808e011418944538cf2263a189c31308a513c643684f08177132c39586f701751a6e084898102c11a4e366831105a11a36a608aa903420664804467f8df630f2279c66b09e519964be85aa89e71bbc0f884f28c97195ca50463b8cea1ab20fdc66f03f518e653f8355167d17060ad84bd052a171439a8d028983145c26184c124390f4680381a71f790ad607380f3095219dc038807309ee0f4415a45b582be333a2d9c6070c19162e1c18fec849718ec36d85b280f301cc03b807904951066309872700d2004412781cd083217042b885610b6a15d4369882b01062b3c63c8759177a2fbc636855b10aa472c44a858a8c2701a416f44198da6184c2cd83770831184e30984751181184e39386130dda18e2309c6c10c2618e6acd80108c27130c393852b0a3617961738c2e806f196c01b45c18e8601a400045b58b6a0a7403480108b6b) (q (ReplayFast.packedGroup 6 0xcc01f8d09007a169c2d285a319de03f43b2807d0082348c0278cb300fe028404f8cd5287a117c1e08d91082612746ca404f807e342467785a50066204c01e85a701fa1d9402094331a4501066778175010a32cc9918cd4807f33bc0278055007e363402585a3257a1394020881d10820e5c6c885031b360f942914041809e015423d8d2301fe00fc6c680330b4e16942d0881500ae366c2818d9100820f743b383ab010a020420d8cd5011232ca02acd43009e01540818d9a80ab013c677803f1b1a012c1f28055102a2104291816d09ca07d2038d41f196500fe0278071248a007401f8d2319de05d40bc8cb32812367a038c03f19de348c0b68d42807f013c677802f015e35e40388d9501c6012c23d9205278e44746a18d831b36139410983e703b6211c42287bb063a46bc0638d91007e356c6b581c3274501c60388d4307e2495c4bf407180e2366c0278103a78e1e6469182191b4101c60578d7907e2088c0388075026a050c6c182131a86037c0258ca1020633541238d91008207dc27383c91b41091e0818cd50446350c1cd92e5082636840488d23043306740e64103815e35e41f8822300e201d409a81431b06084c6a1804f01be012c01d8103025213940fb8d9107364b946d081a3039907de2d285a307c2086209acd43009e01148bc80eb1a4604d466a4075805e33ba038c07500e202bc6bc804f03ee0482111c3f1015e35e4027814112fe03d492281f783ee12146c141f799de00742d185a1044209146ad8d6b05760afc1288255018a33520fad11d1a45076e0258522827306040b681851966348c96a8d9e815f02bc6a18cef030205b40c28cb31a46367c07787ca8207350c0818d23026b066c0e640af81e60504057404f85d60bec6b5804f1b360b5c2d385a31b0608340fb87bf102a04d402b8d8c826b0b5c6c182fb1ad608342d385a303ee1efc677926f0f6e031c3c58d5a818f169c2d082bb03b502be11180ae80af16942d082b280ab16942d083ac809f328402784d710c5013e1758d831b1a015c02782d71942169c2d18055028a012c2d087bf0f7a20543fb8247061a364438485032815013e650820d009d015e08384f9294d01560fb804f9ad60be418085aa8097012c6a1813519dd012e677812d1a1204e46cd804b19421422025c04b1b3604e4677404b809634240968cee80970b5c027804b00aa169c2d285a3018e335402b80fb0206348c6778085026e1d9c6c187bf05de07dc6b5405785ae015c02a85a70b4a168c9ae932109ca36441e188210f8a07dc0fa40c780ae01542d285a301ce031c9ae932109ca36441e188210f8a092c0facd6b05de360c09b8cee818f015c02a812b0b4e16942d1801d1006031c1288cef08be04dc6c182ef1ad607d43e38823078209cc6c8424b8b4e168c0fa81f704a20b5c062801d15a101e61b8837500f205941c5824b09860b7c20182510dfa1ca4007832b0b261d440088637053e0e941c39257257207f48cc925700221ca437e863705420a7c1d3924f0a5a17dc99584f70bfd0e9e261925723320e9c2b983d50a5a2ba426c932b09121036493840c87ab47dc61543a78866377426e43a5851e15d40e680ad07260b9c445888d276e276421b874d19210cae24186fd0806457403c838b0496020c16f880102ca07344159013245a073419583a70afe319c5d68bf317b90e2e12584c30dfa00048ae848306ea455c916861b10ca1b3a195cc3b18722e945f98bcc80f3120c2c784c30dfa1ca41b883750db65534916810b0d9e01e41ea432982a217e2125c483049655342c784cb0dfa48b41b886db06520dd445e43298a3e0e2c1ea424b84961bf4a35859306e251ac3948506849701a40e6824b02a631ac3e18c6684970ca4648841d098631ac0e6928309061e8c5be8c3f104a1df42b9897b23ee21441d28c8311c2092a194c40304a2073437e87290ed2130c20e8c07090630bc903832906562094385857312f647dc21f844b0bf619ec1b880950e06003c1c388ee8f871e8c31e8403083a4a0c5b688cb0f5f0dc45ee47a38ac220923b4c403039a319c6e9848306e230ec5f4857f045a0d5c79c440386ee100a3a6cc671c2e2fa2201c403164a19d48ab874d039a163c2c98b1b161a054c2b3877d10aa472c1ba837115de4a3c57b440388060ddc1b88af68807100c3a6c76905be1d323b4c0690e9b0ddc5944403839a054431e83570e9a15d42c7859306ee2c6c58684030ace44ba3a6d22d0eb6020c24183750e991ad611687e68d67057c00a46ab883a4a0a1dec4e309be13142b9434188da04542c283bd068113f626586fd0e521f8427e44d389a600a2352c4030afe056cafd86b30d4a1aac35a94de8e9715ecafe466789920aac2d54501927a432a22cce691a7e3dda015c45906da00aa22cc06908b100ae0158069124214048ba8741190e0dbc8ba89210cce2edc38e88ad238e22fc592474198ce0fa62c081cc80570fa411191e1005645d40348741295625ea3a0d1e122ea01a495043e9805604641b2836d23c245d40348de10e960e4a015c36523c2520c015836523a24784a4187410c36188c1f4931906e218343b485990f691da68f0917500d21d2e92b91990c010fa61b2836d23a245d4034816306de0d24360937707d21d2c05e84de8e974ddc6f083ef28be0e4a015c29d06ca) (ReplayFast.packedGroup 6 0x2ec408a86f322ba15d40348a53094220149a485df0b8a31ca09ac13517462c2492d8c10826b04d45759553173d04d609a8b0516021b5c2e24135845a128479c85df1819040e379915d04a6164c28340438de619d407086530d4217d42f98565095a010c3fd40e1801e0a140708103041604d41c4828b070a094c034864d01d2032c1c081cd184a0864373814d223a2a2c82a8eed0336404a10cd26515162872105c6e700ee040c1c4828b01c20a241c281390d5e05342f483b9004a04a209ac13505160a240348139041504d61c2850d04a6040c1c4864d01d204d434a844923d21d740b28ab48417149c1de42098cf619fa103c72b102105f6256817c82f30cf40bc41f9a3ae1f7a0fbc749161d018e0318286806f1b0c01b40178ace005a0fac34d0fb5076e013872083b318cc37741c58e5a199a08ec4c30239067e06d869c8333190c26d417d81da07e20bcc3470c3104f62f48c2a826b0a2c1448135027314cc29a8044826b0e24081838102fd040e1458c2f0be6010a070c3190df21b8206fc0df01c103fe50a8bb681fb2eec5b38bbc81bf1cbc06f835b06a22a42070ca9517320d3459f40df8c722cda06ec3530055035e64687571915034691c887a818f304c95f80c382fa2f0205bc4510cd1028621680a113e502be37894488157048409384cf020a1daa051cd330e5a1cac41640a18eae021204fcacd0eae2b2a044c47f0f0e1bbc23940858a7a07645ef408188fa46641df407f81ea4664258407d827a03843bb407580c2542a02bc5bb28c501561788262809f0c7c94f82cc8097101c1db804f0d8a137c1fd804b2a5a128c2f4884b2646015c426913309f60ae2025c3b7009e1b1426f83fb0e52189c025856b0cae4dd420385ff278214d403e80452a5603942cc8492809f0154027807700de195c1db937500ea17fc19285350d5d01d6a9692390d450156027806f00ee012c2b58657076e4dd487d8857120e0154351801f0bfe44cc9e085352a5618348fb842328fa030c55a404f809615ac32b83b726ea43ec03e952b2646013c42b83b1120e0154351801f226603249e0940d0b32123a027c3b70cae4dd403e952b2646012c2b890fb080e077403a804f076e195c9ba807d2a56011405586970e32015a03ec3f9094a011203ac657076e4dd4a9580752332096203ac3b70cae54ac991804b0ae2101c03a804f87de17bc2f5804e80eb0edc32b952b21f607749ba804526ce02ac34b805f00ae1c54038c78d0725015e32b952b2646101c3259309114e212a02ac4070e521a04220404f89221a04647404b8cae0edc9ba840708b646cc4dc80f107f24a8c2ff853509c501060e29462807f141431b40398d1223ca019c0331b1a0104677803900aa350c01f8d9f009632cc1d08056809733bc01f818f1b3d00fe020803900aa350c07a80331b1a0fc4650843f096211bc33b803f00420ee432786c30cb64de201fc041006636341f8803900aa350c21f846f0d1203d4258845f0096366c027803f1a1233bc07e8075007a32842d385a50b46502465980711b220f1c40e88210ece1f940428cd508fa0314130851704a235e460180db014609e2038c04108ea02046d040398b4a169c01f8d0919de03f403a803d0096366c02780390f2a1d9c03e80331b1a01042d1807108be0c5c6c884751b4202049288cb280e316942d3803f1a1233bc07e8075007a1d9c0198d8d00820fc43918cb3031e01fc6cf8cd5087e5142025c0331b1a01c40258cb2810300fc6848cef01fa01d4020803d08be11e466a80d100fe06ac044407180663634020844328b9013e27280410066363401f8d0909d213ac6d083611b2101066778041009e367a020c0411b3600cc26c8d8c809f013c0c28d4280af05e4691404f8082366c0a480710082366c0198d8d009713646cf818f19dd010601f8d09008203f467740418082350c0e680751b2a0f9c01f8d09007a169c2d28057009e348c0258cd501ae076c41f88450eca207c05b807f093a32cc20d956a809736540208d4300ae013c691804b264632cca1e845f00ea00fc684803d01ba0f9c2d385a50a461ddc320883e809f33bc03a804f02f2367a027c3e70066363401f8d09007a012c2d385a5070e360c292883f0eca01f4040804e80af07340208d43007e342427284e900ae368466a81a51a4650946cf8cef031e50cc6594057807e342427480571b4102262d385a50f0502160198d8d00fa01fc027d409196501066ca83e7007e342467780411b4213a40d0804e808300bc0c08cb300820732027c03f1a12220c042879c808300fc684819f009e335441192d90082121c6c840858096503a02bc0331b1a00fc68484e509d64efc6c840418b4a168c27583c2806716942d0803300820acc6cd4041806616942d083ad00ae36541fb80851a86052407a8045040e33bc1ee80411b221efc1b38b270f6e360c0638d5a80ab00fc02a8d08810b33bc02b81391b29015e01985a50b42299202ac199033e06846918cd523da3682027c03f1a1200f40258199033e348c66a849f1af2037c02d82130416083c6c18d6b1ab6070c174826d243500ce0198d43007e3424677818119664c8c66a819f039900ce40b87c50066010601f8d090b460f941f183dd1b3636546c8814901ea09141b38b271ad6360c1048d5a8067205441888131036))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc721808101c6396217cc3e702ee32dc0408e5880b705dc017803d1c86084c389805b113a212408a852285ef05246f281771cb50bc66f4838302ee397a177cce70d222af2174cea703563e3a15cc2b921390b7e2808f69031e397a15fc61b17190af676c86911dcd0ae6721818f1e990ad6679907b057a42aa159ca5f0a5d0a2e8568fbd03563b7a144d20b23f217240398b0a850f52f44f08e6d034210a2142c3450b71062e394818a84230e041088389067108460e68211050e15448eb8389050a038405682fd0c4618ac19b857903f10a1e108828525c64c6c1c480e1015a059401583710ae62564a9c809c84230e2407080ad04220e040b6800f0caa52b442590e32a7105b62b6899702da1cf2108c285276e1952063c4e3050e343406382110666166c2cc8825056a323a108cd111a2616e439480c709c60524995919924ae10cc22a8389050e344468985c306e20594651844f0d22084431b80bd07064412108c1650022006c5c583830185031e27181492656466492b843308aa0a1c6888d1304221d4c1b88383070e18a416784b502ca031a108c4e302924cac8cc92570866115468680e707120a1c14483330b8608442478c69191e209430684e113ca1ac46dd84c928fa4b7c03d421188aa170ca9c90db214e08443488c168513138c0a4932b2332495c21984551a1a039c1c48287144225e425a95390b861ac41088ce31cd624f47bc90cb02ca51f41c683631a76077c5579086850f138c6d78069017909e66f98e5709d6396a139c26d2789098e1db86572342116c1fc930481ef03dca6d4261a6f6091212cc4d52219092e2ed804a848f102c2f8853523e50916a3f85d6847f151c024418983122da20e0c22b03ea1dcc32340df81be0dcc2f4836d00d20dac0e08af715be2c84aaf8a7881bf0dcc2ef80de83ff08fc13e40dfa6ca037a065c0cb0cee16fa0f1c1e301aa50b20f1ced901b6372a0e0c31901c20e4c1b685e9020601a48cc81ff0d9a24fc17a81491a1a4cac0738c1314420704847936d0b862eac27041c181c20c641c981ff127e343407382f502924cac081836d00d2304c510801b24ee05f42b981c129ba3a0c4b88c2519790706034831901c20e4c0ff893f1a1a052499584d901ce0bd4081836d0bd2495c97381e31826088c17b8aa1019e2be416b86890e124dcc66e8d4b041e359c8ad827d07c607020ffc10304a207fc6034223a11a426c12a8ee683ff1be418c80e10726094c92b919906da01a421985df0ba61894609830303fe1ea410cc4d50185070611f8e5482070c8c081926f0646006c12881358a1a0df2081d36506c6006c12885df06fa037e19182530df20a6c4438a09126d010e070840480370dc42ef806906ee17a41ba801b036e0e0c02181cd01be2f9c5f68af708364afcaba8a9f06be029c71d81f11729037e06f81030ad205441ab885f14e22b0c6a0928e8207040c2b48cf4820723b456186d723bd037e5948bbb026a322a021c371008617d45e3801b070e1bcc33a80e10ca6037c350404380360e1c379867501c2040c0214135852a08b410c4043826a073402185df0381086633581f1117e560c99a8873034a3b120e0c1512b06305209ac3750445010e00d83870de619d407080430207194c35085f501bf1fec2b2404386ee2c0a00dc377008604d458181c100860dd41b8801b26aa04d460185df02060734070806904320d2c01a80df15060a542368c2084330734081804300364d5409a8c030bbe08641ba81350447010c5d04219894230520e0c04306ea0ddc00d9355026a300c2ef81030de645742c881cd15fe2e740e084a117fd04d62ef810306ea0ddc00d93550de645742c881cd026a07046148b0d187212845d241c182061bcc8ae801b0b220dc40708069069600d45428351069a2ae209ac37101c201a40e081350c8a16841ff85df02060ddc00d86f30b720a3c10c822d045629e210cc7252382201ca7a88610ce22c8a105c4d1074504d6081837506ee006c9aa81cd0bd204d42ef8bb318a22c842508c7c826b040c2f480e100d20d2c01a8ac306aa0d345c1410386e20ddc57b837500364d5437981cd0b720a3c2ef8be7172a4cd408a8bd48037006c3d7813506e201a400d8bed0de645742ba83750bd2082c10c8b9702061b5c8d28b908433082c200837100d2006c5f68563026a0ddc57b85e90bbe2f9c2d1866b117e21ac3b6890f13f5082e021801b026a0dc40348bed0bd22f2432186d706ea2e3c1bb8af70bbe2f9c2b38835117d006e1b880e100d2006c0e0c34b006a304a09ac37101c20d2c01a80691825006e00d80690086170a00dc37100d204d40e0801b0206313a00dc1c1026a073402186f322ba15d41b8815b04162ac4404876f0a82040c00d420b86e20ddc0348103163107060e680430de645742ba837506ee082c0ad81c1225a10c49348aea841704d4021837506e217a41bb891f02062e9c6258b13052a1b5cad241c18c92100434f413580d20ddc2f483750de645742ba8043039a04d410c86b7052a088c10581c115e5088e10c82950d5201a41bb85e906ea1bcc8ae85750086073409a86490e76469444b8aed222a234210cc1cd00861bcc8ae857506ea17a41bb8b450416247c10c8b1d0dae0c5453b4219968a08b4660959f100a1b5c67d8bae84170dd41bb8069163e) (ReplayFast.packedGroup 6 0xf96015925e87bb00ac54543d580564e721e3c02b0b8d07de01581f6878b00ac4f743c3805627121e0c02b14290efe0158c12876300ac2e1406d805601b21d6c02b19ad0eae0158b8a874f00ac92a43a580562b921d0c02b19210e5e0158c6a871b00ac4ee438b80562eea1b5c02b16f90da60158c8a86cb00ac64c436180562fb21adc02b18ad0d560158c1a86a700ac61f435180562ca21a7c02b18850d360158b30867300ac1b54337805629f2199c02b15950cae0158572864f223439a8192856f1cac2688ada82c31cac08581610a9616c2099c1331f8e04b47b241338266353a15ac2b5056d0c96afa8c26816f00ac21689f30eaa02da051d1d701450c860158c990056161c62b431f85d6050c38542c5884a300a137c3270a6a0a9c28886ae81130224137406380c62232153c2c5127d07e62ce8c2520c1012615385ad03f208d41188048858f0514163431d91f20c3a18bc1450f250c4ea9a85910df60652180c6f503b5091e2b5824681f31d2407c8bbb00362edc27288a11676006c5db84e5000e0ddc1b8863d15de2e5446582fd8ac22fd217dc3130e1d098687d83b104c10be640c8a8e85a71c1431b42c7a4ca1be43d042c38dda1662153c023003a0a9a10dc3ef0baa086ca2a84f7004e173a153c10b009107960f280828533079430b89d084f709ec44b42898ace054c8af853e84f74454a3b41e58eb203e43ad89d10ebe1d6407c89d106ea12040e6875b02a2079491683771916560c52041e58eb203e413d89d100f207340a88725065e1d6c62b837509020454371800700020f14144859118d605940f2870d1f190a263ac80f913a201e41ba8575039a120414a81510eb6315c08a8c3f06ee1ad4520427b8eb203e44e883770eb203e4520875b0eb203e413d8bed13a200440e68375245a05442409583191509ee3ac80f906e22742120c57b0de21c7c2e0873303c908fe073943d186508a614986d5111107d61bb8af683cb0a5425e8b730e9612f4ab841e183463f7a0ebc1d71d62067477141d7833606a482541d1834e06a474a41c1864606f60158c8e8373052c38c940a836313e4388418786324812034c2c50b55013e36189cb0b5900ae015804f038206f407c80690c2e1b7c0c38be90ca257048db8bdd153e2f1c053801102ca20b41f4855b1c2a1dbca2e88af234e4abc57b4187837a03e403486170dbe07441a9882d030e319c5b686510422551439f834f052646dc2b08abf100e4e4c604822b1862244c560842b18c5061e07c81d1009e185c36f83e906e6061caa28ac716f21a6c592418781f20fa430b86df0ac215c40c388a90e3a4abc30781b115bd061e8c290f70e861cfc5ad404f809e00ac07c87490c2e46dc63c404f839a00ac02780f90e9201a40c381b91afe51dc1a9880904522eb20dcc18700562e520c3c02b009e03e43a480690c2e06e45a5830706a620b40c38bdd02ca0fa4804838706fe15b206ed24522d20e4a027c06901ba03e4acd80690e92013a0e0c1c10e4e093c188836901f21d2430b80690c1a20b40b281870b5215b20e0c06906a506f630b875901f3184c07c841b124201a45f78353039a2bc463681bd1926566c328821116fe55cc5668ad9038207d41158299190a201c32e88fc837b184c034835318da24845f780f904f62b320c3c35302ca061a0cac37709061a0420894b70db60a242898195054d060e2c59012829b28ec05c8bd081f3184c8db8c1c80c7222c223884e80ab036c120827680570d94907802a809f21bc6e640378d0a00da021c4270abd00fe006804f007e084461382f90642053201fc00d009e0a7410888dd26be015401f86730d42194c16987ef077900fe02780430bfa0fd414e82d3007e137a02ac04f053a00341088c270692288432785ed0d420cc436591f901f2022c16782d303ba16f402f8d2b0f21013e10883fb00860a740068c27069228849af872d059e0b4c46e814b299a011498493e30b5e075c8de89d726c657b402a8a97282a0dbc8fc81dd0746018ca9c804f20823afc1639036809f2ab4a008cbd03060a1a01fc4c529060792006c36f22ce0dc417d803f001a0a741e2804f23360b3c169831f070e05fc16183490ffe18d40f0823f0bb206f2161c5c925aa152c161421f86420c7c022404f85f60dc48b3800d053a013c9248321070e159410f404fa4ae013a17dc371001a0bf414e8349060212a4256935f06da0bec8bc83170b3615cc26043178e5a0a74006803f05f60bf418080f509520d241b69179015a13042a8801286030bec14e83012656013a180c2fb053a0bf41a4836d22f2003402283f107d6129c28b859b0a96487217ec29d05f60fe418080f5070e0bf402243018c561cb43fa834711150bf611082cc85f70c8428642f9853a0d24a669248807f00fc1939248843f15cc0bf403f883203d4021400d853a44141fb829d059e052c169821f008a03c407a800d0e5a14dc2d7803f13ae459c161c469280108e61438183031a37b211bc635047208dc16142f78cc61b6c332429185224f520bbc43f1a1d016e0e6814100b606940bb42f187ce4a642c2853a80b7050402d81779ba20e0c0bb8df280b7053c0a381a705e20e2402d838319b9016e02d838305ed016e02d8dbd070605dc6e5405b82920e0c02d8ddf199a01a45cd8a8a80b704ac17c805b02ee)) (q (ReplayFast.packedGroup 6 0x71c19c83bf15f2362415c89551ace084c8cb830d009a1fe43bf8789026202a40c78421136102a673c8ddf259e02a2098cf67056a26c2085c0ff013200dc05e8085098a00b474184e129ba250c42d8591058e05240df80ed01ce033c99583f30216176c4f2410b898a138438782a501be0b5c208870907120e1c24893f30cba19f4a4f8383039a1e2c1df817712aa359c0858223078a1ee2085c69118a6324c5f481b3158d03fe01b80bd010a1c3c262802d1286216c2c88099058e05240df80ed01ce033c995890321c6136406f82d70e120e241c3838305ea337455083bf15fa352c6bd8d670d22465c13e8c1707c656a201bc085098a00b42c88411013202f44a182c70e1205240df80ed01ce495c9958389070e03fc1c1837d04a24fcc22982bf006e20ec085890309b204c415782db03be05dca4d8d7b26e61a44953413199ba0fac6a58d7b1ace084c1878a4f17f5042ea6e801525d103fe042802d0b22104404c8149037e4cac073837d21de4fca042c099017a00b44a182c7029206fc0769257070e16640b2838300360dd4003837719ba02145db80ff0876072c1d582190ba503fe1f280c79f0a0b747fa4099805a508c05e802d12860db40a481bf06de039c07680990b221314063867701fe057c2a585d322aa131c00a40ff920603fc24340c7898a00b420880bd12860db40a481bf06de039c0768099265612444f2854b01fe031c2e940ff870e1434032c68907060192063d199017a05240df80e701da00b41b6836f01324cac208849107ae009c4f2856b077616441c3850d0712121c2f48057018e3b241c18ac516ee30546a48c7c818f07341478c59165632345de811509e5026637a81db038a0dc42cc84110b720aa42da8028805b02f40a481bf01da039c995802d06e20264063860d01fe1bd433e81c50926258c203832b0d6103fe0a4932b037e039c247919915762794440832a818f039c2478c69081e0dbc1b683870a1a25c401383010736526c8aa4099839a026426a80c6813300b405e8149037e039c04c932b01da0dc461280ff27ea042c1a2872d0ba5042e35884d90656249c206810b02270e0c1a4410b855210da07fc099017a00b41b88c250e5a0b1c1b68149037e03b4995838922f61ac4195840902fa129c07f8c53022a37fc78881751f210266016872d029246642628099082a52242aa84d904160f641a292f08133131405e802d0e5a174c3598154805b02f40a481bf01ce4cac1c4838702261ea4655816523ae53744b884c523d24fd4016801b000e0ddc1ba85d3176e0e0c90d8209051e0f942158055921235ba016c149037e039c995811329ba05944b88c25022632ac0a481bf01ce5374995816512e24fd48f484c523ae1ea405e870901da033c1c3821705d200b40e687150ba60e0c1be810b01320ab412883c307820f1c34884d9055e092416289311cce04dc02a402d85d207344f68387005a37a46ff8e671cc6394c017812d07be084c64e91f4805b27b43848387005a0e0c177813105be06347af8f751ee20f7c0cf42df85be430485690c509b20f7c10982c522b50bbe788818d1f9504c6098812d1ebd0ba61c48f551c9206341c1909e842f044ca6e8149037e039c995816512e24fd426291d7017a1c3c1c1821684930924857421781be216c1c4837305ea0efc65e83c508c5044e05e8149037e03b49958389070e044c39588d90aaa029464491e9058e136410b841714420bec1748c2505dd0ba61748bb7039a0e0c16286bd0755044e05e8149037e03b492b932b07120e1c25381130e5248b400d837506ee44841638203010a2edc2188ff920120b747c841138712052499581bf01da129c05e870901ce033c1c3860d0d62339c55e88cf1bb6253426c832b00760b1c5028d8f010a073462990171f22044c1f18115232d129e003860d05dd0ba62c182e8818f135c0634463997a3bb486290c108c62c42079c0f501e512967458fad04aa3eda162cfcb218a42ec72f81150589128606c91ed00cd12762f481e6856705d47a3417784861002032c38906e206f41c38177185e01941ee82b31a9501960328903099a1ac20bbc16306e2495c8cc83871f8625fc237849d02f20d240bb919e893b0ebc35781bc85670cbc6bd8691039a0acc28e8d5c890f14740e644858e5a1cac12991d7016e349a079c0f301ce36da240c6352b2d11fe182871a88fb165c15b8244846b0dd445e954c846308c411a8402832b16440ca447391ee32943a3446d81ce1462228c1cd18fe2c9461d8c6708a22fa2174ca6d18be1614622405780ae1a820e8ca8d03a20ba2234c6db281a14a2228c6430d49113e0b281511fc111268f48c0288870a8414f828d07361222220c563160e2f1c3528c00886f1b3415585b700510d06150810c83e307c4335834088671d042198483192510ce0e68c670afe30ea218c75d000e51ac21640a38762028a216cc670aee314a215cc3b190e2c942368c5288531c4c72d44278cea003c350414b87f6052c0224425878e30ea209cb7f0eaa0daa202d3610655100e39584d30cc9035e11a809a805700ac06b4019805600621dec02b0779027e015809e814300ac05040ff805603fa200c02b18450ffe0158aac81fb00ac07e43f780562cca16dc02b05b50fd60158a3087e300ac5a443eb805620021f4c02b2a9d) (q (ReplayFast.packedGroup 6 0x13e005804e803f4aec00f800b98ce13140e6800b065e297c04c804b05ae0dc402990e30ab214740a483cf1569014e005833f00e21bd4633800b02be012c16b8099039a447402a832f14be0dbc00780b9005a466492b838726d61abc5fa82031d6a50242b5851d052211bc11e8053091e1f0205cc00f00e21b0463384c50e5621b445c800a80e3319c142800a80ab485c005cbe9039a0154633837713661d2438480c90ec222d404c8c670de6314c116804b052a0b5c2dc8c3b139a27242158071039619c405c867b048a1fcc12f839502ae05640f6800a819301541bb8b2480ab063c649804b052a319c04c83a10dd6314c0e681150b0e0d5c947815127261a9c17188092396274c02a842504120c140f487ab116206dc34281b50a8a003c05a8c87072609c437a833904620f342eb40998132319a04dd233038230ba04cc04b013601e41d092330132121c412409b8096026c29586f7019249f41d540c9819201e464940c9813614ac37b85b9051e01e404c858d0aea132c1d080c9115622a46b2819918fe176c4148c868193448c3368424813701e4027409980f20e8491982d7013243f445e8606813301e41d0923300f747a4092404b80962edc1ba807a811b336c1d0407b976e49dc0de404b8096319a03ac3a10c86316c00b8c7e80e3161461d404b976e314c1ba872b098a012c5bc81cd1926161c374804f0e1e0a8c5f48d2506e62c92027c01f1925012e42d862d0379011e0078392808b003c01a402586e226cc37982350996163c1e5922d0a3e1b6c1f6401fa3ca0e8200bc20b002e0114012840b085a18a431890fb0442077c00f8857076e195c02384e307f6012ca02947d0b2e1fa2025c1df08aa276ca3e80d2808f10b401185e3074e013c2cb80471569009601290fb0442005c0ef8023003e011410583b70cae098c2b5842d28fa165c02585ef00e24c8ca02913300de048c1ce407188ae276c55a404b8cae192c06483f916790096022820b002e176c01240458496101c00b90fb0442012c33e804480bf1aec38d404583f61f72012c1bd0df619ec1304017804a01142b5807b0742017c038843d264601d4025867d092615d400b4075804a01142b5820b074210b400bcc6717d2005c5634071a1f607741db86570fe201d430f82a1099218bc086405f808a15ac03d8025041643ec32b843507f2111c046842d13b6017c03880990e06222c55a82c90b2a21c494140998e52026467f8cc503023552038c3f9008a023425b80eb13b64dfc105856b088e10d4012807b21f6189c04d84d5037201c204dc62b21f6077434b81650135017e1fc8045011a276c5a3820b088e43ec0ee82210cae17fc9f691f70d2e1b140ed86c300be222a046c04507f212642b5802504160edc87d86570496012c33e808d09be4be40dc8139059227fc0de4139859e0e3c031408d809619f41258045093215ac03d80250cae1b14381805f136e0d9c031405f800248b40de4045a1f6077411083b70cae21e427186c50992017c1fd80612342116c078808d0272011459c9149168d01ee1db86bf0d820e8469583fb0e2a020c4ff957c804b43ec0ee820b076e195c39680250bb6092c97f807b0de61c549668061046e16b41b7868680f7009412590fb03ba0714331806100f60b2c12c826280f743ec0ee80250bb6082c12592ff038a12241db8663048e058c0458075136e0d9c216859701390096396820b0cae06ec2ee80250ba20e7c2e6866303aa16b2012c20b076e0d8c03d8025003a4b340dc84b880f7195c87d83b70416077491081bb06c60a743968061046e122403d85ad069219ec2e5808b0cc601d4297859f136e0d9c3da41bb853a43ec0ee8221076e17fc59c83f907de4b3403a82370912022c0dd420b841601e40de420b876e4f020fdc7290379076e33d81bc80ab44043d687a70c225212007c211070a0e04007805503b604d6937813483b7003c0de805507020a0c13f81391735071e1b281f70105063e0428bee81c30d940fd835a80ab0384007805481c3082c12d83dd01c207340078381070a0e2420082171116358c56982ed03b6063c0e38373024d076e54e81db03360aec78d421784160f740e68381071211cc56986548417096c1ee81cd001e0e041c4849f0416287417285988417096c88e93d1180d08261e28b2483b73b1c0cd8ff0838f03841c2818f28c20dcc01191f10251067e14e82cc831f08744804177a5b60d6a0b7c35b06a607c41b4415586da02120a6d22d22ba17fa0a4c383065904c6991888a8217111404440ff9aaa34e40b78cc4819f4d941639278815330bc4a14099848e092c2ca408599ee0d8202ac211037900de2c480830eaa0d4a016c02d006e16741b880bd005a00dc2ce837506ee250c2cb84c5070e174c0e5801b000e2edc1638575029206fc073925726560e240db80550706026404282471855026631f8099029a088c1ab81cd01720d3a04ccaf7162e0d34512811506ae3f12042c9090bf20544592916310121eac8959525035d015605e802d006e167400d837506ee001c37989430b2e13141c385d303962edc1638149037e03b4073932b0712059c1d582b7002a438c1c1805519ba031c1948d7a806f02f40168943058e1c240a481bf01da039c0678389070e026404284c5006e0b5c37c885b01fe3a0c085841b048e) (ReplayFast.packedGroup 6 0x11f2027c0f700f2001c5ea801f17ba073400881e5033248b437f8be703ea2e540f881951799001e07b8079009e0efc0e68151024a001c0a98011033248b437f819506ee003c19c81cd20261ea488e91f9040a3f2c7768cbd1186045458a415381ee006c003c125039a054407b8079009e0efc00381e50de654d40a98b6b16ca0dd41bb8b3b0aae2b7a0a9c63d0db21cfc8e588a305fa1cea092c1cd02a203dc03c804f077e007c0b28b6d18920a4c1ba8bad251e20140928d6500361bcc20e847f179504960088083060e404c1bf900881ef013c1df801f039a049407b8bdd105631b48ff875723962d9c458854502ce319207bc01f077e013c092815317de063c5b380f7178e586444b90e50a8a059c5f340f782a6063c07b4153803e0efc027812502a608a40f491cb1146586407b8c1c83d307a40e640f78e5647a42b58011104a03da114c3bf009e007c0928153045109ee19c8046845318f436c81cd098a51dc40291cb1146586439d8c1d0ac2488464282f91599054e0e681510db21d5c5b391ff2396228c45896190a8a054c37580df02ce2ed20a9c54516ce1d5c395871d0c061cec2b0882502a647a407bc0f70b39054e0b38c14824b07345a58b6d16fe0a145b380df16764a3c375829523964e4c4518b6503f6081c5ba87cf16b5013e2ba801f039a013c2b08569024a054c8f484b5180610442c28bfc82a715842ba81cd0762312430685850e520eb407b912103c9049602785690ac215d41df801f00f20a240a98125076231b4a9c8757058d049687f812482a72db460c8b5a809f15d41df81cd009e01e4144815304522dfc2c48b64845354e42ba8125839a47a40928b670451054e03c801f02a631b43ab8b67001e07ec0dc879a82a701e41df81cd0e56054c13d8b7e82a71cac3ab815316cd0a2603c8575003e07345ee8bef031e1cac2c48b67179a054e07481fb0f35013e2ba801f039a013c5ee8bd50b0e16145f78bcd245a0652027c575077e007c0e6804f0b0e054c6368b7f184a1cac13dc6d9051218f413d873a851307340748229983a586444b911503d323447d08b2b06e62ef20a9c1cd0b0a15d41df801f245a054c5b6819516c9054e0a8873f0db215d4916871f100e20148e591c71aca228c39d86030c0a18f40f4819901061b7437f8229052e13b4a7b8bb4809f15d40e68c4916d6013c8e588a32c321122027c15123fd007e0e6801f0e5201e41df804f0aea15fc2bd8c2916d62f5436c912103ca03a43d98c032396228c15b404f877e007c03c853902ca07340a9804f0022015619c9012809f159c0e6801b0c7a01545a58bd50db20a2200fc1cd0532013c2c087570eaa159c0a980831696037c5ca801f12310a6616482990592063c1658b7e85932fbc1648b7e859707341fb856702a614e439f805523961834451961912464f0460e83b719090b260e683f70ace054c29c873f00aa472ca9c88a32c323074163c00f03710b16125859a8577125c2e4848c8573132cabb9358856f192443e400b897e002a15ac49d00150ab6242800a81e703cc005418f8d12063a02bc05700150a96213800a85470c94005421b8436002a14ecb5d00150a46383800a801b0034005428f8c76002a0c5c18b001500fe01f800a8087010c00540f781ee002a065c0cb0015037e06f800a8037006c005413d827a002a050c6890141040e081800a850b1a2420042838d5a002a060c0c10015081e103800a85030ff4005427f895e002a13ec5310015098eaf6800a84c31a243a240138026002a002c0050015097e1d4800a84b70c2c005411f823e002a12cd5b10015094e3448308815b02b4005424b88e2002a124cdb70015091e613800a848b1a244ed42419096002a0bec17d00150346068800a846f1a2422e42359066002a118ca21001508b61f8800a844b1a241f442238502002a110ca050015014e029800a843b1a2423742198d12276210bd56f001508463449382841724ec00542098832002a0fdc5e9001507b68d3800a81d303a400541e9a8d6002a0edc6a30015075634482f283834c4400541bd8662002a0ddc959001506e643b800a836b094c0054199a2ba002a0b4c5d90015059e2ef800a82bf1a64005415b8cf2002a0acc6770015055e33a800a82ab19cc005414b8ca6002a09cc64f001504362fa800a81d717cc00540cd895a002a064c4a3001502e63448600813712ac00540998d42002a025cfbb200a069476e4017824e04a403788028017012c1b88017039a002c0258375176e0e841208be8811b0e1c016871a802f314c0258729039a002c29c83a109060ddc00b808d1a3a0dd42958c2f25161bb41c3837f063e05a40b380cd075611ca046c3a1011a1ce40258377090607340058c3b0d4a2c9200bc04b06ee120c0e6800b0a720e8439b8441002e1142046c1cd001614e421983a100ab056c02a408584262fea03ac4c906810016007800480e308940a54055a25a0cd4305856e80a7194c3e8404b9926073400583a10096013e0a985670b024a22025c155039a2edc00585810e920e842b3815319da587c44b801f101e2de4042809b06de314c4a28208803f16043018609104d002e0e6804f00960264633800b21c6314c8f48575029e15ac6388c3b06e22fa41bb85571649002e00f808d00ea0e8400580830da2012c0e6844d17d1)))) (q (q (ReplayFast.packedGroup 6 0x1c0427e873126c601dc011820109020df2014c149000e104420b91990712038c2aa83d3005201ec95e4029851a18a431a8075070e0e0c0148231059a070c0ee8236812b02540168042812b038c04a8007065a07cc0078230812b010c1c183870d79010e07184110e560254070807b00860514093803d000d03860e6865f264609940708891137d025607184110c52188439581cd01da197c1328d9301c202544df807303ca1a0c3488701156e07e2076c40b0c52188439580ed0f3e222a076c0770086001c966840b0a4e038c1c081e50461038e2088d9901c5010e395807700f60414208840b039a010c37692bd06e20f3c6128ab4808710440a481e5008503961b6800680f701dc083872b10c501de20b8555005201ec07680070e62048ca53807702860392076c36d00f710448b4812902422b44922806f00f633c457a40e58816105c14682d113820ef2071c40b16be0734995865f0e56102c5af932b0c4218d43148785156a034c2a680e3024e30941bc862d000d038e205872b16be038c28d870a81c7188431a86290e561e142058b5f2656222c071808306fe1182071c40b16be1caca88862528164f8c28283db0a1103866cc823080870cb41b7836d001e0dfc39581cd01c2197c26280a50a12010c26f823100de1c8c3858af481c3003c8e982310149036e00788b880bf15d4886860d184a576c20881cd064232ac1c4805f01b60db41b781770b0e2b345de894b06be04541c18fb681b7001c93c837d0c1a44340618c250aea466420895db00be001c94684690ad6087202fc05f221a03cc074815902ce137c2938eb5000e098c15d82330c39031e00d88a1006d030e2ba860d2b4e309203cc1e5048d01c60a087b0809f07342ba816b2646075c0f08e9e809b0644245403d8362142201bc371000d00c65668b67066500be8f48ad88017002c1ae8359066d002e537835f0749001e018804f005e0134008800b02ca073401e80f7000e020ca3b8351239622c4038837d06ca038433786df023a1c740df80f3006d01c61a881cd06ea01e4189922d02de0e2a017c0710e12002c3d4803124ae013c0ef9433077e09441c18389070e00f40178421048622d406d8a0311b501c61b98377000e071a027c031009e00b41c38055985e0792027c031070e07944e1804f03ca301c1be404f80620e1c0f2910d001607341bb837308f60f04142818f28ee472c458800706ca19848918575296a0c82018c3390016059401882b100160ce401880471376042402a8010807b001c1b54031801e002c19c8047299a013c3d491d7039a0efc6ba8c55143a00c499181930f6a4c5c01e81a11c3e3cbc8148b8901b604b4107917100b6413c1f383e320a21364826405b82be0222027c00b0672011c0f28319009e01560b291d710da1c5c2a78326809f47f4005403b812247e40de80c4805f001c3b1400b8016016c0278055007601c419c802e80e3111c195403b801609ec005805b009e01540e6807101ee001c416839706fe002c02d804f077e073401d900d089e1254807857b0afe106c03e4071a82201c407282eb0cbd016e2ba8339007501560058339111500ee00583bf039a00ec7f0815101ed00ee00583bf039a222c01d932302da0bb40cd80111a4e011c18c85e526b500ee00583bf039a4c8c239402f911a002e1c483bf0706030c1c381cd001600ec0d481ab200e3ff47c2821301aa050478d932b005e04dc80684650d2236b429d900b07ce403c02d89b480170efc1c180c300aa002c1c381cd1dbe3b647508213034e3a2c0a08e79265600bc09b81751b4a0af47738dcb049203b410494c91a1a3b94774821b0e26360417840c3801606dc1df818300aa002c1df81cd07063bb40d28fcb0282507c6ae405580aa039c6868387077e4c8c1c1879680ab01540738d0d00160e1c1df81cd2646059c104810d028211b41c18d871aba0f440288273034e13a4a7680c7175101560738d0d00160e1c1df81e5221a030c02a838701ce34340f2910d0016038c95c823f0d0654e2071c38701ce34340f2910d0016576c89091990da61832061c0c32bb6448405040c3a57208fc34180a081030ec40e8405b870e30bc016400b870e00440058383009a1dc41df804d071207341be818f02a23ff4348900d1f86301a026c0df00360df2005c3830022466492b8387077e0734005804d04c23f0c4bf837706e637240c783c102ee054408a8f84809b002c1bb8389077e07340c781511ffa1a448064027871207340168d0d09fe039c259869111bd002e008837724ae0e241df80df055a01340b3800b005a13d468685d301ce045c15f400b80220e241c3804d02be059c1df814b257e188c0fd925703ce037c38480270016039c6588133006235ec6c38d4b01c60f9c5018007071a1de2013c2512332495c1c481cd04da08040f1802700460ee492281d31b1212cc46f8a031b0a04cc8fa404d802207ec92b8377077e0ab40f3838702b609448cc8389039a07b40408fc326561fd44bf84b30256030c0f18d87188233746c48a03084604fc8fa8269009a031c16e82b300b503e678b8e6f04aa3c5207bc00706c1013e871833902620efc0e6816d19a6067424a401fa866077c11e400781ee01e400f800717ba013c3799535179a2f540e6837506ee03e457b81f117ce19ec91685b90396) (ReplayFast.packedGroup 6 0xdbc1b691130292575c23d8359051632f425282dd03563b4a028d25728fa077a00fc00b070e1434008400b803e005c1c38c2f242e0e0c00f805f06da0dbc3ff921b0e120e1c0078371005a4af42ce893f0226466caeb8d7500d2091ca02932b08ea014454c84b302f6063407c800a80a304ac66e8aa11b520f7457c80511b0e078c9b9807125320f847b08e5702ea402a038c279022a07fa034c05f242e00b41b6837100e20dbc0344071870e24fc03a405f870e0dc46178598803f0d1439686ed00ee14841b7836d00e2495c0fe936b08f61c241c18387001e0dc4016805f00f2007ca19845919920f7414581e3213e32f44c2827680f300b41a283710e5a01846374077a4ae01c41c1838706de0dc409a81de80e30dbc1b68345070601c40e792572906080c03ac6f50b7101c61c1948324ae0e0c1b7838706e204d41a2836d056a495c3c780bb0bb601a601583c1050a05dc0e483c480cb4edc8fc810103721c5c00c40638826020a030c54b0585005619f94dd000e00541bf82d080ab03040758222809f059400b40499bda27540d081a31b7d010e1c88290806f0bdc0034029839a0ddc00780290e9e47a437e83710de61bfc3608157000e0c4c00b91f9223a1ea401b804306fe01245af93ed04b9012602b82d0808700a43608371000e1d3c00b80370dfe1bf488e8377062647e40e683eb143900de1c18387059d00a639484c5005216ac09c8157006e001c1bd829f031605a4021866504760ecc02483a30b1e164497f4043805204e4262872902ae07ec01b800706f6062c91085ab012e577c16080ad00fe001201bc4c50b5604e433181c505520d0c13f84170b5900a601b84c506f600a402185e10abe137c01680c70159010e01484c509c2152c0cc40298e5213141bd802927f6157c26c804300d20e1c056888b050603bc01a4043898a157c4e189f1015a0b5492b878e8053131439485ab0052198ca6e934a807b084c18e402988861964147401780aa005c0308043009e18bc01e802900c60194a1880710f4218344ad80b7111e020a038c32b000e130c4bd8637049e101421c844301ae0df2032c02900aa0cac027803d002e001c038806126462ad43069539098625ec31b85150896110c049826680c7013c01e8017000e4a0c0f2819880ab010c01e807100521fa426e924f123a0dd4306404f807a4bf402a86bf007a005c003807100860184014832b080a34ac69e8ab5076a10fc031806f0286013c666857d0ef5015600b807100c200a4991888b01a60cac085838100d6019201ec017000e010c030801d828a142401e82ff0f41005e038804300520dc400b860d06da049c094806f003a44cc55a401786da130c1b880710086018401480750a12005ca9c84051569005e00b802900ea0184195838100e20154991810b00d603a202ac1bb06fe015203ac37100e200a441287e901a654e40f28240802f0dc41b7836d00ea01c40218029039a183400b816c80eb0db4021806100ea45a40a181050aba01dc887803d02325054966407782c613c203ac04700e3010c0309257071246640a0897f00e20e0c1b68127024204143768079069101c6021814100c201c435f84c30f4101c6021806110c6010c0038387070611aa031c0630c1a54e401e8711091e493c26f81210a160cac00e844280c718b4055406180521b14038804b039a25ac394802900c24b6403b406180e21cb4014847900c220b469c406180e2126439486c50d7600a4306851500c203240f9806280e31ca431886270e5a010c014882d1a7234b4306953909ca117c670848d0a0634bc0388d1b00fa106c030c32b0145012e7e184df00f61372021c04b0086001c014806100ea4cac7e18147059e467c687807b887e0caa03ac06100ea010c003804b070e0b3c16a807b005a181c0f2407b97360754687407580c2012c8cc92570086001c1c39295059e04f461586c1029a04e40f6837c80c30e0c025c0430052073432f804b001e018403a81e50c0e031c30680a102e6042c08d40758e5201840e6865f00524c8c0f285b301fd018600781cd0052012c32f80430296018403a9323037201dea9c80fe80eb073432f932300cb052c0448061001e08840f68099076a0edc1be80cb02aa037ca8c40618e520224152404b86560192021c1cd0086181c025865f26460184098837f1a8e1a32030c72d0096010c030872d039a012c32f932300860dbc01491d303b211e4495834903e603a4116806587621dd2030c1cd0cbe4c8c06981cd0cbe4c8c0078029065613640988853124e07cc12f404b8086181c2618029039a495c8cc838707061ffc02580651a1a3564286806106560202030c90700c202e40be406580860e0c8748349098637540bc404b8706466492b836f01ce343406280652915010e0e68043009604c432f404b86e2010c0078075005218340e69257233200b41c38077009601ec07a800f00ca24cc1a48691048d01ee00783872332495c3ff8371005214340ef8065069205e491c823d0062137435783af065501961c3850d001e24fc8cf8d0f0656101421f83b70896019414e4077a4ae0dbc3ff837101ce4c8c062850d0126077c1a4823d127e00c203ac163008700a41b8860d039a0e0c32f9323156900a60528043012a104420b85550e56495c1c491992aa20524003828d0052)) (q (ReplayFast.packedGroup 6 0x30bc12d8167036a007c1c180d30032131400786c902d6084c00e836f0676004c3cc813b02be0082009c00506760dbc00f838301a600041bf800302ce005c004801b036a00642a484c5001e1b240b58213025e004c010c01f01a61584002800104ae000c0da800f0e12007461b80d90ba655d469e854314e5007e0008017000606d400f80b301a2438c08f401f800a0dfc00180010036005c0048c2f003e052c12d401f8002000c002837f185e01cc07881670036003c00b9323016200841eb82810b3900060028001002d002e0228030800b007c44580170012002c93d8003003a003c1c382cf05aa1b1c14f800500460df40ad805700fe495c125813918550016001801b0009007e00b8009001649ec001801f257e50140a5808f0316008e001801d06fa085c11a859a803f005c0058003008a02b2005c009003a001c0e683490556002c9918033001e03741ee847280170734003800b1115002600186330c56008c004801f11150026004833d000d002631586330006007c157802300121c243198003003a003c9b28103064607ec12386c902d6010416886c1054e0c5c097803d00ce09ac0ec4023801200941c18022804b00cc00340238006495c021813c8013000c0078017000200440048246803f1fd415140198006166c0ed832a801b006c0564009801a00c2001c1e5000600641b886f30bce007a001c019063600240018903002d002600c83830006005c0e68019003a0e0400480230e560094034809f166a1b2413a83c507f20dbc1e48007031e27dc9b28151083e00d47bd402380320e0400180170656008c0f993c10986101421f806a8047031c2cc400980320e040018017003a1e64497800900d6008c6ab832a804700641c08003001201ac00e872b0e1600e400480190702000c035843f15fa111436480170e560b9c0b58213003a1e6409d80250a1e0f041fc83c90d161a3c0888575039a0d2c38485e5120a1c2c09486f50846008c07d802b15ce0844113833d0b4629cc5a0949b031e0b640f782af02a24e9c68b830f1aee021c1cc86148013000c00b801d125e1e64202872b0ad60074059806f0e15000e0a7801906961c2400e838107060dfc19f8007055e07349b280c7223a491c1be812f04a2009c1b2863d18b22b345f78bbd0de2470c1158295022a201c4028809239602bc3e68d650f4a1eac45182e1041a0c3c3fb87f90ffa311c3c487e3000600a43f980b500120a1c781808511a627f402c8188801306140c08923001100a62628acd0aea030c2b0802f1246065c004c0090499000e78081ad035e3e5408780d50b0a000c05f402780320cfc0039365039a19843ab835b06c206cc199401fa4fa001a00cc1cd004e007c26280190e56011c1918007068a21b200cc88b111a007c00c84c5043235b40078170803f073400f802780160e1c00382cf0d8230bc046401f803e0dc40138345242e1cb437685990c1a00a404e88690ba6101200fc00702ca1aac01340198032007c0e6801d008a001c3968371004e0d1401686ed0c1a447404e9323143900a60038193264600a2016c02700c220942cc4027802e22344458d690b31007e0e680190016001c0b2801717363f0c0134019803a073400c801f005a222c991806308e500b6016801f00320734012801d0a96447450e9323262e00d61e0811502ed00b600f8019004a00740bf800f006a5044023401f80320734005802d00bd00660e6801d0032002c8cc8387000e0b3c2358825003e005c87e8245004e24fa00fc54b0c0d0066412803b09961bdc0e680250e561c2400e854b0572012c6208019000e1ea4a6e8037055e441419182a1012e02441be800f02c210bc44d801f00ce2dec09582131ae60c3c9d187fd04e236048d7805d08ee362a00cc3450ad60062025c1cd0e5600740459323006e28740ae800f01b900ee012888d21fa222c129884f0ad608943ab849a804b00940634029839a0404513804d050d00760729295070600741b68007062200a40e6836d000e005c0b287a929ba475c37c885b019e100c2a78091011607aa019c00b03990076000836d06321be400380a9053649f400e83730b560c0c34982150bb643ca018c03b000a0df403881cd01fa0794003808307ea0f540fb86e50e3e0d5c94786d1052a00cc8e586b9114612ec025804f18f2033404d821f0062011c18a8fc30f01013e0369280809700ec00280fd01060f540e683f5251e472c45181e500a200c42338c78805300ec0388046800b001c0f28049015a00041c3925700520b3c61586cd00960012024c029009d00ee1ba800706220a6c01d8001059d00ee041801702ca47a401883eb0076029c56c8b6706a900ee00b80070536475c169816523d24c64188803b008e392c05e84288077005c00381e50536475c169816523d24c6426294dd039a003c1b9886307060124905803b2b9a4c240e092cc80e307940008017248e00a401880fd01060fd41ea91e903ee1b4463c806d256501a60e688ef264601aa031c129024e36ac445405f9736001a028c14b03d9007e0e695cd13764f1c11c81608017007c00b800b28660dbc9b5836d08f60e0c1c38051033e007c007837100c600c411e84ef06b24b3c0d58a9b0515014600f801706de0db499f800b06e200c407e83ff07060e1c09a806300a2007c1c18387001e) (q (ReplayFast.packedGroup 3 0x141be8251000609640048007055e07341bf812f001e51bc117806700621c2401e400f803a0014001837d02b6096400087a923ae024400a805b00ad002600e800122f201bc88e8005000e000c13e8030800b000c000833f007e073400e80050022036c1b795b9240a482c0044005800a000c000833f007e0d1c1a291d7039a036c007818700120184080931900a6047c2a9886c80130f7450e4005800600041a2849f01b60dbc0324001800600040da801b001e005c0048005029606e4162856b10b1001600180010036005c002801d06fe30bc2ce81590026001c1be826f00a9004e00180010036005c004800506fe) (ReplayFast.packedGroup 2 0x2000c1b88004800700cc000c003000e0004006804880030004003c0070062000c1054001800600240568709000200147418007055e059400e82590646040c9b2911d0b3a04bc103931909422d5401e8b56801300040028003003a0df4004808b226603c4028931880130014003800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34560 : (runProg 6 (evenMask 217) (s34560,get4 s34560 0) p34560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h14 h48 h64 h74 h78 h79 h86 h95 h96 h106 h112 h116 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34560 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7337,(R u1 Z8 1)⟩,⟨Z967,Z4724,Z967,Z967⟩,⟨(R u53 Z1879 53),Z5659,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2718 116),Z6764,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R u1 Z180 1),Z3823,Z7528,(R u1 Z180 1)⟩,⟨Z1215,(R Z5074 u86 86),Z1215,Z1215⟩,⟨Z2014,(R (R Z5840 u48 48) u112 112),Z2014,Z2014⟩,⟨(R u117 Z2846 117),Z6902,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4165 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,Z5250,Z1387,Z1387⟩,⟨Z2223,Z6170,Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R Z7038 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4414,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5404,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2417,Z6484,Z2417,Z2417⟩,⟨Z3382,Z7176,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7389,(R u65 Z30 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4931 u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1933,Z5700,Z1933,Z1933⟩,⟨(R u117 Z2740 117),Z6785,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z237 14),Z3878,Z7667,(R u14 Z237 14)⟩,⟨(R u121 Z1271 121),(R Z5109 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u48 48),Z5914,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2909 u128 128),Z6922,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4225 u48 48) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1432 96),(R (R Z5292 u48 48) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,Z6250,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7063 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z712,Z4540,Z712,Z712⟩,⟨(R u65 Z1700 65),(R (R Z5447 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6557,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3454,Z7197,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,Z7431,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z4978 u79 79),Z1090,Z1090⟩,⟨Z1962,(R (R Z5737 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z6818,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,(R Z4062 u79 79),Z7751,Z317⟩,⟨Z1311,(R Z5170 u86 86),Z1311,Z1311⟩,⟨(R u57 Z2102 57),Z6016,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z6946,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4288 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,Z5326,Z1479,Z1479⟩,⟨Z2319,Z6306,Z2319,Z2319⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7089 u74 74),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4650 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5500,Z1788,Z1788⟩,⟨Z2613,Z6715,Z2613,Z2613⟩,⟨Z3501,Z7249,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,Z7476,(R u68 Z161 68)⟩,⟨Z1158,(R (R (R Z5040 u48 48) u79 79) u112 112),Z1158,Z1158⟩,⟨Z1982,Z5816,Z1982,Z1982⟩,⟨(R u53 Z2808 53),Z6860,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4128 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1364 u31 31),Z5203,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6092,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u57 Z3001 57),Z6986,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4346,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1522 u32 32),Z5362,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2348,Z6370,Z2348,Z2348⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),(R Z7130 u74 74),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4670 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),Z5563,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2698 116),(R Z6740 u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3547,Z7297,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7350,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R Z4905 u79 79) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R (R Z5680 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z6768,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3837,Z7578,(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R Z5080 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2022,(R (R Z5844 u48 48) u112 112),Z2022,Z2022⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4174 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,Z5256,Z1403,Z1403⟩,⟨Z2228,Z6193,Z2228,Z2228⟩,⟨Z3052,(R Z7045 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4486 u48 48) u112 112),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5411,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2421,Z6502,Z2421,Z2421⟩,⟨Z3388,Z7181,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7401,(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4938 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1942,(R (R Z5718 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z6789,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3882,Z7691,Z251⟩,⟨(R u121 Z1279 121),(R Z5127 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,Z5970,Z2066,Z2066⟩,⟨(R u57 Z2918 57),Z6929,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4240,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1438 96),(R (R Z5296 u48 48) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2270 106),Z6262,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7069 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z720,Z4608,Z720,Z720⟩,⟨(R Z1734 u42 42),(R (R Z5474 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6614,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3464,Z7205,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,Z7440,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R Z5010 u79 79),Z1099,Z1099⟩,⟨Z1966,(R (R Z5789 u48 48) u112 112),Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6826,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,(R (R (R Z4093 u48 48) u79 79) u112 112),Z7760,Z330⟩,⟨Z1319,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1319,Z1319⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6038,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2942 121),Z6951,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4308,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5332,Z1498,Z1498⟩,⟨Z2323,Z6322,Z2323,Z2323⟩,⟨Z3211,(R Z7101 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4657 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,Z5526,Z1796,Z1796⟩,⟨Z2639,Z6719,Z2639,Z2639⟩,⟨Z3527,Z7253,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,Z7491,(R u68 Z165 68)⟩,⟨(R u95 Z1166 95),(R Z5049 u79 79),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z1995,(R (R Z5820 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z6875,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4134 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u95 Z1372 95),Z5208,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2196,(R Z6118 u74 74),Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6996,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4364,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1539 96),Z5371,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u14 Z2368 14),Z6408,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3321,(R Z7134 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z917,Z4682,Z917,Z917⟩,⟨(R u68 Z1848 68),(R (R Z5568 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2703 116),(R Z6745 u74 74),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3566,Z7302,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7358,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4914 u48 48) u79 79) u86 86) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z5685,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z6774,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,Z7594,(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5088 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2026,(R (R Z5848 u48 48) u112 112),Z2026,Z2026⟩,⟨(R u64 Z2879 64),Z6911,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z493,(R Z4184 u86 86),Z493,Z493⟩,⟨(R u96 Z1421 96),Z5264,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,⟨Z3068,(R Z7050 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u14 Z671 14),Z4502,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1649 96),Z5422,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2441,Z6541,Z2441,Z2441⟩,⟨Z3418,Z7185,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,Z7412,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4950 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1950,(R (R Z5725 u48 48) u112 112),Z1950,Z1950⟩,⟨(R u117 Z2749 117),Z6796,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3886,Z7719,(R (R Z279 u78 78) u86 86)⟩,⟨Z1293,(R Z5134 u86 86),Z1293,Z1293⟩,⟨(R Z2078 u112 112),Z5986,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2925 57),Z6935,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4254,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u31 31),Z5308,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2278,Z6278,Z2278,Z2278⟩,⟨(R u64 Z3169 64),(R Z7076 u74 74),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z729 u31 31),(R (R Z4621 u48 48) u112 112),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1744,Z5486,Z1744,Z1744⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3738,Z7448,(R u4 Z151 4)⟩,⟨Z1129,(R (R (R Z5029 u48 48) u79 79) u112 112),Z1129,Z1129⟩,⟨Z1970,(R (R Z5796 u48 48) u112 112),Z1970,Z1970⟩,⟨(R u117 Z2781 117),Z6835,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4106 u79 79),Z7805,(R u4 Z335 4)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5185 u86 86),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6960,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4314,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1507,Z5337,Z1507,Z1507⟩,⟨Z2330,Z6336,Z2330,Z2330⟩,⟨(R u95 Z3257 95),(R Z7112 u74 74),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z864,(R (R Z4661 u48 48) u112 112),Z864,Z864⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨(R u116 Z2647 116),(R Z6731 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3534,Z7275,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,Z7506,(R u68 Z169 68)⟩,⟨Z1178,(R Z5058 u86 86),Z1178,Z1178⟩,⟨Z2005,Z5827,Z2005,Z2005⟩,⟨(R u53 Z2822 53),(R Z6886 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4154 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨Z2212,(R Z6130 u74 74),Z2212,Z2212⟩,⟨(R u57 Z3015 57),Z7010,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4393 u48 48) u112 112),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5393,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u106 Z2391 106),Z6418,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3339,(R Z7155 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z935,Z4692,Z935,Z935⟩,⟨(R u68 Z1857 68),Z5574,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2707 116),Z6752,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3577,Z7310,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7377,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z4925 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,(R (R Z5690 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u53 Z2736 53),Z6780,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,Z7639,(R u65 Z219 65)⟩,⟨(R u57 Z1254 57),(R Z5104 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,(R (R Z5852 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u116 Z2897 116),Z6917,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z515,Z4194,Z515,Z515⟩,⟨(R u96 Z1427 96),Z5283,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2238,Z6234,Z2238,Z2238⟩,⟨(R u116 Z3098 116),(R Z7057 u74 74),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z706,Z4512,Z706,Z706⟩,⟨(R u1 Z1672 1),Z5429,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6548,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3427,Z7192,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,Z7424,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4972 u48 48) u79 79) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R (R Z5733 u48 48) u112 112),Z1955,Z1955⟩,⟨Z2753,Z6806,Z2753,Z2753⟩⟩,⟨⟨Z301,Z3915,Z7743,Z301⟩,⟨Z1300,(R Z5146 u86 86),Z1300,Z1300⟩,⟨(R Z2082 u112 112),Z5998,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2929 57),Z6940,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4281,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1473 u31 31),Z5319,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨(R u64 Z3173 64),(R Z7082 u74 74),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u14 Z759 14),Z4628,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1761,(R (R Z5491 u48 48) u112 112),Z1761,Z1761⟩,⟨(R u116 Z2598 116),Z6678,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3491,Z7232,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,Z7462,(R u4 Z157 4)⟩,⟨(R Z1151 u31 31),(R (R (R Z5036 u48 48) u79 79) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1974,(R (R Z5801 u48 48) u112 112),Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z6842,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4120 u79 79),Z7834,(R u4 Z345 4)⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨(R u106 Z2173 106),Z6064,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2953 57),Z6972,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z613,Z4334,Z613,Z613⟩,⟨(R u14 Z1517 14),Z5355,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2344,Z6358,Z2344,Z2344⟩,⟨(R u64 Z3269 64),(R Z7122 u74 74),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z887,(R (R Z4665 u48 48) u112 112),Z887,Z887⟩,⟨Z1816,Z5555,Z1816,Z1816⟩,⟨(R u116 Z2693 116),(R Z6735 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3540,Z7287,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3805,Z7516,(R u68 Z173 68)⟩,⟨(R Z1206 u32 32),(R (R (R Z5066 u48 48) u86 86) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2010,Z5835,Z2010,Z2010⟩,⟨(R u117 Z2836 117),(R Z6891 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z384,(R (R (R Z4161 u48 48) u86 86) u112 112),Z384,Z384⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨Z2219,(R Z6150 u74 74),Z2219,Z2219⟩,⟨(R u121 Z3029 121),Z7024,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4400,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u95 Z1592 95),(R (R Z5399 u48 48) u112 112),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2413,Z6453,Z2413,Z2413⟩,⟨Z3355,(R Z7167 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z942,Z4704,Z942,Z942⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5584,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2714 116),Z6758,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3582,Z7329,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7339,(R u1 Z12 1)⟩,⟨Z968,Z4726,Z968,Z968⟩,⟨(R u53 Z1885 53),(R (R Z5673 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),Z6765,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3830,Z7549,(R u1 Z182 1)⟩,⟨(R u96 Z1216 96),(R Z5076 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2016,(R (R Z5841 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u117 Z2847 117),Z6903,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4166 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5251 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u121 Z3040 121),(R Z7041 u74 74),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4416,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5406,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2418,Z6493,Z2418,Z2418⟩,⟨Z3384,Z7177,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7392,(R u65 Z31 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4932 u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1935,Z5704,Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z6786,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z238,Z3879,Z7674,Z238⟩,⟨(R u121 Z1274 121),(R Z5112 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2059,(R Z5958 u74 74),Z2059,Z2059⟩,⟨(R u57 Z2914 57),Z6924,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4226 u48 48) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1433 96),(R (R Z5293 u48 48) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6253,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7064 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z714,Z4548,Z714,Z714⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6602,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3455,Z7198,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,Z7434,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R (R Z4995 u48 48) u79 79) u112 112),Z1093,Z1093⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6819,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,(R Z4066 u79 79),Z7755,Z323⟩,⟨Z1313,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6018,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2939 121),Z6947,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4294,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u95 Z1484 95),Z5328,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2320,Z6309,Z2320,Z2320⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7091 u74 74),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4652 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5507,Z1789,Z1789⟩,⟨(R Z2634 u52 52),Z6716,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3503,Z7250,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,Z7480,(R u68 Z162 68)⟩,⟨(R u95 Z1160 95),(R (R (R Z5041 u48 48) u79 79) u112 112),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1984,(R (R Z5817 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z6866,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4130 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1367 u31 31),Z5204,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6106 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u57 Z3002 57),Z6989,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4350,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),Z5364,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2356,Z6390,Z2356,Z2356⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),(R Z7131 u74 74),(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨Z914,(R (R Z4672 u48 48) u112 112),Z914,Z914⟩,⟨(R u4 Z1831 4),Z5565,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2699 116),(R Z6742 u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3548,Z7299,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7355,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z4907 u79 79) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z5681,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6769,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3840,Z7582,(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z5081 u48 48) u86 86) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2023,(R (R Z5845 u48 48) u112 112),Z2023,Z2023⟩,⟨(R u64 Z2868 64),Z6907,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4178 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),Z5257,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨(R u64 Z3059 64),(R Z7046 u74 74),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4488 u48 48) u112 112),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1643 96),Z5413,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2423 u48 48),Z6524,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3413,Z7182,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7405,Z35⟩,⟨(R u53 Z1032 53),(R Z4940 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1946,Z5721,Z1946,Z1946⟩,⟨(R u117 Z2745 117),Z6790,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z258,Z3883,Z7693,Z258⟩,⟨(R u121 Z1280 121),(R Z5129 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,Z5974,Z2068,Z2068⟩,⟨(R u57 Z2920 57),Z6932,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4246,Z546,Z546⟩,⟨(R u96 Z1439 96),(R (R Z5297 u48 48) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2271 106),Z6270,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7070 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z723,Z4614,Z723,Z723⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6618,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,Z7216,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3733,Z7441,(R u4 Z145 4)⟩,⟨Z1100,(R (R (R Z5022 u48 48) u79 79) u112 112),Z1100,Z1100⟩,⟨Z1967,Z5790,Z1967,Z1967⟩,⟨(R u53 Z2762 53),Z6829,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4094 u48 48) u79 79) u112 112),Z7763,(R Z332 u79 79)⟩,⟨Z1325,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z6040,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z6952,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R (R Z5333 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2325,Z6326,Z2325,Z2325⟩,⟨(R u64 Z3219 64),(R Z7107 u74 74),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4658 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z5528,Z1802,Z1802⟩,⟨(R u116 Z2644 116),Z6721,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3530,Z7254,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,Z7501,(R u68 Z166 68)⟩,⟨(R u95 Z1169 95),(R Z5052 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2002,(R (R Z5821 u48 48) u112 112),Z2002,Z2002⟩,⟨(R u53 Z2819 53),Z6878,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4136 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u95 Z1373 95),Z5210,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2198,(R Z6122 u74 74),Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z6997,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4366,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5383 u48 48) u112 112),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u106 Z2379 106),Z6409,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3323,(R Z7146 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z924,Z4686,Z924,Z924⟩,⟨(R u68 Z1851 68),(R (R Z5569 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2704 116),Z6748,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3568,Z7303,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7359,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R (R Z4917 u79 79) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R (R Z5687 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),Z6775,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,Z7619,(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2027,(R (R Z5849 u48 48) u112 112),Z2027,Z2027⟩,⟨(R u116 Z2891 116),Z6912,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z500,(R Z4186 u86 86),Z500,Z500⟩,⟨Z1424,Z5277,Z1424,Z1424⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨(R u64 Z3071 64),(R Z7053 u74 74),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z672 14),Z4506,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5423,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2444,Z6544,Z2444,Z2444⟩,⟨Z3422,Z7189,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7417,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4951 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5726,Z1951,Z1951⟩,⟨(R u117 Z2750 117),Z6798,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3887,Z7720,(R (R Z280 u78 78) u86 86)⟩,⟨Z1294,(R Z5136 u86 86),Z1294,Z1294⟩,⟨Z2079,Z5989,Z2079,Z2079⟩,⟨(R u57 Z2926 57),Z6936,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u31 31),Z5311,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u106 Z2282 106),Z6280,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3170 64),(R Z7077 u74 74),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R Z730 u31 31),(R (R Z4622 u48 48) u112 112),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u106 Z1746 106),(R (R Z5488 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2581 u52 52),Z6642,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7449,(R u4 Z154 4)⟩,⟨Z1132,(R Z5032 u79 79),Z1132,Z1132⟩,⟨Z1971,(R (R Z5798 u48 48) u112 112),Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z6836,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4114 u79 79),Z7812,(R u4 Z339 4)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5186 u86 86),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u121 Z2128 121),Z6052,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z6961,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4322,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u14 Z1508 14),Z5339,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2334,Z6338,Z2334,Z2334⟩,⟨(R Z3258 u128 128),(R Z7114 u74 74),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z879,(R (R Z4662 u48 48) u112 112),Z879,Z879⟩,⟨Z1813,Z5540,Z1813,Z1813⟩,⟨(R u116 Z2648 116),(R Z6732 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3536,Z7279,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3792,Z7508,(R u68 Z170 68)⟩,⟨Z1182,(R Z5059 u86 86),Z1182,Z1182⟩,⟨Z2007,Z5830,Z2007,Z2007⟩,⟨(R u117 Z2833 117),(R Z6887 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4157 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1377,Z5220,Z1377,Z1377⟩,⟨Z2215,(R Z6132 u74 74),Z2215,Z2215⟩,⟨(R u121 Z3026 121),Z7013,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4394 u48 48) u112 112),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5395,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6422,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3341,(R Z7159 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z938,Z4694,Z938,Z938⟩,⟨(R u68 Z1859 68),Z5575,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2709 116),Z6754,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3578,Z7317,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7380,(R u65 Z27 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4926 u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1924,(R (R Z5691 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6781,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z3875,Z7646,Z225⟩,⟨(R u121 Z1265 121),(R Z5106 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,Z5856,Z2033,Z2033⟩,⟨(R u116 Z2898 116),Z6919,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z517,Z4196,Z517,Z517⟩,⟨Z1429,(R (R Z5285 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2239,Z6236,Z2239,Z2239⟩,⟨(R (R Z3101 u122 122) u128 128),(R Z7058 u74 74),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z707,Z4524,Z707,Z707⟩,⟨(R u65 Z1689 65),Z5430,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6549,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3428,Z7194,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,Z7427,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4975 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1957,(R (R Z5734 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z6808,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z302,(R (R Z4050 u79 79) u86 86),Z7745,Z302⟩,⟨Z1302,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1302,Z1302⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6941,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4282,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u95 Z1474 95),(R (R Z5320 u48 48) u112 112),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2306,Z6294,Z2306,Z2306⟩,⟨Z3183,(R Z7083 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u14 Z760 14),Z4634,(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1765,(R (R Z5492 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u116 Z2599 116),Z6692,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3495,Z7235,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,Z7468,(R u4 Z158 4)⟩,⟨(R Z1153 u31 31),(R (R (R Z5037 u48 48) u79 79) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,⟨(R Z2805 u86 86),Z6843,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4122 u86 86),Z7837,(R u4 Z346 4)⟩,⟨Z1344,Z5194,Z1344,Z1344⟩,⟨(R (R u106 Z2183 106) u122 122),Z6069,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2955 57),Z6976,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z615,Z4338,Z615,Z615⟩,⟨Z1518,(R (R Z5356 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2345,Z6361,Z2345,Z2345⟩,⟨(R u64 Z3275 64),(R Z7123 u74 74),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z888,(R (R Z4666 u48 48) u112 112),Z888,Z888⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨(R u116 Z2694 116),(R Z6736 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3542,Z7294,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,Z7518,(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R Z5069 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2011,Z5837,Z2011,Z2011⟩,⟨(R u117 Z2843 117),(R Z6895 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,(R (R (R Z4162 u48 48) u86 86) u112 112),Z387,Z387⟩,⟨(R u95 Z1384 95),Z5233,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2220,(R Z6154 u74 74),Z2220,Z2220⟩,⟨(R u121 Z3036 121),Z7028,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4402,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u95 Z1594 95),(R (R Z5400 u48 48) u112 112),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2414,Z6454,Z2414,Z2414⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩,⟨⟨Z961,Z4706,Z961,Z961⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5586,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2715 116),Z6759,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3583,Z7332,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7340,(R u1 Z13 1)⟩,⟨Z969,Z4730,Z969,Z969⟩,⟨Z1893,Z5674,Z1893,Z1893⟩,⟨(R u53 Z2722 53),Z6766,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3833,Z7554,(R u1 Z186 1)⟩,⟨(R u96 Z1217 96),(R Z5077 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2018,(R (R Z5842 u48 48) u112 112),Z2018,Z2018⟩,⟨(R u117 Z2848 117),Z6904,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4170 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨(R u121 Z3041 121),(R Z7042 u74 74),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u14 Z665 14),Z4481,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5407,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2419,Z6494,Z2419,Z2419⟩,⟨Z3385,Z7178,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7398,(R u65 Z32 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4933 u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1937,Z5705,Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z6787,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z243 14),Z3880,Z7675,(R u14 Z243 14)⟩,⟨(R u121 Z1276 121),(R Z5113 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2060,Z5965,Z2060,Z2060⟩,⟨(R u57 Z2916 57),Z6926,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z543,(R (R Z4228 u48 48) u112 112),Z543,Z543⟩,⟨Z1435,(R (R Z5294 u48 48) u112 112),Z1435,Z1435⟩,⟨(R Z2266 u42 42),Z6254,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7065 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4594 u48 48) u112 112),Z716,Z716⟩,⟨Z1712,(R (R Z5457 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6606,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3456,Z7199,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,Z7438,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R (R (R Z5005 u48 48) u79 79) u112 112),Z1097,Z1097⟩,⟨Z1964,Z5749,Z1964,Z1964⟩,⟨(R u53 Z2759 53),Z6823,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4080 u79 79),Z7756,(R Z328 u79 79)⟩,⟨Z1315,(R (R (R Z5173 u48 48) u86 86) u112 112),Z1315,Z1315⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6020,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2940 121),Z6948,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4298,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u95 Z1485 95),Z5329,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2321,Z6310,Z2321,Z2321⟩,⟨(R Z3208 u128 128),(R Z7092 u74 74),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4654 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5523,Z1790,Z1790⟩,⟨(R Z2635 u52 52),Z6717,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3505,Z7251,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,Z7483,(R u68 Z163 68)⟩,⟨(R u95 Z1163 95),(R Z5043 u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z1986,(R (R Z5818 u48 48) u112 112),Z1986,Z1986⟩,⟨(R u53 Z2810 53),Z6870,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4132 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u95 Z1368 95),Z5206,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2189,(R Z6110 u74 74),Z2189,Z2189⟩,⟨(R u57 Z3003 57),Z6994,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4358,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R (R Z5366 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2357 14),Z6392,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3317,(R Z7132 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z915 u86 86),Z4674,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1833 4),(R (R Z5566 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2700 116),(R Z6743 u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3604,Z7356,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z4909 u79 79) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z5682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6772,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3841,Z7591,(R u65 Z207 65)⟩,⟨(R Z1231 u86 86),(R Z5084 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2024,(R (R Z5846 u48 48) u112 112),Z2024,Z2024⟩,⟨Z2869,Z6909,Z2869,Z2869⟩⟩,⟨⟨(R Z436 u74 74),(R Z4180 u86 86),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1419 u32 32),(R (R Z5261 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2232,Z6196,Z2232,Z2232⟩,⟨(R u64 Z3064 64),(R Z7047 u74 74),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u14 Z669 14),Z4490,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1644 96),Z5417,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2438,Z6537,Z2438,Z2438⟩,⟨Z3415,Z7183,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7408,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4945 u48 48) u79 79) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1948,Z5722,Z1948,Z1948⟩,⟨(R u117 Z2747 117),Z6793,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3884,Z7694,(R (R Z275 u78 78) u86 86)⟩,⟨Z1282,(R (R (R Z5131 u48 48) u86 86) u112 112),Z1282,Z1282⟩,⟨Z2072,Z5978,Z2072,Z2072⟩,⟨(R u57 Z2921 57),Z6933,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4248,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1444,Z5299,Z1444,Z1444⟩,⟨(R u106 Z2272 106),Z6272,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7071 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z726 u31 31),Z4616,(R Z726 u31 31),(R Z726 u31 31)⟩,⟨(R Z1736 u42 42),(R (R Z5481 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6620,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,Z7217,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,Z7445,(R u4 Z147 4)⟩,⟨Z1101,(R Z5025 u79 79),Z1101,Z1101⟩,⟨Z1968,Z5792,Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z6833,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4096 u48 48) u79 79) u112 112),Z7797,(R Z333 u79 79)⟩,⟨(R Z1336 u122 122),(R (R (R Z5177 u48 48) u86 86) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2123 121),Z6042,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z6953,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4311,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1505,Z5334,Z1505,Z1505⟩,⟨Z2326,Z6330,Z2326,Z2326⟩,⟨(R Z3237 u31 31),(R Z7108 u74 74),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4659 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R Z5535 u48 48) u112 112),Z1803,Z1803⟩,⟨(R u116 Z2645 116),Z6725,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3531,Z7265,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,Z7502,(R u68 Z167 68)⟩,⟨(R u95 Z1172 95),(R Z5053 u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2003,(R (R Z5822 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R Z6884 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4142 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u95 Z1374 95),Z5214,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2200,(R Z6126 u74 74),Z2200,Z2200⟩,⟨(R u57 Z3013 57),Z6998,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4374,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R (R Z5390 u48 48) u112 112),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u106 Z2380 106),Z6410,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3331,(R Z7149 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z928,Z4688,Z928,Z928⟩,⟨(R u68 Z1853 68),(R (R Z5570 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2705 116),Z6749,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3574,Z7304,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7371,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z4919 u79 79) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R (R Z5688 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z6776,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,Z7620,(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R Z5100 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2028,(R (R Z5850 u48 48) u112 112),Z2028,Z2028⟩,⟨(R u116 Z2892 116),Z6913,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z512,(R Z4188 u86 86),Z512,Z512⟩,⟨(R u96 Z1425 96),(R (R Z5278 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2236,Z6222,Z2236,Z2236⟩,⟨(R u116 Z3086 116),(R Z7055 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u14 Z676 14),Z4508,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1659,(R (R Z5424 u48 48) u112 112),Z1659,Z1659⟩,⟨(R Z2448 u112 112),Z6545,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,Z7418,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4959 u48 48) u79 79) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,Z5730,Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z6800,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3890,Z7727,Z281⟩,⟨Z1296,(R Z5137 u86 86),Z1296,Z1296⟩,⟨(R Z2080 u112 112),Z5990,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2927 57),Z6938,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4260,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u31 31),Z5312,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2284 106),Z6281,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3171 64),(R Z7078 u74 74),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z731 u31 31),(R (R Z4624 u48 48) u112 112),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u106 Z1749 106),(R (R Z5489 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2582 u52 52),Z6644,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3488,Z7222,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,Z7450,(R u4 Z155 4)⟩,⟨Z1135,(R Z5033 u79 79),Z1135,Z1135⟩,⟨Z1972,(R (R Z5799 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2784 117),Z6840,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4116 u79 79),Z7824,(R u4 Z340 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5188 u86 86),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u106 Z2163 106),Z6061,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2950 57),Z6964,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4326,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1509,Z5352,Z1509,Z1509⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨(R u64 Z3265 64),(R Z7115 u74 74),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z882,(R (R Z4663 u48 48) u112 112),Z882,Z882⟩,⟨Z1814,(R (R Z5552 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u116 Z2649 116),(R Z6733 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3538,Z7280,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,Z7509,(R u68 Z171 68)⟩,⟨Z1186,(R Z5064 u86 86),Z1186,Z1186⟩,⟨Z2008,Z5833,Z2008,Z2008⟩,⟨(R u117 Z2834 117),(R Z6888 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4158 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u95 Z1378 95),Z5226,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2216,(R Z6138 u74 74),Z2216,Z2216⟩,⟨(R u121 Z3027 121),Z7019,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4396 u48 48) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R (R Z5397 u48 48) u112 112),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3351,(R Z7160 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z940,Z4696,Z940,Z940⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5576,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2710 116),Z6756,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3579,Z7322,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7384,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4928 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1929,(R (R Z5692 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u117 Z2738 117),Z6782,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3876,Z7648,Z228⟩,⟨(R u121 Z1268 121),(R Z5107 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),Z5867,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2901,Z6920,Z2901,Z2901⟩⟩,⟨⟨Z529,Z4198,Z529,Z529⟩,⟨Z1430,Z5286,Z1430,Z1430⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z3105,(R Z7061 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z709,(R (R Z4526 u48 48) u112 112),Z709,Z709⟩,⟨(R u65 Z1692 65),Z5443,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6552,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,Z7428,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z4976 u79 79),Z1087,Z1087⟩,⟨Z1959,(R (R Z5735 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u53 Z2755 53),Z6812,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z303,(R Z4054 u79 79),Z7748,Z303⟩,⟨Z1305,(R Z5163 u86 86),Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z6010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z6942,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4285 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 Z1475 95),Z5324,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2316,Z6298,Z2316,Z2316⟩,⟨Z3204,(R Z7085 u74 74),Z3204,Z3204⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4644,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1782,(R (R Z5493 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u116 Z2602 116),(R Z6713 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3498,Z7238,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3775,Z7471,(R u68 Z159 68)⟩,⟨(R Z1154 u31 31),(R (R (R Z5038 u48 48) u79 79) u112 112),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1976,Z5812,Z1976,Z1976⟩,⟨Z2806,Z6844,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R Z4125 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,Z5196,Z1349,Z1349⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6070,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨Z2999,Z6979,Z2999,Z2999⟩⟩,⟨⟨Z644,(R (R Z4342 u48 48) u112 112),Z644,Z644⟩,⟨(R u14 Z1519 14),Z5358,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2346,Z6362,Z2346,Z2346⟩,⟨(R u64 (R Z3286 u32 32) 64),(R Z7124 u74 74),(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z899,(R (R Z4667 u48 48) u112 112),Z899,Z899⟩,⟨(R u4 Z1822 4),(R (R Z5559 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2695 116),(R Z6737 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3543,Z7295,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z175,Z3808,Z7525,Z175⟩,⟨(R Z1208 u32 32),(R Z5071 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2012,(R (R Z5838 u48 48) u112 112),Z2012,Z2012⟩,⟨(R u117 Z2844 117),(R Z6898 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1385 95),Z5234,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2221,(R Z6158 u74 74),Z2221,Z2221⟩,⟨(R u121 Z3037 121),Z7031,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4406,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u95 (R Z1605 u79 79) 95),(R (R Z5401 u48 48) u112 112),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2415,Z6456,Z2415,Z2415⟩,⟨Z3359,Z7174,Z3359,Z3359⟩⟩,⟨⟨Z964,Z4714,Z964,Z964⟩,⟨Z1871,(R (R Z5656 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u116 Z2716 116),Z6760,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3585,Z7333,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z7343,(R u1 Z14 1)⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨(R u117 Z1900 117),Z5676,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),Z6767,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3835,Z7561,(R u1 Z188 1)⟩,⟨Z1218,(R Z5079 u86 86),Z1218,Z1218⟩,⟨Z2021,(R (R Z5843 u48 48) u112 112),Z2021,Z2021⟩,⟨Z2857,Z6905,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),(R Z4171 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,Z5254,Z1398,Z1398⟩,⟨Z2226,Z6184,Z2226,Z2226⟩,⟨Z3050,(R Z7043 u74 74),Z3050,Z3050⟩⟩,⟨⟨(R u14 Z666 14),Z4482,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5410,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2420,Z6496,Z2420,Z2420⟩,⟨Z3386,Z7180,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7400,(R u65 Z33 65)⟩,⟨Z1023,(R Z4936 u79 79),Z1023,Z1023⟩,⟨Z1939,Z5707,Z1939,Z1939⟩,⟨(R u117 Z2743 117),Z6788,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u14 Z248 14),Z3881,Z7682,(R u14 Z248 14)⟩,⟨(R u121 Z1277 121),(R Z5114 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,Z5966,Z2062,Z2062⟩,⟨(R u57 Z2917 57),Z6928,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4230,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1436,(R (R Z5295 u48 48) u112 112),Z1436,Z1436⟩,⟨(R (R Z2268 u42 42) u48 48),Z6256,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7068 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z718,(R (R Z4596 u48 48) u112 112),Z718,Z718⟩,⟨Z1724,Z5473,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6610,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3462,Z7202,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,Z7439,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z5008 u79 79),Z1098,Z1098⟩,⟨Z1965,Z5752,Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6825,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4092 u79 79),Z7759,(R Z329 u79 79)⟩,⟨Z1316,(R (R (R Z5174 u48 48) u86 86) u112 112),Z1316,Z1316⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6034,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),Z6949,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4302,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u95 Z1487 95),Z5331,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2322,Z6318,Z2322,Z2322⟩,⟨(R Z3209 u122 122),(R Z7097 u74 74),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4656 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5525 u48 48) u112 112),Z1791,Z1791⟩,⟨(R Z2636 u52 52),Z6718,(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3506,Z7252,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,Z7490,(R u68 Z164 68)⟩,⟨Z1165,(R Z5047 u79 79),Z1165,Z1165⟩,⟨Z1988,(R (R Z5819 u48 48) u112 112),Z1988,Z1988⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4133 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1370,Z5207,Z1370,Z1370⟩,⟨Z2194,(R Z6114 u74 74),Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z6995,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4362,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1533,Z5369,Z1533,Z1533⟩,⟨(R u14 Z2358 14),Z6404,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3319,(R Z7133 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z916 u86 86),Z4678,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z5567 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2701 116),(R Z6744 u74 74),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3563,Z7301,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7357,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z4913 u79 79) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5684,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6773,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3854,Z7593,(R u65 Z208 65)⟩,⟨Z1235,(R Z5087 u86 86),Z1235,Z1235⟩,⟨Z2025,(R (R Z5847 u48 48) u112 112),Z2025,Z2025⟩,⟨(R u64 Z2874 64),Z6910,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4182 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1420 u32 32),Z5263,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2233,Z6202,Z2233,Z2233⟩,⟨(R u64 Z3065 64),(R Z7049 u74 74),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u14 Z670 14),Z4498,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 Z1646 96),Z5419,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2439,Z6538,Z2439,Z2439⟩,⟨Z3417,Z7184,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7411,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4948 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,Z5723,Z1949,Z1949⟩,⟨(R u117 Z2748 117),Z6794,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3885,Z7709,(R Z277 u86 86)⟩,⟨Z1288,(R Z5133 u86 86),Z1288,Z1288⟩,⟨(R Z2077 u112 112),Z5980,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2922 57),Z6934,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4250,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5307,Z1447,Z1447⟩,⟨Z2276,Z6276,Z2276,Z2276⟩,⟨Z3158,(R Z7072 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z728 u31 31),Z4620,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u106 Z1743 106),Z5482,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6630,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,Z7219,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3737,Z7447,(R u4 Z149 4)⟩,⟨Z1102,(R Z5027 u79 79),Z1102,Z1102⟩,⟨Z1969,Z5794,Z1969,Z1969⟩,⟨(R u117 Z2780 117),Z6834,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R Z4102 u79 79),Z7800,Z334⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5181 u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u121 Z2125 121),Z6044,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6956,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z599,Z4312,Z599,Z599⟩,⟨(R u14 Z1506 14),Z5336,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2328,Z6334,Z2328,Z2328⟩,⟨(R u95 Z3256 95),(R Z7111 u74 74),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z859,(R (R Z4660 u48 48) u112 112),Z859,Z859⟩,⟨Z1805,Z5536,Z1805,Z1805⟩,⟨(R u116 Z2646 116),Z6728,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3533,Z7272,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,Z7504,(R u68 Z168 68)⟩,⟨(R u95 Z1175 95),(R Z5057 u86 86),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2004,Z5823,Z2004,Z2004⟩,⟨(R u53 Z2821 53),(R Z6885 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4147 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,(R (R Z5215 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2207,(R Z6129 u74 74),Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7009,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4390,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5391,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3337,(R Z7152 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z932,Z4690,Z932,Z932⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5571 u48 48) u112 112),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2706 116),Z6751,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3575,Z7308,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7374,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z4923 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R (R Z5689 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z6779,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,Z7633,(R u65 Z218 65)⟩,⟨(R u57 Z1253 57),(R Z5103 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2029,(R (R Z5851 u48 48) u112 112),Z2029,Z2029⟩,⟨Z2895,Z6914,Z2895,Z2895⟩⟩,⟨⟨Z514,Z4190,Z514,Z514⟩,⟨(R u96 Z1426 96),Z5281,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R u116 Z3087 116),(R Z7056 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u14 Z677 14),Z4510,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u1 Z1663 1),Z5425,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6546,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,Z7420,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4960 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z5732 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z6803,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z296,Z3892,Z7742,Z296⟩,⟨Z1299,(R (R (R Z5141 u48 48) u86 86) u112 112),Z1299,Z1299⟩,⟨(R Z2081 u112 112),Z5992,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2928 57),Z6939,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4265,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z5313,Z1472,Z1472⟩,⟨(R Z2293 u112 112),Z6282,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3172 64),(R Z7079 u74 74),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z758,Z4626,Z758,Z758⟩,⟨(R u106 Z1755 106),(R (R Z5490 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2585,Z6662,Z2585,Z2585⟩,⟨Z3489,Z7228,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3750,Z7461,(R u4 Z156 4)⟩,⟨Z1139,(R Z5035 u79 79),Z1139,Z1139⟩,⟨Z1973,(R (R Z5800 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2785 117),Z6841,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4118 u79 79),Z7827,(R u4 Z341 4)⟩,⟨Z1341,(R Z5192 u86 86),Z1341,Z1341⟩,⟨(R u106 Z2164 106),Z6062,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2951 57),Z6965,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z611,Z4328,Z611,Z611⟩,⟨(R u14 Z1510 14),Z5354,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2342,Z6354,Z2342,Z2342⟩,⟨(R u64 Z3266 64),(R Z7118 u74 74),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z885,(R (R Z4664 u48 48) u112 112),Z885,Z885⟩,⟨Z1815,Z5553,Z1815,Z1815⟩,⟨Z2665,(R Z6734 u74 74),Z2665,Z2665⟩,⟨Z3539,Z7284,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,Z7512,(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z5065 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2009,Z5834,Z2009,Z2009⟩,⟨(R u117 Z2835 117),(R Z6889 u74 74),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4159 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u95 Z1379 95),(R (R Z5228 u48 48) u112 112),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2217,(R Z6146 u74 74),Z2217,Z2217⟩,⟨(R u121 Z3028 121),Z7023,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4398,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z5398 u48 48) u112 112),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3353,(R Z7164 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z941,Z4702,Z941,Z941⟩,⟨(R u68 Z1862 68),Z5582,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2713 116),Z6757,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3581,Z7326,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,Z7385,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4930 u48 48) u79 79) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨(R u117 Z2739 117),Z6783,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z230 14),Z3877,Z7649,(R u14 Z230 14)⟩,⟨(R u121 Z1270 121),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u48 48),Z5868,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u116 Z2904 116),Z6921,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z535,Z4220,Z535,Z535⟩,⟨(R u96 Z1431 96),Z5290,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7062 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z710,(R (R Z4528 u48 48) u112 112),Z710,Z710⟩,⟨(R u65 Z1698 65),Z5446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u79 79),Z6553,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3451,Z7196,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,Z7430,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z4977 u79 79),Z1088,Z1088⟩,⟨Z1961,(R (R Z5736 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z6813,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z304,(R Z4058 u79 79),Z7750,Z304⟩,⟨Z1310,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1310,Z1310⟩,⟨(R u57 Z2100 57),Z6014,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z6943,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4286 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u95 Z1476 95),Z5325,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2318,Z6302,Z2318,Z2318⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7087 u74 74),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4649 u48 48) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1787,Z5495,Z1787,Z1787⟩,⟨(R Z2611 u122 122),Z6714,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3500,Z7245,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,Z7475,(R u68 Z160 68)⟩,⟨(R Z1155 u31 31),(R (R (R Z5039 u48 48) u79 79) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1977,Z5813,Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6845,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4126 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1363 u31 31),(R (R Z5201 u48 48) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6090,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z3000 57),Z6982,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z645,(R (R Z4344 u48 48) u112 112),Z645,Z645⟩,⟨(R u14 Z1520 14),Z5359,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2347,Z6364,Z2347,Z2347⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),(R Z7125 u74 74),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4668 u48 48) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),Z5562,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2697 116),(R Z6738 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3546,Z7296,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,Z7527,(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R Z5073 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2013,(R (R Z5839 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u117 Z2845 117),Z6901,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1386 95),Z5247,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2222,(R Z6160 u74 74),Z2222,Z2222⟩,⟨(R u121 Z3038 121),(R Z7037 u74 74),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z662 14),Z4410,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5402 u48 48) u112 112),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2416,Z6462,Z2416,Z2416⟩,⟨Z3373,Z7175,Z3373,Z3373⟩⟩,⟨⟨Z966,Z4722,Z966,Z966⟩,⟨(R u53 Z1874 53),Z5658,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2717 116),Z6761,(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3586,Z7336,Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34560 ok34560)
