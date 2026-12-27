import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s39153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277083) (lf 8191102043237306908684) (lf 90117)) (node (lf 88858040197222780681601030) (lf 112159112151116) (lf 8191327243009885143088) (lf 88858040197222780681601030)) (node (lf 1564857) (lf 123156980072494) (lf 1564857) (lf 1564857)) (node (lf 1576329145188270158) (lf 131956428636260) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 1646737) (lf 3342663) (lf 936830091722489876) (lf 1646737)) (node (lf 130304007577741) (lf 1035945570965700694) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 9372062981116543303732) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 846758100450377748) (lf 893003) (lf 893003))) (node (node (lf 3422740499) (lf 3424627) (lf 7674701301061115166742) (lf 3422740499)) (node (lf 417811) (lf 1144050653250650117) (lf 417811) (lf 417811)) (node (lf 62127843418185) (lf 1035940071327039564) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 124807857881120) (lf 974947) (lf 974947))) (node (node (lf 14832328853) (lf 95666571952174) (lf 999907975236206624) (lf 14832328853)) (node (lf 66524279136281) (lf 1035951071141085228) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076770979996205891734) (lf 123159664312404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914457788476) (lf 1022425979681292348) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1204359) (lf 3227943) (lf 8191237151226128269324) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9060384846) (lf 8191291218610912624696) (lf 8486322021408760414342)) (node (lf 1613893) (lf 8043600170231632674868) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9372063008604333998182) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3490133) (lf 7231952420594004721684) (lf 11476787339)) (node (lf 34637770711055) (lf 1080983766262743130) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 1116992771199713334) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958091) (lf 1022408384944848918) (lf 1958091) (lf 1958091))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 8191102050933888303130) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 810742496161595436) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609772716176) (lf 123158993338444) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056419) (lf 1022421580024102948) (lf 2056419) (lf 2056419))) (node (node (lf 12819062927) (lf 1080959575597105159) (lf 8117423166527531106340) (lf 12819062927)) (node (lf 136901614297241) (lf 810743596075876398) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043081) (lf 139653010145364) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712081633) (lf 1022435875420307518) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1613957) (lf 3375413) (lf 7305649321597894688782) (lf 1613957)) (node (lf 12416524455) (lf 139646903238734) (lf 8117540273311982485564) (lf 12416524455)) (node (lf 47834058006599) (lf 1080962874132250676) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1022424876948422668) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3244383) (lf 8191246162823429537812) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 136354475212807) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 1008926175512969270) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 124804904779802) (lf 893005) (lf 893005))) (node (node (lf 1253401) (lf 810742499852582956) (lf 990882084149297184) (lf 1253401)) (node (lf 9002857884217955877012) (lf 9371765739143089799212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076821) (lf 15033073742) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798679) (lf 1022438072832983078) (lf 7986798679) (lf 7986798679))) (node (node (lf 19327623184) (lf 1035926877187244039) (lf 8117414160427787976742) (lf 19327623184)) (node (lf 1414164371881672730) (lf 8043699246124900122670) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 12765570287955625001034) (lf 9371927891819419615318) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211529) (lf 1022435876628267088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3506491) (lf 7305793436785970806798) (lf 204817)) (node (lf 783720904639398026) (lf 131948912214021) (lf 8117504250012521594950) (lf 783720904639398026)) (node (lf 1646665) (lf 9150566944242804670516) (lf 1646665) (lf 1646665)) (node (lf 7584145481) (lf 1022421578547707918) (lf 7584145481) (lf 7584145481))) (node (node (lf 3288604689) (lf 3260777) (lf 6936723451720333836310) (lf 3288604689)) (node (lf 132503030849709) (lf 139646433263623) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 124805575901216) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 1080958476085460999) (lf 936852081955274784) (lf 14563877013)) (node (lf 105015777091735) (lf 1035922479140995116) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 1117012562409111630) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8120901689) (lf 1022420481854636088) (lf 8120901689) (lf 8120901689))) (node (node (lf 55528894308389) (lf 123157517213750) (lf 7674692308155511570480) (lf 55528894308389)) (node (lf 69823216672815) (lf 123156979941422) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869909) (lf 123159932862554) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 8117360102938608271372) (lf 548871)) (node (lf 88859811120685952352403462) (lf 123158993625164) (lf 8117414170323392626744) (lf 88859811120685952352403462)) (node (lf 1548465) (lf 1144037462332391470) (lf 1548465) (lf 1548465)) (node (lf 17114603743) (lf 1117019166458445926) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379454317793767374980) (lf 3359055) (lf 7010501419716539875348) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 1117010364392734806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 1008918478931460150) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1022425976996937748) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3408249) (lf 8191237156723686408214) (lf 12013707411)) (node (lf 12282388643) (lf 6641611587432091074604) (lf 12282388643) (lf 12282388643)) (node (lf 12396716465226540187664) (lf 8043744298613848326220) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 138002668584992) (lf 811059) (lf 811059))) (node (node (lf 12684796045) (lf 963865986695086126) (lf 999917870841004064) (lf 12684796045)) (node (lf 11511308765289750364184) (lf 1035922479141126188) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 48934106603593) (lf 1117010363385823316) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563509310) (lf 1022435875286089788) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335443) (lf 3375405) (lf 8191327223218675843084) (lf 1335443)) (node (lf 2751782949) (lf 119855827861582) (lf 7674701321951836094524) (lf 2751782949)) (node (lf 55531042054213) (lf 9371765743541136310324) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 1022398488668962828) (lf 827491) (lf 827491))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 8191183112428646236180) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 1144034160575987717) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140421) (lf 100062269702198) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 846759199962005526) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 3473791) (lf 7969840201240773361690) (lf 1237015)) (node (lf 99517816152213) (lf 1008905284120641580) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 1144037464345657420) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 1130517866685792292) (lf 1728691) (lf 1728691))) (node (node (lf 14966513807) (lf 1144009971319816199) (lf 8117459195324550135844) (lf 14966513807)) (node (lf 136901614280873) (lf 8855247898978539700270) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454570648) (lf 139646433263700) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139654621692128) (lf 1022435875822960708) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 319495) (lf 3359031) (lf 7010555459613533536270) (lf 319495)) (node (lf 828759099802173604) (lf 117656804573268) (lf 8191237178713918963774) (lf 828759099802173604)) (node (lf 98531217785703672605851654) (lf 123157382594612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 1022438071088152588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 7674539171474529533974) (lf 9961593105863866925062)) (node (lf 8781505959233624260750) (lf 139653010145287) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 9150566945342316298294) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 1022418280818081818) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 94566926155820) (lf 999890383049900064) (lf 5972893719)) (node (lf 34638441930791) (lf 918828888695078956) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544200349672429731860) (lf 136347495596110) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 846773493613166640) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1144013270325116980) (lf 8191210143922015158310) (lf 2617548835)) (node (lf 4094074925) (lf 8855355985369596788782) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287405265141786) (lf 1117015867252473942) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 990910671921840216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3547567) (lf 8117504219226196017166) (lf 598057)) (node (lf 26941055082509) (lf 136348368306260) (lf 8191345275000580702288) (lf 26941055082509)) (node (lf 598087) (lf 1080987067951743028) (lf 598087) (lf 598087)) (node (lf 7584129097) (lf 1022435872199081998) (lf 7584129097) (lf 7584129097))) (node (node (lf 11879456911) (lf 3391851) (lf 6789194535126662774806) (lf 11879456911)) (node (lf 11879686313) (lf 1117019160351539302) (lf 11879686313) (lf 11879686313)) (node (lf 61029271347279) (lf 112155823816780) (lf 61029271347279) (lf 61029271347279)) (node (lf 17114718439) (lf 138000520839200) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107127827) (lf 1116987274648551468) (lf 882809985133166624) (lf 6107127827)) (node (lf 135801968320663) (lf 1008923975818592300) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 131956428636238) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 1022431476971077688) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88255274414891845003001860) (lf 100064618643510) (lf 7674701315354766327856) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 8043744282121173909550) (lf 17114325175) (lf 17114325175)) (node (lf 15101305051) (lf 1144037465285181530) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 7305586270103599759372) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3457315) (lf 7010609501709550452748) (lf 286739)) (node (lf 127005338443943) (lf 1080976068271767559) (lf 8117423177522647384120) (lf 127005338443943)) (node (lf 4765294659) (lf 9371981913024715604014) (lf 4765294659) (lf 4765294659)) (node (lf 17114587351) (lf 1144050659827368056) (lf 17114587351) (lf 17114587351))) (node (node (lf 2885787659) (lf 3178833) (lf 8191102047635353419796) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 123159933132890) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107521035) (lf 9150503894947532996662) (lf 6107521035) (lf 6107521035)) (node (lf 13355938164704931299370) (lf 1022438071625023508) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14161207443) (lf 3219847) (lf 8117504223624242528278) (lf 14161207443)) (node (lf 31339638579221) (lf 8043564137036567134252) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 9150548943038434689100) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 124809334456352) (lf 2056437) (lf 2056437))) (node (node (lf 103364428988556) (lf 981880385338818606) (lf 6936804524210208047140) (lf 103364428988556)) (node (lf 12416639157) (lf 8855473077860397006892) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865689) (lf 1035947767908483156) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114718399) (lf 1022439173821022268) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1089541) (lf 3408175) (lf 7305586271203111387150) (lf 1089541)) (node (lf 3288670245) (lf 126452763508814) (lf 7969876248729490063420) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 8043699249423435006004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 124803965255692) (lf 1892579) (lf 1892579))) (node (node (lf 9887797121270329483268) (lf 3342681) (lf 8117414150532183326740) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 15033204743) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 1144014369366638646) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1022425977131155478) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 100064484048903) (lf 8191237158922709663770) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 7527091331768779194412) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 1144026463994675276) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 1022418281623388198) (lf 2023543) (lf 2023543))) (node (node (lf 122056126677134) (lf 98964972617780) (lf 8191327236412815376420) (lf 122056126677134)) (node (lf 4228358171) (lf 819750795330633774) (lf 4228358171) (lf 4228358171)) (node (lf 1794139) (lf 1117024657037197396) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 1130525565414785092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3227961) (lf 7674674275065304383502) (lf 1368199)) (node (lf 385067) (lf 15033073671) (lf 8117504245614475083838) (lf 385067)) (node (lf 127007083520195) (lf 1144013269855010868) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846502) (lf 78071969611790) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 3457381) (lf 828744798566613014) (lf 1187857)) (node (lf 62125695672361) (lf 131950321729636) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323533) (lf 1080987068085960758) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 1022424877887946778) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 981879285827190828) (lf 882802288551657504) (lf 3825475609)) (node (lf 34638307581975) (lf 94563637772332) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1035945568885194830) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 1022425978875985968) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 100060793061383) (lf 8191291208715307974694) (lf 11476967587)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1117010363385938006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 999920070199853148) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3227973) (lf 6493929535256949604372) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 139646433132551) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 1080962874132430900) (lf 5973352521) (lf 5973352521)) (node (lf 8121098313) (lf 81370504495124) (lf 8121098313) (lf 8121098313))) (node (node (lf 14027202705) (lf 3285391) (lf 6936804516513626652694) (lf 14027202705)) (node (lf 16174686353) (lf 1144040757645852679) (lf 16174686353) (lf 16174686353)) (node (lf 52232104501263) (lf 112156897558604) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211025) (lf 103360737280032) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269899) (lf 810743599364210734) (lf 990896377800671264) (lf 1269899)) (node (lf 9076626847213796245654) (lf 9371909854331165917228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 131948912345166) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 990893079735795768) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6641602578041397330052) (lf 1080963975187660854) (lf 7674728336952530599984) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 9150548926545760272430) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1144034160576069722) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7305604284502109274124) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 7674701295563557027852) (lf 1204357)) (node (lf 127005875298467) (lf 1144026463994478597) (lf 8191237175415384080440) (lf 127005875298467)) (node (lf 14161584323) (lf 7527091336166825705524) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 1117024657037197412) (lf 15101321433) (lf 15101321433))) (node (node (lf 10403029131) (lf 3342673) (lf 7674638249566820237332) (lf 10403029131)) (node (lf 34637904994343) (lf 119853479051271) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504387) (lf 981884780365332534) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 82470016122902) (lf 1941707) (lf 1941707))) (node (node (lf 46732801155093) (lf 3441021) (lf 792718200034033690) (lf 46732801155093)) (node (lf 33538661720085) (lf 9150368781461153497132) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229187940496) (lf 8486484170782192386124) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 1022413883442593828) (lf 2056439) (lf 2056439))) (node (node (lf 120958896734348) (lf 95666437914670) (lf 7010609514903689986084) (lf 120958896734348)) (node (lf 12416639145) (lf 9372026947921477763116) (lf 12416639145) (lf 12416639145)) (node (lf 12691900403601361141784) (lf 15033204820) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2089209) (lf 1130512370872401982) (lf 2089209) (lf 2089209)))) (node (node (node (lf 565253) (lf 3244337) (lf 828740400520101902) (lf 565253)) (node (lf 401449) (lf 131948912164871) (lf 8191246184813662093372) (lf 401449)) (node (lf 109964384813188) (lf 9150503893848021368884) (lf 109964384813188) (lf 109964384813188)) (node (lf 6778560549) (lf 1022418279878557708) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758505101) (lf 3473755) (lf 8117423157731438084116) (lf 13758505101)) (node (lf 96218744414351) (lf 131956428636167) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 8486466144289054965814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 1022438071759241238) (lf 7584194605) (lf 7584194605))) (node (node (lf 12282159251) (lf 783720902088310828) (lf 8191327230915257237530) (lf 12282159251)) (node (lf 6936804533563976614036) (lf 8043600165833586163756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 9150666036628746534988) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 1022424878693253158) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581216882830) (lf 981883683873701940) (lf 8191147093527231856678) (lf 999903581216882830)) (node (lf 4228210715) (lf 8855256906177794457646) (lf 4228210715) (lf 4228210715)) (node (lf 51133398212635) (lf 981902373222563926) (lf 51133398212635) (lf 51133398212635)) (node (lf 3482023) (lf 1130524466037358662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204807) (lf 3359035) (lf 7305766415188206534670) (lf 204807)) (node (lf 11611234467) (lf 6711574535) (lf 8191345265104976052286) (lf 11611234467)) (node (lf 1035937878814244998) (lf 9371909858729212428340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584145509) (lf 1022413881966198798) (lf 7584145509) (lf 7584145509))) (node (node (lf 5435957263) (lf 3424615) (lf 999881586956828694) (lf 5435957263)) (node (lf 11216124826914795126800) (lf 136347495727111) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132676) (lf 1080963973644058678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 1022435873004388378) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 94564711235591) (lf 999895880608120864) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 1116987273641574444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 123159932780622) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 1022438073504071728) (lf 16577650871) (lf 16577650871))) (node (node (lf 8338730055520019054755) (lf 963870384875814966) (lf 7231952435987167510576) (lf 8338730055520019054755)) (node (lf 1564735) (lf 1116988373153202222) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 9371981935014948159574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 6493893502061884063756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384581) (lf 3162439) (lf 8191048004439824875540) (lf 1384581)) (node (lf 97318390243469) (lf 123159664697430) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 9150620987438333214772) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605658472488) (lf 1022408384810631188) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1812111379) (lf 3482023) (lf 8191183113528157863958) (lf 1812111379)) (node (lf 434227) (lf 1144046255204073477) (lf 434227) (lf 434227)) (node (lf 100949364644899552838074382) (lf 1144026463994495052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177905) (lf 138001460477984) (lf 16175177905) (lf 16175177905))) (node (node (lf 14698111123) (lf 918829990421299246) (lf 990899676335603744) (lf 14698111123)) (node (lf 31339772813353) (lf 8855419034664868462636) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1144040757645852750) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502253116) (lf 1022421581634715708) (lf 25502253116) (lf 25502253116))) (node (node (lf 810742502202318980) (lf 1144014369836744758) (lf 8117459201921619902512) (lf 810742502202318980)) (node (lf 12819341497) (lf 8486484154289517969454) (lf 12819341497) (lf 12819341497)) (node (lf 69825364418639) (lf 9150666044325327929434) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 990868890009731084) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3178785) (lf 7010555458514021908492) (lf 90119)) (node (lf 88859811084653856798556166) (lf 963882479369502796) (lf 8191345257408394657840) (lf 88859811084653856798556166)) (node (lf 1564849) (lf 1035951071275302958) (lf 1564849) (lf 1564849)) (node (lf 123710025195735) (lf 136354475212900) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1384601) (lf 3375437) (lf 972858889278324756) (lf 1384601)) (node (lf 103915460010125) (lf 1035945571099918422) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819716) (lf 918834384776822838) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 892971) (lf 1022420479438716948) (lf 892971) (lf 892971))) (node (node (lf 3422773267) (lf 3473779) (lf 8191210135125922136086) (lf 3422773267)) (node (lf 12282405043) (lf 1144050653720461432) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 1080976068271833164) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 138001997414432) (lf 974931) (lf 974931))) (node (node (lf 12684845197) (lf 95666437783598) (lf 990906273405468704) (lf 12684845197)) (node (lf 66524279119913) (lf 1080987067414872108) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061472918) (lf 117654455763028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 936852083230507068) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3260711) (lf 8191246158425383026700) (lf 1335431)) (node (lf 8486322024707362447494) (lf 117656670355534) (lf 8117540271112959230008) (lf 8486322024707362447494)) (node (lf 55530505150531) (lf 1008906384169156660) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101272273) (lf 9372063014101892137072) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624270987) (lf 3408215) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 61027123585063) (lf 1080983766396960858) (lf 61027123585063) (lf 61027123585063)) (node (lf 51132458688581) (lf 1144014369366589494) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958059) (lf 1022413882503069718) (lf 1958059) (lf 1958059))) (node (node (lf 12147925139) (lf 3383707) (lf 8117360110635189665818) (lf 12147925139)) (node (lf 101716973740181) (lf 810742496564248620) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1035951073288568908) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1022424878559035428) (lf 2056371) (lf 2056371))) (node (node (lf 14966546575) (lf 1116988374025961518) (lf 8191210142822503530532) (lf 14966546575)) (node (lf 12416622761) (lf 7896017207143898185774) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 126450683117652) (lf 136903762043033) (lf 136903762043033)) (node (lf 2040049) (lf 1130524465500487742) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1105927) (lf 3424565) (lf 7305658328797149446158) (lf 1105927)) (node (lf 11879653541) (lf 139646433083399) (lf 8191327249606954909756) (lf 11879653541)) (node (lf 56630687899719) (lf 1116991671688085556) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798663) (lf 1022425976460066828) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593089371192508422) (lf 3277151) (lf 8117504222524730900500) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 136354475335800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849541) (lf 981884781036519478) (lf 121509793849541) (lf 121509793849541)) (node (lf 892973) (lf 1022407285701640218) (lf 892973) (lf 892973))) (node (node (lf 1677910037) (lf 819749699107340332) (lf 999889283538255904) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 918828887621337132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 6711574606) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 1022439172344627238) (lf 7986798647) (lf 7986798647))) (node (node (lf 158331889188880) (lf 1080962875541815348) (lf 8191201136722760400934) (lf 158331889188880)) (node (lf 1414163271698956314) (lf 1008918478394589230) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 12765570287955625000986) (lf 123159664427094) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 990906273875329104) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3522875) (lf 7969885230639977381902) (lf 335889)) (node (lf 1417261) (lf 131950321729620) (lf 8191327255104513048646) (lf 1417261)) (node (lf 4899528773) (lf 9371927873127721943092) (lf 4899528773) (lf 4899528773)) (node (lf 7584145449) (lf 1022424877082640398) (lf 7584145449) (lf 7584145449))) (node (node (lf 5436088337) (lf 3309929) (lf 7305658333195195957270) (lf 5436088337)) (node (lf 11879702697) (lf 139647037456484) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 9150666024534118629430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 124805710135328) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 1080958477629521964) (lf 972880879511109664) (lf 14564139161)) (node (lf 101717107859607) (lf 1080958476085788716) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1144034160575987790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264353848) (lf 1022421581366280248) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 55528894341157) (lf 123157516566535) (lf 8117414165925346115632) (lf 55528894341157)) (node (lf 1432213954964668462) (lf 95664223191086) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6241869901) (lf 1035951074228093018) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3293473) (lf 8191147079233580695564) (lf 155659)) (node (lf 96218610196643) (lf 112156897542151) (lf 8191201146618365050936) (lf 96218610196643)) (node (lf 1515697) (lf 1035923578652753966) (lf 1515697) (lf 1515697)) (node (lf 140202699612375) (lf 1144040764222718054) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1138699) (lf 3440975) (lf 7231862348601457147924) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1144031962022789206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214723) (lf 918834386253217846) (lf 5302214723) (lf 5302214723)) (node (lf 811083) (lf 1022431474555158548) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3424633) (lf 7674737329858134196246) (lf 14161191059)) (node (lf 12282388627) (lf 6715398563727063498796) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 1008923977966075980) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 118753900298272) (lf 679987) (lf 679987))) (node (node (lf 14832279693) (lf 963865983540641799) (lf 999920069864292384) (lf 14832279693)) (node (lf 94300641405253634983526424) (lf 1080958476085919788) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 1144031961552699476) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884026638398) (lf 990895278759051324) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1597587) (lf 3440941) (lf 8191345237617185357836) (lf 1597587)) (node (lf 3288670247) (lf 15033475150) (lf 7969849227131725791292) (lf 3288670247)) (node (lf 55531042086981) (lf 918833285265195060) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 1022399588180606988) (lf 843875) (lf 843875))) (node (node (lf 9887797105876965343236) (lf 3227993) (lf 7010609506107596963860) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 1144034161046044762) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 1035927976699134006) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 1022420479572934678) (lf 2056363) (lf 2056363))) (node (node (lf 47832446984211) (lf 3506559) (lf 8117414153830718210074) (lf 47832446984211)) (node (lf 103916265447589) (lf 810742497637990444) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 1035940071327170636) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 1022435873675477028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966841495) (lf 1144009971924451374) (lf 8191246171619522560036) (lf 14966841495)) (node (lf 16711622809) (lf 9150395804158429397038) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 1080990361923141716) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162371) (lf 1022438074846249028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3424567) (lf 7674638246268285353998) (lf 581639)) (node (lf 1400875) (lf 119855693643860) (lf 7674737351848366751806) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 98962758074420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1022439170599796748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745239183) (lf 3375461) (lf 8191048005539336503318) (lf 11745239183)) (node (lf 1450033) (lf 139653010219134) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 9371927874227233570870) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 846761398985261082) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 94567060373548) (lf 828759092217905184) (lf 2214797333)) (node (lf 34638441930775) (lf 8855355984270085161004) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544182333624451366932) (lf 139646433132622) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 1022420481317765168) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885984291) (lf 1144013269854748679) (lf 8191237165519779430438) (lf 2885984291)) (node (lf 499765) (lf 9150503890549486485550) (lf 499765) (lf 499765)) (node (lf 122610379350227) (lf 1144037465016746070) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 1022438076188426328) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014184452) (lf 3359043) (lf 8191291195521168441358) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 136348502523988) (lf 8191345279398627213400) (lf 33538393350157)) (node (lf 5436416069) (lf 1117015864970772532) (lf 5436416069) (lf 5436416069)) (node (lf 7584129065) (lf 1022438071222370318) (lf 7584129065) (lf 7584129065))) (node (node (lf 14026940559) (lf 3457387) (lf 7674638250666331865110) (lf 14026940559)) (node (lf 11879686289) (lf 1117019160485757030) (lf 11879686289) (lf 11879686289)) (node (lf 52232238784527) (lf 963882476215320652) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 101161713991712) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107127819) (lf 1144008871808172037) (lf 891817184522125344) (lf 6107127819)) (node (lf 7010591510958326464662) (lf 963864884968865836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 136354475212878) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114393) (lf 1130517868027969592) (lf 16712114393) (lf 16712114393))) (node (node (lf 99517145063587) (lf 1035927978913873974) (lf 7969849220534656024624) (lf 99517145063587)) (node (lf 1564847) (lf 1008923975952810030) (lf 1564847) (lf 1564847)) (node (lf 14832853197) (lf 1035947767908565082) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 7674521151578461880332) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 7674692288364302270476) (lf 548883)) (node (lf 127005875314855) (lf 1117004866700378188) (lf 8191210153817619808312) (lf 127005875314855)) (node (lf 97322144410151951708749891) (lf 9150666020136072118318) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621479638) (lf 1080990361923141732) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 5033271307) (lf 3211601) (lf 6789194534027151147028) (lf 5033271307)) (node (lf 8707709976289488437388) (lf 123159933149274) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 9371864823832450269238) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1022439171136667668) (lf 1958125) (lf 1958125))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 8191291199919214952470) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1008901985585709100) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 9371909871923351961676) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 124809468690464) (lf 2007267) (lf 2007267))) (node (node (lf 120956615032972) (lf 123156980342830) (lf 7010591500505180471332) (lf 120956615032972)) (node (lf 101717107974313) (lf 9150620983040286703660) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691760790363645214744) (lf 1080983764853276756) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114587327) (lf 1130525564877914172) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 106501) (lf 3457327) (lf 7674521152677973508110) (lf 106501)) (node (lf 3825541157) (lf 126450682937351) (lf 8117450201319434911804) (lf 3825541157)) (node (lf 97926681115943860034904068) (lf 1008918478797242420) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859779) (lf 1022407284762116108) (lf 1859779) (lf 1859779))) (node (node (lf 11610988683) (lf 3359067) (lf 8191201126827155750932) (lf 11610988683)) (node (lf 97318524477583) (lf 15033491556) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 8043744286519220420662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 1022431474689376278) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777044238889312262) (lf 9060384773) (lf 8191246166121964421146) (lf 10256777044238889312262)) (node (lf 134702591025301) (lf 819749695416352812) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698602707) (lf 8855473095452583051340) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 846767996055027750) (lf 8523817079) (lf 8523817079))) (node (node (lf 122058542629014) (lf 98964972666932) (lf 8191345250811324891172) (lf 122058542629014)) (node (lf 4094058523) (lf 8043600166933097791534) (lf 4094058523) (lf 4094058523)) (node (lf 52233044189267) (lf 1144046255204073556) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293443) (lf 1022431477910601798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3277113) (lf 8117396132835138928654) (lf 1630343)) (node (lf 352291) (lf 15033491540) (lf 8191291221909447508030) (lf 352291)) (node (lf 127008023060679) (lf 1008923976355463220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071983720075411622) (lf 124804099473422) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140973581) (lf 3506533) (lf 936831191234117654) (lf 1140973581)) (node (lf 62125695672337) (lf 131948912345095) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306960629957) (lf 1117015865104990262) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 1022425977399590938) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 123156846125100) (lf 891809487940616224) (lf 5972959257)) (node (lf 65425170161703) (lf 981879282807193644) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775721043) (lf 1080981565829988430) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783927) (lf 1022431476434206768) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013838499) (lf 100064618463286) (lf 8191327237512327004198) (lf 12013838499)) (node (lf 1548469) (lf 981880382318821422) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029675210) (lf 1144031961552814166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 1022439175968505948) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646727) (lf 3260741) (lf 6789077440436839301140) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 139647037456468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 663625) (lf 1116991671688265780) (lf 663625) (lf 663625)) (node (lf 8121098281) (lf 124804502126612) (lf 8121098281) (lf 8121098281))) (node (node (lf 936845489248256140) (lf 3375473) (lf 7305739397988488773654) (lf 936845489248256140)) (node (lf 8855234388183685070992) (lf 1144040758250029158) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 100948774286038799349235726) (lf 1035940071326990412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7583965233) (lf 124807186710560) (lf 7583965233) (lf 7583965233))) (node (node (lf 1794203) (lf 819750798618968110) (lf 999903577189629984) (lf 1794203)) (node (lf 9076653869361651826838) (lf 1008926174841880620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 136347495727182) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 1022438074040942648) (lf 2089211) (lf 2089211))) (node (node (lf 774711505958748292) (lf 1116992772072472630) (lf 8117450194722365145136) (lf 774711505958748292)) (node (lf 140200551833775) (lf 9371909855430677545006) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 8855473103149164445786) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 792710503452639244) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8117423153333391573004) (lf 1335429)) (node (lf 127005875364007) (lf 1144026464464650316) (lf 8117459206319666413624) (lf 127005875364007)) (node (lf 13624729795) (lf 819754093462863924) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 1144046255204073572) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3375445) (lf 8117360107336654782484) (lf 11476770955)) (node (lf 26941189316623) (lf 119855827943514) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504331) (lf 123157516763190) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 124804636344342) (lf 1941675) (lf 1941675))) (node (node (lf 10182836929063844724740) (lf 3473789) (lf 936833390257373210) (lf 10182836929063844724740)) (node (lf 11363464596172608782372) (lf 9371729710346070769708) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1080978823225868432) (lf 8855419052257054507084) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 1022418281489170468) (lf 2023651) (lf 2023651))) (node (node (lf 10403111055) (lf 1035923580733145134) (lf 7674692301558441803812) (lf 10403111055)) (node (lf 12416639129) (lf 9372062976718496792620) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 126458870415444) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114734817) (lf 1022431477373730878) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1155205) (lf 3260721) (lf 936826793187606542) (lf 1155205)) (node (lf 466985) (lf 131950455947342) (lf 7969930291925018607676) (lf 466985)) (node (lf 112163408068740) (lf 9371864822732938641460) (lf 112163408068740) (lf 112163408068740)) (node (lf 13134568224772871192612) (lf 846753702403866636) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13758734477) (lf 3490139) (lf 8191210134026410508308) (lf 13758734477)) (node (lf 105015105872015) (lf 131956428824688) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 8855401025763917086774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893029) (lf 1130524462816133142) (lf 893029) (lf 893029))) (node (node (lf 14429642899) (lf 783720896249823239) (lf 8191345245313766752282) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 1008906383632285740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 9372026965513663807564) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1022425978204897318) (lf 8523800679) (lf 8523800679))) (node (node (lf 158331889188880) (lf 123157382332421) (lf 6936804525309719674918) (lf 158331889188880)) (node (lf 3422904347) (lf 9150404811357684154414) (lf 3422904347) (lf 3422904347)) (node (lf 52232909905947) (lf 8486484176279750525014) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 1022439174492110918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 3391803) (lf 7674701296663068655630) (lf 335879)) (node (lf 11611234443) (lf 9060515924) (lf 7674737355146901635140) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1008926175378751540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121016421) (lf 1022418280012775438) (lf 8121016421) (lf 8121016421))) (node (node (lf 2214731789) (lf 3457383) (lf 6789140491931134230550) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 136348502524004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8117504253868195217548) (lf 1116992771199893558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 990876587061379098) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 936849882931986464) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 1144008871808450604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 119853479051342) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1022439173015715888) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 981884783251111990) (lf 7674674293757002055728) (lf 1351717)) (node (lf 4228309039) (lf 1144009971320078382) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 9150666042126304673878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 6936615359831718608908) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646725) (lf 3211591) (lf 792714901499150356) (lf 1646725)) (node (lf 130304007577765) (lf 123159664713814) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270279) (lf 9371981916323250487348) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605524254760) (lf 1022413882368851988) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 3422724115) (lf 3506545) (lf 7010609507207108591638) (lf 3422724115)) (node (lf 450611) (lf 1144046255673950320) (lf 450611) (lf 450611)) (node (lf 1712209) (lf 963882476215369804) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 107758783856672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 918829986595848199) (lf 999906875724562464) (lf 14698111115)) (node (lf 31339772813337) (lf 9150566939844758159404) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 1117024657037197390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502122044) (lf 882808887701962812) (lf 25502122044) (lf 25502122044))) (node (node (lf 1368103) (lf 1144014369366392839) (lf 8191246178216592326704) (lf 1368103)) (node (lf 12819341489) (lf 8855419035764380090414) (lf 12819341489) (lf 12819341489)) (node (lf 1576312102422495310) (lf 9372026973210245202010) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3375385) (lf 999876089398689804) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 7231916387398939181068) (lf 155655)) (node (lf 88859811120682653817520134) (lf 963882479503720524) (lf 7010609525898806263864) (lf 88859811120682653817520134)) (node (lf 12685090993) (lf 1080987067549089838) (lf 12685090993) (lf 12685090993)) (node (lf 15101321435) (lf 139653010145380) (lf 15101321435) (lf 15101321435))) (node (node (lf 1646745) (lf 3457357) (lf 990873288056242196) (lf 1646745)) (node (lf 130303739076749) (lf 1080981567239487574) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 7896125297933001785398) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1022421578950361108) (lf 909411) (lf 909411))) (node (node (lf 10134659219) (lf 3539315) (lf 7305793441184017317910) (lf 10134659219)) (node (lf 12148170915) (lf 1144050653250650119) (lf 12148170915) (lf 12148170915)) (node (lf 12396576851988690042896) (lf 1117004865827668044) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 114355853721632) (lf 974899) (lf 974899))) (node (node (lf 14832328845) (lf 95666572001326) (lf 999913472794427424) (lf 14832328845)) (node (lf 66524279119897) (lf 1117015864433901612) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798001593970114710) (lf 1035945568885194836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 1022431477239513148) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335435) (lf 3309863) (lf 8117504218126684389388) (lf 1335435)) (node (lf 8486322024707295297670) (lf 117656804573262) (lf 8191327247407931654200) (lf 8486322024707295297670)) (node (lf 55531042021443) (lf 8486322028001467220020) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764496) (lf 138001326563388) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7969822183543728963604) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1117012563281772634) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 981884780365381686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 1130500273559961622) (lf 1859787) (lf 1859787))) (node (node (lf 12147957909) (lf 3408255) (lf 8191147086930162090010) (lf 12147957909)) (node (lf 103915996995749) (lf 7896017206044386557996) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 1080987069562355788) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1022425978070679588) (lf 1859795) (lf 1859795))) (node (node (lf 14966841499) (lf 1116988374160179246) (lf 8117450188125295378468) (lf 14966841499)) (node (lf 12416622745) (lf 8043591159733843034158) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570696) (lf 131948912345172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2040033) (lf 1022425980218163268) (lf 2040033) (lf 2040033)))) (node (node (node (lf 122887) (lf 3473717) (lf 8117315068041846112270) (lf 122887)) (node (lf 12416524453) (lf 139647037456462) (lf 8191345264005464424508) (lf 12416524453)) (node (lf 56630687948871) (lf 1144013269854961716) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 1022431474018287628) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 8191327227616722354196) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 139653010145285) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 8486484158687564480566) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1022408385213284378) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 819749699241558060) (lf 891803990382395424) (lf 2214797335)) (node (lf 1499191) (lf 8043699245025388494892) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 126450682986574) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1130525563401519142) (lf 7986667575) (lf 7986667575))) (node (node (lf 158331889188880) (lf 1116991672560844852) (lf 7674701309857208188966) (lf 158331889188880)) (node (lf 1414164371210584090) (lf 918829988206706734) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 12765570287955624935450) (lf 1035951073959657558) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260681) (lf 1022438075651555408) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3162431) (lf 8117459183229922230286) (lf 598033)) (node (lf 24741897609229) (lf 131948912214023) (lf 8191345269503022563398) (lf 24741897609229)) (node (lf 5436416071) (lf 123157382725684) (lf 5436416071) (lf 5436416071)) (node (lf 8121016393) (lf 1022425976594284558) (lf 8121016393) (lf 8121016393))) (node (node (lf 5436219409) (lf 3342697) (lf 7674593214670058078230) (lf 5436219409)) (node (lf 11879702673) (lf 1080990361923141639) (lf 11879702673) (lf 11879702673)) (node (lf 52232238784583) (lf 9372026953419035902006) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 96763667415072) (lf 16175194343) (lf 16175194343))) (node (node (lf 972878684850667668) (lf 1116987274514333740) (lf 990895278289027104) (lf 972878684850667668)) (node (lf 135802102669463) (lf 1116987273641623596) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 15033204814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130777) (lf 1022424879901212728) (lf 16712130777) (lf 16712130777))) (node (node (lf 88253503491431971867082756) (lf 123157517230134) (lf 8191201142220318539824) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 1080959575597416494) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1080987070501879898) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 8191020978444014092300) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3326241) (lf 8117396131735627300876) (lf 286731)) (node (lf 127004935774371) (lf 1035940073541779532) (lf 7674701319752812838968) (lf 127004935774371)) (node (lf 104466222612656) (lf 1116988373153382446) (lf 104466222612656) (lf 104466222612656)) (node (lf 14967070935) (lf 1117024664016584816) (lf 14967070935) (lf 14967070935))) (node (node (lf 1006739467) (lf 3457359) (lf 8117306064141126238228) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1144031961552699399) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107553867) (lf 8486421108292781178934) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1130517865612050452) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 3449251) (lf 8117459187627968741398) (lf 10403111059)) (node (lf 819754100241744018) (lf 7527055302971760164908) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709085556937) (lf 8486466156383682871372) (lf 123709085556937) (lf 123709085556937)) (node (lf 1666396739890462770) (lf 124809065988128) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14832607381) (lf 963865986829303854) (lf 8191102056431446442020) (lf 14832607381)) (node (lf 11511308765289750265880) (lf 1116987273641754668) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426882073) (lf 123159932780628) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884494345342271550) (lf 1022438074309378108) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597603) (lf 3457325) (lf 6493920524759159963662) (lf 1597603)) (node (lf 3825541159) (lf 15033491534) (lf 8117423179721670639676) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 918833285667848244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 1022401787203895308) (lf 811075) (lf 811075))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 7231970434992514236436) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 1144034160575987719) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625501773) (lf 1080963973643927606) (lf 59929625501773) (lf 59929625501773)) (node (lf 1663147) (lf 1022421579084578838) (lf 1663147) (lf 1663147))) (node (node (lf 10256632912558071889926) (lf 3539327) (lf 7969849208440028119066) (lf 10256632912558071889926)) (node (lf 103916265447573) (lf 8855247897879028072492) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151171) (lf 1080976068271964236) (lf 5839151171) (lf 5839151171)) (node (lf 16712114357) (lf 1022438072698765348) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966841487) (lf 819754097153851444) (lf 8117504231320823922724) (lf 14966841487)) (node (lf 9150418326558640242840) (lf 9371756733043346669614) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150593986187843141784) (lf 1117019159478976596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195139) (lf 1130524465903140932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1171591) (lf 3473719) (lf 8117360104038119899150) (lf 1171591)) (node (lf 3154485291) (lf 119855827861588) (lf 8117459209618201296958) (lf 3154485291)) (node (lf 98531217821735768226848774) (lf 1080962874132299828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1022398488803180558) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11745222795) (lf 3391845) (lf 738672804677025814) (lf 11745222795)) (node (lf 26941189365801) (lf 126452763508836) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306960662733) (lf 123157516943414) (lf 130306960662733) (lf 130306960662733)) (node (lf 131957301805228) (lf 1022420479841370138) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 846773490995822624) (lf 3825410069)) (node (lf 65425170178103) (lf 9150503889449974857772) (lf 65425170178103) (lf 65425170178103)) (node (lf 12544200348022960848916) (lf 123159664312398) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130743) (lf 1022421580829409328) (lf 16712130743) (lf 16712130743))) (node (node (lf 87650737709102135901454371) (lf 918834388467810358) (lf 8191246172719034187814) (lf 87650737709102135901454371)) (node (lf 499757) (lf 9371864819434403758126) (lf 499757) (lf 499757)) (node (lf 122610379350219) (lf 1035945568885309526) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 1022439175700070488) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3178821) (lf 8191345238716696985614) (lf 1187975)) (node (lf 59926672416781) (lf 139646433132549) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973286981) (lf 1144037462735044660) (lf 5973286981) (lf 5973286981)) (node (lf 8121000009) (lf 1022439170734014478) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879456909) (lf 3506539) (lf 8117360108436166410262) (lf 11879456909)) (node (lf 16174686381) (lf 1144040757645852677) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534087) (lf 981896874993238092) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114718383) (lf 124806918242336) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270064574753816586) (lf 1144008872278605868) (lf 936853181466918944) (lf 1270064574753816586)) (node (lf 9076653869361651925158) (lf 8855401020266358947884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 139653010145358) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114361) (lf 972878681226281016) (lf 16712114361) (lf 16712114361))) (node (node (lf 99517413499043) (lf 1080963975053443126) (lf 8117423173124600873008) (lf 99517413499043)) (node (lf 17114325167) (lf 963865984480493614) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1080983764853358682) (lf 15101305037) (lf 15101305037)) (node (lf 3326229) (lf 8117243009348296425484) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 8117414146134136815628) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1117004865827602439) (lf 7969876246530466807864) (lf 100617059360931)) (node (lf 13356277955) (lf 9372026949020989390894) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 1117019159478976612) (lf 15101321437) (lf 15101321437))) (node (node (lf 1812062219) (lf 3244369) (lf 7010555462912068419604) (lf 1812062219)) (node (lf 1433647) (lf 119853479051269) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 100061195911222) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 1130525562193559572) (lf 1941731) (lf 1941731))) (node (node (lf 1220629) (lf 3391869) (lf 8191327228716233981974) (lf 1220629)) (node (lf 33538930286613) (lf 783720899873718316) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 1008926176989364300) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 138003608223776) (lf 2007251) (lf 2007251))) (node (node (lf 120958896783508) (lf 123156979630087) (lf 7674674287159932289060) (lf 120958896783508)) (node (lf 101717107974297) (lf 9371981911925203976236) (lf 101717107974297) (lf 101717107974297)) (node (lf 103972048106303450790821912) (lf 1117012562409111636) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9408965512754617893054) (lf 1022424880303865918) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3178801) (lf 8191029986742780477454) (lf 172037)) (node (lf 335909) (lf 126452897726542) (lf 8191237177614407335996) (lf 335909)) (node (lf 112713432342723) (lf 8486421107193269551156) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859747) (lf 1022408384273760268) (lf 1859747) (lf 1859747))) (node (node (lf 13758472331) (lf 3391835) (lf 7674701299961603538964) (lf 13758472331)) (node (lf 131403519221927) (lf 126458870415367) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 1008923976489680950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 925805) (lf 1130517865746268182) (lf 925805) (lf 925805))) (node (node (lf 12282175639) (lf 126452897726469) (lf 8117504225823265783834) (lf 12282175639)) (node (lf 103915996881045) (lf 819749695819005996) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 1022420480646676518) (lf 8121147495) (lf 8121147495))) (node (node (lf 122058542629006) (lf 963869285229969460) (lf 6789194543922755797030) (lf 122058542629006)) (node (lf 4093992987) (lf 1008906383766503470) (lf 4093992987) (lf 4093992987)) (node (lf 52233044189211) (lf 1144050653250650196) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326211) (lf 1022435875957178438) (lf 3326211) (lf 3326211)))) (node (node (node (lf 57349) (lf 3309881) (lf 7010609502809062080526) (lf 57349)) (node (lf 352267) (lf 6711574533) (lf 8117540274411494113342) (lf 352267)) (node (lf 127008023044291) (lf 8855401024664405458996) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 1022407284896333838) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731791) (lf 3539301) (lf 972859988789952534) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 131950455947364) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793800333) (lf 1144037462869262390) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 1022431474957811738) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 123156846141484) (lf 936845484885409824) (lf 5973155865)) (node (lf 93694038668630720082395158) (lf 123156845674540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775721031) (lf 1117010363385823310) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 972874283179769904) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 100064484294710) (lf 8191345251910836518950) (lf 11476983971)) (node (lf 1548461) (lf 123156979892270) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675162) (lf 8855473100950141190230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 1130525567025397852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3293509) (lf 7969669061156398088212) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 981902375437156438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 729161) (lf 1144013269855141940) (lf 729161) (lf 729161)) (node (lf 13282160192310947151912) (lf 137998641659924) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1204243) (lf 3408241) (lf 7674674279463350894614) (lf 1204243)) (node (lf 1466419) (lf 1117024657909678192) (lf 1466419) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 1080976068271784012) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 104460248924192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 819750793317302279) (lf 936856480001851424) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 981879283478380588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 139646433263694) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 1130524465097834552) (lf 2056411) (lf 2056411))) (node (node (lf 810740302977712260) (lf 1116992771199516679) (lf 8191237171017337569328) (lf 810740302977712260)) (node (lf 17114325175) (lf 1008926174976098350) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 9150621008329054142554) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 828739301008474124) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 8191210129628363997196) (lf 1597573)) (node (lf 6715398561535624495238) (lf 1144026463994478599) (lf 8191246182614638837816) (lf 6715398561535624495238)) (node (lf 14161600707) (lf 819754093865517108) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 1144050653250650212) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624254603) (lf 3424597) (lf 8191147083631627206676) (lf 13624254603)) (node (lf 61026184060967) (lf 1035947769988956250) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 100062269653046) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 137998775877654) (lf 1958115) (lf 1958115))) (node (node (lf 10182981044251920580612) (lf 3506557) (lf 999883785980084250) (lf 10182981044251920580612)) (node (lf 11363464596172608782356) (lf 6715425585324827770924) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1080987069898653840) (lf 9150566957436944203852) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023635) (lf 846766896543399972) (lf 2023635) (lf 2023635))) (node (node (lf 12819062935) (lf 1035923580867362862) (lf 8117414159328276348964) (lf 12819062935)) (node (lf 16711622839) (lf 7527082325669036064814) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 131956428636244) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089201) (lf 1130517868430622782) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1220741) (lf 3309873) (lf 990869989521358862) (lf 1220741)) (node (lf 11342766245) (lf 136348368306254) (lf 8117504244514963456060) (lf 11342766245)) (node (lf 112163609419908) (lf 123157382545460) (lf 112163609419908) (lf 112163609419908)) (node (lf 1892455) (lf 1022420478901846028) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 8191237155624174780436) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 136354475212805) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 9150548930943806783542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 1022439171270885398) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429905047) (lf 783720902222528556) (lf 792723697592205344) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 819749696892747820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 9372062994310682837068) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 1022431475763118118) (lf 8523800663) (lf 8523800663))) (node (node (lf 158331889188880) (lf 123157382996020) (lf 7674674288259443916838) (lf 158331889188880)) (node (lf 1414164371881738282) (lf 9371765740242601426990) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 52232909840411) (lf 8855419057754612645974) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1130525565549002822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3440955) (lf 8117423154432903200782) (lf 598023)) (node (lf 11745452195) (lf 126452763508820) (lf 8191291225207982391364) (lf 11745452195)) (node (lf 1035945575462789254) (lf 8486484157588052852788) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6913040457) (lf 846754801915494414) (lf 6913040457) (lf 6913040457))) (node (node (lf 3288473613) (lf 3506535) (lf 7674584207470803320854) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 139646433263621) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707800064226900869260) (lf 1144014369366769718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 1022438072027676698) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 1035922479140667399) (lf 990893079265738784) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 123156845723692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317907527) (lf 1035947767908483150) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147481) (lf 1130525564072607792) (lf 8121147481) (lf 8121147481))) (node (node (lf 55528894275619) (lf 981884783385329718) (lf 8117396151526836600880) (lf 55528894275619)) (node (lf 8523341879) (lf 963865983540953134) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 9372026971011221946454) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7674485122781442850828) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253521) (lf 3227975) (lf 828743699054985236) (lf 1253521)) (node (lf 103915728511117) (lf 117656670470230) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 9150666023434607001652) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 1130500273425743892) (lf 909421) (lf 909421))) (node (node (lf 5570207763) (lf 3359091) (lf 8117414151631694954518) (lf 5570207763)) (node (lf 3691405347) (lf 1144046255204073479) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434573) (lf 123158993207372) (lf 62127843434573) (lf 62127843434573)) (node (lf 16174948529) (lf 124807723647008) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094669) (lf 95666437734446) (lf 936857579513495584) (lf 10403094669)) (node (lf 66524279136309) (lf 9371927868729675431980) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 1144046255204073550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914457788476) (lf 1022424880169648188) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 30239724216359) (lf 1144014369970962486) (lf 8117504237917893689392) (lf 30239724216359)) (node (lf 1564861) (lf 9150566940944269787182) (lf 1564861) (lf 1564861)) (node (lf 1576329145188302934) (lf 9372063002007264231514) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3162395) (lf 7674584201973245181964) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 7674638245168773726220) (lf 286727)) (node (lf 88859811120685952419553286) (lf 981896878013235276) (lf 7969840217733447778360) (lf 88859811120685952419553286)) (node (lf 1548473) (lf 1117015864568119342) (lf 1548473) (lf 1548473)) (node (lf 15101321431) (lf 1080990369439416422) (lf 15101321431) (lf 15101321431))) (node (node (lf 1646761) (lf 3490125) (lf 999880487445200916) (lf 1646761)) (node (lf 130304812884109) (lf 1117010364258517078) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 8043699250522946633782) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 1022424877485293588) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 3252619) (lf 8117450180428713984022) (lf 10403094675)) (node (lf 12148170899) (lf 1144050653854679160) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 1144026463994544204) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 124808529051680) (lf 811091) (lf 811091))) (node (node (lf 14832607387) (lf 963865983540641797) (lf 990910671452045344) (lf 14832607387)) (node (lf 11511025036863824265240) (lf 1144037462198173740) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777753) (lf 1080981565829988436) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 972880880249536572) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597579) (lf 3326247) (lf 8191291194421656813580) (lf 1597579)) (node (lf 1384489) (lf 119855693643854) (lf 8191345261806441168952) (lf 1384489)) (node (lf 46734412161093) (lf 9150404814656219037748) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1022395190134030348) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3178841) (lf 8117396136133673811988) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 1117012563415990362) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 51132458688525) (lf 123157516812342) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859755) (lf 1022418280549646358) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 3441023) (lf 8191183115727181119514) (lf 810731505810817156)) (node (lf 103915996995733) (lf 8043591158634331406380) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 1117015866581385292) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1022431475628900388) (lf 1859763) (lf 1859763))) (node (node (lf 12819030159) (lf 1144009971790233646) (lf 8191237164420267802660) (lf 12819030159)) (node (lf 16711622837) (lf 1008905284254859310) (lf 16711622837) (lf 16711622837)) (node (lf 1008925627905540248) (lf 136347495727188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1974497) (lf 1022431477776384068) (lf 1974497) (lf 1974497)))) (node (node (node (lf 188423) (lf 3522869) (lf 8191102044336818536462) (lf 188423)) (node (lf 12416589993) (lf 117656670355540) (lf 7674728344649111994430) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 981883680853753908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 1022435872064864268) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863934074886) (lf 3342687) (lf 8191345242015231868948) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 139653010202750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 8855419040162426601526) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 1022413882771505178) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 94566926106668) (lf 936839987327189024) (lf 3825410071)) (node (lf 34638441930803) (lf 1008918478260371500) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544200349672429731908) (lf 131948912214094) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114800375) (lf 1022418282294476848) (lf 17114800375) (lf 17114800375))) (node (node (lf 1335331) (lf 1144013269854748677) (lf 8117423167627042734118) (lf 1335331)) (node (lf 1548349) (lf 8486421103894734667822) (lf 1548349) (lf 1548349)) (node (lf 12765561280206010400794) (lf 1080987070233444438) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293449) (lf 1130524466708447312) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3350935) (lf 8191246159524894654478) (lf 335897)) (node (lf 33538393350181) (lf 131950455947348) (lf 8117540284307098763344) (lf 33538393350181)) (node (lf 5973286983) (lf 1035951071677956148) (lf 5973286983) (lf 5973286983)) (node (lf 8121098341) (lf 1022431474152505358) (lf 8121098341) (lf 8121098341))) (node (node (lf 9731956877) (lf 3359083) (lf 8191102048734865047574) (lf 9731956877)) (node (lf 16174686383) (lf 1080990363466727526) (lf 16174686383) (lf 16174686383)) (node (lf 44535523106831) (lf 9372062982216054931510) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 124806381305888) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 1116987273641295879) (lf 999902477677985824) (lf 1269787)) (node (lf 100617327796375) (lf 1144008871808499756) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110882003) (lf 126458870415438) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130745) (lf 1022425979412856888) (lf 16712130745) (lf 16712130745))) (node (node (lf 88255274378863047984037892) (lf 100064484425782) (lf 7305766433879904206896) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 1144009971320127534) (lf 1564855) (lf 1564855)) (node (lf 123709890977997) (lf 1117015867520909402) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227925) (lf 675616912067182604) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3359011) (lf 8191183108030599725068) (lf 548875)) (node (lf 100617059377319) (lf 1080976069681348684) (lf 7969849224932702535736) (lf 100617059377319)) (node (lf 1597507) (lf 1144009971320258606) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 1144046261780856944) (lf 17114587355) (lf 17114587355))) (node (node (lf 1812045835) (lf 3490127) (lf 8191093040436098662420) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 1144031962157006934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 8855355989767643299894) (lf 5302214667) (lf 5302214667)) (node (lf 614443) (lf 1022435872601735188) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 3187075) (lf 8191246163922941165590) (lf 12013723795)) (node (lf 1482805) (lf 783720898397323308) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 8855401037858544992332) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 120952923586592) (lf 2023669) (lf 2023669))) (node (node (lf 14832607373) (lf 981880385204600878) (lf 6789194542823244169252) (lf 14832607373)) (node (lf 11511308765289616048152) (lf 1144008871808630828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 119853479051348) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783983) (lf 999902478013808700) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 6124994650483552600078) (lf 7158066364012550996100)) (node (lf 335911) (lf 8926298190) (lf 8191210156016643063868) (lf 335911)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 76972457984012) (lf 811043) (lf 811043))) (node (node (lf 9887797121270128132100) (lf 3293529) (lf 7969840197942238478356) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 1144034161180262490) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140365) (lf 1116992771199762486) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 1022424877619511318) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 95666437472263) (lf 8191210137324945391642) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 9371756731943835041836) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 1117004865827799116) (lf 6107586627) (lf 6107586627)) (node (lf 16645005492) (lf 1022413883576811558) (lf 16645005492) (lf 16645005492))) (node (node (lf 104463940632718) (lf 918833288956182580) (lf 8117540260117842952228) (lf 104463940632718)) (node (lf 4228358195) (lf 819750794927980590) (lf 4228358195) (lf 4228358195)) (node (lf 1117015867454455960) (lf 1144040757645852756) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227907) (lf 1022439174357893188) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3211577) (lf 7305739393590442262542) (lf 1237127)) (node (lf 368683) (lf 15033475156) (lf 8191246185913173721150) (lf 368683)) (node (lf 98531217821735768159698950) (lf 1116991671688134708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 1022399588314824718) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 783705509597364358) (lf 3424613) (lf 792716001010778134) (lf 783705509597364358)) (node (lf 62125695688749) (lf 126452897726564) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510062301325) (lf 1035951071812173878) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1022421579353014298) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 981879285692973100) (lf 855780690384781344) (lf 5972893717)) (node (lf 31339772698647) (lf 9371864818334892130348) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200349672429617172) (lf 117654455763022) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783975) (lf 1022424879364341808) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 100064484245558) (lf 8117504232420335550502) (lf 11208532131)) (node (lf 4094074925) (lf 95663149400110) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350171) (lf 1080981565830103126) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 1130525566756962392) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3195205) (lf 675621310113693716) (lf 1253511)) (node (lf 33538124849165) (lf 139646903238740) (lf 33538124849165) (lf 33538124849165)) (node (lf 598085) (lf 1035926877187637300) (lf 598085) (lf 598085)) (node (lf 8120999977) (lf 1022401787740766228) (lf 8120999977) (lf 8120999977))) (node (node (lf 14026940557) (lf 3539307) (lf 8191147084731138834454) (lf 14026940557)) (node (lf 16174686377) (lf 1144040758115811430) (lf 16174686377) (lf 16174686377)) (node (lf 43435743043599) (lf 123158993158220) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 138001057775648) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 1144008871808172039) (lf 972881979022753824) (lf 1269907)) (node (lf 9076653869361651925142) (lf 9150548925446248644652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653084887) (lf 126450683117646) (lf 135804653084887) (lf 135804653084887)) (node (lf 16711884985) (lf 1022435875017654328) (lf 16711884985) (lf 16711884985))) (node (node (lf 99517413531813) (lf 1080963973643681799) (lf 8191210149419573297200) (lf 99517413531813)) (node (lf 2089151) (lf 8855401021365870575662) (lf 2089151) (lf 2089151)) (node (lf 123160135155916) (lf 1117012562409193562) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162391) (lf 8191029985643268849676) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 8191201122429109239820) (lf 1138821)) (node (lf 127005338427555) (lf 1117004866834595916) (lf 8117450199120411656248) (lf 127005338427555)) (node (lf 13624713411) (lf 9372062977818008420398) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 1144040757645852772) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9597722763) (lf 3260753) (lf 7305703368091958116372) (lf 9597722763)) (node (lf 26941189349415) (lf 119855693725786) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 963870381587415094) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 1022401787874983958) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122323) (lf 3416479) (lf 8191345243114743496726) (lf 46732801122323)) (node (lf 31339638464533) (lf 8855220876281263800364) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 981896875664425036) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007219) (lf 1022408385884373028) (lf 2007219) (lf 2007219))) (node (node (lf 120958896783500) (lf 123156980359214) (lf 8117396144929766834212) (lf 120958896783500)) (node (lf 136901614297269) (lf 9150666019036560490540) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900403601495359512) (lf 1144034160575987796) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800369) (lf 1022425979815510078) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 303109) (lf 3211569) (lf 792711602964267022) (lf 303109)) (node (lf 3825606697) (lf 131950321729614) (lf 8117459208518689669180) (lf 3825606697)) (node (lf 918844288368394372) (lf 8855355988668131672116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693605) (lf 1022413881831981068) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611021453) (lf 3440987) (lf 7969849205141493235732) (lf 11611021453)) (node (lf 105015240155279) (lf 126458870685798) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 963870382527004726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 1022435872735952918) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 139646903238663) (lf 8117540254620284813338) (lf 14429659287)) (node (lf 134702322458773) (lf 7896026213243641315372) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 9371981929517390020684) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 1022421580158320678) (lf 8121147479) (lf 8121147479))) (node (node (lf 122058542596238) (lf 981883683739484212) (lf 8117360117232259432486) (lf 122058542596238)) (node (lf 4228276267) (lf 819750796404375598) (lf 4228276267) (lf 4228276267)) (node (lf 51133398278171) (lf 1008926177660452950) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 1022438074980466758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139271) (lf 3326265) (lf 8117414147233648443406) (lf 139271)) (node (lf 11745468587) (lf 8926298196) (lf 8191327250706466537534) (lf 11745468587)) (node (lf 963880284776317062) (lf 9150548929844295155764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870067985174806694) (lf 1022408384407977998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3408231) (lf 990874387567869974) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 136348368306276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130305886822541) (lf 1035927976699265078) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 972862188551864346) (lf 7584210991) (lf 7584210991))) (node (node (lf 84628054252200188107210772) (lf 94566926286892) (lf 990888681219162144) (lf 84628054252200188107210772)) (node (lf 93696104730989123407855654) (lf 94564711514156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317923927) (lf 1144031961552699470) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577781943) (lf 1022435874480783408) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 100064618512438) (lf 6936804530807277813808) (lf 12013854883)) (node (lf 12685058221) (lf 95664223141934) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 9150621006130030886998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 639588115048153100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3342661) (lf 8191029990041315360788) (lf 1253509)) (node (lf 103915728511141) (lf 981902375571374166) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 8855473082258443518004) (lf 13490512069) (lf 13490512069)) (node (lf 13282196221107966115880) (lf 1022407285298987028) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1543675923) (lf 3457393) (lf 8117396137233185439766) (lf 1543675923)) (node (lf 3691421747) (lf 1117024658043895920) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 1117004865827618892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194289) (lf 124807320944672) (lf 16175194289) (lf 16175194289))) (node (node (lf 14698111115) (lf 819750798753185838) (lf 972885277557686304) (lf 14698111115)) (node (lf 1515577) (lf 8486484153190006341676) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1117019159478976590) (lf 118211661586583) (lf 118211661586583)) (node (lf 25502253148) (lf 855787289937690684) (lf 25502253148) (lf 25502253148))) (node (node (lf 810742502000967812) (lf 1144014369366392837) (lf 7674737344151785357360) (lf 810742502000967812)) (node (lf 17114325167) (lf 981880382990008366) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 9371981937213971415130) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 936825693675978764) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 7674728317161321299980) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8926167118) (lf 8117504242315940200504) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 7896026217641687826484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 9372026979807314968678) (lf 15101305049) (lf 15101305049))) (node (node (lf 10403045515) (lf 3473749) (lf 7010591491709087449108) (lf 10403045515)) (node (lf 34637904994319) (lf 1035947770123173978) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140427) (lf 1080963973643878454) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056431) (lf 1022407285433204758) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 8191093043734633545754) (lf 83418980840614172431630340)) (node (lf 11363464594523139899412) (lf 7527082324569524437036) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1080987069898621072) (lf 9371927886321861476428) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023603) (lf 1022420480512458788) (lf 2023603) (lf 2023603))) (node (node (lf 14966546583) (lf 1080959577006932014) (lf 7674701308757696561188) (lf 14966546583)) (node (lf 136901614297257) (lf 810743595673223214) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709622509721) (lf 136354475212884) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089185) (lf 972881979761164350) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1351813) (lf 3326257) (lf 999877188910317582) (lf 1351813)) (node (lf 11879653543) (lf 136348502523982) (lf 8191291220809935880252) (lf 11879653543)) (node (lf 1630279) (lf 1035926877187457076) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1022421578413490188) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3162463) (lf 8117459186528457113620) (lf 1171471)) (node (lf 7010555477762724118670) (lf 136354475319416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 9371909859828724056118) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1130525562327777302) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 810742494416699397) (lf 936838887815544864) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 8855256905078282829868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076869) (lf 117653516222542) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 1022435873809694758) (lf 8523800631) (lf 8523800631))) (node (node (lf 19327623192) (lf 98962757812231) (lf 7010609516003201613862) (lf 19327623192)) (node (lf 1414164371881738266) (lf 7896125293534955274286) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 50033349713947) (lf 9150566962934502342742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 972891875365814352) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335877) (lf 3473723) (lf 8191210130727875624974) (lf 335877)) (node (lf 11745452171) (lf 126452897726548) (lf 8191345268403510935620) (lf 11745452171)) (node (lf 1035945575395639430) (lf 8855419039062914973748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098343) (lf 1022420479036063758) (lf 8121098343) (lf 8121098343))) (node (node (lf 5435957261) (lf 3228009) (lf 8191093041535610290198) (lf 5435957261)) (node (lf 11879702701) (lf 139646903238756) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 9150620988537844842550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1130525562596212762) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 1080958477495304236) (lf 999900278654697504) (lf 12416393365)) (node (lf 101717107957911) (lf 94564711563308) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1080983764853276750) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147449) (lf 846777891659677752) (lf 8121147449) (lf 8121147449))) (node (node (lf 29140078370853) (lf 123157516566533) (lf 8191183127821809025072) (lf 29140078370853)) (node (lf 8523341871) (lf 981880382318870574) (lf 8523341871) (lf 8523341871)) (node (lf 51133398294605) (lf 9372062999808240975958) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293455) (lf 666609712812425228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384593) (lf 3293511) (lf 882786895388737556) (lf 1384593)) (node (lf 130304812916909) (lf 117656804687958) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 1022418280415428628) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3391859) (lf 8191201127926667378710) (lf 1812127763)) (node (lf 417827) (lf 1144046255808168048) (lf 417827) (lf 417827)) (node (lf 44535523155985) (lf 112156897607756) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919390896) (lf 108858295500832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12684845205) (lf 95662746484743) (lf 990900775847247904) (lf 12684845205)) (node (lf 66524279136297) (lf 123156845854764) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 1144050653250650190) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914457788476) (lf 891816086956720188) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 56628540203047) (lf 112155421147141) (lf 8117540266714912718896) (lf 56628540203047)) (node (lf 12819308721) (lf 9371927869829187059758) (lf 12819308721) (lf 12819308721)) (node (lf 1576329145188302926) (lf 126458870415460) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3244315) (lf 7305658327697637818380) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p39153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f5e3708920a7ab0534976477f8d7618a44658841122618ec18f85450efd4f4e35d8778a7a30c6c13893cf908a20b647c882ca79b00ec020851109c54be62469276a507094494149218ef24be4490488d91f2223242cc5f50f091ef63de8858a74b150c9d253cb861a1caa9dac72d27694f2612883db07794f1e12783c926014f0e01e803f27854f1601d803f05c2095c14653c3874e4f061e98338a54f4a9c38653b5807a00fc18193b4a77f078c78f539da73a01aa9dec06b273a02c29ddc11925d94ee61ce83e706d92366372865091172364486888aa76f4ca44a348d191f223429dac39d067d4ece40481c28f87241c3e1806aa76322640de886710194dce284937300d54dde035937703c94ebe467890d12314eb60ad808885630ac410f53ab8ada15cc0db53a9914e1fbe48787ee91ff245c47f870c8f8b1f1403553a7837a4e169c287f2a74b4e8408e88a90fcb24443f252bd8bc634a23e6c7cd257a0b729d1c3cb165d4e862368598a73f01ac054939da7021f029cdc80703894e666c685e51a294e5e2f185e119f94e5607b812ea7274e4c6b685f31b954e4e2fa85f71a994e466f4938f9ab217e46db538d85b60e344288838a71706ec970d2e10f99212e486884a92032434480870c9157241c455538990061f5e48787d6a70f06f44559385920e201a9c1c893270324443e6537f869e4bb24a0c3cd079625029bec7cd12221fc29bdc5f50bee353a9bcc83d038a23144055377902a1f023e2c7c5023a23c43f453758b324ba603592e911594dce3e189071129205e4838816a6e32b7c5718088a6df03ac04442f182c60222177c2f105de02229b6c24f079a0f029b5c6e705894da60a381550ac54d9e2d49276a6cb0f049ac85c8a6c714cc20e8456a6c308c40f2535fa68e1764357935d8a7614e412d8259005d4d6e0c39170a6b3218c43488bca6af0f7499a48a5921a22929aac0f101114d4e434886291b723e446d530187ba4c02490c92110b24d463c3934f8e0a0ef29a6d2a312254d2e34b869307ea49b2444c92311114c263159308a6931cec36c8784a68f1a9439285d88ffb243c3fe534590124d0e974806a90a3241c4284855918a21529a0c13501112456369878491d723ac34847b78f6e245299fc4fd0de94cf6364851109bd4c4e36093128f7b1ef44898778a6771e7c64045c3916a22cc2e153398d9602ec14748b391661ef44898776a643248c45945c38b8a170c3439320a66f1b7c3c553358e7e1e2245ac921124a1ef43db8913116a4cd2975c06b25d60e3a99ac5c50b531a043bb45a58b4a02142d445838eb204f41ba457d8b061c742be53338dc21cfc1f08786a6631ddc3dc932f8e761b643c346498c5619223c0c6c10f014cb63188635043d239e3de88e70d2122ee34889131246239a3ddc7bb11754cae36085e3265113be27793298bee1ddc48987bd116624849475327922e22d2992c497092600ba991c4fd0971147628e88b4a61f4c3c49353218e061e1298fc6330c6a00ba98ec5330c1a176a98dc73d0bf21e1298cc91b110b23e444248f5922a245c47a5317a4ea23ca98ac5270bbe1702989c9210f7a244c2f1877691af1b4c3c3485b8eb204f41b747b9a5f22482277c5e1189d0aae315885b10be1edc3dc883111ae23ac15584ef0c914c46394858489df13bc348530f921a2362986c25105494c2e493878491d323a43485309888a192297bc78d25ee0a92983c2ed05154c161ea828aa60702ec148530185f60ef297fc25105f60f1297ec5330eb2183409e8584a5f722cc97cc923122520ce47c8832a5ef20cc47c8928a5eb08743758220a5e7041409352f18e9a0e743b852ef80a211dc96892e6a5db0e3403592eb90a64ba647887c4a5cf105422c4343807e08f40e781f486730ce438b8342a5cb052c07c811b037e4b8e3f292e19222201296fc5330ba94b7606d81ba8213042c084872aa5b70c0c1b752718eae49c296cc4790a354b5e2b3856f0e554b5611c823b22954b4e01e815f01114b46318864b0d5d4b3e0e781f2a593014c9645285879a4a12966c05104ae096410f516b88d245aa965c23f047a0a2a964c41b08ad4b1e0ea8260a58b11cc2379174a58711dc23c84d8a577014495d52c180a2090404452bf892a1aba95ec911106d4aee110802d08b54ae631887730e9e1caa40ac91110294ade11e8051039e088295ac2b12567014411f8222a563003c001800100d6111c3df8879921e21e2957c50d01114ab639e852525574aa43bf89130f7a216447e83bd0d1a1c32954c67f0d061c341de92a79202243442e417b80fa169a0bcc17902f600ba952c5330eea176c24c8458a547248c42c52a185f61cfc1e2929fa5121e1a94ec135036d14763db89248a2f145c040851ca53704f40dc52818c521afc9405299827a15fa94bc7f3120e1f6a94ac40d03b60b2c13852938eea12542ec5291827a06ca947c6df091a1e1438185c0a51b1b0c1e78778a50b4a143de891324fe216c3db892525171e2c33e8778a5132494943c91710b54a1642c8921077e1c143c4528385f20ef2940c1e30c7549fe1e086830ef149f645988b50f7a1edc48989250eee19f43c2527b8d222494474c91711d149e617d83c2a4ef149c2f085c0a4eb248c49052738f7624aa938c6310dd6086c32b526f8836117a936c7530f29) (ReplayFast.packedGroup 6 0x528e29b857ea9431ca42bf42a984a20aa2a4fc8c7124d52760e481e4a93709e40f954998f721deaa4bc11b292b1f943f854938dc21e32a48c8430639523e11a9342a91b1af4a35548b891212eaa44c21b06e9521e06f850b270602b297bc6e125ed521617b8900a9071a3c1e254818c522402a3fc5270e665082a3ec3cb250551ee1bb836ea8f31cd448054778612087aa3ac257051d51ce12b86aea8e3036c058546f83c60c6a5a5c6c1169551b635d86c3171551ae215863aa8d320e4428838ea8cf1ddc3dc8788a8cb1d5439554638d161702a27c6c3289d51863608d24a8bf025c017545d8dda50f2a2dc6c30eed516617b944ca8af162c2b154558b16151aa29c6c127792d2e3618b4aa8a31d54328544f879e1df2a26c62b0e862402a25c0bb0d96095c16f828ea8931fec48954478e0e238aa22c4732887038c9a2d3450375510604380830b5d50fe2018794a87b0fb43ca543b8fca1efaa1cc07d0b5d50de24a9424a86b093c17c83c2a86714942a35431892a17ac2ec4311913a231c480854906221d8aa17c73324f950b649287b70eed50ae35d8776a85307b414554278a4e5082947c495251d509636580bb09bd49f693e85c10d021a1c3bb87b90f0950862f0936724fa17044929420a84721a444a54218d0e1e12a0fc7b90ef15076375864ea837074c0f8541991422472a0bc41508ad505639b9403282710fc32754118dd21d3c327540f8bc21aec994540da64e1702a05c42d10ee01aaa04c8ff1249501e3db8908a80b0b14163825d0441500e295858b24ee158445288b6a80320f43e053ffa77a17129ecc7c1107a0b6a9ded2fb0ef94e56361877ca6cf4c9c3db9366a6c31eb43ec535f82621fbc3da531585ca0b8c04453039142234a97fc6c10eed4a9697d877a91671b042f188b3254314ac2f1929d89121702947c5e70ba5248e2938917891a1702488c2eb05d20222487c7c1107a0b72486c5330ba5242e35d877c920f09441e2490589124c52155c6e30555240e01993bc91fb1dd49af48f980a64a9247bc5f7251d23c61ee92a087431d641d048ef808e4e52476c6c927b10ac602882b091d700dc9b048e58d964c0a470c3db25fd237e1f3929c823700d408d41e7806e079a0f4c03703d1079601b81e4885f00e4217442d807210b2218c039086102b601980ac815f00cc05740a9806602a2055c033015502c601980b08263011c098412f808e04ba099c047026504b6023812c823f00d408f40c1808a0302062c0450189030e02280c28193011406440c7808a031a101c04904050816024820484030124100420980920822090c035024110ce01c8432840f0124103411d806a0472224c04b0891112e025844a888f012c223444f8096113a226c04b0899233648b88cc8ff7248c3fd44139246104a3e3c9230f8d212649188488f6323c43d8487391e221ca411c8f11045206647888188fa323c43e848c991e2238241dc8f110751f7647887dc912f23c444b47af920e1eba43ec90711bd21c648388709043241c41047f3920e1fca3f3c9070fcd21a6483887c908f21a4423482f90d220ba450c8c91141221e464888691c723e447541cd91f20732467c8f911ed231e486890a90872434421489d921a2272462c90d119d219e43388c690ef219c43b48bf90ce2392458c8671161226643388989103219c440486f918a238a41ec8c51079209646288249037231440d47ad92221eb2435c91110dd1eae48787aa90cb243c45f481d921e2192408c90f10391c36482870c901f240c38647fb91fa1c32348c8ef0d211f264768690882721ac20941cd902207323e3c80f0399055e3fd815680d71f2403547c18f8e01aa3dfc7c100d51ed63df806a802b1ed400a47b18f6200523d9c7b300291ebe3d780148f5b1eb400a53fd88561af425d80a705224fee0ed863a90c7218c434892d0f1918ee314863aa7df014c9f753e78c664f9a46cc63111b14f3636393cca6c7014c9b152f580a24bd2979c03d25e54b9e02992e6a6371b7c98d531d8eea4c7296fc77525bd4b3e11e92ce843b014410e421f80a2087a110c05104410896028822488b7014c22d445f80a6117a22cc05308b1115e029845688bb014c22e526f80a649ba3cac7730f2949b63b9926c8447014411141f3807e07ca2ebc7750bad17563ba85d48bb71dd42ed45d38eea174a2ecc7750bb1076631a81d8883f18cc20f40cf809a033a32bc6310cad04fe027813e817b00ec05e4127807a049a32ac6310ca9194e31886528ca318c4328464f8c62193a0f8c03f03e107e601f81f883eb00fc0fa41f7807e07da21bc041086d10ee020843a8873010421c443d808210f29f1c03f27c54f1636493c4a68f1dd49a3532d80a24cb23d5c7ab00294fe605186aea7ef01ac08d87e50f814fd622d8633083a1caa29bc5350a6e00ba9f9c6a727e54e960a7803927494fce35280a5263d4fc60cc8195013202f2939d2370c8e4702447c6df09ee1e34939888ea7df106c22c53ed809a014416153eb8d7e078c138529980a615f21d0c60725310e7e1d0839ea7d345e431c9140a7cf11ec23f841e873f0e7c04453e5a286421c18b915ea7c701c401181f4a0bf417c92984e7249d4f86027805106e94f7e1d38338a7bb09449eb53b98e9a4ee29ebc3df27ad4f6e01d803f078e25049ecc2ed0525)) (q (ReplayFast.packedGroup 6 0x87c01280ceac8f025406056458c723662965d2cb05620dbc110564382a20e22b20c09f263d58e63539638a6ff0e5cad74ead9c7e3d8c79b8ead047600cc06d815126fd58fe027810d2c7b05c498f5613ac263c6c7b083191cfd58ee06a8e66ac730a44a65828eac6f1bcc78356359ce6053c786563390f21122b18c65f1b4502c625580df016158be0c28ec0ac5b050cafac0f7025934ce3188d332bea10ac69c962b8cb234d2699c6670cb634cc2158daa98e718c46378c730cbe31c2b14c3192939589e0a9814b1d1d5896353961f0e4a1c9c31886350e260144965822106864c7c19e83630225588e1b18220ac431fa408e561f807e00ec148561da6861d84429838eac37036cb0cc08f0151532e31a94caac2f05842d756158c62540e6ed95031ba157c6af88c78ac27584c74183131ced584e18a83171e3d584611a822f1e2d583e01c80371e455836239846f1f4d4dde0e49376ac1358243df560b81b6038c72254f18fca53c2b04c7e50241581e26a843aac0b37546e8865f1b9d36166c28d88ac070cbcad756018092011472b55ff812e033aae1c6f32b8557f611c822f1e5d571623d95c4abf7058c23d85aeabf303e49d255f79f8a1bcc7ac4dd58c6237346eb86671ba957d63188db12be7369c32c8dac9a033414680865b19fd57c632c8c7cabdf31c4af6c65b18ed57ae3eb80c0abd3036c04795e7a71602a2af2c4a90a7e33f2ad7c6352b5d578e7b987611f955786aef8dff0cce381aaefc65b0cbe3802aeed2a31081576e7648ec3062e39baaecc6391df9575e0a2812eabab21cc3fa55d38096011c75855d181c2243a6c2c6311b0a196c6c155cf8e361c94318863308b21602ae6c68f0b8d572e77e85431e1957263198438ab8f21bc3e055c58c6218cc2b6845aab870a6ca8955c1a70202a2adfc4c708fa10daadec34f1d3556a601e95a8ab771c6c39386310c6a0dbc1b883f1043d56e63188da91b6619646d755b79e3618e47b255b58c622ac455a8659157156ce1a182c0ab6303bc28c55af848a07d2ad6c927265d4e3e3c19393271d3f367768ee1062e39ca7ddcfbb1f9a156c75e55ab847e087aad4c10701324c7aad3c0f10a3d569636987330f0d4ba69748592ab471a4c34d82c4ab43075c186559f82ba15cc09f559d82ba15ccacdc47b0b552b663b0863915b15666004805900ba164c218959790e622b2acac5770af21caaac9c1c3100a56463f2811aab1f0e34ac6c8512735562e1208220a5e705649795589839e07c2ac3c23f0ca956163658290ab0703b407884dc886b1b1c287843509b9560637e840c8373013c02681b8aaff12542f385d6aafb059c29585c8a843149c2fb9420aaf71cfc3c35579892a174aabbc02903e955d62ee8776a8a71f7440052a1a542178ca295573a83e1e12ab8d2fb0b8d55be3bb92fb122d55b63058794a80f501c3b1556b8eaa15ea42cc73d10b155a61e8833aaacf180c96f55638c064a3a16bc0a92ac60b5aab2c0dd05aa02a4ab1d381106d55863c38689077914f642188c712020c7429e8762aabf1d54327555d8ec2151aaadc8e3101d527ea4f8786aab3234445c5557910e234aaaac3030e55554e12783bcaaa3073c10e554f8e3e0ceaaa6c6030af5552e93a8786aa930c1c091833caa8f0a4c14781ed04b600baaa2c71d0ee1550e09492daaa830f2c3bc5317a62e1e129fdc42127f554fe2999430aa7b2d742f08b72aa7703540dd5539827e043e088810f0e551f8644087e0aa6f097410b95358dd60b02a99d5230f69138e34986a109b9136e271869909b54ec607193b10a0954c608d83872a5f21543f5552d88c6104408e9505085954ae3238202aa53038c9cd552781b600cc0a581210fd21f449a18003015554960ad824106c60eb2a91c7ef0259548601980df0f69547e34d86ad09bd54769c38592aa370cbc093551991021fe2a8bc04b008e443aa8ac6e90f29544e3e0883d05ad25d64d483dd12e9544621688770fa9543e0788520aa1b03bc28f550b825a004410055098bd650daa83c6930d42137aa39c6cb28e5541643b87ecaa0719646eb5501810e01fc28f54ff88d21f0aa63c303298d4c463ac813d2622160a268c7570dd6086c32844c18d321ab4145437389821344357436b86e61c7c1b554fd829e03dc2ad81309497287c2fb8a4aa9f7188c29054c581ce5312a7cc0f7023953de20e856908ad53d60e981f4a9e718742d354f18236002c05454ef8c4616ba1b2c573282d0d7e1b2835f0e551f4e40d87d2a9db205c3e780a8a9d703e408e48c38fba230aa74c13b005d539e3f894e58fca0472a71c00b015553860f494df840a204440954dd90361faaa6dc34f03920812a6ac08d29a953669c087d8a92b046ca4a812ea2d7105421b516988de45a423094d722d5535606194d50fb11ffe07f816d025e1fcc3ff54d7882a10e2a6ad3810155534e04780a902da1ff43e55351a4ea4a8c9a854d18e4e1c6c1b854cf8e021c24a66c78725120ef2a65c24303e9532612281f2a98f1d341b654c5812e02f2a61c5ed284953066cd94bf8bc2378aa5ec5f5285d52ee33e8786a97303fc09654b781ae03548aa54b5812a030aa59c0e301b240daa58c035007200dc84554af8dc2094449054ad9f6a191c79f54ab8f8221bc33d54a98a5614946cb54a78d861de2a52d4070ef5) (q (ReplayFast.packedGroup 6 0x14c22a802eaedb566c327576b89f6136aa9ac21b2a6952263ab9488aed3197c70b5767a446429c2a19216aecb149c2e357638c9e1a8420f5761809e01340db575f9bfa35fc2f98ddeaebb17cc6ee575b9bee37642f98d78aeb316ac0ae816306d55d5e35c8272a81b136c26f80412649213629388fe86af216429585f5281a2492152c25105f607fc1ab82a510662132aa7c70f2a9d50a612c9428aeab0c0c0f6974eaea71bac32857518176065aba7c25d042a07629b1d36325921762ba6c6890f0d5d2e30297498bd25d1eba281790baa175c29d849b005d5d1629c84990ba55d0e24a80bb0d961382957c63114be4c7a289c513255d5d0624c849b02f200bc0918194ae7b5cf439485d2ae7f0ce4260828902fa1762b9ec5d70ba61c5429c833b03da05e2b9dc24d27d55ce6373825705c21b24160834305155cde35d83cb05f24f4cb86d41f12261a24b86573584ae1b2435755638a66558a9ffc4890bc64ffab99c6d70dc236cab98c3c50e16171ab97c6052e5b05cc2ed572b905e247aa0fd41f0f0d5ca6aa0934d28f95c9e6c8848d1a89554e17c83c92aa558c63339630acdb052cb36542d8d6a50b2b88c6b52e215b9e0a596e6ab2f11b4acb5725890259c2b4cc14b2d315c8e0a9951c8b2b053c2ca567588c659d2b42c1472d0902be11480aeace7057cb3956258d2a5892b90c14b25c554c60a69530a8071cdca0153f580a64fd294fc73f253d5be60aa96f8addf11d4b7753a781fe4e9a461c0951185539623394e4ae3f1cccab9571d828a06f2b8dc47d22d5533e34294cea5cb00d497256dd85f65b72abdc6d32af5111e2338446aad30e44ab4565d829a5972b33c0d92ccd59ae06c966aacc711bcb3147d382921f4ab30c0d92cc158a61149628ae330514af4564981d25922b8bc14b0239535606994d4aa5708bca9553678bc24d9a209c62d0825073631781cc8f8f18bc3e357038e9e5c0ab80c15d2e0159be30b966ea93b08a4a4e4435892610d2b1cc6952c71546e0af951aa98f0e5ca63549b8486526aa5bc0d9296d52ce07294b296971ad45a5546d8d6a51b2a25c3d5289523be0a188ee856308fc15855eb81ae0b6caf58834aaa308f4aa854d788ee535aaffc0e72bfd5c5623f95c8aa2b1d3ca8a571388f24fba973c47725cd4b3e01f92cea53f0f7494f9300adbb093c1ee83bca4f718ac93d932ea85b50b4abd4307860e5b72b88d41f2af523f60b388fca8eb0b84a3a570fa6a6247c3bd570da5460ef2b85c4950bd6175a2e2c5f70b895c2635d8d98a6b34d641e157078f3a3682b82c67d0d065332b81c6112a290bc612382f083e3090c0f857018aea04fab7fc47101ca1ed2b7ec4810b555bee23c845c888f15542728446adf31d841c656f7810e020413c949b004a02f2b7ac7550ca95bce0438085043a00a409f53f9808e05243e141e78392079a157c0e9019e0abc9fc40c5801e031212fc25f057a4fe2b78c59d0af95bbe11d81550f855bb636486feadd74b8496e538ba7165ab2b74c5dd032d5b9e2a292e2adcb1a4c351828a9017206c40556e38e961612b70c0eb019d5ac607796b0adbf132cb4856dd860a00bab6dc4152b7d5b660758518adaf1b0424485e30965565eacb842ca8671794a1956d5890e12ca47ac8f50de955a61819568ada718cc31887250e3615ecb68c47908b10b1e06a939a857f0b1c35182bead9f18ac36888e6ad9b1824b65c6111a995b26496878aad8f246cb62c8d10c755b0e299860b0ba55b061c892daad7f1c5c1b756bd8d6a5502b5dc25111e15ae6372864e921b183448655f581ee57d2a7cc14329f15ade9a196b5915a165ab59d3812d155ac626580bcad0b0e2cb42812cab8f571c33b56af895e5ab604680d301555aae2729688ad5300e423593428033008400c816109020222b53d38b01555a9623d8088accf0254b335679828a59e2b51c04b26895a86440806aad3f1274055569d8dde145ab4dc02b2d350a4e047968c85130a2434d8292ad3715cc22b5699811a01949c087e50156109c08e569782625756a8c844aa9cb150c20894fd2baa10c22cac59529ca22a2acbd5970b255a5626c9396ad2711e422b5691882a11dc21b568f88fe169a461c0d909d616d406188c30bfd5a3606f84ab01555a2e04780aaad13119422353a7828a4e9c0975687828e08ec096838d2d0b21543fb55f58286539cafa568381a6030ab40c47b08ad59fe40281c4acfb157c22354ff809653fa198c1d30619005e00b801f01110c8619883210e5554be23284e50a0953c69c094f0824354bc090567b896202aab3cc047268959de20b8436aceb012c208940aace7049c19183330e5559c6265843c813b052ca75409b81360274357566f890205742b885a6acdb00d40e28805100e1f943e18005023959ae27580c2acd30a840605589847a5622b33c4e70185599603f8087017a009c21b47c5806a1f12b31c4110c8e1122b30c08d095602b2a7dc48129f54e6620c843aa72f4e5c9cc565f81f254b62a2952c8fa7156c09740af815e1f4ca4e565d81f20c5c08d551d8a825472b2dc855070d59664128204acaf051407f93a70259595622e845f0102594e01380ce82f702040bd5651845207240f4564f81c24d12b26c6c709c10abe05082af019d4b8e0de92e30239505e23b9416ac971dbc2d256498566) (ReplayFast.packedGroup 6 0xdb4be4840d315e048c01e879d0ee65174376821b042a0ab42f898ad0d5e1ac4c4587790eee62c61e6953cb1172464452988ab15f1c4c967833ab15b0c0c3a993e1264a6234c5258aba8da0f34a9e8b7317062d545bf8b130eee1b5c246862904a222eac29d2f930a562a618183913089629e6f2865f1bc5626ec4d8c32b14b349432f8d22b1471d64299813d0c1a15fac50c5e525fd5efe18497beb13b6274ab658959232227465a9895199a1494aae589f82e64b7ac4ec1733139620e3ad85a5248248cc2c5842b1b8560ae5f585e525fe60ac60092ff0d82620c48c589d8d426222c4dcc6909fa30f2c4cc7510e5561cec398dc4a5bf183496f536da69a4db2c4bcacb158e00bac4accb530564bfac49c5e519116246192872ab11f174c0c385dab11b179497f8919114a231cc4583772ee66202c45c36f025260d4c40d8811b896226299860b0bb5621e01f803d06816216376956d8ea255b2c41c3770856231444e946b03b61d8419c81150a9d57eeafd857eb103196c6e1587f8c523482bcec88511a218a435e979d27f94a6e1f8929ab0fb10ac6325859b0b25b32c3dcb7328422d52c3cc5f7124561de2fa9426b0eb1b843c3587389a22faa46cc75711b15c3e370970eaa97552c48952db87e24b6a28ec51d122d61c642e98708e1b533c386890126a661c64939560a99f1a34a67586f8bc21ddac36c1b7036661ae04f80cea54b37a49528d6cae1f1b7c5ea5283ae1e4a0ac34cc5b18da17dc61e40ad811a034c05657358dce5cd2c33c47f0b5d61962d785358afe15f429a8458b0c757fc0d858618c561234be2585f8e665082c2ec60f07e9616e99096cca54b4be42f092a4b0b3149439b9542ad9b17c46db92f92d99550e46388a50b16550ac25c3d73095615e307985582e65c2aaa1d77306ee550c2b15853b09a3532c25c2e104ae4ce2936c12930950fd61fa926cb0a3029c144584f8eee50ac3608d20b09b0fd4308926cb0970ddc96d549781ee050ca4b584989a2378ac1bc58b306d611ebb7864eb08b0fd442d5843af261382c20c303024a0e5419e583f88fe10f2a1ec7510dda1844a1e583d8dae1bd2c1dc28903160ce2c1cc3f5027a18440db57d98a22530abcfc5252f3d06e62f486050baa1c74394980507e206e4bec836cb06f11142b058358a4a515ac19c215058160c60e7828cb05f22742a3582bb0562462c16c15f024d60ae4639772af635ec448d54c3892a530a433c867002960a631586db091a238aaaec42b2ab9609e6bf980d1bbd51e63159478b04b15248b1923b01c65fa2c11c89d0c5210ac480875d0a8d211e3bd8847123d60863f38894b03f038411c9344b03b17942f08d1eaf1b137cbc684e0b0274a8cc09581b8d4a1caabfcc2fb2ff114062138500b03317b41eb9750b02f0c1c39545018a0212cac0ac5252f51604e346870907795fe629297f8b0230424093580f8aae2402c06c5f325f1602e10b9752b0131d3439683970ee1601e31c842eb00b00ec01e8192aecb1784bb255458e2a5512c01c4730f855b5621596d4b0031d2432757dd88565f72bffc7170e3e1dc2beac625032a161cbea57fd890e238abfdc6e311c55b3e99086b50bc25e5424683b92d9d5fe63a292aa9047208c404465780a2014c32b57f78402208c3fa480b901607a2bfac087043d5fce0b397c0af2b149cbca57ef8e725fbabf8c48909715fbe17b853cafdb17845bd5383a7061412bf5c1cf043d140e28180db0dea1a1c25c4f7185ee3dc29c4d38903795a9e04780db2d4d525ea4b812cafd303e4ac9c14b2b255f9e01a80390a995f9644a8871085d5d1630d850d2e8a10e2bd4c62b2f515d3e184974ea79700ac01693caafc713f4b6a57e18e8a2402befd2cf298d4c0e981863aafbb1534a458115014e0642378c42b0c5212242ef86b7110a238c37884b2afb7126c24c8307005e07b419d57d9842a5d2abebc3f129115f5608a8548afa7150c8c357d1819603cabe7c3d72f9b02eca8f9338a68306d40d980cb2681555eaab948a9ee3210c463853d063a1d8c2a08f70af9705cc30285d4af934b3c19c57c78a661caabe2c6db11cd522e2ef948aaf87167c0b257c18c0e4a42bdfc30b005d5ef63ab8654a8ab1494a2a57bb8d1e0f0abdcc43909b55ede10d836caf6b038c9d357b381c6595abd8c82d04e55ebe30281732afd5eb60d981b525e65eaea628192af531d0448057a782521612ac2c5ed01764294ac257a58bda5d42bd1c81b0f655e86374874f0ca15e7e2c58548af3b092c471579b820e049abccc47f086d5e5e2ef977caa531f0ca9456c588425b12bb3c0b3032d42961eb81252f05428685290a12ecd5e5624685c6ab0b1b2c35195072b0a587c0f78512af271a643568290af2300fc01d828887e71bb41f9926caf1f128437a54578e6e515abc6c50d08715e2e144817d06714afe36392beaef7177cbbd54858e725212bc4c7370b1617cc2b1578781da02f2bc2c6c511c548560f68290a14b5d9c2a0854524294286850853f21495e0e2f680bb03314cfe36a933eaf0316ac31244c5898a135c357577b88565decbbec5272ef95dfe468888527f95df624485c6aef7556431d57798d261a8426c4417882e10eabbbc47f08714fc60cc80ed27e15dd68f690950a8247aabb9c7370b161d8aae3c4732b8d5dc60b08126aedf)))) (q (q (ReplayFast.packedGroup 6 0x14941c883d32a86515c3ab954f025205cc1b581af081a08f4b245849879a2c4c176840ca40f0b9c20651638e6649547cf94670f1217ac3608927062230ca1c2c591070a1d8a562c1770936176a486c2ad2f8a372c39b858b0a4a1d6c2d2890d158a2b248b18c6d07960be43bd891b123220b444e88c712025b342a485472ee61a3490357c5877e5eb6306817325214ab631597c4921b0ab41df85dd0bca34a424a890d1b964ab463681732e1617642f887290e3a50bc48c928d170e51ee1ea9750a85f149445288c728ae51ecbb953fba8963022956c2ad121a372c2c5875b0b4a458a486c3bf055a179469484950bba243291dc6d90c910efe1f393fb077e4ab4293923b271e50baac0c3d3072210343d482ed05ce2da45f593d7879a4aae12786c327ad48ee293875b0b4a0ab45648ac51b96162c39b916318da62341e582f90ef64aac48d8919077220b444e88c72d9a24042a485472ee6481e1ea867f1e16053418b846f07062e1cb278270a2c72b1456483d3072210343d482ed2b022e1c1e69163240e48ec0a8823b28894ab69fd83bf055a37a46db85252f5a316c1e582f90ef6612495657ad855a37a43ad83d3072210343d482e730ca0f7c5fa53fb877e0ab42f08de91b6e1ccc29293fb18b60f2c17c97ad0e1a612648c83df2f5261245fa53fb855a17846f4875b07a60e4420687a905ce2fd41ef93fa877f0f9c1df58659bd22fd439986e10f0e24943db942b1bc14fee1e982ad0bba4e5c2f08de917ea1ccc37082510f0e24a449288d10f6e1704a9e86cb0176378431486bb11c6199c2428de509c24a969fd88ec877f1d6415692a5027a5b040d9816730ca0efc293988d285e622cc34588db11631b22d4d3270f6e16a4bb2588b87960be43bd891326424a8cbdd9764877f37a462d873307960be43bd891912264a8c1df83c307be1a341278bf50a7a2dcc1bb988187aa0b7c20658658bc237a462d873307960be4bd689132546619434483c2af5b0be41e593972a824a34bd65865a72e49d4951878707860f7c127985997ea512ca9e584d87be61d2952c759055a17c409e96c1309a6164293942f18da0f2c95258599ab237a462d94998dbe1ccc1e594990f0961369cb85e11ab237a462d86df0e660f2c17c95730d865eb6b82953d07be512c5fa547b825251eabc4c5f10ac1557617c825107854a0e17c8c68855b0fa415692832aba0f54bc45413a82e50422b0c7370b16149445294130ac15e26307817307e606d40d995ff2bbf4bcc0c8555d855a4a0cc4e955d0dd26172aaec79d30ae183cc2e81732f5a629435085db0bba62842918919113a231cc4097732aba577c6ff56cd8a4a162c39b8f8712014a0e156875306060f4c1c8928306d9500e2f59742a507183c0b995150d6306d49a5840c8b830f34a5342ad87d20ab2184c3cb25050ab615683090d621e74a01951507aa1d4cb6685e10be21ba4a0a86b50eee246448993210b815b363ad85a51bca36dc62d86b50a4a162c39b83cb05f255047c39448a8070c24358879d055a0f54b6685270bc2500c35a87771232244c45288c72642622c1bb840d05be0bac2e0986d0252197c6e297891acd17062f085270be21702a01cd691b8e381c24685f3088a500ab66cde51b6e378c62d86b50a4a1cdc315958385f25124aa046b18d620ab2a9ac25705be54d2358d84d0c2204f4a1e86930d460f54c1c986d2bfe03a414743098ea61ac43ce83090dd254542f892cd0bc2560c35a9414a59b37943338de086130ab4358879d0eb616943a9830327c20f5cb6683912d820db409a840d047e4b3410f802d003607b422f891111ca145c18456cd86061d4c1f985f1311a512cc5246b18ea604f4b6044838d66238a184c43b09050ab63a9879d055a0fa418486b130b254542f886e9282a1ad4c3285270bc21ddc48c891326421706b6692f90b82162c39b8c3d0d160c42c32c6b50eb616945b98bf51b6e316caa083cd059e14942c5873705f224644808f8708123d52c2cc79d30ca629c35a85e10eee244c990865f31523712358c2ad07d20c2426886b0a82b37946b48dc7091a5052358c3e90f3a0fcc2f8875330ca1ad4358985906ee622c48487b726ce550462d46b18d6a1ac4c5385e10eee244c32f9321315360346b3588baee6620e32f8dc4b0cb31a417c9844b0b30db41b582f50252611435a98590a4e17849b3877711462464a3c94571b8961665b98db71bc60f34a539853b02a2462c22cde50a4e2e0c70383cd294e51e448c55fb8d865ca2184c7530eb60c242c18611027a1ca498895fb06d50c26a1e87530eb60c241b1839b0c225c0cc36808130c90c26a1e98450c225c0c09e830930da01fc10f534b847e5922358c21b314e178435887bb123a1ddc36186b517051ac61f985f10dda614a156d8a905590fd611f82f2855b0e4418183d30ea60fa41b696c10f3a103411f82ad05e603b41fa86b12696067c0cb85dd2b0717c43a987771232244c990985887eb0f4c1c883e906061d4c1b696c1081a08fc3ce82ad05e603b404083f52a2a50440cf94172592065cac185ee87eb0f4c1c883e906061d4c1b697c92d82103411f879d055a0bcc07680e901e2020410f802d0872622c1fa81b509c606049cb98a53156620ac45c5f1033e622c0cb85dd28db51b43bb42ad87a60e441f483030ea6) (q (ReplayFast.packedGroup 6 0x17742f2989f02ea0f54176979104b62adc691933926ba614a12dc25b1a52342c896932e84b70bb41ea933930a6096c12c85230a7614e4a3c95ad312d05d65c38b8102ea2da499785232f52249ac29c26128624ce42f8816704960f149a9892d26ae382c0bbc65b1c0905d63ba8b8712aa254c5c08b470db24cbca18892502ce05dc0ba928711e2238498f824b16261b9c95f5849a54a48ac3ce984930d21ce4c4e95cd310617acc298d231b8a4bfc2929448b0a7197c6928dc730a64bfac41c75b0b4a49542c59881b106371ac39c6a12e5961a6bc498498c1e5452a09d4132e855e262f29785b0ae6292952d22b01f61d6cb668b3b2f0a33543d4873330920f542ee989328965c3c9528786af0b03ec3ce8cd10d6a5e24bc258658cbe333abc4c0fb30ae624a915c0fb05f61c143ad922b19aa1ea4bc49849aff61ddcc12c91324ea1e1c36f8c9aaff71aec666578981f60bec17c8c2307a627944f087050eea1774c499789199e18c437292bf254a1e243c385f10dc25d1c12e8bb4a54b24a449288d10f6e170459d8ccd2e8602ec35d92a4af1303ec32d8ccca45703ec17d879d19a21ad491597858eee5b0e48c865f199e5454374874f0c165e2465a522b81f60bec66882f918460f4c3ad85dd31261254b6185a5196a162c32f922b199e0f3459d974329ae5042ae6c75b0b4a18ac7cf858b1b894b36ae683c487771d6c1dd92cd0f520becbc287390a4e1784be286290cfe1a143bb891324ea1e1c70257c5a30e240448c942b1c095e1617d87391bd25b345b983d52d8a316c1be83cb30e23ddcbf756c58d920f54b6297850eee246c48988d1110a49d43c386870dc22fd4a2582571a2a4ff46f057858d763782b62c6c905da0f542ee939730964ce405d970f0d5a23b46f0878709c2076c35d96c512514b361dd879d05f64b3439c85e10a4e5e1435a87771232244c4809479264218a4aa18dfeaf0b149cbc28919122651e499095431c0d5e16a158e00ae1b162c7cf56cd849e0f342e0934d07790eee07d8cc107765b2e66a95dd8e665606a108c9a8777149c2f080fb0f3a334435a87771232244c9909543199e0eeca3c55438a4e5454374874f0be2158448b96ca877703ec64d87092642123436a97950776239aa66c24f2977121cbc2542f8a4a162c7cf8900a3ff4a241e251eb8bba627a8c3c8ff1202249448c94ba868f231cc0a83472ee545be3998914a2c71b4c42c513785f20c7a894c3df2b4942de17c824f03c60f0caee831e9eab0be43998beb87be1b8412894cc921b0f9c42d46f796fe512c60044ed8bee33ba247c62b0db2556a245c30307220db2213c5f925ed0efe371848711cd0ede24697fa86030b9c15f42ffa70a04ca156c1c50f62202207dc3e701f509862f5957884031b6431583df11b60edc18082ff11c6123c24584ed0f5a48ec40f822f040103ee3ad97c50b4a24341df90b704c21bdc5f580fb055a17ac8b798a1122649d498d83df17a90ab60b9858b0a4a1ccc7e49137230e0ab4c508919113a0c449728548855b5c3c894875722c503ee1df890d0e661d6cbe285a5216e09845f586f7055a17ac2c58525068a47acc508919113a231cbf385490a8e5dcc0a684270476134407d83cb05f20c44a3c96cd1e162ad4204964f1ea903ee633953101f660528f5c52518660f2c17c877b123251e42688d22855b0ab41df890d0e661d6cbe285a5216e09845f585250dee162c0b98fc9226e461c26887a922520b9cc5091ff1232038444e83112fd215225f5c6f70e66314c1ef83cb05f205cc5f5877b1232244c93a91eb0bd6342c3608d4d090e61cc31592ad0a7a093c1bb988116d14c2e39497bf0932176a903c6df1a9947ae3998d4d09a21b7c6e2878528f217c429185d48def179437b817322521d5c268970f22c7458c8b7c3df1785458e399970b286217c4394942f261544a68948c3319de348c17c931b225b60544935129ae1650c42f887290e3a50bc493931b2692359a37bcc531a160f7c1e581732e162fac2f8944b1a9a2da436f86c32e3d098685b875b2f8a169448683bf055a0c3cac085250b1609841e9839102e610343d486fd05ce1bdc1ef98488df3246444e85488def1dec8949419304909863ad82ad06060efc3ba85dd07a60e440b99347032e103407687a90dee1be417682e7013602f4a1892bf0e2a09840e8833aa16f1d6cbe285a5121a1ccc1df920723d6483c292858b1f3e458c2f88173225a45bc0d992f3216e4b941888919124e52eea5d8776a41f314c90783cb05f21b04b8698a0a3d7481cbe2890d0e660efc2f2920f30ca61a43ad82ad2f8a16941df890d0e66481c2f2920f0b161ea47d085250eea1e24aa1892702e647ac45286f70df20abca2b8129035d61a63ad82ad2f8a16941df890d0e66481c2f2920f0b161ea417391eb2a8661962f885f902e65c2c6775543877e243439997c5240e1794907858b0a4a1d6c2d283450f12249c0b988a5225a45bca2b80e12cad483e6298d0b07960be40b994310a461c32903c2ad2f8a1d6c2d2890d0e660d1418783d307225604292858b1f3e48ac90787a9240e61243708787124e2274480823b2a8617742a480fb2a61550e4868733055a5f141e983910eb61694ac0858b24561ea41df920730921b843c389272a8617c40b99649832e57fc0da5543914a) (ReplayFast.packedGroup 6 0x3ec0ba8cd50e6605dc1ec825b19126094c50541fae0a507abc4c5272a954c06489868925464c02ba1c2512d894d5e3189356aabf1bacaaf55ad804256b20e0c62d0c5e0704787573f900606fab62c3bd269a1df20bac17707de05d2aa5c5e1230d52fe1bf96fe82eb1d6c3d4973f02ea1ce40bb83d905f60facaa58de90a4e1784a5f554bae864e5cb628527230f461c33f86852a961ddab62cbf52d8a0c2462d574385da0f5405d933904965d0c3708bf51802149c2f09448ae871e1c478892502ce1edc0cb85dd0eee50ac33f884d1bc15cfe0bb83d92e1a05d439c82fb2d9a61eaa17c16711c105d60bb875b02ea0fbc3d4520fb0765cfa76bc5e507750d66369971082eb05dc1fe873902ee0f6476b83ef07d605cc0ba93350d920bb41ac920f181231b469485e50611483e907852505f61c341e5942f174e1ee4a2b435982e64cd40bb83eb07de1ce41ec91eb0c1a4c74356828f2bfe06c4094984f1232244c425927505f60d641be8c6d28ae2e9ab67c84306354a961e592a49daf1ce40bb83d90eb60c3c1f783eb02e605d436482ed266a53a42d296cf2e8634a46e582fb0bca6284292858b12325f1444e8ed72f0b3c2c972979eae871ce4a2b982b17855b3e39c8927124a1edcc508d0b0a4a0becb65d87f120153a6bc881730a66183498e8ac50d5a1264260828f03da57fc0d8804f29d14cd62f5975082eb1ce40bb83d92e1a05d4b6798a1122649d4a2b96cb162505d60bb83d92e1a05cc24e849528625c2c98e871d0be24cd449389250f6e0bec2e0817516d21b942b0570dad962e1ab67cb472d970becb665581ab0233027b8c73906fa3dc2b61c6b50eed5736270847d0a3d56b60378126aa87183c3ca52d3848e4b4aa5fce05289318a4a24942aa923628497d9796a8f31b4c36f8d68a8cb013c02681aea8c7524448c545787c261d2a17d8a11865505605384b8a82705a40b581c0a6af14cca3252bf89f612f2952c37d07ba0bec3999871299e5fba8ffc3dd05f6174c2ec85f102ce47fc3c4522b849e4a7a903c5270a4a36da7dfc13730d90d1e243955a82ef03ec0bb8fbf240e0d1c66085e10f3a334435a87771232244c9909543199e5b3c64d4c038c5a18bc78581c18f6207021a3c177254a0f6c9038fbf26ae300ca1e8c0307b60bec95f89193102227445288c7068e14942c5922b2ee652fc2a485f106ee0df408a945d18ce1c3c38f93fd87a60cf295fd8a1257e1ad4c22944b1a494d5eb8195150dd21d3c2f894150d6a4afc48c89130ac2616a95fc5c10eee4e5c2f09858a54b1e7490352559232244c480932128c548ae39c858b2ee60d2c2b152079f7e03ec90396cb1981481e7df873907ba0f6c6f492071811070640481bf837e01840e05207a54a149c17d922a9f7f03ec90392551f7e1e7466886b5257e1704c508777167632242ee94132f114afe07d96c29f7f495490382fb0f3a183ca8a92bf1232229439c875b0b4a05ccc2b81b30a2e04a4c4085250b160d1c2b294571202359c2728fbea57f6284bc25255a40e03ec92a8cb519aa0f7c5da92bf122649d498d8c9aa57f1704c508b3b2896322292ad20707ba372c1ee83db18124954952c5c131422e1ca258d28a4ab14941ee82fb0e7248ae48c98691201481e07d9207310a55b43ce86e9180661946684c0387b6301432f8c02a40f1d6c3d480fb245627844f28cd507be2ed490391eb199e1b64667862b0c1a0b9c299877502e60984bfd931d19121ddc64d86a51236533459d83d528f148ae1ee83db181247ac5638acb240e382c315860d0a6609846948d6d31421b6c48d88d1110a5334ba18b86a40f1b9c173860d2abe114c0b981b3263a06d409b86ad0196022410882c0a25b17947cfd2ff0f724c6a1ddc6d32859096e2f5989e82ef1d6c1dd98490f524a9439c922b2d9a05dc95f825b0b4a4ff47cf92ff1232244c93a942f1b96481c3c34f9f8eb6169407d9357225a17ac68585250b163e7c8c3512d8eb6169407d9255225a162c68553fd8eb616945b4970d30a5096e3ad98490f5248ac95281770dca18c4b66873901f6096c1ea86c92b5a4bfc48d891311a2221493a95cd0f0e1a1c36f970f04ae4ff46b255cda54a1ce4c24875b0f5248acb6681770c621b9412d80fb2b5a1b0497f89131236221446897432b9a61a63148e04ae8735b424386c907aa095c9fe8e04ab9b35b460483bf84a20efaad6d357313e17acc27891324ea1e1c36f8ceea6af34a42f5935684b72e1c12d92ff122649d43c386df16a9096e299825aa57f1d6c1dd98490f5248ac95281770dca18c4b66873901f617742f291eb0b4a4afc9ab912d1a1614942c58f9f1202249c9aed31b19dd4d5e694912da89644b295fc75b0b4a1ce43ba8b8716d22d1c292858b257e3e7c125890110ba249c1e2935702ce17c4b85512d87aa1b9405d974311da535caa8865284b71dd45c38b4716aa50c495f86df02ce092c47841778e7244b40bb95cd04b6382cad68dc484b744b40bb825b0bd64d7436092ff26622464c0a8dca84b71ce4b66912d02ee5734c29875b0b4a495412d858b0d824cc46e55853970e2da4ad6c525230d05de896873902ee382cc4f85eb1a464bfc48992750f0e1b7c6b34177a25a627c2f5935d0d824cc40bb54798dce5cd412b84c1256e0b029aecd2926621aec690512dad9a))) (q (ReplayFast.packedGroup 6 0x4ac39c82fb1ca217742f694491dfe246c48c891324aa221444e88431096231c480944d26424a8c17e97e70d1618b4bb2816b02d2055c9e48591031a0f4c1ea858f0f660d6c3d580c90fc61d8c1c0854886b71ce4024804713960df41ad40c98c5a1ebc064880709fa06fcb6b85431ce11ece39c8a1d18761ecc3d8837d063a20943fa867311de080c1ad458f8e722bf463f87b306fa0c6c4378763046a163c33a45918c5a18847788f83037e200c43287ab0c02287427e8afc82af18b409585dd0bda3bfc48c884b0e720bec1d881570f5e1eac40381bf1dea187c310840308023c2c7828ee51dd61644a5f542f847255929e4c2fb279139462f08e511ee30f1c293812b0e720bec3bd89191226227448093212fce1a2cbb2840702d605a41e98f711396070299fd2a307853bfe3bb92ff0d6a34ea77dc3b102d605a40ab81c09ca3394417d87390a4e17847c587fb12261dea728c2fb0e7204ac29385e11df6394470d8d310d6a6284244891b1232244c92a8885113a4c842f8888f2ef93bee2f082fb0e7204ac7288e1b079a1ad45c787772896244cbd28c0f254650ba728c52728910e061c0837d023538be0b981b09b0703dca4a4a5984a20ef252ac6b7267d24b60b397a4911f059ca0a45bfa50e4c9ca4145b78c2606c22c6d5fb2edd152e36f94ba896f03849bc82dc825716fc0958175089f199c6cc4359806e5e8cb2841578092011c1ae40c98c5e18b43d687af10f620143ec87cf089e06fc0648eff1ca21884b4894c51e0a3becb468e2e825704ac1ee85bf2b4a249c496873905f6055cbc483bb254a17741ac81670b6e065c48080bb0c5233fa1acd6bb0cce33fca258be282af04ac2df83dd0e720becbc4974d2fa904aebfe85bf07ba0eec2ee892d0a9660ec0b38197032a029c05d81150cce0f741ac83b502ce0eec2ee86b52b4a249c4528929119e221493a86d30e72363c52c8a5519fe559c6c18d430bf25f1427e933f090e1c1c316862f111e12dc3398671012a035c218886d10d61eac40287bf025606fc9b4858d02ad60ee2df83dd07761774ad28925125a152c94389270e720bec1e2868d1202199c29197cb1b1d5ff62df974d125a152cbeac66716bd55d629197caa907520c2e45457a8ae5aec49281670f6e55d40ca57c58d825ff2952c6c125495cde40381bea3ff1e9c07d45bf925a0f7439c82fb2e9a47fcbe297d530765c245ae8d992e6e4a941768629189233f499c984b04962f8437094572d7624a449385bf11c55f562d883dd0e720becc3298690c521e9c5b18d030d76512cbea8d4717ca24a42469852b0d31e9c6d25865b0ca1af4952c5e328ce4bfc8c385bb122649d495192a4b0cb4cac6a157c5a3fe0f7439c972f85f65e228ffd74d125a152c8ff972f307636345298a4f16ba33f417686c9289612542f5933917c223f635188fd2d755cbe496854b0f4e364c5b18d0328964cd45928be4a3ff24b42a5974d07ba1ce417d98650c521af4b97983b1b1a2d74b9b8775189261a44948927124a24043db852325fe17748ff8be10cb6366c31897c52e6961a63c386df1a815cbe35e8629125a152c1ee873905f61e9c6c98b632e6e17a462698691252249c480852323fe2f94be2972eb0d30f743c386df1a8d47fe1289853090a47fac32c92d0a96616e6d287a71b3116fe2df8900ae9b0f34ba658598d421382c29c6e104a2238ac27d6cf10b9612638385bf2f0b093c35c88e28a3b5e142fb851cb08b013c02681b0b07705d46ce582b8fee04ba496c3c72e990b8612b86e705c20b02343d353125a21843dd852b0bea1e3434385c8b04b0fac160543ba876047abeacd931a8e5e1636f85f70f195d3639c9300ae0b1b7c2fc878ca83f0fac0d9530185f60f74b8287792602507aa1bc7552ea54a96ba683c4985f041cbb8454b81f6152c6174e998b1603ec2ee861f2f0930be61783dd2b4a24943db98a105f65b3494386671a2e2dd4a2597a5285e2fda617c7a705f60f74b668b790e7230bc68d98a1122649d43c38c558dbe357a617d44b2f4a2fec592c1672d75152e07d87a707da609462a83dd07761774ad289250f6e628495282fb2d9a249c463889d0cce1b4c39c80fb164a14942c59773120219cc33883810d1a18b44788167032a04549798e990a952c965928c2f2faa186ca1b4c5587ba0bec39c92a518aa14948c385e52f5e30dac12c0fb07da0d142f4860502e6065c0ca8123024a04fcbfdc1b103660facaff57d585f65f52bf7c40b05153a6601c842f10d620140df8ef51d323c2c20180470c463b943df80e51e095f56947957f0a46059c480868d11e15aee37096baaf8b1a64356961f0d420b7c26093ed03da5d02b24c171019a06d2afdc16f027606caa0ad7d5032e13eca0a42fd8c5e0bf43fd55dd816a125c26f4fbf80fa3efaac0c17303291c360ac813e87db17a4c4f425b88524d120bbc5e902e61814b2440fb81f605d40bb97c502ea03ec12d95dd1981096e07d817502ee096c1f68bb52b020f641ea83d3167657ec611425b82ea03ec0bb9581078e0f6466a873304b632d4292870d05f20f4c61157c587de3352ac0c17707de05d407d8cd50e665f14ac045a98f6e16a41d9877aaf8b03ec0ba8cd50e6605dc12d97c51912624cc4a98a0af8b33541ec83eb02e65c3c99a8787167624943db85c084b7) (q (ReplayFast.packedGroup 6 0x1ccc38a94153102508497d536d82ce5242451c39107ca228a2b2c35b0ac94bee0648c9c8acb1594ac34d31aaa219422b2c3e70ac92f16174851295c74becc5048a38e2e1c3cbdb45a9a6da17022b2c5630aca1b946ba95870b5204f46e985251c361ad439687150f525054bd88df10be655ba2b2d5870b5204f42b245a98e1e5b022b2cdd32b0e04e409a81290e6e162c2928ae315be158c396870f0722122c1e9840d0432193c21f94d70aca228c3db98a10b8234c45c786cb01764c94176891109ba14343d4456386b6158c2d48bc51c2e1ccc37083df0f0e24943db98a10b8234ac5c494c301f52f168ff8bc4aac7012c0248fc8978b0d6c39687a90b52158c5e283df2ac55d5e1ef8786aac71b7439a8787124a1edcc50865f1a5a1704a618b8a8b5316a46f595630cbe37b2ab1c5a90ac637ac36e873506b637c41ef8787124a1edcc508d170b822dd405d83d30d96032466182950e1e0bb4ab183e7091516a62b1835b0b52197c8ff8e1b07be5d5a2d4c5e10a4e385c39986e107be461c2d48786aeaf1cd4bc4932f0b5316a44925563a8520a240f7821e8ac703ec3cf856301f6385c3d38bc58cbe386a2b1cbc50ac60f64ab1932f124a1edc2e080c931425d5ca2583e516795d5e1f29756aac703241f28cd6a51f179c94945a98bc216a22b1c73301f6158cbba8deb284e17dc6b7456381f64a3c2b1865f0f4e620a2b1c7330e2e0e4442d865f0f4e373c292858b0bf24c6c2b18926a51f03ec32f87a71ae12f1607d8c0b2ac62f145fb85f717ad2f1638a8bc50b0e162c5f683a1306d2f1638a95630be24a3c5e298a11232231c2f286c126620f6439987170ec60ddc5eb85f917da216cc1bc0c9176d558e399942726922fdc4938925114a1edcc508bc52ac62fb45eb8525306d622e1f2839105ce61eac42c5710b49620e0648cd8a4db0e4448645638e1e2294463856324da1d8abe4c6df0bee1e12bd8c8f12eeb1c54a0a57578192322aac3c0c919b9515e36a86d717b523c635a85e10bca1bbc2ee870f11e2197c3338d17152e2a6c6f5945706660cdc091812530f6621410682cb16ea029c12785c1079a5ec2a2bc3d30e1e0664bc180b928ae61ec19c97c904865d5aa2bc391310123c635a85e10bca1e7c39685dd0e1e37bc6fe8aa71a3a2a941e9865911e237d4ac383910666102c1d183a51992066405c808928ae193c23d83dd2ee9515e39f83d30dd6515c5fe558787a61bbc387987b2b0e0ce40cc9783259e090c07697578ca21bac17955878e5a2a94553870f066e048c092988516f608340539883123620b412783cd2ead0836ac394d709b608342898693047e1942ac3c64f2b0e144ca83420d89c2136c35093250a260834328588587a65614365891101765e4c961864eb10702ec2e08b7a91e31b4c1e9872d059661ec1c8833319920654bc1816716f6093c47858818192330ac3fcda51b62196c6d555f3ac6257cac3dc3d3081961c613284baaab32414aac948cae8b1084a0154c38bce530cba29402b0cb11ec22d583b87aa0bb499c573987aa5ce2c03c23927b15ff611d9344afab05cc94957cb847605449a257a38be622cabbec13507360dbaba6c605251d5c163998784adf3183413056cf85ee23fab0fc78b26ce24923a3c7470f294dde1149376aa171fcc410950aaaeb02340605385837a4e14b16554388fe010402680e905e150ee0a780f9287554d6a2783cf03c65b3c48c55338a5617cc48b52a18be64a82a74c0f70f8952fe24488e2a94b1c9cc57549588de601aa41c23b2df150562f497caa6af1cf4b8252558eea4d5a91dc3e52a693f2639d923a9ee30124a994eff8cb6386a77dd86d01d206da74cc85f279139c62f085e51a3531c62408518916f149c2f092550efa19fc3408901116e49da1c0c211286d05d633f9540819305d43cf8175019204ac3d385e5070234ec345c6671a610e06bd78175025603243d385e1070117f60428e708b230fbcaa1450381c2140a2c7c60f0bdd0dfe32f865b18e10326064835b8f3e03ea0e0c71502af05cca1840c9a3fe05d4064812b0bd2055c77f89192aea231c452889d0bd21ce417d89012fce3c3c0e0858b2f3e5dcc2a38fc902960dfc23786231f86038c9a282fd8096011c2b241c18bd23c3c09585e90b6206fc302858e82af5ebc064c12b06b650e439c82fb28923bec6f882fb0e7204ac77f891912021a2c44e97e712260bf4990944d24aa5d940b581690382055c2c8812b1dfe244c95193c906b603246ee45918b1617f474c40c982563bfc48993210d165d940b4816b123622141ad8a8d1a2616441e9818d07aa316406485fc838304ac77f891326420bec39c891912021a2cbb2816902d6059c92a85f10cfe2274bf3891b110a3dc40e0941514393bee39c82fb02560d6ca1c94491be20bec39c812b2892520c48c89010d162274bf389132642212c2f68f712eca3bec7c554838eee1ad470d54398a4e14946e042ab855623829f6c3ef31393c2e0b9931d09321a84356869907a618342998ac505da587ca7493ed28520facafd802e9deb0204a1c4e7180fa146a1adc17507da0d6c0ba47ff812a1ffa728c3ef2e051ece05d828886b71e7c1ad81748bfb1ce41be83cb294a1d8a1adc7a706b5163e4018fd110ca17f21adc12b06b60e066fd86671be10d6e0ba85270aa2) (ReplayFast.packedGroup 6 0x367c69398a1259a1cb45c28d9f041a349c21585e50d7618a448d88d1291a4bec6b54bbb87ba2eea97dc885090e61c42a552f98d1e61c254dc9250f6e0834396942b259a367c5618abf1ab662846f38d27153617045c252cd8f4e0aaa952c78b0f121a249a74e5184a20eda6d1c79d0555356e2f08d9e9a934be42f093bc9a87149c21585df0a992f162fb933691e310acaab948c90b30e441f2840c86bb0d7421f97a685571cb415588591b2a1c54a0a8d9e85572f1442c872d1ac22f14478885905561cb438b85f91b7e35245fe8d5b07c2350a6adcbc510b21cb46a48bfd041a37e456d8d1d055623c42fc8dbf1bce1aec38b94af078e0f345bd926d2f4a2c946644d4990b21cb45e2820d1bf22b6c68e82ab11e217e46df87171a92350c17d96cd28962dea6a4c3dd1a8749b46644bc5978a1cb4bba8d6a978b23c42f8872d0e2a2f142e98d430bd238326a1c715041a2b6c130872d0e2a350a5e2c72d0e2a12545e28d43a82a349a5e2c20d0e5a1c5456d94151c1923c66a188f1041a1cb45e298a127a62b0c55f8d27079a2a6c5c24bc585562f14369872d122649d49a4878b0f0a1cfc39e8d491bae32f439688a307be2fc26a4c2ab178a1b4c48992750f0a1cfc6a1872d11e208346a48d5b15b635aa6adc72d0e2e49b46484d498e2a5be26a1c8f110b21cb46f348f185562f1436988590e5a5dd44788d1d3142244c93a87851a861cf46df48f190b21cb4bba82ab178a1b4c10686291a9236fc39e85250f0a249c49289010f6e50ac17d8cc907ce23c26a4c72d2eea216410682ab178a1b4c6a4878b124a1edca1585dd27a64a1c38b88f1078e49b41f58cc917fa0f344708b7b02ce5d426a4d77505562f14369820d07b2350c49287b711e250aa6a1c85905561cb43c2873f19921c5c9364adb8d6617942158adb31412f165e2872d10b25dd46fc4bc58e5a383242cc2ab0e5a2f1442c85f71ad5216642c872d178a367a42cc20d0d7617845ab885899e31cf4c3b4c0d8e0a16f49664bc5855608343968c0d1b6229ac5348d490d761b5424693292656177468283d319e22d9436597830176429419b979309be2f141444cf18c520f34bc2891b27a53036155820d0d76178499488598556083439687171af61b4ca15891324ea21646aa926d19422fb61ee83ba97c71b4c3c54b578a4e1784ab74adba6325f8a418c68f2ec9159631485e1076e0ece48d942a85571cb415583b30f3e367c396879f1bce38343cf872d1ad61784106942b1236149c35d86290e5a1c3c24686d52ade238c2f8945d04a2301a2b0c5272fb90ece155820d0d761cb46fe8db50a4e1784a15891b1232221444e83b31a7a10aca48948b0a9a059c053811507a606421d9c72d055637f47118db50bc20834a15891b12264c843148d7f091a1b54bca97851c22059cc0c8b9a85571cb415597751c210aae38a870f07de183cc398794841b1cb410682ab1c3a1e7c70142ab841a1cb41558cdb0e2e0e441d98def0ac2244c93a890d1ba24c6c6b945618e5a083456b8adb1b4e62842e08d2f15362e321d9c20d0e5a0aac66d83911b4e1c5c2b0873d07651586a1385f507670f9c42d8dd085571cb41068da705f60aac6f78527076630342b085651c3a0f74aa54565841a1cb41d98c0d055637bc6d385e10a4e1c3ca2e879d0be235cc70c86b52add1586106872d0e7e1d1470e943d1ba10ece396820d07661cfc3a187451c3a38547288dd087671cb4106825107b6369c1558def0bc2149c17d97891c3a0fbc3ce8d731c321b8c24686b52ab655bc31585f12a2a3852155c72d041a369c38a82ab1c3a0ecc60693332d7624940b387b72862628469743b3841a1cb417d82ab1c3a1cfc6d383dd2d9a2e3412b82df0766244c93a87870dbe35ca155c20d0e5a1c3c155856318190aae396820d0e2a1c3c1ed825107de183c3ce8d730f2a545470c86a11c2a1ad42ed874303fe059c15543f78e7e4c021d9d8a11a5e0f5c99c420d8ac208346548b57025636a2106c5650ac20fdc5f18715041a2d5c6d4873307be52bc1e383cd07662d7c5f688311b1d2fb60b392a51b325e9467f4b578ac22d5a106c561041a363c38a8831a82a3662384d85d0c1e61ca106c561041a33fc1fb8be30aca09442f184890eee244c5f6932125465cc2106c56107ee2f8c2b281c11b1e1c241e383cd16be2fb405d83910aca15841fb8be314b6295c38b870f07ce0dbc1b6977d081a04e40fd82cb05da369436b930d10621edc32f87771b4617741068d9897db15841fb8be307be2f5e6d48b578f3e3662384c2510ef2246c48992a307861c241db8d42953717ac1e980bb2a12500c23e8199066e049448882888acb158435a985a87ef0fdc2b088a31b46366432f986887ef15841fb8ca88ac7183ca2e43f78ac21c3c0958da90dda0fdc3ca86091b31158607d85650e6615844899275309a1584489927525f615942b187330f0e1b7c5eb456387b2158448c88a525f6159438b870f01922edc1c896c110b604a45f698350bf22f5a2b0c715282a1594399856307ae15822b1cb570b822dd22b0c56531421ccc2b085e128421ddc35a8cf10bda02ecbc18d71066e5e4c99e45618aca158c3878a9b1a2e0324ac28cc31ab615846dc813d2b0f0f9cb604b578bc25084a2d8b568ac34c6c2fc8561124d4bee2b188a30aca))))) (q (q (q (ReplayFast.packedGroup 6 0x23764958861123a1e7470888dd180e4ccc1ef987519a64cbca3e87310e7a38246358dc90c62040418193011b3e379c5b08e0291bb1e74708892b11ba334c39f83dd0f0e4dde36f8d6a91bb4ddc5c2879d1c2224ac46e923b07ca382417086d90e7607ec324843f1ad65f2422293e79bce4bf46e45377923a17029b4d353123e4a329a7c2f928fa0f2cc2753098db64c2299ec52b0bea1cf493e45c5891a1712998c099005d4c3635d9330a6031dd4be348638e161c0c1ef8863120d222e7e4888b09f149b63069290a463040401f803d067d42be181926c8d630e44245817307a61ac23e8d34d14b10aae85785452461040608082ab0fa203ea8ffc23105aa20e440b87c3000e079264ac04926ed0406080933d0fa23672080c79d02011ece1eb87b294871b2cc2143b391c60eca3e8c79f020119be1e68b668bcf09a416a452981920f345a042658d9251d20e0c1c109b108363638511092a179c26c41c1831e1372081c0c919950406155820d0cce040464a830f038234ec6d981031bf635f429480fa8207178c35d866f0cda18a4293842b3142524448d891912262344442889d26425234c1196d72916350c2a397e7120a040c06f808f029e47fc08d87e90fa2290c05484e904ca52ea8ffc42b0a4e177c35d98a12922246c48c8885113a608cb6b948b1a86151c08180df029e4fda64ac7a71929329635684d88383070464ac10105562f7e07d8da083831e9c5ef82ab020208343338db3192a30541288101055608343338db3192a30540e08dfb0d7615946be4c9589a22d0a5efc20d0556196c33381010f4e387a5a1c0c919c914a62f28487041a10ac24e86bb05560c3ca15866717be246c48c88d1110a2274a46865b09765b540ed80df168632542c3861f0a8e153c9f485292b2532560808c950c060834b6a84fb0bd2189264ac7a71bb92d0e080871529ae105c21d843d27ce1c3c9868ddd2d7237621f4c3e92a290baec5192fd08f623e2080c2ab0e2a0bac5a18100991b23a46464c55825632625efc58b11d12d862f0942a82031c5c5b0926d02020aac106812b05d6199c8ff8cc68203083415582eb020203ec2fb8b6102561c5c93686670f4e327a5b0c2ab041a04043c18b6117be17dc9c986670f4e354a5efc2ab16c2083417580fb0cce555a5b0c2ab041a0bac08085f50bf203ec33387a71abd23a621598a1283250ca451cbe90bf22f4a19bd27526650cce2ee942a85d70bac19b81010be20aac106871511460ccc5f048a3aeea0baa199c73311d10bae155820d05d60ccc6c642eb96c20aac08088a305d523a637097570d7618a449489250f6e50ac2ee85d3090a614a19bc33711d20d14155820d052a2d8432d8bde96c31c5c93681010bee17d469f48e9866e0aac08082eb82560baa19bc33711470aacbba872d8256329a19bc1010be21c5c387839107ca228c1b693e1042a4c0452e97491b350bae65285f71929040617581010556083435d872d066e1e9c5b0930111d12d860958bb1195a512c3698c552e3d23a617587a702020aac10688e90cce2f92474c7150e5a0bacba68101041a1aec314944b11464d3c5b08d452e4e249412786df11d10cde19b82ab05d6040410686bb0e6618a437087850cce24a472887a71a8d0cde15582eb0e2a1cb4ba68101041a0cce3d386671b250bae155820d0e664da436f8785124a1edca1585dd0d765c7c1e3872d079a5534a9e86cb017606640cb8333066e5e2c472979311da0bacae6951eaa9b1c54bea5369820235026c8c27501ba09c25efcbdf194a228c6c84101855603ec155873302021e1436f954d284e1cb438a974d19321cb4155873302021e1437086df284e083432d87152e9a2f4c4518d5c820355341558733041a18a41878927114a19bcac2955b0a4a60d49b48901020204b4b2dd65b0fed556e39682ab041a03ec333954d0e66509c38a974d2ab5561638a872d0556083407d974d0cce249c463954d0e66509cbb9955b8e2e1e9c663926d1b79555e3d38dbcaa9b04ac1554b43a82a03ea396c72d0f4e2d0a97dc3df25f5315609583cd16692d0e1068c5516864e5ca15891324ea4d3a5a1c20d0d7631543968629269e24a449287b727a650ac1e385dd1a822d0c24398532b022f84199954b85ce4afa5a1c3c70e2a0f34ac08b4306660cdc176920ea69f0aac39993490f0a1b7c3708d45179e04ac4518c9498ab03ec155472d8f061cb43d4977518aa4cf615586670419315662a8d031b264cac6a34c558556083439994271ce250ac489927518aa1e12986c7150e1e5532980c2ab0cb6083297dc25125ed4b361c882df30f54afe1f5840c9b471ee43c54a9b85da0f44b7688ed09f6029c25e43af830a1362155cda305561cb41d787a71c21203e1e69300875f1cb49668d6b0e5a2a6c96686df075e203c66992bf180e228c9a48e08a57f2a6c1d786df1e170f7c3c5480f8e7e0f743c643af8e5a0ebc96687150be217dc1308de6875f083435d82ab0e5a4b346cf8d270bca10ac1e992fb05da0ebc3be891b11a22214a4681db11da5b9405392bf2dd90ebe39692cd075e379c39692cd05564bec364820d1b3e349c2f283d31ad6122436f98792f3a22e21d7c2ab25f61b241e9872d259a367c69385e5153608343148f0b1ad6372436f84870e7a14949ab979d075e203a97dc72d259a) (ReplayFast.packedGroup 6 0x4bb26f3cde7079631fa6f3caff15f61a9c34a8713079a2e646edc28f1b935524059931e9b3f37242018d9e9b930a9c70d86311c3e1c9c31a871305c60b7c0f98b991af60cec63f83c9277d367e70d86311c3e1c6c39386351af656ac1b642a79c3618c470f82a71af70e746bd42a79b3e0a9c043847b08fe386c57f8afb0c62387c38d869d0d4e1c9c1f3890d2b760db46ee8139265a4c7c06682c505be35f496784451b633c9431c8fa49b3f386c3188e1f0e361c4c3b88d7b8cb60cca36ec10d2c810a9e57f8afb0e361a743538727054e1b7499683e506de0574044931501960b1236ec71b0e4e0ff41b642a7878e0f9c1138e1b15f22bf43188e1f068a1c6c393836d03f6083c11e8c150dba196c9e9891b106619746bd82a72b9256da6bdce1b1dc218e4ae48efc854f054497680d501c209441534d6b862a0c5c8ce4d5b9dea34e6240851e97bf2f7c1004d31990231d432d8c7a9a4f036c671c14b0375334e2bf85810be210fc6094c7d89024dba635c6b52651304e9a4930f1f91301e07d8200972f00b410c8458970b03ec5274af7a8c61df257ac52b29792b0e934906d09ce4992496c04d009e38ba47fc5332af1233603780730b4d22f636f97048e9f01bc03985aa8dd31ba43a78656917311ecb4d959e9097013c029858481874d84061435d8e7607fc99983e11252249c46d884b06ba3f22431c4eb29a91c2602996a48d136224350956c8d0f08dc9c645c5a46642c42a19240818b01ac3e188810fb6031422443338402233410087091bf217145cb824f079a1b0c3438d391af6123436f83330ef25f2448d870111c51a1e47f82008b8b1c246fc8ac30d12218c45e8c1311fe34e43438d7b1c3212342e286290d76614c45c48ff8e1223fc6fc48bd8e1237e4a2588bc8d131a2463e83d907ba0f7c67192cd1825218e3848df910c622f647f8d3890c72b0c1ea892d11791a261ea87091bf20f2c57a85e31a72512c34497a5182635ec0b382510dc212342fb886326c92bd61e587091bf21dec489932124ea23dc6bd4ac38e1237e42f08db091ff4cac6bd48bd91fe22f43dd9353123a0f04341877c91ff1c246fc85c51af523363cf8e22909b178c97f47098bd21814384478d87ba5fe23a0c71d0e520f9cbbe47098f3e388c0b995672afe376c6d88d39225a35ea358c36d033a0dc2199c33312491a1e0b383c70176065c305c5ed04010cce6d892870d0e0f341998b9719c6512c609860b11c11a1e3438b970d62182e0b3860a8d631a243db928724fd1a1e3db93950c1617840b98df88c17182c67183330f6e1a1a344c3df2896304a343d3d31c310cce3db88cd15ee2bd41e383cd07962e5c63e83910d9602ec08083032a920cec70c81db03da1aec31d932508420ccc270460b8e7e0bec70c862911fe213429194311bf116fe2fa852b0d0e16fc1e289250d121e32175c2eb24aa4c7424d930a8b2311e422d456385f25b1225ec7412611080625e8de70ac6615c1004563840212f46f38d270d821ac463582f92a8224642b1871d0a66367c6e498151c121ba42c84563840212f46f387090ac513e605f84f88ac7349c36086b118d6550448992a30796080425e8de719a64f2460381730ac61c3c38f8d270d821ac4635954112320be410084bd1bce4ae4704944d1b3e14946e4860b0ea2176a358c6b11a4d1d4e08087750d4a126cc0b45db8eea606c2ed46b1840212f46f38d9f314224645618d9f040212f46f3860f0a4a0fbca8a8e092f520bec66987530d612b0e9f68dc89583149c4804a9b859e2952241c629090523f605a84e091771de448d89133026394242cc6290d7622ec9e947c98f7a0f0a25ec7c90f7635ac1008e031ab654cc6e483ef2e061e7470486591c1912d625e8681096910d636085e32fe1080610086bb1c050cde19b89128403380c6cf8e1111f63834100843519a61cfc17d83c7079631ac1e68b8505da21643e488872f12379c47e8d270bca10ac55e81db2dca2a6a47ec6c915862afcc25983b092a17ac47e8c06886b0f345c283cb18d60f1c36482ed02022b0c55f83912ad261046cf95491c06076c0f78abd1a4e60ec05d86a32a8e10d404485152dd92af6c5093af291921661ef83dd180e2164669420191f638347088abd07be0f746038cd309a238243bc873b07be301c37382e707ba334c1ec891b1226236c93a92a30402092c16081fb1ad63f24be4931b087e4f9a100c3df180e0f741004abd9c224ddc708892104a2093c6038b8527d2244c93a8787265e52ea47dc6ef0f5108066b593490e76334c5608abd2f9208046f383c302ce547a46ec3cd2db91f2649588dd1c1a556c66987c91c2223961ee957a8f93556c6699557079a2e141e388dd1c1a1ad4430891d1a6223ec6f395611a4e512c4728c070496380c36b88e10c5250ac2dc87c8aac32474ab048fb9a622474ac29557079a2e141e58c6b11ba383435a88fb289654243d98c0709f60b2cc1e4d31aab6555c1e68b8511ba383448e8e030cb238243a786e91a62512cac2cd272ac362846cf555baaae0f2c6358101079a2e1446e8e0d0d6a247446995691b3e076c70198a116c218ec69397451bcd555e48e93e8aa3f547c6e488f9b1464bf4306847b11f2553610d9436aa3f4c6c6b554bb8e7e382491d8cd2a8eb1ad43bc54338e7e55829f4d3d31c05)) (q (ReplayFast.packedGroup 6 0x38474f9345020a00d473b530987b21032607d2cd05860f64adc96cd0c6618d431882a70cba4e8c982822100f21a743538e17058a03340178ce50e4a1c9c0b78c0f2a3e044c09d8e0b0e8638149e981e312362d6c5b888db2611547eadc8c0f05860f64b6686350c620a9c11080791c2e021c32e92cd03ee1a9434a818d0312388cae484e12a3e59045c75305ab720b0c1ec869d0d4e0b042048f34a59b0b0c67283db2e9a0b0c1ec865d054e4c12698c65d0c6234c496687a318fd4c16ade86a70d2a0b7c98256cd8d3a1a9c0268051059156f634e86a70c624adca6582c08cbb1974adcc631058633941ed97448cbb0b0c1ec8e61054e1a7435387270c621c4c32e82c1256e0f4c19d558d84d2559232ec2c307b2398416f84090cb94fa61a88ea68cbb1a7435387270e26529419d8e0905810b0e15382c30cba1e9466a465d854e0b0c67382a70c620b0c670865b19b90b0e16184090cb9385e3188635047e0882608cc111dd9197632e8e61054e18c431a863307d6385c7b18f4d04424adca5e80871e42116401b8f971dee012c23481512c9d4ad601e86350c66027c083802e9ef31ad435d8e1a9c3f023cab24c0f8f4a1e9c70f465d85860f5432e4af385f627f612796c48cbb2bcc4fe82c307a62eb432e83fd1e412bce161863513570f4c0fb465d981e078c58d42c393fa2bcc1618f791cc23d844d587270e26197475592b524620cf408281a7263e3bcc72f808b02a203549ecd38901814ad69f483eb1759383639386350e2648c419d833d2936383232ed3e91cc23d8415387270c6218d43898047069e051c79a8221044a0aec95a92b7044e397c7a5833b01ae271c63a92cd0cba4f629f4c2a70c6218d49f48f3507d608929f4ce611ec20dec1a78eab033a069c7668ef31cbe035456ed3892c8d26ae027805115b90b0e16189fd054e1a9c34a8631274626ac16f828b256e385a4d5c3cb17590b0e4fe8e610e4e1c4c19d82c31355386675086471d6126ae4d587131cc21c9c19d8e09054e18c495b8e17079a2c6a70bc69d0d4e60924d5ce610d4e1a544d58dc9051d376e7628e97069e3b226e4c72724621c4c6e449ab85be0bb4b9842c3854e18c495b869d0d4e18d4038804d135607cc16f82c2982356f47714af38c6227f46088af307d63de2579c63115de2bcc73086a70d2a1c4c1e683cb172a31ec16f8dda95db03246d74add9d560d3c79a49fd85f60a5473082a70e361a9435387270d2a18c43898add0eb61e8c3b88aed13fa07fc70b8aef0d765ca463d83d306760cf4aa481db02c25c5498f95b92d9a2af45ca8d3701664ce426e848112212bb63188635054e08947308f311e6e08ec20183fd1e5e3b8c79a80e102a20f2c570d58d071d2b763188635054e0a541128e611c324fa47988f370476100c1fe8f2f1dc63cd4070815115da2b745808e1d160a1974b934add8cb6199456e8ae12e4d2bb670c863115da2bc470b8e210cda5c9e1e6890ea7d30a5415386312e4e03249f44e61854e5a942008ce52ea20f6c7308f36aea31a7420586a7054e5a9420082c12e9b18c4ba2d7311822303c3d1865b182d3986672840708025d141ed8f79080218c434e840b0d4e0a9cb5282c1080e5d1467283db1e9a0a6c73081ff0d2a0f345ca95ff051d3396153863119ba338432d865919ce1e8c67257458d3a102c35382a72d4a100416086312e62304460787a30cb65c9ab98c6311822305432c8c0eae4f388467381ff182d5c1634e86a7080a0fe416056f9adf23eca77fd6dd1e01387e70c863106663bfc70f570388ea11cc7e055bf8c6656fab7cc6471e795b763238ee2ad8f1aecb63942aadab11bc23a8fa8ad833c8cb288f38ad4b18c431a958aad3718c43198458ac8359045638e22ac8317bc9cb8de6ac6f390472385431c514fa631893e91b5127f64fe8af303fe26aaae5d5cb1ce546768ce8f569bf3386c6fc8c7e8a532e6c2948b66abb3324c68380c91a79573641782749c1318d470455bb9e4e38cc2558f22ab6f39042578fa6ab573b9c1338ef2a7470f349d153078d4e1a5498355858d3a1a5437f55799c7a3df42558f849b3f18ccae4843b0bda367aab3ce311dce09a4770556183e60cac147555b85363b8aaabcee11dda0c4c7795547847e4cb2a8fc6a50d2a138495e8f591e5a09a472454bd846608dc78c54bb87ce10329f6c23701c20b72153c2a70f464fb2a31cf310c8e3d9aa26c20f04914ff6265843688b718c4319857308b54fb615387a717bd4fa66d7865b1b694f9e38d87270c6218d41b782b129a14efeaec8ee0a59b18c4966538d8cb22bba9bbc3172a614d96393871327f90a9e9b282a70f4a3812153ce19054d4dbe01b823326894af695e8de891fb1a9434a88fca6cb0a9c70c82a70f4a4d92711c6350c66388a9b2c6310cb2382a9b0c3171e554b3663a865918f54ae61e881f28da31b4436a8d78a4ff3ecc7d284ab1c85495617c83cb0635467673d85431e9d38663188e189c4705e49a34e199c32199c32c8e209c3318c4bb48e1c9c23362c6a585f31b2d383608293f284ef18d413b8e09848607ca701d6371dcd37e60f18b989bcf3cb431c8faa9b3f1a9434a863308fa35ee26f843a95f3002cb8b42a79c3618c470f8345054e367c6bd8e1b15f22bf43188e1f1bce3d847798f4b04760544070865b0cba) (q (ReplayFast.packedGroup 6 0x58349a147eb85863e9c9828f65029a00d402787eb106a1fa4a7e966b1cc601143df9381102a570c79183172cba046c76880f5002207949988e412d5a09bcadb95b91ef94cc631a863300764cc2ae1c2c31f4e53f401a87eb260a3d940a6966b1cc601143df9381106a1fa402781150e4e18d43198713007e570c187833d023603d407c802f1da2026472097272d59570e98281150fe63d3c0228f65029a00d431a834303ee3ce413195c2acd70b0c7d394fd106a1fa43f5804f260a3d940a680350c6a59ac7a7969b1e4600fc36e8ed101f2046c1878315068607dc7be8f3904c60a0c9848e4127025a0ab4dc8350fd259ac7a782c31f4e53f43f5804f260a3d940a68035062e597408d8ed1000a004436e87bf00762054720826903c959ae9828f65022a1fcc791965d03363b4241ac2c32c8220d2af6c23f259b0acc996483585863e9c3f593051eca053401a871b0d3a1a543899343009601240228fa51e72398c41a808708f64cb47d4877105661d847a786ff0de60cca41ac03505863e9c3f593051eca05349a1804b2d363e923f5c46108e2119441a8fa885873bf49668ed101f24c147b287eb061e04543938713067e053408d87e5100a1fcc16147eba59a3b4407c93051eca0534b35811b0fca201477e87eb05870b0c7a747eba60a04543f992cd1da203e47b2814d2cd6046c3f588550fd2206411d86312a620e3c1a28e172d821bf433395ecad07023c06e80a8acd74b3476893051eca08ec0a68115006a18c431a8633062e0c547918f7d0fe607d40fb82831e9e021c1318e4101ba5864b3587cea59b3bf49828f65029a045496680e101b603547a78e411cc61fcc01d8183009a068c36e96131f5e3abca8f8d82a59b4c147b2814d03764c147b2880727ea3c8cb41830f25995a0e9828f65022a1fcc7a78237029a00d431886350c6607d4043966ba9fe59aa966d3051eca04549fa8f230fe63d3c11b8807100a1f940a680350236001407b87c3259a3aba9fac80710a2201440a87e5029a00d4119831702360e3c00280110f8619b40f45305a7ea3d3c77e814b0586201c9fa8f4f04723bf4070814b260a00d4b4187c2a7ef023405453f5aed24fd43f2863527ee390401d80992936060c7918f7d06323bf40a5811b01ea03dc98f804f1d5d4fde9fa93812daa4fdc731808d0152098c70497311e454fdeb6a977d27ea4fdc7918efd029653c4b98c26f2e615df618795af1e460c64b9857699da203e498293f50fca3bf40a5811b061e56bc7919683046a5da2982c049260a5a9479c57699da203e49fa87e51dfa052c08d830f2b5e3c8c18c8f7d2ed25dd62028f4eaed300d477e814b2c9d5d4631a826304d2532479145e781f2179aba6c31902355d16352869504fa063c26c94c4ae6310147be5727ab6e56e60c38faaa7ef013412393f5270218d401f95af03e6526c18782631c8253c4b0c81431da21b7475753f58fe24fd49fb96a4a7eb00d479c80492b723abc0a1822f2d061efc9fa9641a9fa3e9a9fad5b91d5e03dcb2093f4adab036c77e56418fe2120423c8fa90fa63e92a7ec0e31df94fd679c95b91d5e050c117803500921fc4b4187bf0e361c9c39086310e265b547d495cf27ea3e94b2094fcadab3ce4adc8eaf028608bc01a80490fe25a0c3df81632daa1544a8f8faf0c2e169ab6ac0f7028604c4b20c3511f2a0ffcb208f4ead0718c4319846108d259ae22c8fa4acd3034caba55b99e72102c7a7822b009200d496695b90f7e59060708efcab7b038c0de55b982963bf2a8fc5510c6218cc2ac855f1f5261947d253f786c60d14b168eaea613012411787bea60b01240238f3906c63aba966c4612daa11a441ac45b1f491fce393871304ee0cf4a6547df81ee4fda164ce630fbe0b2479c47df81b618c431a822508860a5441a87d72ae90b26731808d008a0b243f9815101b600cc3188633045a1f0c23087df10061f5cb4196691ec23e547d7845903563e9475784412bad1f7e0a892dc8bcf052c08d44438c6218d41108225256e385c11382950bcd0b2673180d3011a029c02286310c6a00441648e7b033a06947578faf1dfa03dc0a28e871ec21f6c3ec93811042110c79c8225052a1f7a7b0c08d0c6218ccb3596831f4e13c4b688fa4888700cc2218f6502fe580c7be8f2304de02a2221c7f30e361c9c39086310e2608b41a782050f8604cc230855108864fd47d24e7b81ea3b4407c80ff1d0e3abc01e883d809e4fca3efce6301a655d43ef883d0c6218d411092b71c2e089c2f3cf230bce3d3a164c69d0d4e39ec1648e17058939ee7318f951cc203d43188635044a3ce473d8eaf01fe0d44768897712e658f273dce631f2a02340698e7b0fae200c07a80a7009e3d8476893f301f200f47434f61809e3bf47b0803d1a4e3a1a7b0c0f52c7939863188635052a0a847304e7b8c6218d40609669052a39861128f38928b2cd44a189451c46178459c4e5981c234c69bc82d499cb03540708e58981f0e74b52465d8cb61964199437b9d46041473d42c381c206ea153d5b9259a197467282c307b2398434e86a727460a9c0fd8349058210247b042a79a6219749668e61058633949d182a7260a385c34e95b90d4e0f6416293090c6218d411080870c661164b668079019a00bc11381f7181e3c6c78c8f251dc20d2c1bd804b08d2) (ReplayFast.packedGroup 6 0x116e1a59686876b18cc1cfc47d27f90e2e1ef82a685933eec16485550ab23ac2164cfb50abe3ada14ec04f021a4cc214bcefd05923ebc14e8ed1073e398c14b8e8701aa05fc0be8f7d1c8212840468f6129b202a2164c2971d0e0a74768817d08b50a761c5829d0c320e2c14e862305923eac1cf8e631f5e16d441a87250d4a059c2ec82971d0e1a543188fa709b213ac4618ced1aba1b640da8189095a127c1ec8f7d076a49ea41ac2c91f5639041cf81671cf6398c04a845b1f5e16d47b0945302d9116e720839f1cc60e2c1648fab053a185cae28fa72b6e3e9427394d4873f0a741c5839f0c323eba1cfc39f1f4e53f422d8eaf2a3e013414b8e87256a3b449d38efc88b70e7c7d3804d052e3a1c1c582c91f5600f408281a9263e3ebc04580971c8256dc06f80ab0faa2264a978fa508f6116a1cfc38b0c460a721c5cfa91dfa054c41a89351da20e2c75780ff073e04bc2c8c7ef2e7d0e2e14b8e8707160a7441a803d009e041498f80971cc6186c77e80d5126a3b447d48153037a200c3eb94b5106a3ebcb6984f10b210e2e49a8efd052e3a1c01e8e4101b625dc7578105107a20d414b8e87126a0b240cb87251dfa390406d89771d5e4bcc1968f6504761a9476885d91f560c3c0828fa902a606f44038851007a013498f81a91f5e069c06687611e9e16d4b698f9507160f6c5f44977926a3b4441a8efd1f520e7c9d349359f523bf40a982971d0e4c140bf817d1cc63df472080d509420234af348359f523bf40a982c91f560a5c7438fa701c620d4768930502fa398c72095b7271520d677e8fa701c60a7416486251f52054c3188633037a200c3eb860708be3e94b338e6303523abc3f5c55b274d0e7e2a8855b0b210b2614e8efd0592054c30f8fa885930a5c7438efd031639040c08ed1031a1fac7be429d852e3a1c01e829d05920e7c2218835020a24d40c0818b03524fca49ac2971d0e20d408282c9073e110c01e8fab1c464f8241ac2c9073e110c38d86a50e4a1a547578581106a25dc7d593972586573a221c71b0e4a013c0298580873f0b242a8829d0c6257142b88fa52ba63abc1cf804d00a2398c79c8efd028a03542348647045e24d43da84430fde3b4407f812e873f0b2414e85711d5e25dc41a8fab052e3a1c2a893e101ea3bf41cf814530550e7e14b8e8705920a742b88eaf106a3eac4bb8efd02c23c8c1cf95c51f4a1a9434a863110aa53049cb94d309b213847b28481031216bc7be875b2d354f8601e931f11fa4e5a791c39f05920a742b88eaf12ee20d47d595c51f4a0a5c7438161007a1a9434a86310c6a18cc9f08f7d29824e5c26c88fd09c2120401780ef017616bc07a8123011207dc3ad8f2329a75a943238f38873f1a54164829d0ae23abc41a834527c23df44bb8fab052e3a1c0b0803d0d4a18d4319939709b223f42708481005e03bc05d85af01ea048c04481f70eb60e7c791c2271e463d941899684a7c30a5c743817f03123bf47688e4101b6595a730d5e1040120d614b8e87030220d24bbc2971d0e00f431a86331c4605e441aced1106a3bf2164c29d052e3a1c01e86a50e4a1a9c164804f020a067c0d4931f014a02d40c58fab0bb24e5a164ceaf08860b247684443853a0a5c743803d0e361c9c083930502e2069498f8e631f2a01449f096cd1e7239841a889768593534c14e82971d0e1a9434a8efd106a3eac16481891efa110cb079694a8bf0134a2f560facae0d140a282971d0e18c4b7d8fa5037a4e9c403855b10a23ea4b20875b2d363d94b0196a52c1e5844a7f569b868a0514318834f04763ce41c792b706263c8a221c0d51cc606b41d88f9485933bf441a8167053a39040cb80db2d36595c06d83452d823d941a782c91e7220e422156c1aea25dd2164c34506960b240d68f94ad375c647204835828a20d2a69c2971d0e16c40b98ed1268e03fc0c6818b1efa3bf472080db0942534aa87c6fd2a1d57ae14f95eaacd71204b0b564182c212042d655e18c625782ae1c105263d37260d48580853b1a9434a829d1b9213847d587250ba64e5a6e4cfaf053a3eacae18ed10b6a1a9439285d3052e3a1c0c48f7d15260f2c1d883cd18b63e545b984011b91570e14b8e872b8605f472055c3852e3a1c9828e631f5e3bf47b087d72e7d0a7614b8e87053a3ea40c0818d03163b447be8efd1c82054c3f55305809a4ad27a7c5510aaa16467d283a98c6218cc2c8429d853a0a5c743871b0e4a12040b085a710963bf414b8e87031639040b084810b4e15440c08ed10b5e00f4393871301b64e9c757810525e64fcc0c68c7d1efa0ea47b2833b02a2090caf4826b1e9d0a7677e8fa7052e3a1c071829d1da24c140a88f652c063c8c0c6818b037e3df4720880504de56e69c09618a60b0a747688835852e3a1c0c6818b1efa39043f5d5e90943098c137826b1e4638247a742c38b2603ec2cb429d852e06047434297852e4c147b28115046e08cc7a787f31e450a5e16193051eca05343f58eaf01ee0a5c720829d0236590441a429da60a3d9431a830f062e0c547918f7d050607da14bc7eb1d5e03dc02382c31f4e4c147b2814d022a00d434e86950c6a037c41a811b061e0c5c18a8f230fe60d0c0fb8f4f1e725344b0686ff04c60d3c379890319b2544c250829d052e216241ac047260a3d940a680350fd2)))) (q (q (ReplayFast.packedGroup 6 0x4d1449ac04b093e399221bc935076a373c6269703052e1a9434a863315ba10dc63b8e631d860c4c76681891af5398eb8183b5189a373c49a8add18ee01140be8dd52ff931de0228f691ee63b2478d823502fa00dc3df8e3927025aba626c153128b05447b74437808a24d41da8dcf2e060a5c35286a70d2a18cc56e894502fe05f41488c7709be10dc23b8dd5189a376e11a9344989b3c9c7928c4d1e3d375601b80331c652b7602283b5052e18c456e81bd052a200c40487d725ce31e49a180371e4e599c7924c79844e4cb4b084945808a3b249b78ec2926b0ed46e79703052e1a9434a8635106a589c26f94252bba5724a6b8073010e07cc4a282951baa011456e8ddb18f23b7449a8e6e98f31c9c389833f0d2a0a5c41a95dd00824c7c07a86a5284a137c1da8dcf030659fcac88c789bb7584c0c195da9bab1c9c389833f0e361dc47348e6b1cb6393472a85410ec20c5c6274dcf81c658ea4a2c6a5052e20d4a1295c9010e535c24e8945076931e67268e891d063a2c626c4e712ed251631a81f3265a58443c496012c4e5c0c4a294430e361c4c3b886311f8a3f047b496f90a821d846d649459c9a3a2474584e727611e2601a80371ced0b9e17387890e261c6c3b88631189a31e44a28d859b36196c6cc4c79928a0802626c71b0e261dc460389458352189244ac20101f631223c4c04d052e010434a88352bba4c7c39387250c4f128408942e7852e0134ae48087093e0104711871b0e261dc41da869d0d4a1a5431993050876137ca12818918ee4bcc76882e72bfe0adc37f86270c4a3982313d2f30e361c4c3b8869d0d2a0adc37f84ad0d4a0f6439383710e4a1604a1286270be21e4c15388950f120cccb0a8be30a4a1cf467889252d9e33223c4d2f30e361c4c3b884ad0e4e0dc439285812bc61ccc3c48927124a4a1c62695531289313625686271b9e1494a4248958c6257cc77e812b19590b9e34a86a509be57fc626869d0d4e0b0438d872706e21c4c3b88631112a0b9c6ed8eaf1b0a31e46fa83cb0bc23e326c2ce192df23a1cbda42e78c62337c66d82e70cb9225638d872706e21c942c08631112a03247318dd519721d84a314c4d8d3a1a9c160871b0e4a160438987710c6257cc6c28efd1cc63abc173837d18993bf610087a706653b4638d87270c6218d410f822105760dba757cf3127d23d8a743d4ad1c32156c1a58f969cc722546ea87611ece156c7534dd59f825ecc75b4dcf895a58546ea837d28c531de39386350e260cec0f98c73810e572244aced90ec23b2240bd6151baa197c32d8dce895b18c46398e630cba199c63b43b5876a0a5c7298e411d0e3b8411a8037009a010431886351e0e11cc76897151e1a3bf47738e031d5e0394256881727f23a6c082931f012e559c44a82412c452256771949d061e4bca256c0e5112a18cc256850a9dfb3b44b8a8f0d1e0e0134020871b0c6218d431987132bda3b8c77e80df1c62025c01781051d36102c776877127ce1d841a78cdf25ce3bfa77ece871dc257b47718ed12e2a3c349828f0708e608d401b804d008218d43198efd1c62025c01780f5020a3a6c0a48f7106a20d3c77b84011dd93bf677180491d823c1c2398ee1046a00dc319808f1dfa1efc9c0969f08753bf6b8a8f0d02aa102c7764ed19e0e11cc7398efd1c62037c7688f23029a053c77695431e193c8e7438ee12bda3b8c0248235006e010431987bf27023c8c76084ad2d153c8eaf68ee3009a18d4319809f0dba00bc74d80f51ee20d440d08ef69da33c1c77e8e3101be39cc2398e871dc208d401b804d00821a7435386951c061bfcab3828d12c23b4436e8e9b028618cc25689029da325847188e731d8258643e78ed10f853bf67398efd1da3053c7684efd809a18cc31a8041012e00bc07a8e731e0e3a1c7708f2301ca3b9caf68ee3039257fc14a8f3902361f8c408952b1df93ce62058fcc9e4718cc21d8e871dc208d401b8f0708e63c8c9a188ad0f86225424e84d52e2a3c4473984730c623c342a0850b2c621662791c04b1dfb535c7804ed1ae2a3c32757ceed0e361c4c2c387610ee23aba743ce871dda08ec7208f0708e61c6c31a86330e265c54786877102aa1d84757949b1c1238c4131843b29ae037c24e8f010096240a757c69d0d2a380c37f83329d0f390478386350c660914ad7960303e60c3c1958e732e2a3c340a78e872c0e00d413184730d4e1a54718828f01be53c498492cd1dc53a1e35294251069398e31895f118e50ed614b8e63076939ee1ee82a69b07050c6c14e638c624b9c78084e71c823c1a1dac2970c620ed49738f00894305bcb1e43b5852e12841da4e4188fa5722590c14329d10ed63198f0708fa0ed421b8e31093a5352283c3632d49128614b846509423c4427d97151e1a036402286330876127426a8e310066023405587cf0faa5bbc44c8eed0a0e102c701483d9f96156c75c44a1887e119414b84a1107925de1e68b20926b010431a863300e6021c23f802f03e63b6407a8ec3029e150411a87c49187099ca4e483d9d8220f406c8e31011a12bc9c180aa907b010414e8e9b02fa39cc06c86350c66230c0bc883d0bc2178ca7c98210a09230e31880511dfe28d241eca2902de4cc241ac6330875128631984a1095b127421d44a188ca036428288910fae599a24fc63125cd) (q (ReplayFast.packedGroup 6 0x19da094c0511c2e0bc49f340198032013401d809702de4c7a00cc04d0076025c98f82972bda18d4a4d805701a200640678295056e24d409484331d863c841d884091e3d04a607a82650d4a1c943938e9702263a7c7508eb11c32062c0e484112a561764094881e926b18c431996d08867099431c809701a2033c14b804d00764c7caf6871b0e4a1c9c318871315ba06a409d85db28ba0ea415384331d2639e463b8e888867025c38d80d1019e517415387270e261c942ed82650c720a54026803b263e03d4af68631126a0c642198f911e6a3e0463bd37b0c8e37aa219c2650c72013401d8097263e03d4af6806100ca03440c7827d017a1274219887510ee20943f6811d0a8a3d047db81c92a5510ce1328433085e15142088fb6926b0184031811b0fc61fa43fe88192ca207a47628f43001a4dec0b6412984ca00e431881c90c721eb40b58dea8033025c06880cf052e025c026803b263e1c94393812902260adc2c880f5052e57b4026806101a2575c0968551075200641a8834f1f2e3d8c3e9824702be31f47d0401981ea3cdc79d834b0fa63cc479f824700310deebfb812c852f038449a8ce501c63d4c14b8129009a00ec04b931f01ea1c94393837b1eb6068c0d68ec702263d340c483b11e950dee0df88030fde575c2a8855f07523d4214bc04d0076025c98f837b1d460a747638c77052e027263bcea3053a1c9c389871b0e4a06a42ed804d0076025c98f837b022a09942108545233a3d64267861d0bdd31361138239047608d46268f4695f359fc9c087e515f202aa44cc4652a511f1607c9720893f11949a1443b88d24d0a173cf9b056e57fa14bc7e5100a06fa132c2972e2a0a5c17386332c0e09921dac6352bfa526cb084265887608bc3e2849f076a22643e2843b046a127c1138239189a018c2838264989b1a9c34a86351e325584ad742658c6218d410f82952d4a0d1414b95ed04ca39dc7198e9f1caa55d494b962c84cb18d40f9827726fe09946cf8e609133019c03182270c6a39e471a96112b5e07cc187826329e259fa3e2c43b093e0a5c17383b52c06535c0c087c52c065844b52836300c6089c11a8d7b1d3e4e9c76147c5846a3caa21dc49f052e0b9cadf9703076a18cc3e28fc101c63134b03843b1c8e060424e8ed92d161f5444c850b0de6102c7ab4c4d8f8a36ac7da83b5052e0b9cadf8fc101c6589c747803529fe375241ad6b30f7d1f1614b87c5093a20d23e2c29705ce56fc1da8633189a0b9c14b95bf2e06127c6d58dad1b4e0ed40a983771b4a1f1463b8e0d0f7e01ac9c088992d16376c74481811da5376eadf8e411bb6060428586f308163b1a720ce8b1cde139c2728e4d03463a4a3e2c7c5052d38366d383b502a60ddc63b806b113238326d2c2e7052e56fcb81849f1b56369c1da8153006a36926eac8071ba9383614b95bf1c8a142c379840b1c6d37560e283b49b5b369c1da815306ee0a5cadf80410c66572421d807309aa582c63b87bf00d64e0444c85051f663914b458ed501565ab49588e670ab61b747594c77806a00dc0198c771c51369e30485072ba53136b03960a8f8b18ccb03460b81f21f1224fc29705ce313424f871b0e261dc4319843b09aa391c71c87610c15313638d86a70e4e1a543188635044e08e411d8235045e3d1c78d8f3103ea07cc13b87f300a257b496581811c19127e14b82e72b7e369c1da80db00663134b81849f2d463d9a6d3c3b501b600cc38d87130ee2313414b82e70c6636b46ea8e8f0876535c24e8fb529fe1f3c6d34df380963a226edce8b03023b526eac76104020a5c31985ed087536b61da80a70e361c4c3b88c4d052e0b9cadf9703093e36b43b08d9f040136b67da823b076a036c0198297009653fc3e780330f7e1f9431a86332b9210ec043849d0156240c0058263023607cc9b04dab893e0a5a6d3c0ab2d5a023c73493051db135ee31886352c06584479282210ab60d8c74f4c779c66580c71c4c738c62199c32f8ace95bb013cae142e7852e3904173493581c2036c71b478982a6051475b44378ab64ba2173c3b5052e5c0c6398c77086e373c1738e691caa24d46bd42e7876a0a5c02086950c6a18cc17381532c4e051475b8105009e00bcaee843a85cf0ed414b8c7318ee10dc6e782e72e062b743c482350472102c78c4789852e31cc63b8789008a36969a283b48f1300dc3c48dd502fa3b0a6bdc153006e376a21bc2e7052e01040268437263e025c04f8d77880e065a304c04b00923cea21bc4370c120804173869d0d4e05bc2038c0f081610040cb82c12bfd20f641e8fb68c1318946bb8609054d35de6bd8625086e1e942f882970082013471186311c2a37d46d686bb16ae35da6bdc6250be210dc14b804d0082388c9a489251af61e946f793671b4d35ee3d287a70cb910de14b804d0082388c35286330876509421b86251af6369430482a70db21cd42f88e231b56196c5ba86c3079a55ca6d5c7350be2509c6d54da58c4a1a94a1286311b4a37ac5c486c30be218c45ab8d6e9b4b18942f886670f4e36926d5c79f054d36963188df30f3e51fc1534d7b886e18c46bd96310f4e36aa6bdc6310cb61e9cb188da4886f1d6c3188c071b090b9e14b8c7318ee0b9c21b4c778d4a18d431981f3284a10ea21bc3b51b9e3134b818297086e396c72a823b006e) (ReplayFast.packedGroup 6 0x11e428d851f093a18843119117222a072415c82bd0d5e4b2425f8551221214fcacb41c984ee033c325849701421aba003c04921ce011481a8ebd1d7e545c0e486ef0092439c0229035056608fc07482f3000e102c87c400785023fbc022903504c6000c02b805b29da001a13bc0eb08f2594c22c40078092439ca8b80071d7e3af40e4826304fe09ec87f90df062607920e4c2b32696192c1574129a9ba5972030d2e70702505a008c0151d36004400a826508421a9439286950c6a04a40be818b03123c442ec80612936072478384d901b212a4729827702460a5c2059556852f30c42f08c2c8393005400881290c6a0184a4d8ee102fa3b0407f81891de6015c1328421277e0a5c7298095126a3c0420883af1dc607241e58358875f385c20593e6852f18d4a4d826508424efc0c48ef30c6257b413b89351dfe048c1e58c6e80c30044094817d002a3b0407f87270d4e062439286a503161764788806100ca099438d86310c6a3b9c06b80e51ca63c1c13b893502463c0420882970a7e3c341d79603068607dc1b88c1126725b7466b8c8d2d2d0ebe34a8f110d4e0a2c77095ab0c4654f214bcef30d4e1a5414b828b1dc256ac1c5c3cb16450a5e38d87270c62580c1a1837118223bfc6554129802200ec00a82650252060c0c28e731e22151414b8ee701ae394c02684a0852f00547798e730022099421087270c6a1c4ca4d8ee106820e2a094c297002200ec00a806101a2099421087250e4e18d408982771ce6394c07b80d901ae3c1c7738481293604a477093bf1dc60ebc0c78ef30632046ca6e9650875f0344008803b0252005473982651e22151452d95f505e2304214bc297002a01841328f0d1ce6394c2a180f701b2047478387e305620ea43f787d31e010e2e18c93bf18950a5e008803b0e4a1c9c026862704ef00ec31a863328bd004600a838b01ba3b9c2c8829705620ea41c580d3002a09942108631075e00441a28e171d36394c7868ee31dfe3c041a8855b1dee37349df81a104ee580c0c840118716034c00a80112bda394a008c591052e0ac41d4801500c2019403182650f363c347718eff1e0210442ad844b2d2e21fc00896588f37005474d43af8b220a5c15883a9002a4f9c70b83af0e361c4c3b88eed0c623c3477f876119bd0ebe9f38e1718210ac638d87250562160214bc38b075e120414b838b01ba00540688ee70dfa147a14bc38b01ba034c06f801504ca108435286950c620a5c3cd83af0752187430b8e9b1ca63b9c7808f111e2657b42af84b11dfe1384686479b9e0e1c6c3928617126a161214bc38b01be005438d8725052e160449a8f06852f0e2c00a82970b222004786879b1d35200613284210d4a1a5431084e08f370374069801500c2019413286311ca63b9c78095ed0822156c77f844b1a1a373443c842b114e164a2c8c38b075f037c00a8f068717005471842b188f2573a14bc6310c66117a00cc47b08b10056032826501b6035414b80192c16389caf68e35126a390c2088647002a38ac1c58e2d01fe0ac41d7844b2a32575a1d7c9351c8615442af855b1c96391c30b82e7890205842d342b18032036c00a8e2b00ca582c06a8e27052e57b471a89351c86191c15882650822013406887270c621c4c71482e70ab6391c24082f10fe638e419f93e71c660c5c1a78c248717099449a8e4308224c140d18e291c96157c173d5d511dd005606d8019052e582c06a8e272bda38d449a8e430c8e0ac402686dd00290ac61328631007e0ac456640158032036c06a8e271c5a005471e83b1034e38fa158c6391c65005600a803d15ba006406d829701aa389caf68e352c1624d4721864704ca09dc719863907f61c6c34e86311c7e06a406687950716302a00ac0db003238b414b80d51c4e57b471a960b126a390c323804d04ca1c6c34e8631032209dc7198639002a2b340d3931f1c7e06a409c87951cf6335a00ac01901b60a5c06a8e272bda38d471981c904ca582c71480f9126a390c323841100ae019401c808b002a1ec444088010352598c225816d0be6392a00cc29701c6034413284210c6a00eca4d80191b9e5d14793804d012e57b47c28f3d05620ebc76a82e715ba3a2c18c92e4875f18d4a4d8f2704ca108435286952b523a2cb148263075e02f2173c0e300323acc2c880e300320a5c6e7804d0076025c98f80f52bda3cf4030812d06a20b9a158c0e30032099431a829729363c9c6e795ed1e7a013401d8097263e03d4210974500c2204c40c87e90f363acca9182b1069e3e6c1ff8f688f373e1401d8add2e9a3a2a158c06106a2548a00cc635052e526c06a82650e3618c438980191caa18e449a8e650f3639a467280511c2e0ac41a28d7b0a0e1dc472d8c770ec235cc222813d1ba135ee7348e6504ca393ca728e4d2b5206ba672c0d500321e6c49a8e6504ca0a5c31a949b1caa18e472b8647081631de734871b0c621c4c3b88e5b0ec238523cdc0d5003224d47328265052e18d4a4d8e550c7200ec068863109021e6c72781291cae191c56782f127ce396c1a78cd68f37120413280d5003224d47328411052e18d4a4d8e550c7200ec03280d10c62013c0ae82f10112396c11f8e570c8e35bc2198875292a1274ad8851b2cde1e6c43f8e6d054e17e42254433839201940318825103621bc102965106fa))) (q (ReplayFast.packedGroup 6 0x742c686c12e3e1b4c36f84c88b1b00742c68965278a085c19983c728ea244c56b92750cb22394574923b13e5163600e807700ea01e403d83cd0b1a01541fb89f28b1b1b0c2c689f3079a007439f95730dbe28f22c6c6c3003a16343bc891324ea4d242688ae88b1b0f1c1e780a3138914d62a1925e86af12242f1835689e70f4cc4344d7808e4d7a264ca37278a251a25fc6df2ae5125e35a877c855f1b049ff401d855e1e6400e43818d6a2d5a19ad1792fa6421200eca6f07022724157849715be00745558ac70bd260140f183cf02ce0be4127933f0efd007624b81e30d860f3c2f0877d12362344940946b14362b1c01e801d007e01ec2f693cd211a0cd42a186eb0e92193c8d7859d08ad125e1d7896c87eb1b2c14643af87aa085a1c0d3c3055d0b5e48992a30786059c16b435b807a00ec0cc42d7807a00ec0c842af85ae2c0c157835b0f4e2bec268865f15dd0d6e56382d785ae1e7c55f42d786b61e7c52742bb8d761b0c4ab42af93f229bc0648b0285031b0c4fe40558502015404482af14960154044801d05ae0aec97e42d7855e0a0402a82d701110d6651585f914f10b5e50f85f9148d0abe1408055011217c41f98a6e85030154044801d0be20fcc14082af09a2116497e8ac705ae2a42157c5f1003a0fc415793110577134422c42af8be20abc2ce801d07e6086c22c92fd0f4e0aea195c9b10bee26da15dc32b05762b7c581865b15dd0aee2fb8a2f057628c2195ca971542196454e42d78bee28aa157c759027a15fc29a82978e525f5a140c055011201042f883f3052e0abc16b832b05020d64555820d158d0d6602085f9144e0834515432b943617e450042d780aa022414b82af0be20fcc268832b066a17e416b8a30866b4e3457d432ba6e217e451742af8be20fcc50185f10502615453a4281855e17d414042af951617dc511429780aa02242688297144629f4540848708561af415793c5129a093c95688cb0cb64a0454393b513690abe5408a7d0cb22a1214bc5f107e6015404484d1052e17e45188a2f055e0b5e32c8a36855f17e45178a31055e28aa15dc65b14790abe32d87a114790a5e01e803b15160a045558ac7050f17a40b98192850317cc520421f8eb204041819300842f0b7cbc841c986060e4491840a382020c0cc434055809a013c2f883f1036d001e024804521ce40d4051805503923fbc10f82170d8e4b3c86f825f21de09a44b08959000e18e488984c92211097e07483f4842f545c10b825f22260124873821f259e437c0e48fef095618e4505425f8092439c10f80a304be4b3c86f81c91fde545c23c86fb22d643bc88482690c72256212fc045206a545c12f911304ff03ac96c425f843e07247f7804921ce545c96790df000e2b4c508863904be45ac884421f83923fbc05195170d961b2410f847904be444c0038a10843f028c36486cb008a40d4a8b916b2212087c88980eb0a35087e05186c90d9607247f78007095628420e4c055008a57fc81a405580aa09fc7f74055843e098c0e48055068a011481a804921ce0acc877800500b609a486f9589061e0cac19a90f92a6241da13fc21f04c6072402290350146015c02e805b298a063c0c484d7222e436483b91090a8a59b210fc1c90146011481a827f1fde039c04b8287043e02f213fc045206a012487382b321de0a54001805b2ac9097e23c8477222612ac88441c9a1fe072486c421f8092439c02a821b07e6028c02586cb12de304c4ae41c98092439c0229035056643bc0e4804921ce098c13392cf21bd072602290350092439c15990ef052a015c02c805b1a61015602290350092439c15d9103056643bc14a805500ae016402e81c9256e437c10f826304be43fc14491ff063241dc0be83b12195097e1ea821f8092439c0e492b721be011481a82b321de028c0028057043e09a41338fef21fe531426b818f0312442488b90d92dce41da10fc21f0392011481a804921ce0aec051869312ba258412f896f0e8e09de32f896684bf01240258c12843f012487381c9256e437c0229035056643bc14a80a30d32000c02b805b1d7e3af437797350d8e53147f7826905ad072602490e7008a40d415990ef01461a64a8b8ebf1d7a0724b9a86c7259e531486f8fef04d2256431c8217ad2244220e4d5170092439c02290350576545488182b321de0a54051869b0d26000c02d8ebf1d7a09dc379911301d611e428d83730d963fbc967958d21bd028e02290350146032c0229035014603ac88980e71fde03a4877807f0092439ca8b81c9043a088caa881d50c96437c14686ff04d2001c4b041c987ce440c0229035014603ac88980e900fe020402490e72a2e2e5c10f864b2a2a1bfc00389a107be2bf2051c045206a012487395171d7e07240514007800e1bcc87740a3819e009c01280a101464b44bfa84588393011481a804921ce545c75f8ebd05720acc15d82bd04be43bc88186af090a106c0e4827f0dfe13ec23c971308ae1934108821709a2545414089370b190a0614083dd13a10a060228043009613cc36f888d12521e1445e873f126227d404485a3294509fea8b848514720a0414b827f24dd0a5e02280490096114ca1e8ae515fa1b6c4454281a7de09fe268951504ef27bc1ee8afc8393011481a804921ce545c00480591d7e3af437786f32226) (q (ReplayFast.packedGroup 6 0x1ef49e44819803a00c440c89a691174f0c10b482f87965d0a10bc2170f3e1e6405148198f3e264a409c03b007e0f542058288842f00c410b8ac68e8f1ab426e4691859e5cea10bc031042e2bec34887a516051a46018866715bd19b61ed9728854b1d0c1524627862e44f2143c52b0b8d085e01882170f3a2b7a10bc79d0cda0a1c10b803104a20f544b68a6f00621aec1ac8a1b0c4e2aac2b28a408cdb00c400e879d134d0b5e018801d134e196cbd0899a850f00c414342178062085c143c79d1391085e3ce803b007e23b4018896d079e0be4018801d134e0934537821705ae4e5210bc0310bc22b1c1438aaa81472e1455f4055895e47c2020c2f917d500c610b80550d6a00c40e4881300aa028c36983d50d961ad401d803f00820a24bc982cb09c213742ee84fb11ea5b0a253c3cb27b900c600e8217006207244b84031803a0154b5e891b119e028c01889390d961ad4369803b007e010417b82cb0dea13ec26e83d52f250bde1ea97908063085c1a280550d6a007401893d7125e260c1e6824f0b82246c48c882d108607244b882f905ee0b4416989990cda078c334831b27760c7a17bc01d27d6266210bc21727ae085c00e86c912e5085e051801d0082085c4c1897312720bec39f83dd2f12500c4c7421780aa1ad410b83df2e5226b49e189e70cce27ca10bc0550da600ec01f83e105ee5c4416583c7051204ac10b896485ef028c02a86b50da600ec020933307c224a41dd88cf0bba5dac37a40a3803a028c4bc8055003a260c4cc8adb12f9028e05180550d6a0f7cb9482f7139a26bc09593c314250bde17b84a713aa4f0c0958a68894f015436998a10bca244ca1692752b4a4f0c4f942f780aa26b476b89b28147015435a803d0076028c0e483df27ba5ca41e389b3137a0a1c0c8936d136d028e02a86b507be52bcb9483c7014626ba02ac05505ed12961e786c10c52078c25392810d22513c48d882d094a238a348c4a30962573434844a7879e1b0446588d5118a239c417891904ea129ca2740558e8e0152409c94127b91296252827480ab015400e898327ae25223cdc7330ec51d1e01d803f0d8f0f5447643f58dca600217bc05514c508361e6892080ab015417b87a304190ebe2fb8d48841b0ebc0e4801d07ea083439989a3138a1b1c50998a112264a8c19546c7947a2b5ca07862715490fd649292870f6e62841fa81c9003a25e419589ae87eb24943db81c90d8e4f6c3bd8c070bba4f32106c3af07ea08341ef8746841b0074020897912fa5084106898e8e8f00743a343f5803a0fd43a3d8750f0e1b7c4be43f587b20f7cc508913264200741fa898f284e33c4bcb85f11312059c94843f58e8e17a460343af803a25cc4f986e10e665d5c4f98733124a1edcc5089cd139e508431389da85ef0bdc48992a3003a267c02a89ed0392270c195c3df28f90bde02a89ed06564ed44e198a1251a2b44507895f16c20bdc550432bb142283c19987330656257c17b8aa1284228da195c01d27ae267a143c03d007617a40cc4055803a01544cf803d00764ccc49287b715a250ac9e985dd078e066210bc03d007e0f1c9ef894080ab007402a87a30256268a02ac7a3042e0a1c99989250f6e62840208055135e08361068c0680ab1b2402a42f78082500a143d333124a1edcc50873f068a01dc0208079061e4a343d183ad050e284ca018964850f249c463803d00820df43b1858701f617a48504217842e0a1c3d182f702562a9217bc73f003a50844be873f284e0f84bc482f706550a1e10b873f003a267c55089c307c20bdcbc44217a7860154361812b0b1a17845524055825600ec01f833312ca0f44476401d80aa4f0c14383f5003a085c1d7879b129e50844a3479b875e085c00e873f0e76250c4ad83f50f36178400e923b05764eda3cdc01d0e761cfc14389db153a48ec4a74217850e015436188130f360fd42f0944f12264c841fa85e1003a61e410b8a2a90270a1c1fa801d136e178499489b0901f2b8c48248018bc21b049de89048f371e94548474782e6601237dc4f129a90d6621585e50a950a1e1ac803d00760a1a1acc3af00aa4f0c00e803d00760fac0b98191300a0f1c2ee874703660d6409e82bb0efa244c9518953137a4f1c4f04359803a0d6437d474782e600f401d8191078e17c430686fb875e00744a98a7914561b0c25fc73d097d1b6e09e836a8d931cfc407458d87ba0f34579454ba89e4ebc94044c9808e2c821adc3c706b50fd652782178f4a015600e858d042e015409589d480ab085c00e807700ea01e403d805507ea244c93a934909a2297210bc4c9003a163403b807500f201ec10b805507ea196c4899275117a134451842178992085c00e858d0d92093c2e0891b0a96273436d866713d9152e314854b139d1b6e02089cf281e276c1068b848cdb19b4463824f0e66078c9f583850cce3644c0346c9803a04ac2c646278076010424a85eb2c991326264858d14ae03244f344c98b1a007403c807700ea01ec02a83f5122649d445e8a2e87eb170410bc58d003a0fd41e3821702562504051894287eb00742c6812b07ea250c9e289ed0cce279a1fac01d0b1a1ccc03b807500f201ec02a84c907ea164636986b52ae50fd601d803f0b22095c9e282df07ea283a2c8c58d12be1e9c5c244c980f201dc03a807b00aa) (ReplayFast.packedGroup 6 0x2bce9c9939095df00ac016830c95d306c4a0f80ce95cb021c04185a68a9f10ac46988a10a9d2b8e31c846f29552b7e5a083db16352b5e1ef83dd161501060208ad7171e2b7c39f83e716792b7e5af804107b22b5c5c78adf167a0becbc48b7507d62c5499989250f6e62845a497af16fd2b7e1f3804095bb0f2c1fb4ad1a332481418b90aa80832b745c68b5f15c62dfc56f804116560c0c1c883d30f4e0cec19e946d259e045448c848b113a1d64bcf8b6a80832b5c5c787330796010458a87a715a22e2a571cae316ea17845af4ae396fe2b8cbd78b4895c717945af4adf95ae2e3c59e8add02562e3256ec7a516fd2b5e3cf8b7e95a708dc9a243c184a20f7c1e0475389321d4a568c65f09a22e22566c6d711cd2b1e1e68b268caf195c5754abf85f25202555c2692c35106620c8438954b17640858126954303e49bb4453847e0d8c01e92b308a65bca54ec03301ba4d0a54bc1532b2d2a4635b88cf2f1e238a545c1490b2e4ea403b494d87962532543d68d09565442542c0ff02d92a0602881cf13b50dee181833a801b08aca8587db0182002c006837a94fb0584b474a79869604ca53ac0ff0ab204ba537c4eb018d29a61ef949294c7090c19d4a5d88f25b6227cc43f09f1295eb489399307e15ea1f4c3e90be216c42fb975b07ce36bc2f0813d091a42bc63d81b305f20f2c0b3801d2f2a1a0c9ac4a4f8796059c00e43e987d2293c3cf80fb1b35293e3cf8a4b8f3208021f4c5f107d1291e244884d0bc655c22a4c5490ec6290608a8377067928f611e97ea8137026c05e4a3981765e4ca124a2f8926107a4ddc34f2cad20fe3b2883e89ab00cc01b8039006a42347f084d5211524fe1e589ba908f0f1c1e983d5145e211c49f4a2f806600dc3618a2e908f211c5134a2f849e28bc3be4a238bc2288ca0c96c2946f11f428d4a318bfa1892517d72b04e9284e98c877c92171aec509890a945703b4179483f82125dc21f0c8bf107d07fe1f081fe944f00dc01a83cb226d288e29397e6943f0c7c9e7827494371aec9e98a13a75e284a44fc5e10a4e5f9c44f8885006600e4360948a942700dc01c863a93070a7c4c144a184460894043802d08b1006e00d84a0941f006c56e4a03803631f236ec01b0db9280600d8e228ea7006c3a9470980361c22175c01b05d527f600d984693f3006cbdf49f580364c2a4f9c01b2e9127be00d97da93db006cbb749e780364fc24f0c01b2681144e00d851293b7006cba349d580364aba4e8c01b2e95273e00d9740939b006cb9e430780360c1a178c01b05e105e600d81789393006cb1f49c58036528a29bc01b0a6d270e00d9314937b006c9f9491180362442177c01b05dd26de00d9324936b006c98f49b380364b02017c01b005d022600d8088886f052421b4055936601548fe84ab23e5015625880549367402480384a92009269e2558fec83ff07fc4d349b184d6099c7fe49af87be2eea4d6c7733131269e25e930f26ad268e6d19474934309e41c89588933f006c24093548acb1aec2b245038d6e140a24fc04b093d1636361858c905f0be4417499b81b65c722b1c3cb0ac516fe39e85be933300dc64a49938d064be2396c0fb0e5901e6025807885cb0b94be848f18d7a23c24c7c3c9216d262635e977a8237050c08d425f8566097a4c1c0d52c8d25f6369945692f30404c204973820255a24b8c1012a910cee080833a868304041a0433d82020cf2397c1010e5d001e023800692db0f94171820f057d123e39d848e92cf0f5c907496581f636320dcc1730371257e01c967492b734cc1324959882a5a4a4abc6b72fc5254e11b964e823703dc08d449f81c6127a4a7c4ab05ad25363db928705f2550434183bc866f0cdc97f494985be4afa4a3c15302a21d8a4a1c053009e14ccb714941a21e139c889493980a2013402783e506d6102c15f493780a601348c2903f09ce460219fc101067d24c69c382c2925f040497948ed84d65a0a03cc46900f10d9623f8364906b00cc41a48d581aa1f12465c14d01b64fd496e488b8c72150c62548198822118c2184813848a0cbcabb951a8f7b00cc06987b48ed3058423f85ab0ed210e420c96728d031d343b844f386d651dc1b7435b8e661cec6fa42f78902543a057c26f015d0b5e06d968a857700d40198fde854b0a7c14d91c6842f4134822829920b907266d486bf14e25504051c3c9049e0be40f186bf1236246448988d1105a210c951928104e2364492a831f078611bc11b814d0c1501ee0a48147244501e601b948e80ef0524097407590c24d4c3dd891f0b8e1a043be403f85120a3c0e881f4807b006c02793ac8077036427380c680630d2cb16401d8bc24ef4bb2401b842e040400d82f509e5006e10b81c9007600c400e801b13f2199c3ce89ec803700f41e6801a807b0074064803d1026252200ec03f007a085c0e4888b00761aec00e89a313e609441ed96c5079a204c4b2403f8bba0d6c10b81c9006200fc00d879f13f1006e01d93d312264a8c03a8079003a006c10b81c9043a4f2416b4075842e0724445801d13464f244f9403f9116028a01ec217007a00fc9e0403b842e00c400e807700ea00f401d801b007e01e403d881905764dc40e483d105ee08744f3833911da0b2c1ed837715a25e8436b82a515990aee4ab82bb079a206410b81c913ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7623f96768f23021c7ee46ed8dda1e44c364fdf810201f42d54ed1807200cc7684fdd810616aa7ecc47f08313f5e0ae8da49f7708ec11c8235231d3a2e74591829d1309947448e7f02a2257a7a1cf4319ae197c66d42a5854a085a7d7cf572222487c7cb834b25d93eae11d8fa982a24baa148c6950d4e0a42690cd6509fa3482726c6950d4e0a3a695c6670cbe34aa0a1ce4d02853e9e23d845c8fab099477f8e531e0e3c043ea8e309f4b0dacac48fa48da31b4c3684fa5970a51340444859849e0f3442c4f5ba82215b4a8a4e559caa43aa637d0f1240a0d448dd49df999a277c59d89e3198112967ad8ccd094a32221bfc6ef06fe199c6374f9b806a052c9a24f9788de11a492d4f6782963d9a7caceb1227e446c550915a9ecf05447574b978296054485140c59ec63ac45cb915b22fa40ec7b38e0d228e00d40a684690c8e03127c8c36703ae08927bec317243d3dc61ea8911081909f60c9827d03293dbe09e8f348c4f41ec313914a9ecf461481d84f122f9182e0a5860a9ecb0544ac74f638096012402290429ec30f545904f4d87aa1032761c1f529ea3b0a730ce611e99373e0258dce9dfb42048b6915b227e434c88d82371df9050e0a1906f028e41f279cc3452b423ce27adcb3d16613d5e025804722153d46377989a9727199c5c94f4f844e088c64a4f379e6e05140a886f321d13b4676890049cc303847304f4d9cc2039406e8ff69e9700d401b80331fc13d0e32c866719bd3cf69df956700813c6613282891c6e3d2c5958f189d0f08ec7434f3ba10245d48c1911b22fa050cb2f4f399e724834880834f238923760208c65199a23749464f399e7243d41a490e49e730d2c1a891bc994b1a6c6524f37828a054487a4113822626d279ac63327953cae0718047028a5aa49d94f258de64762791c6f3219d3a2e3799156899313247584e4f808e3a2a264d2d51c9e132274bc0471d2d395e72b90ea9c8303847204eb19d624202706ce0d1c8139360a58e4c85ff051417f81ba9e430d2c8494efd86962a82706c0e51c193b5e1ea94c49da7023496e93d9100a0b3cae04ed18de6407a764c0390f861f3c258967b001e502a590cb2103ee3b0e31a872a9d7f0d0c64a4ebd84ce010275bc03926893ac6379907a9c9f13ec3798e4e9d5f1bcc8494ea38de6452a090c31502413a7e2348d3289934b1426490d29d2f012c02490e29d170124022902e9d0f08d48cb4e7b80a208fc0444e6f808a4e72736c551282d39a601a96089b4708ec6d14a79a0a2416c53c9032828705340a5814321a1385623584308cc719cc33586631c292e260268b889ccf01440444e638486091c19c4e619cc2036c07190069cc33fcc06f91549cb7396c73080df01b23f5a730cff701a640ea72dc0db01c603547ee4e57abea39568ed834b23d110ee21d91f69c9f45548678473099139360a8814520e5392e02680e70111390ea2e95fe9c8352dca59904a802f11f400b4e2b837a036c06a8fd89c4f42747f1902d0df6425a711c34b292d005e07780168d531a5c35484de9b9b052c6e64121829a04841c74e198dde2d265a48bc29c1b035c81d409b8d9a026a23bc05308ee02226fac80519c5376e7f590dd155643226eac15b06c604fa6e7c04520612c9e1348b26886f011c21b4dcd829e050c86a4dad828a054c83a4017802e5ac26d5c023011110ee025843a9b4b043409f4da388ea58726cfd381000602a2439c29f27b11fa64028d26885b052c04e860b0fd20024439842c9af72d7c6364d33808e00d43da87ef0b4e154447745ad82ba16b2698cc551ac12ece1ee83df1765343634a86a509b9339608083290e55333e13c97869957012c0249144992b08e411d822f2369323618a8319232502f61b980bc9033541440c4c7d82a24dba63dc15d0e1131de11d980298b30acc11f821c974731641ef8ba28063050c1a5965b00612a1e8ef86f32441004e3aa8580801b0a6c006400ba74a150c0058013150d2b361288acc8dc71b0c126848d0dc631dc471891b28b531de383956e8a4311f42904ab9809a531404b89b7083e00ba106c24f04192ad6951927505f60f74a1948dd92264a8c55a88dd1c092ad63cc8c071b31278e946891b11b631dc55c8ac90d924f5cab189e3132a134455a4c778792246442182f928de078c18f814d049e244c95183bd123620b4468823b250211bc3618d910c52028c07d8ac1069a4bb255cd28d0f3a1e6410080fb0cce2ae40514859891a1b5442c4c7182026242625c24f079a4a7a616c04d14053096232967c8a0b11acbf285048fab118c20884e72cc2112444087d49823038c257899b100620143f7938129c6575a2cac55b01ee1652605d1a124220c5c85c4bbb8b9e06ba5dac1d704412e5e81d9147053645525c7d12720f20c5c88f4b6b96d62dca5c6c61303652e2e17d8c18971303a40444b85809e01441b5495382a2254a5bac587305d2c860e981f6936326c45904b6b8bea2da25afcc5b0bea314a5a4cc0509fa2f52570c23b02a22b8259ec4fd16a92cae1378b278c720102591c0f708b50bce040808705e52c868cd826920252c5664d83dd1ad92c2e66783dd1c152b7e91c83b12265072662881c916cd2b5e56b8ade85c70b8c66a83db18110b8e1ef83dd176907e6ac481f905c60b02581c9c12ac6272a57dc61d18e1) (ReplayFast.packedGroup 6 0x325473093972a0e0b043fa82ff015a0b5484a8f2120e103ce73083d30b0a03cc39594d709b613249cb903d0de63ce45bf921e81e71aa473a80f3272e5a4475d80791e563eb20e9c6ef005a0134a808a02805b05fc0b9802c818b42d480c920d1196467a016c3fd005901e675f8fba805b00b42b78575036d00b69d5802d1c1a1bbc03c87171a421dac42d861128ba54543ca86930d423efc2d7808708c211fc7a7822309b2060c7b193971da2074c745407980f24eac01686ef02de060c1e987a90ee61844a2e98392a2a5d840db8795003604dc2b58f6f2a0e26b42d7979906623e442308f4f1da203149cb8216818b3d8c70680c503a72e5c9a240f3a72e3f1a03cc5a30b4200b40b7818301e601e4027819f027a15ac00d80890df60b143b9945d1eb626b40e98f91064a0922162c13d07a6074c34f86ab272e0b141718fa283a73dbc0e947dd9faa3f1c2728fb88df7060c354872b03a60f4c57740798b4616843ad93ab0aa206dc2b3807902861d6c7068f23272e06ec81e88030de640843f78ed314f101e61e980f32026136c354872b1b5601440448227028638347918f6108722bbc1a28f6500f1074e038816f02e2006c017872b03ae074c124466199c606ec0a890a6815b00d40a582e3268a11a48f3402d89021bbc2a895011a72543428b8d5b00da01f406887650cc259bc308856d034a050c37d80ad05fe0f4c1ea802c85ff050c96a90cf20f63a7c8a9402d8eb61274016875b037620149c087dd05c60d1485182ba85ab0bfc7b290e8805b0afc0169589068a0aee03c823b1ec902b63b5856d1b9e050c0d286110eca1d6c2a883c700360f4c1ea887325aa0aec78192d728360b544be875b093a1544a9e87f5059e02b216ad2d51b9e127414a802d015b0d1416a80ad02663f9c13490cc815b1fdc42a838d1fea02b481c48738eb62c8c4be8bb1068a428c4394bb1878e1fd2591c2bf005a56241a2887396fe01e60dd82ff101243cc03c90da8df71bbc6ad87650a2e34e406884812a1a54040a1875b093a21cc5918ef9037608e45bf8807068a00b4171901b00664112330c6ef0902543428b86612a02356c69c80d107fa1bea439d00921da413484d96ad26fa23ba37dc765093a06dc9d5813d005a1bec8398eee8df71bec4398bb10f320b8a5d8d05d1eea13c492646618dde356c28b84812a1a540433083fd0eca12740db93ab027a00b45d8903722b2454c2788ff28cc31bbc69c8d5b0eca145c24e80d109025434a8083fd036e4eac09e802d0cc22ec63cc83c707aa25f43fad53d059e40345d846619c4e00d40a58e2b100a201c9c087dd05c63d6c11194c11e9e3d8c33087c2805b0afca0e940525ea390401684388fbb400cb569048815b1fc43fa93810fba02b4167966890e7489c815925920da054404688728df74024901904d0df647e2542c09515094116a7f924c964705fc84290d726b62c8c8ae503da2ae477480491ed21da08ec06d9044a01b17845fa4bb1976248ac5f34ef9a0a63b4c8064b7f846e3d9216acb7f05aa19a4a004eefa07a53547fc4e9d88e619da5b5cb6b170d39d673a8e9d1dde2c8c77c50b9895e49a481584ab24bd2e5e7b38b969bb30ae496349af935e37641ed8ce69bb326bc60b4d2f8e621ccc39a8737283a3762695cd2b1a5d42debaf90b70bee17d46aa50b79ac217e46df50b18256330a72bce57213142ae92986f323dd40967a89134a0431bcc81244af895e40842549026895f12bc258925ca1475624a0d836c9d47456437991849d1b3a8c8ad4e7d9cfa1bcc74650978de6426a835c0e301aa41aa849d1e50de648fa846c151028a43da7edc0d501b63f6a822c34b1ec93d4637991229d3342c48538313211938660a590a69a431dac3d444a5a0fa348470c90451ea218a44718e9909493dd682e94d520353c8e6e78e0d25aa3ac4791915b21a645b41a590929e473c8c75180f70de6116c8a74f039d3a3c0c74f8e749e133aec7d1845b1ee93ba678486f31dd1424e8be915b1d6211a4845c03527a9420698b86f4a0fb1acc35c80409b570dac198830d049236aa585c8dd0cb22c2a697d62b1a5d41468289260a0e741cc8c54c2589ca309283bc4c7033141d6244801ca0e745fc278903ca0a313c4834504b8902136a822c2511c31410e5fa85e3178540ee1ea8198a06715148f8495392a64d1411891949fe73fcca6a9036a063556c7294fed8172065a720c69330b138367208e0c81af0e9c19d400da0d247f406b800c9efb28242f18a92981746b47be90c2854b57fc0c942179c323d4415282171fda302a817d1191fe631dc3e7968aa05b0c3cac4501f84d244fa006d111243e473c834814700191d1e23492608d371a6c3a35013ae2a3ff2792c5cf0bdd3abe7fe818b1a191f7e0dd880710a220241c78eaf1e4a564c00296a8806339840a18eb125aa0aec7918ea30fbe00c48b44e238286510c313c6f31d623c8c75186271c46453a803c6f30c4d2ed695b8bb5067d4016023910c9ffb1a5435284d89fdf1a5435284e09fdb0a848db41138e4e1c940894cb98f321e7c2d2470d820a1c3239cc7370e721cd465c400d869e00323efceb11e46011c3ef4ead9d5a3bda7f5c6311e263bb47808e9b1dc63bfc2af834f1971373e0238dce9fc751147cb934489933ac474584c90a8a3f868a886f322e9)) (q (ReplayFast.packedGroup 6 0x383a4f0cb5d2e12350436f820c80f7423403d90d693bf14e4017450f8a2a143c04449cd846a2b8a1afc35f0d0126b66f485e11b41268e1fb8dca92ab2d0c6d94949825603246d948f787fa101c1b748f58256321a465d3ed01c24de242ac7552d7112c613284b1095239123a8cde50bc63492376c265084202ec7f746d1980e5c246d093dd17c102f607780bc8d531b0c35446b189021bfa354c24f0f911a7e34f915701ba3fe234fc0e101b64022349c4812db1189e23f904a8c2311bc13245cf827a15b6107836a8acf1d6496d449794a62acc2158a0887f7173c4a142ef8bd62802016c2ef092e168c2d0802d0c1a0fec8f5856685df15b424b85a30b42184452982ee8c23189c308856d092e0f1c3498acb152628b41d786c305da2552349c56d092e168c2d082ee8d134d4cb6446278ada125c2d185a107f70fecbb082ee8adb00b46ce84970b4616846f285e10acf0f4c9418abb078e0f543cc89c31706383c60283df0501137e2f084de89c71ceca04934889bf1dec489932124ea23da26ac2f91581125e3cc8496894b1aec020449787a60f5420387a307fa168c2d0802d078e383c6348b8305f21b0c12793d70d921f246028cd102ce04f40e880cb1f49124e5608918887710ec26f427d84fa5eaa21dc4932f7100b6204802c88731d642c287290d6206c2056c6b511ea125a018c4810dde569a016c02d030e00c405687130d2a00b4b8a8e03002a5834203826500721c6c35287250e4e10e42b8856d2ba63cdc1e98079268910e62ed830d838217ba175c41108c6112a15dd2cf07ae0d0a018c03110aa0aec018802d0dde1ea42f783fd030e1a2215dc0310dde1ea41fe8751057615c40ae87950d261a84c3381c085771bbc01887a90c2200c437787a90ea20ff43ca8ef50dd9075e18781f683a7200c40287ef2702538c09740318f3200c20a1c0ff2bad031656289f4806300b41ea83fd07a6061c0c7818d015a1dac3b7874b078e519401885eb0a664c0498e860d05d62b1424286ad0d4212647ee81b32bf600bc03c85730662075c32782c10da212940624031805a0ff40c381d107aa0f4c056818f1cc206343b5876f0e9617742a885ef093a00c434f87231cfa3ba442d8ce3100620243f7889711de050c0d485730c9e2c2c8558f9d2a5e3e620a1ceb50de63a92018c49d07aa39843a585a1006206ccafd856b027a15cc354872b06623b4434d84e300f20c340eb82c1018a11cc0a18e8d1d6232ac0a686f3205d050e7b381bb268a2014025804900064e040558ffe818b3b4473080c515ae232c5cb81bb101210ec167877312ea4d0a018c1d11cc21d2c2d0875b0aa206a42b3856d25ae050c7b084d500620d1479a843900f2074c23986271c4606ec0258047000620147f4910527025a320e9ce611e72395407a81d28063050c73082bb25aa3e548038030815b00b40c380ac91bb14cc94948cb9fee407c8aa487393f20dba42ac6ef1ab5211e5009396906b1b4c4d14769ae2a1da2175c60d05d51fd606c8a6e8fbf054c53a47dd87aa25223dec0450f791e3e11494da814302846ec477388e63e5a3a3c14b1b59079e11481e685ef188c17b46dd809a1b722b0c6bd0ac11cb601b91fe8df700d4a1d456f87e227822b4c3d71399136606d8834893f1d544fe445b820227ba207cd6d09fa34a2192d08f04d23f9217fc7ef11dd0b1669485e51b4100b6203802c849340345f0420b8dde54320fcc04b008a4192016c2c503120b1437781f908b600b42b487a90f1e390a016c2c508b63b5c26c82c508b6039c02685a30b4202243b581f9005a4b7c1fe81b3027a15ac2b9813b07fa1d2c2a895ff2abe0f4c1ea824904161aa417f8ee88417329455c820b05810bfe35481bf100610e446e8879081e0bfc3ee8fc72d123ee217fc6592981092634f82bd164209220fcc2c5005a4b7c3778551078e18442b3856f0ada15c43d48d2102861d6c2d085a307fa54340e880e72bfe392caaf822707a60f54a628fa5093a1cb4bbc8ca503f252c417f86271e750bfe37787a90eb60bfc81286fb064a06ec84b8473101234cc24f910c85ff1bbc3d4875b05fe038c3ef944513be0fdc56442ff9eae0bfc0708fe28e5b0f4c396869f0d5639f4160823d0e8e1dcc7a880f91e111dcea60865911b91d1e75a8f6b1e520c5c6c1472d87a63cd4bbb46fb81c2038c8fe46a99e6a10e22bac6f3243d0b162ba802d25be4e5c26c82c52bee1bbc1fe86a90df30f4c97946a9836618443d48d210eb60f4cbb8883f01ea3c22330c04b2009116e016845a8aeb136416284db0d5211fc0b085af2b921dac1e9883e8ad31ea43a8861107fa1e5226cc02d015b1bbc056845a89931be43be445b87fa0742192d11124a2487c07f845a85ff42648198e5685ab294c2f08a92858b00b40c94217a4d21bcc90141d382863bf40dd8803100a1fbc9c095d71bb50316062916c83a306bc2b881b481e708043968bde815b03ac69c402d805a027c0d180ad0ea2517406787991de902b637787a9005a06843b285a30b421d6c3778d21033605fc04f81a3009a15440b7818302e63dc400d83d303a603cc39485690a6e216c0568e6102863f647a584db00f213249cb8661207a201c82286f31f5d02b6730875b02860f1cac481d1192a195474b86d1015a3a2c81e8847268a1bcc3a340ad9d2e) (q (ReplayFast.packedGroup 6 0x3c00682650842006c0ca8197044201a47fe88fd075226d450781230022389c7c48ef31f023aac3f58ecc8443099401c86310c6a27d40598f111f963b74507801508da3ae4b2b9679068a089c11083b480d3531430982aa801f2804006c28505c22bcc0078195024600342eb89db00d20c22155c1b503620f9c3864285801e00340ca8197050a0b64922924322ce054c170830f024a06fc403885106124e5c05c82ab0eb60e9c3d1920b2c860e3c1a28227046e1c3404491e5058a0bca155c2ab0f510c260cb8195001a5c2cbfd8b8d0e190b86006800f032a32ac0cb42d9850a0034713830f1bb21d6c1d382d9231649ac9138153037e201c428823b071d0b66006800f050a389c6ec83a7316255142ea4285801e065c0ca800d016602dc574870d07ce06d406787dd172e0d8c170406988b639546ed400f82e62bcc142830f001e05cc0b3800d05b20c249228f8f2486459c3d4953d02a61d6c1d3824f241606fc40388511156590c1c7927905f601a442e85990586481cbf04309801e0a141878173001a37643ad83a73162462c9359227037e054c4038851071e08b411991d5259e46ca16cc7a31bb20aae07986d10722552a142c00f02e6059c71382851af62dac17c824f26d20f0a142c00f1c4e0034922924322ce05bc0df88071c4e059c6e785412166049c979817d02be001c80b920b0066036cb77400f82e62bcc155800f02e6512c00682850492059c16c8c070bc226b4b5d980919810b661288d811b425c246c68d990e7a0f7c314987512520edc6a042ab801e05cc006939715e60a16187918b24d6054c0df8309100e1d6c1d388510fba489c1c4838f068a08b411991d52aa246ca007c16f04c605cc0b3800d050a127405d944b0332049c0a0800f1af60eac17c82ab22ca2d0c80a42ab849209446d585e11b6e37a439e8bea801f003c8b38b43202d003e0078ba6850b05cc0069397073603ec14283ab248245940a981bf100e22ac16c92372d220aac91992f308da43f42ac82c285b315542338596850b301c9cb82d90f46145c1429268873705cc006839b15e60b66922924322ce4af4715815305b220d43a882df0a2e424a16cc1bf101220ec13186ef05da479407088cb096e0b641188e4087370e6c1d5c3cb1af50e6e1cd918b24d6054c0df880711560eac3d4875b0b324e84233925f2d2249921d5c15304c61bbc1769203047212da1cdc3cb1c550c261008bdf180e259457a8d8085570aac2e242858796626a006c00d0c2501ee5c383dd1675003e1e58d3318a633c462d400d850a16c44e78173032a065c03d839b0e1a003c07983a714de2784a6281af07d6554420185171c1a00341d583cd2256459487e830924110eae5a38b3d1705003e713912b2482459487e8153037e03fc40188050fde1ff443587d3025a2a140b6923705f6415c0079417035a5314919922d093a11b41ee834b085e2e1ca9a8c6c8737065c1f384bf1c861254585407b82e6065c0ca80b3073601ec09180f3074e116c53785d903da277a03dc173032a0e6c99a8197139e1dd414280f307561c34aff81af08021c3417195ff0b62100c03d43099376470203dc07b0a2e3834184923d226a41a48fe918324ce44440068d33127e01143ff95510b12254a184d89b06122d221cdc1730be20e6a5cbc2df07ca390a4e7c9cf02e62e5c25f849517192e5e3d180f2971b065ca62819507ce12fc0d7849b25e65e1c1c8840c939f17c40b987a3073603ca4b9c12b19810e661f3839908190a161428612858b0fac5c642859b5a06544b9870d032e17c407987a3050a273c1d382c513c3551494942c5858a53140d783d928f21e2c49287b713c217042f28b46939f0a140ca870d01e6065c4e7849525262a9438a871d02be1dc24e7c2c5298a2e5c0d74285832a03cc3ba8197266a0b146c183a714de09e414289ce9b071c345cb81af2bfe0eae3ee83ab0eda1d9cc084b9787b20facb878b970f1625344924b979b063122585c49b2f0d25ce30983e71b5a065c0ca85f1073612fc24a849b298a5e1c5cb81ae897f0f9c0cb81950bb21c7429d85390e822a941c8837b0916103411e81cf01da00bc05a8b0a87370f9c0cb81950166395c1cd8e4305be09e4aff8973163d0e6e34c82ed0f460e6c6038bdf1a6612fa72bc5d90a7614e43a0802f154a39561c881ed06f5391682a94d52021390e206839d0f5139061ef934e906b4af471590430ea20f7c1e58834974f0f2c63644bf9b025c2425f8d409653389c6368b2925562e9a715cc5b0bc630ca713c3cb079a2ca2711c2790819376e1d380f285570aac29f85412159376660383cd16b9373e5ae824f1b5536b60b986129b575c246248d331b470be43e44d838bca30ca699c3cb189132ae97997fa978f01f428f496592ca36525d8c029024d2e5e206871987224bca1b7c7190e460dba5a1d6eb28e11c4638887190ee12c8e1ef8906964311f4270495592aa0cca58fd2f3035d2c2ea629787035e126c0ac8aa501125bdc5374aefa98a06ba571c21b06d5024e049809111c52b16080955494f30b3c5f34a7582aa368a0f5c1eb0675129636184a494df0cecaa787290ea617624e7c197016650a44b8839b005e14e42ec439ba852273a1ccc39b07320222501c3cb079a2c7a4fec4a7178d27d6376939693df05cc2ec440f881e) (ReplayFast.packedGroup 6 0xac21d4c10507f10ac61588dc9075232345dc43f98e361c94027870d137a24d45e3432d9c66230c71a422b874e389a057c00b2c06057c3d28265084218c431a8633045605fc083979b061e0e5cac5832d1ffa05f424b8a01005e4e5c0458fc51e5a39247c68f41095602ba196c00b030208ae00587a504ca1084352869507f213741159347032e0cb49798789272e09947888fc51dba392425596a68457002cb0183f90f4a06342ca801505225c0c1d38c0f0f46102c71395b51cc208aa2cac291165609921fcc7a504ca10842ca8f0d1e0e0fe47fe95e51e211656b81800b2c061e941328039084200541fc8ffd268e4e5c7e58f2d02a608d431c8ab126890fe60c5800b84ca386400583f9139222b47868e731bb63c442368595053a141c36e8e311dc6394cb00822f01a63b222cac2651e1a11b43ad82b11d360ea42ca8f00915b2724203819913921e941fc8dcf1d0a1bb44564dcf80160fe470c829d05620ea46468da7002a099401c8c0f2c224d124e4c40b13920fe40c2826508421a9c34a8187051e3a1479e4b2784ca38f45938f1e9393102c70c800b07f200540c3818504ca00e43538695051e3a1478c8239181e27241588dc91b9d3766039806d0a31373e1d48c8d2689373600a8ee701ba38c25dcd61104ca00e42108f3d07ff00549a243f9801638643d2875b1b9a0fe45dc8193268e005413284210c624e5ca6082d511fa044c28383b5126a099401c8da7191a52b429f937487f31e941ff8191181e0e741fc97050f320b8c6ec4dcd8eb6373c13243ff8f4a1d6c3538695031e37341d395af2fde389a005c7a504ca1084b81800b1ffa0ffc4568def096233f472bc53f0a8a3a3a456c265092e28043ad933101ea4e5c72b8fca80171e9400583fe880b3c940c2855880170e9c0c38185001658e4713430d84ca1084352869506190ffe3d2875b115a0e9c202839d07fe1e646ec8dcd05c60b7c71340b184ca58640588ed4915b5c0cac28e7d181e57f43d295b511593a1631a94c89cfb005478380e51dcd39d61d3979a94ff09945028a49085629fa646cc8d04c90a4e13280390f7e4d149c08f071d820a4c7184e6584ca108477995791c7a5a9c7664e378c0e1c32115c265007207149a2880504564e0471b8f53129e3b1a730cef302a63e22005d7030eb609947c48f851c7a002c7414e57a74a3a426e7cf0d1ce657e47604dcd84ca3e2474195f91d9922b670c875b04ca00e49a19345115a3c346ed93a0928b373ca5e82311e351e263c48dcc82ab05544a28f0c9c83012c0228e649c5714fc9d04e19ac4e58d26f7c75b04ca3f2c7e28e91001639226edc2650842572a6ecc75b04ca3e8474295f91d9d2cae7708ef3165638c208fc543023d05560aa81531dd9373ea5e8f469b9b3c340a48e9a9b9301240238ea0845708c41158f169b0b080407d8d849507191c5414dad84d21cb26d5c39106f52ace1008ab30cb62ada2d6c69d0d2a16b26c1cee31d36004413280392ba61f044128eff0f1d051e6c18eed028e3a6a6c1c14502a23a9a6bdca3d06d534ce080871f060654e22d6c5710d6216b2686c4650892508c2844cdf88f232aa667c085010e0eb2227c20101f6113c6ce4cab899e56c2642cc8523c5328e3c9840c991b118c2368fb4990b1bcc91e43b7876e5622637c733293e1d8a0eac7290a6e07542c1434b869631bc87d834f237d314e5bd82cf17f9311e8188ee6984313c4a5a4beb847608d48c8434b98de0d2c1a490e097cb00e401b91a483ab0754c184bdf97be054470c4bdfa2ba053484247478e661cfc5ef44f38eb213ca269c74709a527162be8053138914d6863853524d52f7e39d8cde978f37242bd4bb984ca3a4476e95f91f952e9e07d8d9c972f2e5c8284b0b961631825cbc4e509d641922c4c13d07ce06da269cdcd0b12052483744c3809601145a1906320822b64830422589a6130c9774223844a088c012807f019d26c63ac89b0971b00d401c90bc95af168c2d08088936304f4a50885a85c30b844d88ad6862732348448313213d2dae49a855896932f940648bb89687012c022904e967b11c42cb4b23abde0cca01fc6cb007d154e2a9980e94cb078c35f8274925724acc3c4a6194ca2984a894b0b988e03246104a59849e4ab2344c3df0d122962056c2cf015929e653c8b6695d32ba42fb85f51aa52ba66af85f91b79228e45185f50bee2f424ddc73d13752a160b38a4693771cfc4dd4a69a63632624f0c6670081040e0818dfc92571eec49588bc84e71ae4167824d04e5277e0648c9e89c718ac27149cf82b654e24ddc73319790a1e2448286935b04ac64b4965a16237ba4a9cd7f1a960324651493f8e6661d2465cd1102563212439c4870d6e4c8a41ac525157d14b6316852d12011ffe37287572dda11e4b5c47eba7a61de436180408f9b1d1417d89008ea329a49448b228b8b1cf465a41ff945a07fc4cb4599970a21ca2c4c7471b9a420a2acc26508423432290d15d210a0c5c8a044bf810a2f1a25bc6fd0a410ede12b95b287571c4c38d87708713037411b838882db000c002816c87370254af5438984d61f3447643098096011483342e1a33e48a480c8b2b248d0b663a68ac4858b0c0c19e4285804e5a4a110c26b016107c635a946080d3333c13c802503e1003e00a93052b5239ac9fb8e48801b)))) (q (q (ReplayFast.packedGroup 6 0xceca4d82431c1213844cf82632c1a28040cb9397260a3c447b98e6b001e396c0a8823b1cdd0bbe00587a502420fec09082e7015e2804a6587a5075609942108ffd2c1a00e4979939700223c4475c8e872cf10b9e00580af02c21e941d5812103ae1d6c13284210e4e06040c582ef067625c41218e09137a267caf680e92c1a2b5c38482e704564f9c3cc840305be0b8c756459da68a136611d822f1e610bbe057800b25e604843d2818b05de0fee07886fd1a710cfe1328e3d1d9a11bc26c42ef82420eac9f38e171b92532cb0881470022075c4e48594853b09947c28e3d129e3b32057c1d70b3a048400581d7015e0bdc26780b580360642057c3ab02421fcc0eb96130e4e1e9413284210e361a9c34a86310c6a58340578ffd140206544f3819913ea0a7413192cb1e5a2f7c7a08011133102be13284210d4a1a5405784dd075604843f981d72c261c9c19f87a50f3202d42f5825b136a03d409d82a716be184c7898e93002a564a057c00b04ca1084b0683ab02421fcc0eb96130f4a1d6c38d87250e4e18d431987130bde05e42ed95c504561e8c393833f04ca00e4c4d80af1ed23c9c00a82331f51096e05a8185022504860eb872707f6211c1d58121067a0cec13284210c6a1bb447e812303e601c44da412187f6211c31a825b108e099421083fb1fde04840be934700163ff431181d70d2a1a9c14586dd2a7a214c1d58121108e0fec13284211ffa23f4507807908de230a090c84707f618d4090825b8dda07da090c265075601e40eb88470eb61b7412d8e731dda3bcc2a2812084b7075c1fd884707560994210800b00f21e64153840d07b2584c36e8ffd0c463fbc24e875b007218c431a8633002a125c47e8195053a096c0fd8051005e0bbc07a94c1265e1cec36c892908de236c58186491f5254b473f425b802a01e46e4825a908f0fec0eb800b0d4e1c9c34a8635115a1874267828f0756211c19d81f30f465402423c1d707561a9c34a83fb115a133c147863503ee01e42ca884725e61844461c38f126a574a423c3fb115a133c0eb8dcd0756002c03c86350d4e1a5414781f72c26165424b861d0bba10343cc83d9054e211c12dc2650072312412d8c64915b0fec0eb826508421c9c45688c31d5e0cf2461c8ad07f6156446180bb1d09230e0eb826508421c9c7578340915b0fec2ac8635115a02ec0fb48ad8756075c1fd88c32c2622b2461c26508423aba456c3ab001601e434a869d0dfe187c0eb85dd0eb610343cc83d9054e211c63482650842583473e80391c063ea446148478c6226fc98689c08dbb1a9c34a828b04ca10847c68f591e5a379c75e43fb8f4a1b740eb83fb00161dbc3d2875b04ca00e421087270c6a39f4b068847115a0c3c19d88cd294a07ccafe8071139a28040cb9397260a3c447b996011f5127361328039298a2804b0093971e223ea47b948cd9cfa098c726817d268e4e5c7888f591ee657dc11c82dd02a251a2456c84700160994210960d1cfa0fec3b787a5007201e497995ad14024e5c78896791d71211e00581d707f61dbc3d287270c6a0cf442381f703ea4f8c11e82631c9a09942108727067a01e4b068e7d00720654500829d272e051c6e48f592bee243a423c1d70e4e002c3b7833d0f4a584c46643fb8f4a0fec36ec7a30a2d0fee00581d70ede1e9435286a70d2a18d41fd8181031617bc14786dd03e64c7457246dd8e4e1c4c392871b0bb6571413284212c1a39f401c833b128a165497981472ba64d1222cc26500722caa1fdc1d70e4e002c3b7833d0f4a1c6c39286350c661c4c2f783fb03ee07d49f18e4d01662b940bc81130ae2176a1fdc00b03ae1dbc3d2826508421c9c19e80792c1a1a5434e86ff1cfa1a9c14588ad0b420fec057849708b10fee2f781d7108e0fec0c844599cfa099401c86310c66531422c86dc919b0994624987d186522b64668847298a02bc24b88ac90a756ac770426b84ce09ac71948478c6a18cc2f781790321167600d819485cf4bcc38681a7298d075e20487a503ae002c01682e6871f00540a383f883af0e3c00581d709021e942ce802d119a169c0ae8853108d0b9e17381d690a709942108fef030623f4089438f8b3a18c4319800b005a619413280391e223edc00a804b08c61dbcbe58f7283af075c2ce87a5001609942108ffd005a233442341d784ca1084b068e7d0b3a18c4319800b005a61943ad80390c6a3c447db8f592bee012c11c876f1ee605449a189cd2ba2214c796826303ae0e3a2cec18d156100b62ce802c956310240c78dcd0c6218cc0058ab10c3a00b4c32861109020eac13284210c6a4d941ea807903ee3cf424b85a702ba574c1fc4bb98e361c9439086350e264ae47614b2b892e4d12057c727067e02ba558c40904ca108435286950382063c73e86310c66002c1d5861f005a619431a936507aa01e40fb8f3d1562012c93f8db114152ac624b89c984ca1084b068eb691873da43798f46915b18c4319986504ca00e436ece412689125e0a581511cfd0eae3b7800b80160eaa1fcceb704c908ae72095ed0c1102be7838fcd3135002e005815f1cea02bc1158d7685633b849df95ab008108ae057800b03121e941589603045609947c48f8d1e3e14fcb2242b18d4e0624b0186952fdd02be00580af0316580c0c682910816303c1ce83a90f12) (q (ReplayFast.packedGroup 6 0x2dac3088c07092e0994744895f0502549c2168ff0815f18d403c81f7061e0aecafe8bb9080e063c6e681870d4a006c392988f0162002c2f79441093a05545b586110c1202bc7608e731e1a376c37d40af8016301c7348e8880f3101c0c781870d4a006c392988f0d2a02c438d86a70e421c4c13183d7051a3b0c1a180791b9a002c13284210bde510424e815516d6184430489032c6e0a2a052c00b1129006e00d80af126a184411580b100160ac40a3966b031606040aa86fd0442382413182df0a2e551c052849d09b2004448183f91c61088600d80b1015e0ac40a3818b031a165400a87270676002cb358155126a1844115826500724bcc9f38290828f0ac400d80af00164d943f984090dfa0ffa057c293003602c4005826508420ac41708eaf015e382417682210bdd02be13284210162006c14982b105c23abc0c0818b0016583401c8595002a02bcae285a5045615c49f381470523385c2ce40af85221c9c19d8e2717d602ba170c00b0e4e1fcc19e830c8563102c00d42938812006a145ce311c5a38a400a860a84ef03c424082f083eb002c31880410cba2e4c5c8401b803602c4005826508421a743528695030207d4b3585a52c2e3abc35885ef31121ea20fac01b031637340fa86a70d2a0a3c0c080b10016099401c86350c6609dc49a8c8d0516055419686ef052607dc0f992cf061e048c04382270c1200bc4de87bf01165b649c0849d0156391c53a8e3885271a9c34a828f04ca00e42108f19128a2c9c1358041121e012c6d8428b8162006c0fa818b030209dc6e6960304b63c6411c89351b4e32340c0818b07f21e2438c83a884ef002c34e86950dfe0cb434a869d0dfe1a9c147800b2c06096c78c82e7047209ac3d4879304ee0a2c0a98ed907623e8213bc00b0c62258413b895c85175c0c6e6829284b71a9c34a828b04ca108415841f5831a006a089c7270c6a0eac0fb401b803602c408986950d3a1bfc35881f5195602d2089c01b03ea02c4005832d0226002c058801b03ea0cb40b182e104b610140c842e1890216ba12dc6a70d2a07d4145801b001602c43d48793310a061412d8aee82273a1472680b3030a621408941f58c6a07d41ea89aa83eb02c400d8407031e1844005826508421a743538695128a0a3479e81f50dfe16b446141f587fa002c13284210d4a1a543d481f51ab60702140d5db08b21f146f941f580161a742d2956d0bdd006e00d86950d3a002c058828105c20cb437f8935191a09942108727067a01e431a8191099e07d4a6281f70986584c19f8f0d1ce6222c770433f802a11620fac0b100160a04170832d03221a5434e86ff0e4e0cf431a930703ea021c655432d99461ea2170c01b050202c40c8840105c224d42678c8d1b4e145c19f8e8501665894afe832d1de610dc760433f8dde1a9c34a828b298a4dac63c832d1dce3b0477b839b1ca50cb670c82ee85c302c4140800b0d3a1a9c39386950dfe1ea417083411d0a4ce42c742e18162002c34a869d0dfe1ea4140819108021a9cad7828b0b1e096ca9282c12bfe0b82186d61311290b86713838e850302c413284210c6a063c6e68281126a0f541e9840703ee3cf403c82e12ba606a472042e1991a1162140c00b0d3a1a5437f830d0443183c3d440b18c42187c2f6970300160994318828107f606340c08221081602c47838e310b2a3b042558e09011e34ac131948681630554b818727002a07144028403270239940588e0906764bcc0d795ed09b2184c14940b184c602c471683b11c7d0a7638c8e36815f165413284212af239840578a0b067d08861fd818d03020a04110829d1c623bcc7608e031dce0e24776429d82aa1a9c34a828f1cfa5c0c0e2880527020a7417094a5192a0a4c0248e351e5e23b476242e18d2a1a7437f800b079612b2110c6950d3a1bfc353828f04ca1084b018f191e7a0b9c30a879f080206cc28392f305820c3c6d582e1037e20149c0881504420cb21fdc281016a10241fd4613801609940248f311e2e2b6479f43fb9c320a04b818265084218d473e83d307aa07dc20387a7128a3cf417782c9038a000c8ce9637100a4e0405580a904d256ea164c00b0c6257cc164428180161c9c31a818f03160a04a4d83410f4e102c1ff42818bda063c0c581850c2a002c39386350f4e0a04a6283fb067a07dc1ffd61309590fee20081b4850339f40c58e19030a063cb8186a70d2a098c059828b136a044cb1280f5076a0a041fd81a708190fee0c5818f080256bc18783fb07fe58bc21bc3b11ded0ffe1328039268a564c0248e7887f73bccac98e82850339f470c970304ca00e4140960126890eae742833c871f09947798f891d063b3472f854311a90bbe132803907fd0b9e2ac800b04ca10843189579015e34ac69642c9801618c4c3f4281988e3864b818e031bb6298477340a58d4a1a9c50781a90149075e1e6828082430b2453f40438a7e10da007ce5704c9002e0058121001e01b402186fd0c4634e2021c12107561c9c0eb82e70676382413186352936003c02884d900a61844021804f009a0e3c3ea42e782420eac007805109b2014c027814729960b9c30884d9028e3bb46c18ee085cf184413280390086013c0089344815f099431c8f1e801f002c1d5812103ae099401c84210d4a1c9c34a86350f4a02bc0b082e705de) (ReplayFast.packedGroup 6 0x61c683877712264c8412d96490502344c1d0813d0eb21ca414bc537042a0dd20c3c3e70bd2177414b880f2922059c3d297c1216e061c6ab865f09a20fa20c3d8a1123252441a2816902d6061a14bc5e90f4a36d41888d8b0cbe0e8409e82971b5d0c462a88e11116505562ee85ed028e0f9c35a8155179a09441408d13215e5f0461d816701610a0635a877712264c84a998cf884b717c44918cf882ab17742f4814707ce0554a4881670f4a5f04310825b3142246c4678885122652444078a2309121ad45f98a8d0dae09441d4816902d6238c300862d0c5e219a12dd8a11232203ca48834502d205ac85b8187918e229444e8a230a4e5e7c2c587372ee60bf4601823b062254c20aac4890bba17a40a383e70d6a2f9cb9982510eee061c48d891302ce238c99097c10e0e384494e41478bba051c12d87a50666055414089de84b71e944aa41478bba051c3d28bed2d86244c93a8c6b04b6199c64e438fa4ea23920a3c5dd0bda18843d295d92d86246c44288cf028e52441d5829507d6254c1c784fd14aa098c21a816b285d0eaeaec96c312362214467891306e6254c1d4d4910d6a13f454d8a55086a5a0c9c08805037e3c141df41478bba1e942f686152bb236d41d483eb2c92254cbd181471b1657ec09043a9ad86246c2448be72e6609442418da887371c3419e438f8d6a57644a9839b028e0324bd18b57071e32fa1cdc4fd0daa227c24486b5160a2e6c1e6945b049e2004950801d123660a4a5f85f102ce05a40b58885111a18b43178c03036a1eb44ab846d017e21ec11584f4871f17c41c4d5fb2c9204821b9c30d182d0d7e6b0865f1ab90cfe2f98b56815b1b5c056432d8a462a12190c15506650c365f380c91779051e32f81468017002c69942f18016273a177c00b19c90b6600582d885cf002c56240bd801602f2170c00b2a71026e005809a85bb002c63842c9801620fa15dc00b0989087e005821e8563002c98042a780160c8214ec00b2ce50a4e0059594821f002c0874291801651ca147c00b06e504260058108851b002c357428b80161caa140c5f7125509ae5ec8baf01922f3a132c18d0665096e35a932911ca3282115c41108950886243895709fa220c44484f6841b2324b5a40c5818a176a0fac7b9127d07160958c8e831b37ec0958cc6830f122435a96c3148e511c48d4155929232b20a3caed19c104863aa980b13da557a089c00b06bd031e69e84fd1afd02d61c882c481630f2c6d140af8dc21a2203cc0f1096d010e1f885ce804304f42b3401f87a2395200dc153126100660708b7e802b1b0c10640118a7e2a5a007c2331541002e007800b0c623612007c00b0e361c940078011002a185c00c40158036010c28880150bca008400f800b13aa29ac32d8a5a8087006c005805300a2099438d869d00f20b24639853f295a195a00dc44300a60144027801b0c623d047db883d15050046005800f0e361c9400886190033212c3a74011803609942108ffd00a61844027801100a200e42218a7f107a005425884a9076a3f047d980431d650056029800b088629fc0288631142e2834057858b2959003e0078623003609942108ffd002a006435287250ba61e9c05840198c32003a00ac01b001e18c43198f11002a186400c801b1fa609947e2846b0d3a1a547db841109ca02d437786ff0a12343444886470fae3d04aa395ed052a031c73540b580363f14272826508423ff40058631016a34acaf9842b1ae6197c6b740b584ca104400583331a1a196c6b8400f8f4e003a057c00b0c623402007c0b50c3602bc007801b04ca108435286950c66044cbc688fd02fa283cbfd41138d4a1c9400d85d3016102d600d826508423ff40578a010163002c164895b0bca178468b40af815e186c49a801b1fa6002c7e5871b0e4a15ec7db8555102d02be00d800b0c621e7c1538f111f96054c132846d001e10847fe862512b617c40588eb9015e011c21f82ef0cc608bc6098e128163006c979830f002a0a747b995e315c102be00d800b0e361c942c0883d2c09003e057800f059102be00d82651f963a442a182c8814b01b4039851e8037006c052800b0c622aca052c01b00a6013c005871b0e4a17b430a884b0e9e048203cc00b0c622b5432e8ae68037006c38d80a50162002c34e80af00f2062c05a40af8dfa02ba052c0a500f2006c058800b04ca00e438d87250d4e1a5431a8dcd031a060414780b52cd6044cb0181f303ee4b3c2068155044e048c4de89350c2215ec30481a70f86534440381c51fd5044e3538695051e002c78c8b2704d6080407d8b5c816b1c9c389872500361c6c03c81810bb602c42ac85ee814b062c03cc0a5016a102403c40a5816201e431a949b031e044cb09872706820292089c40b00f102bea1f87a880f3099401c86a70d2a01e4057828f1b9a044c12d8f19164e09ac020846f189a07d431c86ef1c6639dc16e814b106e367cae840af80f2006c058871b0e4a1a9c3938713015e044c0c293390bb617ba057c713015e1c9c03c801b01621c6c34e87250d2a06142ed81472c261c9c19e800b095902be39387130e4a006c38d81850bb602c434e8695015e051e37f84cf0bdd02be00d871b0162002c34e84010f2a1ea203cc01b016202bc2038945031e01e413284211e7a37340c386a50e4a623c00585ef093a))) (q (ReplayFast.packedGroup 6 0x134547932b04fa17b426c85e11491145621c84f70be6145453987a716ae1ad457f45158bee1234026804f0a0f4c6c2958925264e17240b381b0887310e44968a4c887313dc21c8c0715962a4c4a18a7b263624943db98a130aa282221cc4f700a60144026804f125a2abc36f976103620f640b3850714ee5bc40798aa70b0e31bc095837708722772283c3d90b52254498d89250f6e2534c5089b90806281c2f697ce89ef28b427b8a2907da17a403780730f4a5e0227bc053148a014402787a7147613dc51296f1147e197cb7a8a3489ef33c451044f580a20134323904709ce4742277c3e728c913665cb8ac289af065c6178198898b0f4c6d5430782020c1c14544c38daa121c27e84f689730f3458e44b7aa12500c23e80bb2a02569c01f44b185f61cfc3a844ad8f4e080224bc2010f4e1e7c640849718c20ccc35a84ef1885125e100933b040217a424b82010f4e0ccc2518c390d82313c25685e5078e101c9ee878d175606e461344ad989e6284489927511ca0cb461344a3af5e080224bd89f18ad120e03a862488b31f443bc444f8d8241d20b7c105027e5c040b7444390320472116c22d069e135a21fc92f032110dea8c8142886b155400d442d864e0a2a213c34f08230514a5c41a182a611d49a2416f8ad60a7204fc09f2dc24b9ca0b81a102de54dc4f64405ae0215ac14543ff928240d21fdc5410b250d4695b81cf25ea6002096c0ff06a204b21fcc6eb25cd0f061e583cd16110ed65a48332875708041d4c0fb01450e861e58ac686db1204a77434781ee151408e42e783ea1892138c6c3294e5cac13840f3809e4a62051c0a318920d1c6ce836d194e0e846d080f30da62394625892516ba1edc1d48d9928561774a2582e7272d0ea61d08da1068e36741b68ca711ca24943db92870da603cc6258b5d1252028c6248be104a223846cc942b090617742dc82e71b190e863cc834706b636721b6c3471b3a0d6c1b680a318920e2e18183d31b564b3c9dc436d814631241c88303121a0f4c1f3840d059636041a38d9d0fba2f846cc82510cce08049dc879903f636846a0873d07be109a1a3d7070f461e0c0518c492e120804079873307a625e46d581db068e2f841ef93d730ea2d74494892505da07bc46887b71b3218eca1586291b0a614c46c86e50ffe128c73396ed0a2a33f21a3c78301e6028cc458c4881470d1c1af970914a21e8c07983cb2a820f9c36880a3061e5ce21a3c3cb06be36846ce834707be2f841ee8ca72e1229443d49541073a1f74051cb5d014636621a3c35f1b421b4cb8495411242244c1288be124ea2ad49978ca709a2366a173c2e70f323682173ca53074e0f4c4b8845b0ad21dd43c1836d068e329c3a682e70ba214e4bb3802e868f1cfc17d8a53074e0f4c4b8845b2e12366431481730fba176499a970f17c235042918cfd04a20d1a1bac74b05610db61e8801f060a07b406b80f286bf292c3ad835b0f3a2e9a1adc6ef089d0d5e2998753263909f6685827d0f4a344213ec3571a161e7c689873307ce09f46848d0b0f3e344c67d942119d50d5e685879f1a261e94465427d940a18140b989d10bd206d40d985d70d5a1a8413e835725e509f60c9827d306657fa1abca0513a20f4c3028173036a17a40bb81972eaa531219dc7571af50cb6a0a85e90a761d04093958081270c1404943118daa239a0a4c14901ee23bc2a094e6852f0f34294428187a602d212dd4911b69086638b836c83eb1e9c03a4187879a0e2a0aad5df036501d63cf8074812707b419d4075812601d42f48dfb0bda346c6c98147030e2fecc50891324ea07d43038155074107d62f48dbd2636357a0c3c3df0f4a0ccc0fa98a0828f1e94132409380ea051c04941558e521d6409e83f12c920a5a0a3c5e90bba0f9c0a396c31236244c46d92750f4a05543038589074204f43ac97c1013e1ca429b857d06ea10fc0fd821504323f241ad8bf907be235a0aac5dd0f4a5b0c48992750bd205540c38dbf0cbe13446dd41878bba1e94b61891324ea17a498d84d106bd05560aa8dbf22522fa20aac73d2636235c1ef8bd2828f17a42f68d1f1b2e358c56d8df0812701d42f485ed0bba051cb61891324ea024c4728c86812717742f486b5028e0554303818707d657ecb2482952d86244c93a891b119e221436988e51932121c27e8a55097208e40908cc50c5629640499564830f5b0c489927517660eecad287a5199105560a385dd2d86244c93a85e911ca29a465941478bd2365c3d2810280eb17b42ee814702aa096c0c38d030a4e0f9c1408d0f0c0e42bc2c483a1027a1d64be08c37013e1ca41ba81670796271403a83c1042a2f220c3c6c107ce061c67893292922059cbe08d52830f061c6c3828195ea1e94199425b9a761b042448db304b63774bd18d7c84b70f9c85797c1149e31fa0aac14702aa096c35a85dd0bda0a043bb891324ea246c46d8cf118d60f9c188832d074204f43d28729291233dc32f8cf2865b177463585ed19d50c461f386b50622181c8578589074204f43ac97c1013e1ca429b857d06ea10fc0fd82191f9227f461a4311977e0f7c3d295a51a210a066358ce884b705542ee8c6b0da6051c1ab825b2922059c1f387a52f8235543338d4e84b71b4c1ab8c6b1a7e061e1f383a1065a5f020aac6b5028e17b42ee83e702aa) (q (ReplayFast.packedGroup 6 0x5d943be826f2c3114f629385df0856350c0a7854683cb314448287bb123a2d820e5c1cb1326079229bc527049e0be44c783c310be218446887bb250215142e345298bc22bd21abc74b06ad147e17c853c8a3b1c3cb5f4515a15e36e212cc2592429144e981854686ff0dfc24b4511ab7222a21c9c39303de0dea287c3770fb913de27b84831a0913de27a866719fd0d5e0b9835689eb340c3d380a284e30f34127827089df2cd40958b64896312c405144bd8f4e0fd2258c7a70f4a364c6ca86671b1d120e3d280a288b74d4c48f9540888b0e443ee443982ba08b21fec6e11e150fd630a86210c3e0e621e2d64f288a1bd2148c04f05210ece31486bb07650c1e12880b082130424c16402380460c1a1ccc02309050b9e01182e686af008c1ab4075804601d20fac02303e9031601180c484ef008c13b41d5804607521c0c02315ad0dc601192d2801b008c006432b8046143a180c02307310b560118a6e84c3008ca06424b80463dc2116c023133d07fe01189f883e7008c4f941a58046116a0bcc0230add03ce0118512814b008c4ed408980462742039c02302f101b6011853680a7008c4e1405180462442027c023136d00be011802e809b0224011c04f00460fac18040238046014c0d281f31545008e02780a501e61cf40ff802309f60144026806c80a7013c05280f30e7a07fc01184fb00a20134029806d87d60afc16586b50da64202029c04f03fe014402683eb06020afc16f8a3b12c61b0c1e68d4914cd013e0d287a7034a008c03680730a36014c30d87a506660294036804f30da0f9c09589f080a7029435a86d3004613ec0ff80f30e7a245449488cf0dea06943d28053147e260432f82cf049628d2029c1a50f4a008c30d80a50d6a1b4c27d81ff01e61cf448a8929119e1bd446d822d059e092c0298aeb0cce2b3a029c0f303fe014c0268445097a0a6c833424b834a1e94011861b014a1ad436984fb03fe03cc39e89151252233c37a82cb00a6014432a86530e3a1a8c130824b09ea25a2125c0a50d6a1b4c01184fb03fe03cc39e89151252233c37a82cb124a1edcb8f83c70eee4ce44a885e1129508b60d287a50046186c05280f300a601444d2865f133a195438e898504c233c44c840f3834a008c30d80f303fe0294c22976102ce0f9c1f589d9096226320ffc0f3014a17c40ff85f5308a059cbb083e707d62764b5d898c83ff17c4052804d009e0dc40d8976102ce0f9c1f58514834b07fc4f280f314f602940d28a930f06013402783dd05f616fc0b385b683ff0eac1ce83e71709069601183ab06562adc0798a7b014a13bc2c089e507d607fa079c02301e6013c0d280a5009a16240d8976113ca059c1f596bb132d0696011806d00e6181c28f8607145a029416a8607045a059c2f881a50602092c1ef89968497029499b8925250e0c040528051250a092c17a82fb0b062792125c3c5120e092cc1d893c845b181c11642d5809a013c0d783d907ce181c011806d00e6147c02988550c1a029416a83810e7e2a4c51680a50a3a149c051438193a627744f589d70e765082079c6230c3603ca1b8c5f112590cae036805300e60dc2052c3f5014a008c195861b070224b45574381814a0cac0118a450a222bfc30d8053009e188c2be8a8f0b6217cc1c043f5804601b4039851b0f4e0caa1b8c3f50a3d02963cf879d01490cae011806d00e62b2c28f8797075508b66ec8022814b029401141f38c0a24b2038c32b092d01be2f280a280470dc411684f70a522aec01187990c1e2a9c51f86b50be22d5c535402386e22b2c1b885290f5208b455d8567004617c4037946502ce0b5421c88b5152501be11685f106e214a455d86d307b21e2c49287b70f52159c01182d52d85008e037802300e217aca84849502e6055c2c0872907fa560455281f301ad159e2f885670ad22f8c1ec858182e651922b4c9250f6e028cc508a088acf17c47be84390ab324943db96c288731b4c35a804d009e2f8c3c283d90e7e06bc0b385c313ba24e421c452989ee0dc43d182008a2b2774b5d899086030144026830089ef0dc41d444ef82e613ba21ccaaf07be26421b8c22d087213dc28a85290cbe1e941b84529845a10e427b87a50a2a17c42ac8439045a1e9428a865f0a5115669a4892526ce197c5354515845a10e427b85150be24d2449293670f4e299a28ac7a70a2914a65538603151114563028aa289ef1e943cf8439160e1e9c32f8afe88731e9421c8a350dd2291451f8733045a17c451094270c0a28a221cc43914be10e411687a715ce17c435a8b570c0a2a7a21cc22d0dd210e427b805300a21e94b7a83711511141e1ea97cc89ef1e94583443980a60144bde843889eb0f5499c44398f4e1ba421c89f10cce27a221cc12b019229ca1c0caaf070229ca1ffc5e118d50dc65358cf10c0a2a9a116c22d07de5d82116c04d009e13dc21c848d045a0dc42f9850715950dc61168acb045a29ec21c84f70bee08b4037805300a2013c03980f307fe17742d7874b0ede5bd442585230e5249f41b8873f0e7627aa1ffc04d00a613dc21c822d0b620b5426c422d887213dc246805300a2013402785150a5203ccb7885870c3e13642f08a73126629ac2fb8733117a0ffc49b8927124a41ac0a293a7118e4c9c3b185c90a625bd452f866509ea08b48e6452980a6) (ReplayFast.packedGroup 6 0x4647af834500ce0c3c1c388512e6d0466082815d00ce38941b08363027a4bcc79994c70ed20cbc0248f7b1e3a5bf401c82291f06511477840678c5e18ac0338ef1029605440a28e811ebe3aa40e4834506c64bcc79994df0231072677881451d52052c74081511ebe054c7c381411c4a05ba08cc62f0c520c3c19781e91e3902463ab830b0515021e97095bc80ff021c3d3809100fe021c2f08b610a4e31b448c88430c521aec08c81c916b602ec55f81cd03b61b1a0e6d2550ebe1e8c6bf41c992362e1c72893fa823331b41e786bb1232244c9518843123620b42938c6d1592078c2a5842902322afc127955324aa36441a682748233210c89b408780fe04640438c7f165e093c3598629274617843be8913188a04762468310810f046403f85270c520be40438b991bf22bf435f83c9049e17843be854b2a6a075c1a9891b123210a411d87fb105a210c3af834d1b22422c18f40878232073435982f900fe4e8c04385e10efa244c99092a3023a059c0e48b7103c220bc58d83eb03b907861ec81ddaf822d0406487a517350726c068b5a810f0be4293862903924a8c3fd95530d660be42f0877d2a6a021c48d8659069a27ec578882d09a21a444d441cd85f2046403f85270c524e8c5c38ac90bc2072404387fa8393078c17c877e8233024403f811928962eb40e4891b16c1072635d86291ca2311208cc07f0d760be41e585e10efa244c951811d02ce2464421889d012202ec29383d50322045457b8119063d0476bdd801c82330c5c31c854c810f1acc3be89191086246c41682f903c6093ca9a81d70cce364418f86690cd615ba03fc1c918a2024435d808701760bb4a2583d500fe2f9a043c1191b6501fe01f808700fe0c043368cb08233199c2418db4822f197471040fd8bbe1582048c0910b6203f431b811712260464683981d07961df208cc11712261094048411781fa18e404881dd0c6e00dc08c82632642045c244811d14e207342f183cb084a0abc94e891b02d205ac2978206839b04745388091023203f408b92a30c72077431b803705f2098c31481cd03c21fec29785310b7616cc24482f9079610941e1891b04aa081e44287af096612ec3e780df01510786538848926421c0c2f184250b8e246c0b4816b110a12cc25d847301be0784b0c41cd823a29c4048811901fa045c24493210c72077431b803705f2098c314852b0ff6178c212855d0b8e246c209816902d622143d784b309761f3c06f9618823b024407e8117264218e417c86290a4e177c48287fb023a155c0e6411d812203f408b85270bbe18e408e81cd839a151a0f0c7cf10d21ebc20984e50c86113208ec09105f203f431b8639022e4c8448286290a4e1fec2ef84890eba047425988851236109208ec475012203f40f08037023a14f40e6c89d1232109208ec597114e219430084ff09fa5adc57e8ac90f422c1208bc6291a0e149c31c863703b616c4c0e83cb0efa246444e854d0a8e045c18b84e905f2149c3fd875d1a7a11d42d8981d07961df448c873110924c8493b801d0aa604744738cf90daa34ec3d08d28823b344c0b385f10b0e0be412883b9179a047464994591a6e50dc0fd8a8b06a90476ba7813d253603344e240fd81220be408c85b1023a1a0c12880fd1a0e2f34c0e83cb0efa2464421850f063503f61ac9321023a094c12a868f0d06024417c811904c607345388a6d0bc60f2c212891b12322344421863b063e0c6c211814d040e03f407c85c6840f1ec4b1041cd8c52149c21585df1312523447895590ff6144c46985570eba221c45084b30a7a037c2888b3c823b02440e6852709ee04744898424823b073429384f70d7a12245368a710a6214bc04882f90c524a8c47385e30796158c3be83c3123205ac4219255063e08ec0a6811d0fc620443d587c70c820d241518206839b024417c862906b207343fd43598122244c1ac84258bc60f2c3c043599a0e0d4e17c83cb0efd0736048811906a61cc431484890d7a239c31f86bd0c52122447386cf01224c8417c85e307961e042e3890b123624640b4816b11a2210ca46863b063e0c6c5388daf0846053408e86510fc607ec0e687aa86a74a8c17c85b11a0e1aecc0e83cb0efa0f0c48c816710860c7c18d81150ebe34f41ea81950f4a17ba13ac75f0476422a08cc0910c5207242938359143a28645a786bf03c60be41e4824f0a12159c9f58d9104ea08e429b8491015604643e7831f131e2084422884102d2234495187fb0c76554c21287af0f8e0d4c14c85688acf0f2417c81e30d7e20ac41688c51086246c31d831f0a8a513a29bc24f07920be40f186bf0a4e1f0c3e785370ace09d4415882910862afc951831b2aa61d7c2b7c34d211515a632282068acf12440554537849e0f2417c81e30d7e263c50f816b01551426293847508de178428944918792023c248853686b3072404883590392177c21586bd091202444b5896f27461df4227891b12322344442889d291a12ecb6b853d03c2023c23980df273d13a62468cf883cb1bbc1cc40919876314404881cb92366282048cc510d7a177c215848911a22214a4684b3291608d406f847303ca02444c994ed03950796628842b0d7a2214a4584890bbe12cc06f88d1291a07944e389cb0c5252fc37884e90a124dcc44993810a7a226c44e93211232))))) (q (q (q (ReplayFast.packedGroup 6 0x9d443588052a7501160008f7b006e3e1c2368ef1008a3a042a182752a0a0272022c0011ef600dc7c3846d0232019c316862b0c521c342a8803d1efe08ac43d887910d6229c21882c30a7e083201ec1190e1a3bc401e80e101c63d247c18479040900f608c870d0aee15e477880671c4a18bc31492f3061e040417782931e3a0c8c7af82331016070a01bcef100023dec01c811900ce057401b8da51d9600f47c781a91cba011406a809503c500f60ae8119006e3bc43868e81027e03d40008f7b007a019c316862b0c52118c22185451f16081c7c195bd09ca58cc40140379de200047bd862d0c5618a42a885710ae63e3c7bf8463045621ec43c886910d6200c3ed88c1085e127401d8ecb00f2397407285fb0b6a00dc7c540e59efe13947c186230d2501e606a8c20807700047bd84630c5608ac4348ef100ce066c1638e5c806f127403381bd2b7a034457d8f82800300dc7a480011f060394033803b033606740cf8ef11cba3ddc7c7829f27121fd201dc0371e9200047c180e500ce3b2c01d8f8f035206ac7788e5d1eee4e244c1403b80f23dfc000803b1f0e17c401b8ef105ce3e0c2388f4901ca019c0e18807115639b4161407980023e0c01d8f870be211c4033862d088e155443c88a705ce0b0a01dc0371e9200047c180e5023238940ae8ef100763b2c03c8e81020a1c34979959f2e0215ac0b782ef1efe3d7c78e804b08ca31f201dc0011f0600dc7a481190c5a067c086819d1fae066c7c7959f1eee154472e8f7f053e5aac3f0803a80f300d4778847f02ba00dc7a480011f0603940338079000602540478e5d1c76392c113934508ca0d947bf407981f23bc401a80011f060464033862f0c5a56f440187ab009600f645c8f7e80033bc401b8f4901c200047c3815d0232019c712862f0c5200f474081050e1a5c042b5816f25e63d7c18782ef046e06f44058f1c807b00f47bf804b006e3d2407080011f0e057408c8067006a06f44018879039204fc6d281e300563b2c1cf808f1c7500f60008f870ae62562000c47d000200f401a80331d0238ec0ac80ef009900f623a80371e9208e40008ef101c211f401e8f7f082a5a4c09b804d01d6397402281a0807b012c070811900ce18b431593430f6a202443c844b0aa21c346718e80800300dc7a48ef1044e0384033847500023ccc1208f5f058a21f49cd400181c2019c317862b000239740d38f770532080c41181c280030124317862b0536080c40888210f6a1f6c00080c0806f3bc401b803d1ebe04640eb870d1d0201e47c384391fae089c1218ecb02523c7203cc0370232075c3868e8100ce01e47c58541041212742658e3b01b62be2104c03701e21bf451b40798b0e131c0fa807883af00dc01e8f5f08fa075c1048f8683af03c40ae84391cf6089c1218f3303ae3c7201ec2470079082601b847d040a3a042a8820908ea161c03382c307f608360fa8f8a841322bc43782c4840b1544078806702b20dc40268e7b1ebe089c1218f331e3a075c7c381cd8ec211d410682c4806f00dc0e685511de23e0c7c3847101c60464102801b1c6e0b9a102cf871de2019c740951d1f1607d449841cd839a397402281190e1a3a0401a8ef11f0600dc7c380e308163d7c03396ef273507367788f83006e3e1c23881cd03cf505c7bf41e38c5e18b409f80f5055900de778840b1ebe3e0c23f815d01c60464033862f0c5a08ec23980371e3a090c0268b8901da397471d80450066548404681e30f5603d409f40378476046401b81e31fae1c347658e81025304a40f441d7806e18ac31481c903c610cc43f41cd9f0e3e0c07181a91f1e0b9c21a4119855e3ccc11782091d0200d40e68f7b05460abc799804902323e1c1a280670c5e18ac102882503ae09140f38f49007a3e0c23882530f8100f623e80f10079079e15181d7048a0d14317862b055e3ccc1028811100608247408035039a3dec02481191f0e019cb7f8f8308fa00f477880ef1a4e38ea0ebc1191f0e11d41a2862f0c560abc7998205103e20543148f1d03ce0a8c1048827117e209474080350092019c3e0867505a6075a104c2a3055e3ccc1a2862f0c5618a408292f32a360c3c78e822929c1073615182af1e6607347408105061608a4a8d8f1c839b04647c3846d05460d847bb82af1e660d14033862f0c56150c13a887510ee20943f68209054239740cd81cc862311b413a41e98c5e18a418b81e886170d14317862b055e3ccc102881f10d6204402481191f0e019c3168629007211b43da84310a7e3e2c0c583019de2036c71d42c58c5618a43b0823b08ea19da157c36305473d7c08c8f87068a019c31586290ec208ec23a8677117e215c1c642758c5a18a42a1843084a7038c77841dd8956141208cc11903ba094c79983631ebe0b1411983431e39094e11781dd9de20d14317862b03ba3ccc10288112e7d081e24094f283bb077477841e38ae63dfc0258067039211a4b5041dd82320d8c7af8e8102ba0d140f081e31ef611fc0ee8ce3100621e40e441dd82ba07742d541e382ba07841b18f5f02323a0401a83451eca078c3ad804b2b3a3dfa0f1c1e100ce11bc9a241e181c603847c18f49047e08b20eec75b1ec9075e2058f48839b53ac76541c98c5a18ac2a885731efe11a42254119823207247784119823208ec7af41c9a5e6) (ReplayFast.packedGroup 6 0xdc74080f70066011c01e8e3b011a034c035404580be00e47bd8415007a38ec01a96810aa25c6c24e804480bf00f4180404580023aa403381d300bd00f601a80392e4a3dea01bc0391ef600d423e80372ce238ea01bc0391ef600f40b0803508fa000475480670c52011403c8f4904ee03c41168e7b048600dc7af8f331e3a207c4128469069e20543fb8f7f2ca225641878551024e03d40984079808a019401c8f7b00023aa416584691efe5a4424e80792702201402f4079806a00e47bd80ab2d5a023c72e809f1d950116022803300023aa4023806700f2204401b8f4901ba1f044378045007a058401a862b0c52035201bc03d02c200e47bd803508fa0004754862b04ee03c41168e7b048600da03cc04500660004754804700ce1ed406d8ef0808b00f40b08035044e08b47a4823704623d7c4098f1c807b00d401c8f7b00023aa47c3803b00f238ec01e8f8b2db63dfc233804511023bc43fc8143013901e601d803500723dec0008ea92dbe05f47bf8ef11d96119c21b8044807b1774053803d1e3a01e47af803b00ce073203cd51b00d3041c0cb403d80723dec01a847d007a08c41198f491ebe03c41b8403d80760004754806708ea07347af803d1012017e4cd8ef0807b00cc01c8f7b006a11f40008ea9008e019c9a18a9d01a20dc47a4403380723dec01a80331c76132c23e843c806b00e47bd80011d52019c31586291f0600f47c3847f1de2038c03480350066017c7408e3b02c205f476593a72b7a154440385ab10fa1d6c74e40699f063bc407180391ef6000475480670c5a01a47c780871d0203dc0de880310f21fbc61280792bad021e7c18ef1010e38ec04a80e300723dec01e8f8700023aa402380671c4a06040838f8b037a304440385510ed231dc7af406980d2068c04a40879f063bc404a80391ef601a40be8e8100023aa407b80672b7a200c3f795d701de58b2034c0951cba021c74080011d5203dc7788e5d1f0600e47bd80672b7a200c43c87ef2bae15440f3846500d1021e7788f8300ce05f40c08e3b1f16021cb5740959f0600047548ecb01fe039472e80950185039677880011d523b2c7c180e300723dec072808f1c764e9cb2b80ef8aa2079c7c18ef100ce038c01c8f7b007a3e1c23f80011d52011c44c82270472392c7a495ff02c60adc159834a81cb000475480ff008e18bc31687ad100a3bc40008ea91f06038cb8e403d807a3bc2061c0d900723dec0008ea9008e019c317862d0f5a01ac3f884e7025e01e67368f7e80d718bc31680c2807b3e0c23880e3007a3a04033806b116200ec1fd80631f1501ae033880d0379018e01c8f7b00023aa40338881116201141618f7f0bda5a4201dc0391ef6000401d8ea8807b3e0c071847100723dec0008ea900ce06f44018879008a3dfcb48849d282e15449d381d3007a3b2a022c62d0c56156c225403b8aa2156c0f340398c5a18a401d80451f0e11b4188842f1d02018c0228f870c5218b401d846d086214fc7c583111d020004754862b03023b2c07f806b1efe07d401c406b8fa6546403c4039807601147c383111d0218b4314846d085e1274218853f1f163bc40008ea903023b2c07f8039008e019c3178a5d08f2337c72e85191c763f6c04a80f10f5a1eac7a487d90f7e1f2cb4182cd2cd10116778806b1f06000475480451d0203dc01d862d0c52039430e8f8b0a8a5b9c032843081cb01ac7c1848101ca3d7c0b1876f0b5d03960228e81007618b431480e51f161514237843081cb18b4314803b01de38ec072849d08de10ba072c0db00d63e0c0008ea9008a3a0407b803901ca118c7bf8a5d1cba5a643f440ef80d63e0c2408caa81cb0004754804700ce2b4c17b8f4880d700ec31686291c2a11ac21780451d0215147c584ab1c7601ac0c28eca80d701147408ef101c601ac7af80011d525fa4b2b83791e5501ae77880e302c618b4314803b08d610bc2558e3b008a3a0470a85451f1600e40008ea9008e019c315806b0eb6571c113822f047208d47998f491e3a03b44d0870906a101ae071816300023aa40238067030a3b2c6fa87e50bce0c3c6718803100e1fbc3e18411044e0d141d64045807600e4316862902c211bc2178ef1008a3d7c03180011d52011c033862b0c5209dc7a4823901c201ac45f80d58cee1d6c1b640459de218b4314803b08de10bc24e803901aa3d2402282f71f05035611b80011d520384b3c409d83023b2a031cf83008b12ac2548e3b03163e2a01dc46f1de221b43f780011d5200ec7c380631d02058404e80e101c607840228f491f063ccc7658277084e3d7a04ecef110d62014000971d1d5101a6316862b00d1018e778803b1f0e21ac402806319c501a6273844880c73bc443b87ed10ea206c0008ea900ce018c07080db01c63d2471d8f8304ee046c1a38f5f061e3e2c0f484cf00d23c7201dcef110ee1fb40008ea900763a0407b808b8a865c5a03cc55b05d5011606d803d82fa38ea01dc03910da21dc778803b1d963bc4435880500023aa40be899b1c7500ee3f780011d52011c033862f0c5a03fc3ef87ab1f1e022c04a808f1cba38ec07380cf035a3ddc0968f3305663d24070823900d500de7998f5f0f1e3c72000c119008a3b2c0008e810e1a00f42a8803b1efd00060228ecb033639740008f7b006e3e1c2368ef100ce)) (q (ReplayFast.packedGroup 6 0x36241e896c312363744442820d0a0e089c13e84fd1aa908366c496c3122649d448d88851ba20f4427d8221045210344b8827d07b2057c1064227844e09f4114c42b157a12d40ed9850844f02ec99c87b30d36076c21096c684430e941d180f31aaa09f456d8dd0840f0be462f41f1a68a3d945a141d380ca1dc2094c775282a61540b987150e3a14ec0d981fd146204fa005c70d067a002c0ae97fe803f0f4c1c8837b03b604a408090af07ce25e44b884b1081a0b2c1388b7d003e00ec12582ed04f637c455e8d1f00be013c26e84bd040e1a043d4412982520e441e9837b03b61084b638df0825312c41c883d306f6076c4b881d31bf61774c0e8de902be2df413882cb059e04a420641d38f4e37a20e6d111134e441a0aacbb103e504261e28f0e8027115400940d194fa0342032c3a7080e05543d28799073a102c20087a30ece1db43b787750c1a0bc400681d3017e17742f885eb0212019426994c52bfe098c14a822103e21ddc1e5891b187a31a40e68c328443145c110840f313651e40f88add0b8a55ca110d16123c208e472c4155881610043b3876d02e60e743ba81b3036a043c1788375263a54fc19884c1298a05520e9cbbb036d05d610c82f9079614941d582210e6e0324113822902ea08bc116816703a608ac22d83bc845f1a0c3469582845b1f241e1867f254d05d617c8927124a24043db817483a70f6411483ab0aa2074a115c67d0d821b0c35a820904561e1498d85f12afe320a115d5d92fb22552114c22704421cdc10c82f907961494115867f12022464493877b0bc208a2115c227044203242c5873704320f2c29295412b06246c48c89130d1a18b43178001105a227442188a5118e49d40588a2705fa5dcc1c28383045217840b4816b099251543d683d5062e11bc3df8d91041108a6081931b18a908861d5879f04320be41e58551044208a456e8745020642dc45b422999ce33c466442218756088467397af192244b465042218756086417c83cb0a4a154456e874503a60f641f592a908b2305a0e9c7750c0a07cc2f494152f5e05cc01481d30e2a1c740d981b503fa04fc06582e7010a1e9c28d4219892e088410c82278f3e0eaa110c497044204ac60e42218442125c0958733044e2c2ca108c1a844f125c09583ed184508863c18497043204ac60f8cf11616125c0958c1f04423064bd78c228443125c09585e51f3e306a10ccc290192314206ac0d51d3108364dd88d6825b25541998265064214a4096420984122cdc59d879f0f4e2d0459f873d0da608343c289250f6e2cd467898a116725ebc598420d84122cdc2fc8b328413082459d83ed1672178459a420984122d041068b3f0d6a2cec10c8b3707da2ce49948b32843308245a0820d167e2ccc2ac931a841b1e9c59d42098f3e2cea102c0af162505c61f88583042a01b40b880cd2535080e03f8c7483fb057417041eb8a4a1f3206ed05f01ba416c278924a83d360a46bf41e7849a20b4548827281eb18ac39d848f09c6240407a41e385b60f8433c41e19aaa34fc0648c9683af093c17c955307860f64bf941d3836606d497982a4839b22342614185830a0cd48bb854120fd07264f08b7a837b0b2c13841ad8912223ca4841ab87aa12da0d1c59b0b3e01320d0c39106061d5c1f297b6831709e45154185866a14fc2a29082830306540cb92f330c505be0b8976682bf0f5c1c98153a14a1b2c05d80f304b209820a7c3e916ad02f63a48654812f025c15e82b901790366835918501b240fa0a4d087065e450a098c1050261050e080842c82631014386412f82964e12068c17f01a104b60958cba82530f945ff411982322e1a08fc8f51a39046e18281ea823308040958b3a821b01b42bd400b80160e6a052cccd014a1e9c66c40a5999a02943cf8cdc814b32a435a8ccd014a01042e083cd122649d40868cc3075e3272086c3ed0231029666686ef0236244c93a810d07b20f7c3d28bb719b60b7c399916f0cbe0fd464e85f119ae5f24a9b80a51985046e6668ca90d6a1ddcc5085e11916530c6614119996e4c6c64e410d8da61e1c39e8cb7021a330c5e28c9c821b0fb466640ff874a0e8c02640f9848e298a07bc161001903d642e85bd078503be37784be81cb18e433d40e3820260243b887491769037627584e520b1036e6fd807f1c3503566b5919706324822069d0c7062a489a068c1810019030e1bf8b228157057cbcd409f820612c204ec5e30bca12c204ac0530819023e29c841e811b153ca46405f8176017a01dc3d10075021e36a822080f308f41a84077829e047a005c723001501ae3b582c880cf42cc2a2923480cb0644792819880c70f2c25c405f8d96013c5909424808f0c4c56840458e1e086201ec0bb051228e4521847d00a100ee6d583911c4500e613495e8806f102477240358bc23472019c15102a63db2000c0331f0e0004754803b006e3a0407b80770fde200c3fc806702923bc47c581bd00ca018a019c033006e3a0401a8ef1007a38ec06d80451efe000475480670c2e06f47c788030abe0bfa019c037006a00cc72e803d00723dec83b8692806718b431780011d5200dc74080f70066011c01e8e3b011a1eb43f887d90f5601147bf803500ce017c477962d2cd211041a282950f7a07f479995511e3a08e41198f4904ee3d7a02fc0011d52) (q (ReplayFast.packedGroup 6 0x11e4173822e83ef57fc003819b0022015c0259181223a3fec0fb823f01d2114c0678c7b22be009c012918918b20d1409a813d290611dcb49884f22f646149c084ab2d1507de0038011009646040d3917303ee1284a8a811683ef001c8ac8011009646040d391732bfe3fec1b1813d081a59541e383d52a2a07dc4c5897f135224ec39e86df04da55ca0fbd15907be25bc13492cf22850046024914900920044aff900100964734003805700b2066c0d39121239206ec402938105ae12740fb813d022e1e7ca8a8a5d25ce47444a791ca8037015c02e801a83ef012400895ff2002012c8e68003282e472cb4691d1050a5b82008c04b009247340089417000e069c8e49149033644841d891c3081246e40fb823911721d5c7d342398092472c003800500ae01648e986f92122150c97141f780920a548a4805700b206ec404883b0022012c8e6805b05b61bcc8e897532df50046003813703ee014c00841f78092001c02591cd0ae6474c2a8914900eb015c02e847905ce006a008c007009601248e685770af2069c8e4819b22420a547a2805b237201d4160825d04ae00448008e1f076209a48e1918d05ba07da07cc6ef01f10046024804b239a0334003813b04ba00bc20a91cb0ae6474c2a881a7239245240cd9121052a0024132849d00220ec48ea818f238501d602491b9000e012c8e6857323a615448a4819b2242032c14a800900ae017437383f9239608e48008265093a00448ea80750035099602c805b298a098c72c4239809601248e6800300b24b74402938105ae5a3424e92d923a108a60028057171e41e4ac9911c83d3001402b915f2152489490c85432e4104763b08f64801f44cc90e90c1001e46aa08bc975022e0f7c4fd411787b625d2085c05700b201747fd915927ca36b48a1410798ce152c6ff40fd826e06ca070c7570c9d031e2f497af2f5500ce3d3810700662e6c063923b022d031e6da810b1a7a628448c8ce7018e059c11c8dfd07da08340f58e1c818f00cc5cd83d51b6a042c69e98a11232227448d88851c3a03f40f58dfd07da0832019cdb5021634f4c50891b119e22142f287a7066603e45828b01049e0f346bf80c70daa121c52a97c501c20b4c16880011e1e3f0c9a284070c4600ca085c10b2f5e37f2085c11d020e512c5cd83cd294e244c951810b092e4c846da81d7304d0476083944b17360f34a53810b0f4e0ccc35a824f123636d40ba820d07da08a46fe81e91c41042e083944b17360f34a538913049e1e9c19986b507a60004bd78dfd023a35fa083c7a706661ad407c8c1702162e6c1ea82651a7a5e0c05d819702ce041c1838497214a054c0f7803c84cb09943148e1c84cb36d43d383333142244c60b86b5077e35fa08bc1171c39096e1e686a884a717b4a3d424d8d6a284c4ab40178996599400b424ba312462c29f917a848f1e2cb0f931309ed09165bd860530aa0fb45a68b6516de44b45ac423984b634f211bc5f1035b1b0429381ac846b628442684b08467251ca2242319cc6062c19c41df8706077c9e8422f95920f7c4ca414b84de57a2072c46f01c9038635b850081a749ac23a918b06ee0384863814b227608bc025804924ca47540dd87c52fd220149fa8535061e034c9c091b32d224914ac4849d05065a2c815422f846e462c0708f9b218d08b618193b883d718a40f5422baf3e2904bb941e7929a24941e592a5269a4a2a0a0c13d0eb2162427c858480e3024458c86ef0282079c62985e12d86244c93a92a304021e7c5cd933300e208220f3c09109462d34115809117362c6437785e531420cdc4898209254601c6078807082832d94048c091045626bc08586d30029042e1158091135e1ae460b8ce7079a0bec22c40f9897a1ea2048c263045608b404886d7059e1ae437780f1092e0f3c07c827307be0be41109553299e02bc479885f03ce1bd44198863055103e6416891b251903c61f38391060642bc1e984c512f2103407c87a9097a0bcc515804d0b56065c0788625033e0cecac34091845a0b3c048822f09890246100822d04560f3424b94751236233c16786d70d721bd4239882d04e6037c0538919108609c40ef824d0162059c17c8b0516020f9c1a286ef2f8208341fa8193022a0c741bb92ed028236d49798127302a14741b7810b01223882117c1db04e108b61158c170da600541ec83cd049e17044899275123620b435c822d092e02c40b382012f82083498d8bd8845b0e441e99295098908a6100879f122649d41148d7f044223945ec954d194108a61f6879f045a093c95186b9046208bc1144231982e4f24673822f83ae42bc24b422d849e0fb43cf86b92a9a08a46fe88591c3908a693a88e51992047438097c8841b08ac6ef820d27ae2fc425683330da6312c65e8229123613441164229841a08a4a53422d9bae18ac106822b1bbe12b419986d32f0a3554a66848d04fa128c6df420d96de08ac6ef8229041a125c56e8cbd045a0ccc35a93dd17e248eca81422d8456377c24b8add197a08a46e886bb27ba2fc41f2973884530f2c1e6822884571e7c1004229841a125a110c25107be1b849a8420d96de0f4425683331b1208043cf83f51bbe0884b61820d12260b7c174840b24ea2fc44b8933302a632f413e8dd106f6089e0ed8abc844336242f085e51b7e530c13e420d8402) (ReplayFast.packedGroup 6 0x1623d94f68007004400380570096066c0d3803900060024002800f061e040400d870d005622e42bb85791f9e0a2c0a18022805700e400380030096015c0cd80090022069c002800f061e006c0808fbd24c604c419380238646018200dc01b117244ccbf490c0803744e4bf490c4801f00140078011000e069c01c800300120a540cd805700b2016c0dd8e5904c6562400d8023117244e48d890c52fd20c649fa9243080e4892011c0570096493c86091ab27ea2b7c203921c80374bcc0034005800e00149798039001e002414a805900b639641e9800700060014386830f004615e42bb8011007203342c381050036003c0d3819b0056099c8d183b1223d00ae01c8007020a00440d38f93053a0182011c011007203340018587000e0014082870d0036003c14a805700b2017402591ab0e5a09a41339023031248e200dd2b7039e1d544f6810c800b004400381a70072000c066804b000a3a54860801b0202008c95b81cf0c9a043c4f6802f009a107416e806080470c3c0078039052a015c02c805d211e1cb413383d32165006e00381a7000a42ec0cd90791d2a161c00780110072002415e82b9052a015c02c805b03763964403880904c60ec4455883b2b1242cc16d83250dde099404b818f07320aec86390bd075238aa002c00f0022001c0d3803900120a540cd805700b2016c02580052266493cbf487c5061e15040dd8e5915be49944028263270256248d5818f1556408a002c5870022001c0d380390566000c00480cd057a066c02b801b282e01240268023027e021404192bb08ae193420e8061000a0c3c16e80e32fd244c48938ad9223d001602b800500b20edc0dd92e3045220142a187e5243259748d340238022001c01c80cd0006161c00d805703360024a0b8049009a003c14a800500b2016c015811108be19340118e5925c6564c0f482630a860c5cac491a6809b001c120815b1baa00ac088845f0c9a0b84011876d0759006e2c38011000e00e400480cb0aa204dc00d80751365006e02b8007033600242c3805d0aa25c8c007801b0099012676f80491f610186159840c809b034c913401b8aa2161c0fa801a801f004400381a700720acc001800901960ae40cd800500ae016402e804b23f63d7489288b92402003c02685510aee15e42068061213a5c8c024920323ea0894b48406182864bca026c8b924021c34a0b909d23ea01262a187c4801f4804120815b136611dc23c91f505ce070c40288070fca22ac16185510e1a022c84e4009800e000c02591811172462400880390566456406582950012001402b805d00b60124120815b136611dc23c917b05ce3a8c16d88390fce21c4007875b01f65494218830f0c7201dc0a4400f80ae016c16d883910fa0174040800f0cf1012600380030096460445c9189002200e41599159052a069c0cd805700ba016c8af8049010a020c07e92bb0c7a1d840f18003000e457c0248083009646040088085034e066c07e92bb00720ae478a845708364b440ac82b3057a0a543778ea304fe0a3c36592cf0215012600380030096460445c9189002200e415991591e2a032c15e82b9052a015c02e805b009211e40268761042208f4030845d2e26450c8bd8551051a18e404086ef04fe133412595988103015c02d80808093456414a8049042208f49738ea3228645ec3b0808185b60f840724049a2b211dc751917b0ec20b6c41c887d0cf20394007c63d256e450a001c039019600441598295000e015c02c804b068a0d8c09e820f0436000c8c0915922be31ecb7d91891d460122001c007002200e4159836307e6086c107813d01960a540018c7b2df60d1402b805900b606ec404883b001e477c08e9200801f015c02d82db0dde2a1c1cc82390f51000e0018007034e004401c82b306c6085409c8345057a0a540cd804b1f7a493c8fd826505224b3c007818915bd000e003801100720acc1b18345052a015c02c805b0096000c811921d23f606ec72c880704c609a442891ab205a0e1a001c0070336069c01c80cb068a00441b1820f0566020410d813d052a505c63d96fb01d2449c001900e81d30d1402b805b01d2000c08e913881d3015c02c9029204e402c37980498ec21a1a001c00300ae0164024804b25ba200c40287fd103a4e040b683e305ae02a460986c5095e4ca45194081800e015c02d804b249e484c63d8f650ec2495a01cc0070072066c0d395ff03ee004411195152aa2020408b912e8103015c02c81bb100a4e0408b901d2346052c555922f081247ba01cc1f72bfe001c0cd801100b2012c09e80812caa28f49a59133204646ac01c91fa8103001c09e813500220d8c1a281f72bfe069c0cd805700b2016c02582130102493c897901d2426505c96e8f65249220143b0938124ae253c616925281030044109800706d20d8c1a281a70336012c0408adf07aa0f4c85192f3001d020600381a72a2a04f4008836303ee57fca0b864b01d210341e383d5045e02040758457083a095c3d387a507ea42e426d8a1112f628745a58a150dae5c7a12bc081000e04f409a85a7000e0d8c2069515068a015c02d82570f521d6c37c8f6503d1095e003836906ce1e8c37f86970e5e0a2a117c0070022069ca8a8213026a31ec117804c84730d143ad801881d3069ca8a8213026a03a473d8c7b045f)))) (q (q (ReplayFast.packedGroup 6 0x25dc9394063a0fa0924a9e94c100c609cc416891b0ef1018e9d1835d00c503de2ea80f681f7069c04a95fe81ef074420183eb01ee4e5c01e8005030103de70681f917ca3a1c3b98e8b268a05442ba91dc80eb1f745ce407198da2e1c2a58e04800b0fbc1ec83eb07ce01c403a80f727ae5aec0b380f705f604acabd89250f6e1ad4002811909de61bc12240058f4a001207bc6d3002a082203ac6d3002a082409580750f4a2c4a002c0a30d6a1e941d382092af624943db89270e7e0f4cbc4877731422dcc2ee8b4706ae0b540ab800d16d2554438e8005302a19545c0407187de0f4c03887a507ce0f64b868cd480e30f9c1f5840307b20dcc038840111f600cc35a86d7052e51d422c91d7229a19cc338891b05f6054446789f713f60f12038c37300e229e416780c9041103c602688e481d71c2c17a87050a9103a63a681fb19a60d8c388811280c301841eb897081cb2c94a3d402b8dde06aa004c6ef0011004e015801281c71bbc07840db8dde08c206bc6ef07e9034e3778d20819b1bbc2fe40cb8656004a063c6ef1c85030e3778d3881371bbc04d40ab8dde097a04bc6ef29f5023e3d1801281171e8400940818f4e004a03bc6ef0d9901d60488b1880c317b40af403d87aa00f202cc499011d000e00183088027004c6a3805900ee018403a932b0bee123400987a5066622f449293270102022c27a83d500c2004cbd2957d1b0d022e0098b62810301d40098b6300c217dc3d28333117a24a4446932b0dbe004c27b86cb0c0e1e943cf83f500c2123400984f706420f9c0a0813d07aa512c0b780bb1df6075203bc05900ea1b7c03085f70d861e9419983cd2e3d01d63cf80131b65018603a8061068a004c02c879f064101d6009848280c3004c2588013195a008c02cc013014500e61f397ac802f04dcbe1401380c2004c3cf85e50bc2177400b8e711bf600e41f387a50666016462f820707963d545fd944b16f2357c36186a90dbe059cb8f97c115d101661e984c50722076c20689710596057c1388b7880731e7c0a340178f3e5ebc3d280231a760714199401380c21e94199879f07ea004c01c8955038a1cccc50891324ea61341da83eb002e0f4c02c8605313e04a202cd8a11232227448d8885066604b40c686070359005e19980c902ea32ec1f6801680730184011803880af0f9c0da81b3032e0654a62803b25e5008e1f380230c0a05cc0d98057065a05dc1c881b880af05cc1ea86f9018d00e603083e700261e941fa83330f3e015c39980391a36357cc508f9f1232244c6de88c724ea42bcc268c5f17f60f2c0218407010100e639983e7007214a4a1083cb1aa633d4bf9844e80af37ec69d8527101e01d4523401380c21e9419980c90f3e5ebc00b80130ef650ac3bb83cb1bda3de401cc7330a5250846a990af1881005e1998955031a617c64f401392264c8448c88c700c21e941fa97af06661e7c1f38013052a512c02c80570102101c02180170be201dc6fd8d7d2872245a00bc0610f4a0ccc1fa97af07ce0a54a2580570102101c021879f00720b9c286808b01e615b44b692f30336064c00b853515d2036a045c083026a05940bf8178807301841f387a506660fd4bd782952896015c04084070086102424e879f0c461e440458085026a0584bac817915c656240c18fa70d3e00e4061408b87ce512c19985ab2b36189c23f92711a5e060cbfd9779194a06d409c82c1042a2ae406d95ef094a148c5748fd12b05010e1f386070b12010c4d880cb034502060649165245a06fc40187ef103a0f8c3998077128e49145748551027a04cc87e4059918e22741e984c5000e0e4418192bf03b608ac165827116d9004e3cf801307a60e44078897102bd004e1f38919113a244cbd783330f3e01641ea816f01765e94bc184d7022a02ac979979b2f3e3d340418efb002601dc6ee4059a5461e7c04080571bf630545cc8d7d18fe1b8c0eb805881030ccc399879f24ea4a8cc2683b5162e2fec07883cd0a522ea40eb8bee80ef1ccc2f894271abe526462f407582ce5f0402c406186be383c03083ab00ea31a41e98077180a0f7c04080d7098a0bd43948cd10e7e0cdcb5d97891a4a059ca188de481034f5c5c186e104a20f7c03081db1c0218a435d942b157a5b1c48d89131a4a1084471932124ea4a8ca0183fd309a37943818c0c80ef0eac03a8c69074e018403b8cd10b1a0f7439f82fb17065e248c382df2896379429189671a4a089c700407780ea31a41e983ab074e13140ed87dd257e06f45c1407580c20f2c17c8add0ef6334448c89130442301403a8b830d52059c03b84d11c0d01de31598150e762b046e388f91bc901d656e8cd1079601843bd8913044230141d5839d0fb901862f08de50bba01845c185c1122649d41af8e0f00ea627c6e34075a63635a2030c5e11bca17946929403092a1774a12805d88fa10640ab405b8e7a20d202ccae92eba35f202bc3cb079a2cb2003c60707e2001a011c605004501360f5892680973564a488cee80931e7c1af4039981614840df8809112e142c232921b23520c5c85f40138eb2243427985990e52004a015c7a30f4e0eaa011c173036900860b9989f2b0203dc552401b82c21c22008c6ef1455003e1e584968013090c0c540078606008409e87590b0605c41208395036e16142bf80cb0e11) (q (ReplayFast.packedGroup 6 0x23c6e180491c0a33c46f085250e7e1b4c17d83dd1896461c02085e500b9018e1ee8cb480af023c1d5405596a617845a84019832e064c1e9806a801f485c8f9801922f1001600280812c95001665c80050ede03e2002c76f00aa058cb7e85ab08fe189cbbc800f0722015c002812b0cce0292002c20d00aa058c2d586272dfa11fcbbc800f00ae0e4405d80050082082407884ee809b0134abd400582c65bf400783d30b4a32e430c840b000a42dc1e6909280af169465c80330176058c83e839107a6566c2d28cb906ee161c02b976d0ca61c7c38e8731259e1d8c1a0890902fa1edc9479475013e61bc33740578e721d8c48487b7052e51d2007c1630b56015431380bb2dfa169465c858700ae186435a8377000a102c20380750742003c0c3806330dd01d6a3a9093123242dc463879a80af058cacd96fd00aa16ac23f9779199e038431380bb0b4a32e49d18619000a102c20380332126197cbad40559972058c1bb858700061dbc2d296fd2b3616ac230847f0c32102c203800500aa333c26b80a700ae059c0338e8b190a06fc4018865042e5b0c48d891912262214463932110e601d42ff82870c0101d63cd800e80ab0e4400284070816000c04e8e8b00ea066402a8ed10e1a07343308145303d01d6001809d014e4bfc48d8913110a49d443981e112a6458c6984067813a000a02ec0310005012e5118a6c806b2f9c19f8bf28063542402e9402803b123435a85e130de007448d81672f0a001e317862d1db6504c78740038092001c0018d28800f1e7c003402d859e00da003c0030f4a34f434580808007000c01880070722020427b87a5060600a41f3885b04fa012c67886671a2d001e00187a50006001c01a806707960be40578bcb00521ccc0168bc080cf000c0448035000e2e741ef86e1048d00d600185f1000a00d403c8c30806b000c2f88005000e0f2c17c803507aa000404086b52d7a4f7448c8bc117961ccc56084f6806b0be400185f1000a001c018803517822c342fa825b04fa059c1f397c0806b0f2c9eb8f551699001e00187a50006001c2f88005006200d41e683cb00ce17d42fb827d215e30aa033cb45088a30c201ac0350062000c00380810d6a019c2fa85f704fa42bc021877919ee33cc61584f706ee2464399862b0a3d019e00180070be2001468e865f1a3100d62688030800f001c001802919da00c43d28d1d117a24943db80812d7a197c61881a11a31001e01880072a9a019a003c0030f4a00c40018035000e019e13e8cf109ed00d60018035092e34d41e5873b0b22020201ac733005b509c27b4003875600c40018035072e0f7c1e9802d29760f345e182df168d00d600183df006200d41ce802d80060f7c1ec8031011e51d44899275005a4d7413e402d827a216c36d851d0e522f0caa680670b42168c016804680cf03a46914035873a0f2c03a8a0280070eac018803503ce000c13e808f17c624943db8c33043e4e5cb614035800609f401884ed00723452001ccef075600c42fc81e726ae24943db874d011e30cc08096c30bba000c9784031806a019c56e8c33006a019c56e8031011300a461840798bee30aa018c06707ba1cfc01a80312f1213da033c035183232240338029190d019e1e58c8309be13da01ac035191213dc01a87a519221ccc014811f2842320a01ac06702560f7439f87a500f2235c35a892509ee1edc3bb8029006901e6040806787ba0bec39f83ab011e235c49396cb07a613dc03383ab074e25c49cb83dd011e1b4c00a8b47034a177429189ee80cf0f741dd808f180d000e1e980032b0d018e399940680a725cc6f4404b99e23472014c6050009009620b93990bb1008e20489e6800b0fb401181f3004a00a400296e11c5d001601481f3004a17a4011862502e606cc0d895ff019e065c0c9807d1fbe055404583d7000900a60118173283d008e3ba98550bd2505438a871d0052008c312402980520222011c02303f900a601480230102033409f403b80761ad44d7804b1bfa38846da82fb0c561d0c249986e80971ad4048957b124a1edc025986f2be5012e5bd84b117fa5aecc5081670402094c68e403b8d6a26bc6738cc90e8e235c49287b730de32ba018c2f9171500263b280d30515000e02488fb0ede1d6c004803125e61c346d5822d07ce073c0638003033e526c0cb40038e1a0f9c06392f31b562a045798003032e0aac01d80aa800705742d3847b00064bcc187848108fe11840cd817d1cb6189c85c939709b2462c91389ff1f5500c60ae85a708f6120423f84610eb60654ac0819f1fae066c579834501b22e340188bdf2316489c11d81f0806302d4ac08199272e02ec0518e2700cd002602488fb0ede1d940048031033a065a018c04911f61dbc0ae85a1008e1d94004840d00a200c409e85710ae6627c0cb81670336012c24e82e301ba39141e68b5480974e5c26c804b0145011e1f58094801304f42b985a102ba03ec023807900120fac02982be801315c4004840d033a060400281ef016e0e02023c15d0b4203ec09e857100c6011c206819d07d60604002803d0879011e028840300a606d40be833916520b8c023406382ba168407d820b014e04ec09e856b0ae215cc07b819d02fa0264206833900a203b44f38e7b00a6627c5179779194a514401781d905ea018c26c80d5187e) (ReplayFast.packedGroup 6 0xf5c0068005214a012c01e812303de054a002c00500cd003600285dd001a4e5c1eb80bb0d9609640258125024600f413081ef06b6032a025c0bb2075003600285dd272e02ec81d83d7074e024c4b8805f0d9602ec02784e108320404092803d00a20ca499c86ab0516065c3a580a6800b00a41eb85dd0096627c0b9800d024604941eb8a7d0b4e00140cb847b012602cc02c802e809717741eb9580809301240254035809200d201dc049007502de0248a78816b012407c4033809200ca057c0490cdd02ae02480e2803f012400f40a780920342052c049052d01fe024807e8147012418640a18092254a04fc04902050036024800c8137012485b4099809226ba04bc0491745025602493a2811f01244be408d809252a2045c049155902260248aa8810f01246584081809229c203dc04919c101e602489fa80ef01244fb40758092355a039c049151901c60248d7880df01245ed406b809232fa032c04918c5018e0248bfe80bb01246e0405b809237da02bc0491995014e0248d62809b0124622404580922cba01cc049163500c60248b5a805701245be402780922dc2012c0491729008e0248dd2804301246ba401b8092314200cc04916cd00560248d4a802301246c5400f809236ba005c04917cd0026004800b068a003c0298201011e01240088009001e002c6f483dd272e0eea008c0490012003c0058de900221b245b94011809200240058345001e014c1008de907ba512c5fa808f07761774072400f8146012400580110e7e0d1400782e32e5d0046024800f002a302412885651ad9003e02485e10a4e301c00582fb002a512439f807f074e023c3ee8d6d10b22e1a005c0490012028c603800b198233542f0808f18d6326a005c0a3180e023c007800b0bc200446788c6b187a42bc6a640118092301c00a808f0d66080c8578dcb067e35b2005c00f002a301c0048c5b098a076c55e800300162fd411681fb00920f4c0048de9073a42bca5d8db705961cf49c792fa801f012400a8c07011e1acc004830f001e129c03f8de8801f0124603808f2d7a24641e582f90012005400780111bd22fd402d954d1b6d004602483cb180e023c1ce801514360c3c359807f075e278c5ea87dd16a9003e024830f002a301c04786b30c52003c03f83af15821cec6b3400f8012005432c8de2801713141f2944b2fbd002602483ab0012002c01c80150146023c0078b87041201ec0268b68801f01241d5808f0012002c01c83cd001e335465a87eb0e7a244c93a8062801f01241e68015014600e400781eb1345003e48c85c08013015c1d58049001600e43ba80150e9a0e2c713801102e60f9c0bd80090bd612540ab9855004200643948fd9018617c420480a711ee07040d495a316520be43f5891b105a003c1278a64801f01240058205170d0026024801b0eea0054005838b00220e741f3806b01a6028c0b9874d068a000c03b983f0856003c00480c506ce17c40d780bf014253140c985dd0b9a021c14682bd00b9003e0518015000610ac0b9875b0016003c0da94c50326177403c400f81460054001842b0016172c011806f001d006e0088039073a0f9c00a800b07162b940bd80a327720dac3948c7b02ae02f4001983f085601640ff849b13de177432c801a80230e7405180112ffe4ee2008c015073a004421580032a8a055a008c0270bba05cc1f3801500160e2c0088409073a1d6c1a2866b25e2551428e81570baa4bccb4e8025035242840c28e0d1ec9009e00a865900160e2c1ce801b043655140ab80710005006e0838b808023012401c800d0bd60e74005877502e60f9ca5d92f10a3a011421f823f01da026c15a801080171dd400a83d50056015c35983ab01460e9c03289710126002c16c837b0502148c29c81db022a01cc017863b0166234c45096e90a99002e1ea802b00ae0eac1d38093002a028c032803902e600c43ee80030cb2002c03a8587307e05ec5728765012e087400d88e91b89006e2c3866b0cd21954b4084510036009c9b181910672033c2ee80db03b6393c706808d1f363f8203ac04900ae00ac1d583a70fba0b8c1ea8971034a040401c800d0bba55140e9972d0e6217c43a48049002a196435994671c1500ae02b802b07550196210842b2806000a015c02b00ca01d203cc523314224645ba954480eb028c00180150fba01c656d805c80730054299817302ae627c98e80030bba1a6424286ad0756028c215803906ae023c03883d52efe072a038c04900e2389c12683f71935017602480150d6635b461e84a717a90056044805d0756023c35a807900ea0c3c0408e270ef2244c95192750da6010400a943507b2059c9368dc326363592044c05d0756023c35a807900ea0c3c0408e270ef2244c951891b0da601046f082f9094e093ca1a8c013092134407a8dfe810301e402e83ab011e01d435a839d094e1f74600407980ba0eac3a6839d07ce31941e984c5215e122ca5d92cf059601741d5874d091607ec03a82df1b86300439e83df04a24bdc2fc8d6480eb0124702405d80ba0eaa029c04900a5018e02486d311ae1e1403185f91629017602e80a50092381456e8c6480bb0124080808f0146381405286d30e7e01743a58075077617742f085e51bc2000c15888dd11fe0bd40b385f118961d4437b407580920f74702405d8146))) (q (ReplayFast.packedGroup 6 0xa40178007000a1ad400583d50cbe244c00f805b00ca48ec1e5806300020c1c0b397a500060efc029400b802e0024014802f000e001448992a31232231c48d88cf0d6a003404a800b01160224032802b05f2075c02e873709620234c0a83851202016c33886730d0a000426883c5005a018a005c02f009200240068095002e00a4003800512264a8c48c88c71236233c35a8015003a02040058019003602dc36b825105f20c1c0eb86f503be612400887372b0608cc01b8000803b178400a800d005e01fc0048095002e00a4003800512264a8c9908919113a246c467882d07ce1ad40478023004a0074037804d00ea09cc05682f90e6e14b4a2a80df03b9007602486b5067e00d40398a9b003a17b40014025af82075c0b397950099008e01c8031008a557419f8022802b00240178029000e0014489932107ce1ad400a80310032123419f976500475fcc0134015801200bc0068007002e00a4002891912261ad4127801509a2003a00ac62b0e6a618402684d50029003e007814f00e1003600b802f000e0f4c1c884c50076197ca5d81db037a0092002c6b528ea5b0c0028095003e61bc0574005800a003400185e32a820192010c0212f46008a003c02f001200a4019800707d600bc00b86b5014200f40648b57067e17c4035865f071201ea01ec02f002e001c050848d0daa012435a808701020bec01e80032896029400c9475049e096c48d88e302d205ac316862f00021ebc1e98407100e006c0df837d1dd500f601783eb0012005cbd180110cbe181c1c4800e800f00bc00b80090146028404780290d6a094400380c90cda0f6c258801b11761234057800507662f5a003c02f002e002405180a100521ad403b807900ae021cc3785e11236244c7289321000e5e52019c09f096100be00b8733005e244c93a95a500665f2401e803f07be09aa01fc02f122649d400b916f0be256941ec8041071200fa020c03d005e244c93a803322c6005c39997c9135900fe01e802f00ce244a01ec02f122649d40199163002e1cccbe4865f2b4a0f6499080090d6a00f4268803f1aa25f046a28167187e20c4058403fa15e354201ec02f122649d40199163002e1cccbe49129007a42bc5e8403d802e00bc4899275225200240148051002e00bc4899275225200cc39997c9161e002401789132546005c93a80330e665f2489483c1007a075c5cf403d802e00bc4899275225200cc8b195a525462464399809717ba261c4c582f9286a1784560800782ce02d40034033802e199c017891324ea5694004802900660f7c5fb4033807a00cc1c8800907a652ec16584c503b6005c32f802903421f741388b76806700f400b865f0cce0024014803309a237aa019c03d0066005c017891324ea45bc951800900521ad49ee8ba500a22c440eb88a2807b002401480170cce2592019c033007a0f2c10c403d801200bc00b8029122649d432f803307420f2c8948c5d24762e92019c3c7001200a400b84b10066199c54a8a9912ca145405a80170ce619c40178919118e227448d88cf0e661b4c35a979f0b161494bb9814d01d604244804033801200a400283cd039100be0048029002e51d4b61812b079a197c333802f006600145bb820900770684055403380520e840068235000500be4268003001a010200bc0090066005c106802f0076125c0ba8add195d00ee01d802f002e083400480290d6a1ddc99e8913071e332201dc02f002e002401486d30d6a001404d804700aa2d945ab8b7a805f005c106873d001200a436986b5005e0f4c262839103b652ec165809b0f0a24943db803b04e25b0cbf68b64807700143bb402f841a1cf424b83cb013655ca00bc0090da6005c1e383d307aa51d424b934d005d005e00480290da61ad400b8497094e0be4aa083cb15ba246c48c891310864a8c017803d016a233c4428029009e04f4021803f28960ddc8b290fd00060c74281812e805f2b741e58029005e075c5b28b7b09be2d62017c0470411005e00480290da642bc023801700d202d40b740178da6002401490af008e181c05a80170006027402f802f08161004afd803b25fe244c0908067a4ea23947a1403ba15e0c3c04c803b23da45c47d181bf100a205403381c703da23ac8d040678eaa01b424f82a72dc900be8578607005225c43ee8093007600bc03689ed0eaa295cbb1404798960f3401eccaf1992137c65040178012019c01e8125002d00f6004806712e242bc3038029007a0794079850d0236011c017806d00761154ab5403d816a002401486230b36011c01e809100d32d945bd83ff16b1019e05a90af0c0e102c1d283a301e60794283859b01fe3fb405c816705ca024458c96bb0411017e5bd932b16b10166c5089132642246444e891b110a179411b890480a3012c00182351236013e46788850096000c1ea83e701ae013c0cb81952bfe2c7a027c3d5013a1ad41318167009e0f2c058916504aa06fc2818803100a1f5c9c080c10152415c80a80e730d5013e5d094911749012e1ea85ed01765e0c0cb979b010a01f401e986b0c36237a01fc067001b02ec1ea85dd001a01a40cc400d81760f542ee8199002600340028127010a03bc01ec6cb017610ea006d44b0d9602ec1ea80050bba5e0c0cb92f32f360214041800d08063bec30d843a801b02ec01f80058bba) (q (ReplayFast.packedGroup 2 0x43d280088003005c004802f000e002c0068001215e0e4403080030cce0082000c001001a005c0048029005e001c35a800b0cbe014491d800e8003003400583d5001200a40178007000a244c35a82950096000c2448acd0002003400482950016001c0258003005e0f541e5801b016a0162006c0170012) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39153 : (runProg 6 (evenMask 217) (s39153,get4 s39153 0) p39153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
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
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h29 h48 h52 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,Z6815,(R u1 Z4 1)⟩,⟨Z938,(R Z4470 u103 103),Z7679,Z938⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5292 u48 48) u114 114),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z5839 u48 48) u114 114),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u68 Z170 68),Z3651,(R Z7076 u80 80),(R u68 Z170 68)⟩,⟨Z1118,Z4602,Z1118,Z1118⟩,⟨(R u68 Z1862 68),Z5416,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6129,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3837,Z7259,(R u1 Z401 1)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z4725,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2042,(R Z5667 u106 106),Z2042,Z2042⟩,⟨(R u57 Z2920 57),(R Z6322 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4212 u103 103),(R Z7471 u80 80),(R u78 Z685 78)⟩,⟨Z1404,(R Z5173 u48 48),Z1404,Z1404⟩,⟨Z2239,(R (R Z5754 u48 48) u106 106),Z2239,Z2239⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z6542,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,Z6860,(R u65 Z25 65)⟩,⟨Z967,(R (R Z4516 u103 103) u106 106),Z7720,Z967⟩,⟨Z1712,Z5319,Z1712,Z1712⟩,⟨(R u128 Z2494 128),Z5867,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3713,Z7120,(R u65 Z213 65)⟩,⟨Z1146,Z4634,Z1146,Z1146⟩,⟨Z1928,(R Z5461 u103 103),Z1928,Z1928⟩,⟨(R u117 Z2744 117),Z6182,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3880,Z7329,(R Z466 u14 14)⟩,⟨Z1316,(R Z5077 u103 103),Z1316,Z1316⟩,⟨Z2082,(R (R Z5687 u48 48) u114 114),Z2082,Z2082⟩,⟨(R u121 Z2939 121),Z6366,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4239,Z7535,(R u79 Z745 79)⟩,⟨Z1430,(R Z5198 u106 106),Z1430,Z1430⟩,⟨Z2276,(R (R Z5773 u48 48) u106 106),Z2276,Z2276⟩,⟨(R u128 Z3307 128),Z6582,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z6952,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4550 u103 103),Z7759,(R u68 Z1004 68)⟩,⟨Z1770,(R Z5369 u103 103),Z1770,Z1770⟩,⟨(R u52 Z2620 52),Z5998,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z302 u15 15),Z3753,Z7155,(R Z302 u15 15)⟩,⟨Z1177,(R Z4663 u48 48),Z1177,Z1177⟩,⟨Z1954,(R Z5481 u48 48),Z1954,Z1954⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6234 u80 80),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z546,Z4126,(R Z7407 u80 80),Z546⟩,⟨Z1339,Z5101,Z1339,Z1339⟩,⟨Z2149,(R (R (R Z5710 u48 48) u103 103) u106 106),Z2149,Z2149⟩,⟨(R u57 Z3013 57),Z6434,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4295,Z7593,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5250,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R Z2316 u61 61),Z5795,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3352,Z6654,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,Z7009,(R u4 Z152 4)⟩,⟨(R Z1070 u93 93),(R Z4573 u106 106),Z7819,(R Z1070 u93 93)⟩,⟨Z1818,Z5394,Z1818,Z1818⟩,⟨(R u52 Z2672 52),Z6066,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3797,Z7217,(R u4 Z351 4)⟩,⟨Z1212,(R Z4691 u114 114),Z1212,Z1212⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨(R u53 Z2821 53),(R Z6294 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4175,(R Z7447 u80 80),(R u68 Z587 68)⟩,⟨Z1373,(R Z5152 u106 106),Z1373,Z1373⟩,⟨Z2210,(R Z5729 u103 103),Z2210,Z2210⟩,⟨(R u52 Z3072 52),Z6494,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z879,(R Z4342 u48 48),Z7646,Z879⟩,⟨Z1571,(R (R Z5270 u48 48) u106 106),Z1571,Z1571⟩,⟨(R u62 Z2354 62),(R (R Z5817 u48 48) u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z6734,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z6825,(R u1 Z11 1)⟩,⟨Z943,(R Z4488 u48 48),Z7693,Z943⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5297 u48 48),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u79 Z2437 79),(R Z5844 u48 48),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u68 Z174 68),Z3680,Z7086,(R u68 Z174 68)⟩,⟨Z1123,Z4612,Z1123,Z1123⟩,⟨(R u53 Z1879 53),(R Z5447 u48 48),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6142,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,Z7269,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5057,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u48 48),Z5672,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2927 57),(R Z6328 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4218,(R Z7480 u80 80),(R u78 Z695 78)⟩,⟨(R Z1417 u32 32),(R Z5178 u114 114),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2244,(R Z5758 u106 106),Z2244,Z2244⟩,⟨(R (R Z3234 u61 61) u64 64),Z6550,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,Z6875,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4524 u103 103),Z7735,(R u4 Z973 4)⟩,⟨Z1726,Z5326,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5958,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3726,Z7125,(R Z249 u14 14)⟩,⟨Z1153,Z4645,Z1153,Z1153⟩,⟨Z1935,(R (R Z5467 u106 106) u114 114),Z1935,Z1935⟩,⟨(R u117 Z2749 117),Z6193,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z3884,Z7357,Z493⟩,⟨Z1322,(R Z5081 u48 48),Z1322,Z1322⟩,⟨(R u57 Z2093 57),(R Z5692 u48 48),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2944 121),Z6380,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4251,Z7548,(R u79 Z749 79)⟩,⟨Z1435,Z5204,Z1435,Z1435⟩,⟨(R Z2291 u106 106),(R (R Z5778 u106 106) u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z6610,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3572,Z6973,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1018 u116 116),(R Z4556 u106 106),Z7773,(R Z1018 u116 116)⟩,⟨Z1788,(R (R Z5375 u48 48) u106 106),Z1788,Z1788⟩,⟨Z2639,Z6014,Z2639,Z2639⟩⟩,⟨⟨(R Z307 u15 15),Z3763,Z7182,(R Z307 u15 15)⟩,⟨Z1181,(R Z4671 u48 48),Z1181,Z1181⟩,⟨Z1962,Z5485,Z1962,Z1962⟩,⟨(R u117 Z2783 117),Z6250,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4150 u106 106),(R Z7420 u80 80),(R u4 Z555 4)⟩,⟨Z1346,(R Z5132 u114 114),Z1346,Z1346⟩,⟨(R Z2159 u58 58),(R (R Z5714 u103 103) u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3027 121),Z6453,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4310,Z7602,(R u1 Z814 1)⟩,⟨(R u29 Z1505 29),Z5254,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2321 u61 61),(R Z5799 u48 48),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z6673,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,Z7023,(R u4 Z157 4)⟩,⟨Z1088,(R Z4578 u106 106),Z7837,Z1088⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5399 u48 48),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2678 52),Z6082,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z366 68),Z3803,Z7227,(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z4698,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1985,(R (R Z5653 u103 103) u106 106),Z1985,Z1985⟩,⟨(R u117 Z2843 117),(R Z6304 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u29 Z618 29),Z4180,(R Z7453 u80 80),(R u29 Z618 29)⟩,⟨Z1387,(R Z5158 u48 48),Z1387,Z1387⟩,⟨Z2217,(R (R Z5734 u48 48) u103 103),Z2217,Z2217⟩,⟨Z3088,Z6510,Z3088,Z3088⟩⟩,⟨⟨Z888,(R Z4348 u114 114),Z7654,Z888⟩,⟨(R u96 Z1586 96),Z5277,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u78 Z2378 78),(R Z5822 u48 48),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3417,Z6757,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3483,Z6839,(R u1 Z15 1)⟩,⟨Z950,Z4499,Z7701,Z950⟩,⟨(R u1 Z1663 1),Z5306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2446 79),(R Z5851 u48 48),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u1 Z181 1),Z3689,Z7104,(R u1 Z181 1)⟩,⟨Z1127,(R Z4622 u48 48),Z1127,Z1127⟩,⟨(R u53 Z1891 53),Z5451,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6154,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,Z7279,(R u65 Z428 65)⟩,⟨Z1291,Z5065,Z1291,Z1291⟩,⟨Z2070,Z5677,Z2070,Z2070⟩,⟨(R u121 Z2931 121),(R Z6334 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4224,Z7512,(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 Z1421 96),Z5183,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2258,(R Z5763 u106 106),Z2258,Z2258⟩,⟨(R u128 Z3246 128),Z6558,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z6910,Z35⟩,⟨(R u4 Z982 4),(R Z4534 u103 103),Z7743,(R u4 Z982 4)⟩,⟨Z1736,Z5355,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5970 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3732,Z7133,(R Z254 u14 14)⟩,⟨Z1160,(R (R Z4651 u48 48) u114 114),Z1160,Z1160⟩,⟨Z1942,(R Z5472 u106 106),Z1942,Z1942⟩,⟨Z2753,Z6206,Z2753,Z2753⟩⟩,⟨⟨Z517,Z3915,Z7374,Z517⟩,⟨Z1329,Z5090,Z1329,Z1329⟩,⟨(R u57 Z2102 57),(R Z5697 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4270 u103 103),Z7558,(R (R u79 Z753 79) u80 80)⟩,⟨(R u29 Z1450 29),(R Z5212 u106 106),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2295,(R Z5783 u106 106),Z2295,Z2295⟩,⟨Z3323,Z6620,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z6986,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z4563 u48 48) u106 106),Z7783,(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1794,(R Z5381 u106 106),Z1794,Z1794⟩,⟨(R Z2661 u116 116),(R Z6041 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z334,Z3780,(R Z7191 u80 80),Z334⟩,⟨Z1195,(R Z4678 u114 114),Z1195,Z1195⟩,⟨Z1966,(R Z5490 u48 48),Z1966,Z1966⟩,⟨(R u53 Z2807 53),Z6262,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4160,(R Z7426 u80 80),(R u4 Z563 4)⟩,⟨Z1358,(R (R Z5138 u103 103) u106 106),Z1358,Z1358⟩,⟨Z2189,(R Z5720 u103 103),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6466,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4327 u103 103),Z7620,(R u65 Z843 65)⟩,⟨(R u96 Z1537 96),(R Z5259 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2334,(R Z5804 u114 114),Z2334,Z2334⟩,⟨Z3376,Z6689,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,Z7041,(R u68 Z162 68)⟩,⟨Z1098,(R Z4587 u106 106),Z1098,Z1098⟩,⟨(R u4 Z1836 4),(R Z5404 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u52 Z2683 52),(R Z6109 u80 80),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u68 Z379 68),Z3823,Z7238,(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),Z4707,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1995,(R (R Z5657 u103 103) u114 114),Z1995,Z1995⟩,⟨(R u52 Z2865 52),(R Z6309 u80 80),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4190,(R Z7457 u80 80),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1391,Z5164,Z1391,Z1391⟩,⟨Z2222,(R (R Z5739 u103 103) u114 114),Z2222,Z2222⟩,⟨(R Z3102 u116 116),Z6517,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z911,Z4356,Z7661,Z911⟩,⟨(R u79 Z1596 79),Z5282,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2401,(R Z5827 u114 114),Z2401,Z2401⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z6850,(R u65 Z21 65)⟩,⟨Z958,Z4509,Z7709,Z958⟩,⟨(R u65 Z1694 65),Z5315,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2486 128),(R Z5857 u114 114),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3696,Z7112,(R u65 Z206 65)⟩,⟨Z1134,(R Z4627 u114 114),Z1134,Z1134⟩,⟨(R u117 Z1914 117),(R Z5456 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z6173 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z456,Z3876,(R Z7295 u80 80),Z456⟩,⟨Z1305,Z5070,Z1305,Z1305⟩,⟨(R Z2078 u103 103),Z5682,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2935 121),Z6354,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4230 u114 114),Z7522,(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 Z1425 96),Z5189,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2268 u48 48),(R (R (R Z5768 u48 48) u106 106) u114 114),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6576,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3547,(R Z6935 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4539 u103 103),Z7751,(R u52 (R u4 Z989 4) 52)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5360,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u52 Z2576 52),Z5986,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u78 Z269 78),Z3738,Z7141,(R u78 Z269 78)⟩,⟨Z1167,(R Z4659 u48 48),Z1167,Z1167⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨(R u53 Z2757 53),Z6218,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z531 79),Z4122,Z7389,(R u79 Z531 79)⟩,⟨Z1335,Z5094,Z1335,Z1335⟩,⟨(R u121 Z2126 121),Z5702,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),Z6418,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4284,Z7575,(R u79 Z757 79)⟩,⟨(R u29 Z1461 29),Z5218,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2304,(R Z5790 u114 114),Z2304,Z2304⟩,⟨Z3335,Z6640,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,Z7002,(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R (R Z4567 u106 106) u114 114),Z7791,(R u117 Z1056 117)⟩,⟨(R Z1814 u103 103),Z5389,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u52 Z2667 52),Z6054,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u4 Z341 4),Z3787,(R Z7199 u80 80),(R u4 Z341 4)⟩,⟨(R Z1206 u32 32),(R Z4683 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1971,(R Z5495 u114 114),Z1971,Z1971⟩,⟨(R u53 Z2817 53),Z6274,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4167 u114 114),(R Z7431 u80 80),(R u68 Z574 68)⟩,⟨Z1364,(R Z5145 u103 103),Z1364,Z1364⟩,⟨Z2196,(R (R Z5725 u48 48) u103 103),Z2196,Z2196⟩,⟨(R u121 Z3041 121),Z6478,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z859,Z4336,Z7635,Z859⟩,⟨Z1553,(R Z5265 u103 103),Z1553,Z1553⟩,⟨Z2346,Z5810,Z2346,Z2346⟩,⟨Z3384,Z6719,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,Z7065,(R u68 Z166 68)⟩,⟨Z1114,(R Z4594 u48 48),Z1114,Z1114⟩,⟨(R u68 Z1851 68),Z5409,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2691 52),Z6118,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7245,(R u1 Z392 1)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z4717,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2003,(R Z5662 u103 103),Z2003,Z2003⟩,⟨(R u128 Z2900 128),(R Z6316 u80 80),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4206,(R Z7464 u80 80),(R u79 Z638 79)⟩,⟨Z1396,Z5168,Z1396,Z1396⟩,⟨Z2235,(R Z5746 u103 103),Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z6534,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z916 u114 114),Z4366,Z7669,(R Z916 u114 114)⟩,⟨(R u96 Z1633 96),Z5287,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2418,Z5832,Z2418,Z2418⟩,⟨Z3430,(R Z6789 u80 80),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,Z6820,(R u1 Z8 1)⟩,⟨Z940,Z4478,Z7682,Z940⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5293 u48 48),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2428,(R (R Z5840 u48 48) u114 114),Z2428,Z2428⟩⟩,⟨⟨(R u68 Z171 68),Z3671,(R Z7077 u80 80),(R u68 Z171 68)⟩,⟨Z1119,Z4604,Z1119,Z1119⟩,⟨(R Z1865 u116 116),(R Z5443 u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2725 53),Z6130,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3839,Z7262,(R u1 Z404 1)⟩,⟨(R u121 Z1265 121),Z4726,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2046,(R Z5668 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2921 57),(R Z6324 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4214 u106 106),(R Z7475 u80 80),(R u78 Z686 78)⟩,⟨Z1409,(R Z5174 u48 48),Z1409,Z1409⟩,⟨Z2240,(R (R Z5755 u106 106) u114 114),Z2240,Z2240⟩,⟨Z3211,Z6545,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,Z6866,(R u65 Z26 65)⟩,⟨Z968,(R Z4518 u103 103),Z7723,Z968⟩,⟨Z1718,(R Z5320 u48 48),Z1718,Z1718⟩,⟨(R u128 Z2497 128),Z5870,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3718,Z7122,(R u65 Z214 65)⟩,⟨Z1147,Z4636,Z1147,Z1147⟩,⟨Z1929,(R Z5463 u103 103),Z1929,Z1929⟩,⟨(R u117 Z2745 117),Z6186,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3881,Z7339,(R u78 Z472 78)⟩,⟨Z1317,(R Z5078 u106 106),Z1317,Z1317⟩,⟨Z2083,(R Z5688 u48 48),Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z6370,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4242,Z7536,(R u79 Z746 79)⟩,⟨(R u96 Z1431 96),Z5199,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,(R (R Z5774 u106 106) u114 114),Z2278,Z2278⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6588,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z6964,Z88⟩,⟨(R u68 Z1008 68),(R Z4551 u103 103),Z7760,(R u68 Z1008 68)⟩,⟨Z1773,(R Z5370 u103 103),Z1773,Z1773⟩,⟨(R u52 Z2621 52),Z6002,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R Z303 u15 15),Z3754,Z7159,(R Z303 u15 15)⟩,⟨Z1178,(R Z4664 u48 48),Z1178,Z1178⟩,⟨Z1955,(R Z5482 u114 114),Z1955,Z1955⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6238,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z548 4),Z4130,(R Z7408 u80 80),(R u4 Z548 4)⟩,⟨Z1340,(R Z5128 u106 106),Z1340,Z1340⟩,⟨Z2151,(R (R (R Z5711 u103 103) u106 106) u114 114),Z2151,Z2151⟩,⟨(R u57 Z3014 57),Z6438,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4298,Z7594,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5251 u48 48),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2318 u61 61),(R (R Z5796 u48 48) u114 114),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3353,Z6657,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,Z7017,(R u4 Z153 4)⟩,⟨Z1076,(R Z4574 u106 106),Z7824,Z1076⟩,⟨(R u4 Z1822 4),Z5396,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u52 Z2673 52),Z6070,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,Z7220,(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R Z4692 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1976,Z5503,Z1976,Z1976⟩,⟨(R u53 Z2822 53),(R Z6298 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4176,(R Z7448 u80 80),(R u68 Z592 68)⟩,⟨Z1375,(R Z5153 u106 106),Z1375,Z1375⟩,⟨Z2212,(R Z5731 u103 103),Z2212,Z2212⟩,⟨(R (R Z3075 u58 58) u64 64),Z6498,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z882,(R Z4343 u48 48),Z7648,Z882⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5271 u106 106) u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u62 Z2356 62),(R Z5818 u48 48),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3412,Z6736,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3473,Z6826,(R u1 Z12 1)⟩,⟨Z944,(R Z4491 u114 114),Z7694,Z944⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5298 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2439,(R Z5846 u48 48),Z2439,Z2439⟩⟩,⟨⟨Z175,Z3683,Z7087,Z175⟩,⟨Z1124,Z4618,Z1124,Z1124⟩,⟨(R u53 Z1883 53),(R Z5448 u114 114),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2731 53),Z6146,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3860,Z7272,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5058,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2056 u48 48),(R Z5673 u48 48),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2928 57),(R Z6329 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4219,(R Z7483 u80 80),(R u78 Z696 78)⟩,⟨Z1418,(R Z5179 u114 114),Z1418,Z1418⟩,⟨Z2245,(R Z5760 u106 106),Z2245,Z2245⟩,⟨(R (R Z3235 u61 61) u64 64),Z6553,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,Z6878,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z4526 u48 48) u103 103),Z7736,(R u4 Z976 4)⟩,⟨Z1729,(R Z5352 u103 103),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5962,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3727,Z7128,(R Z250 u14 14)⟩,⟨Z1155,Z4646,Z1155,Z1155⟩,⟨Z1937,(R Z5468 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6194,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z509,Z3885,Z7358,Z509⟩,⟨Z1325,(R Z5082 u114 114),Z1325,Z1325⟩,⟨(R u57 Z2095 57),(R Z5693 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),Z6382,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4252,Z7549,(R u79 Z750 79)⟩,⟨(R u96 Z1439 96),Z5205,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2292 u106 106),(R Z5779 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3317,Z6614,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,Z6976,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4558 u106 106),Z7776,Z1023⟩,⟨Z1789,(R (R Z5376 u106 106) u114 114),Z1789,Z1789⟩,⟨Z2658,Z6018,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z315 79),Z3775,Z7185,(R u79 Z315 79)⟩,⟨Z1182,(R Z4672 u48 48),Z1182,Z1182⟩,⟨Z1963,Z5487,Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z6253,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4152 u106 106),(R Z7423 u80 80),(R u4 Z557 4)⟩,⟨Z1347,Z5134,Z1347,Z1347⟩,⟨(R Z2160 u58 58),(R (R Z5716 u103 103) u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3028 121),Z6454,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4311,Z7609,(R u1 Z817 1)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5255,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2322,(R Z5801 u48 48),Z2322,Z2322⟩,⟨Z3372,Z6674,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3621,Z7024,(R u4 Z158 4)⟩,⟨Z1090,(R Z4580 u106 106),Z7843,Z1090⟩,⟨(R u4 Z1831 4),(R Z5400 u48 48),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u52 Z2679 52),Z6086,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z367 68),Z3806,Z7232,(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),Z4700,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1986,(R Z5654 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2845 117),(R Z6305 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u29 Z619 29),Z4185,(R Z7454 u80 80),(R u29 Z619 29)⟩,⟨Z1388,(R Z5159 u114 114),Z1388,Z1388⟩,⟨Z2219,(R (R Z5735 u48 48) u103 103),Z2219,Z2219⟩,⟨(R u128 Z3090 128),Z6512,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z892,Z4352,Z7655,Z892⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5278 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u78 Z2383 78),(R Z5823 u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3418,Z6758,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z6842,(R u1 Z16 1)⟩,⟨Z952,Z4502,Z7702,Z952⟩,⟨Z1680,Z5307,Z1680,Z1680⟩,⟨(R Z2448 u103 103),(R Z5853 u114 114),(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u1 Z182 1),Z3690,Z7107,(R u1 Z182 1)⟩,⟨Z1128,(R Z4624 u48 48),Z1128,Z1128⟩,⟨(R u117 Z1903 117),Z5453,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6158,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z436,Z3873,Z7280,Z436⟩,⟨Z1299,(R Z5066 u48 48),Z1299,Z1299⟩,⟨Z2071,Z5679,Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R Z6338 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4226 u48 48),Z7513,(R (R u78 Z700 78) u80 80)⟩,⟨Z1422,Z5184,Z1422,Z1422⟩,⟨(R Z2264 u48 48),(R Z5764 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u128 Z3247 128),Z6560,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,Z6911,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4535 u103 103),Z7744,(R u4 Z984 4)⟩,⟨Z1738,(R Z5356 u48 48),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5974,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3733,Z7134,(R u78 Z262 78)⟩,⟨Z1161,(R (R Z4652 u48 48) u114 114),Z1161,Z1161⟩,⟨Z1945,Z5473,Z1945,Z1945⟩,⟨(R u53 Z2754 53),Z6210,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z3934 u106 106),Z7380,(R Z518 u15 15)⟩,⟨Z1330,(R Z5091 u103 103),Z1330,Z1330⟩,⟨(R u121 Z2121 121),Z5698,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),Z6409,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4274 u106 106),Z7561,(R (R u79 Z754 79) u80 80)⟩,⟨(R u29 Z1453 29),Z5214,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2296,(R Z5785 u106 106),Z2296,Z2296⟩,⟨Z3325,Z6630,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z6988,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R (R Z4564 u48 48) u106 106),Z7784,(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1799,(R Z5383 u48 48),Z1799,Z1799⟩,⟨(R Z2662 u116 116),(R Z6042 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3782,(R Z7196 u80 80),(R u4 Z335 4)⟩,⟨Z1198,(R Z4679 u114 114),Z1198,Z1198⟩,⟨Z1967,(R Z5491 u48 48),Z1967,Z1967⟩,⟨(R u53 Z2808 53),Z6266,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4162 u48 48),(R Z7427 u80 80),(R u4 Z564 4)⟩,⟨Z1359,(R Z5140 u103 103),Z1359,Z1359⟩,⟨Z2190,(R Z5721 u103 103),Z2190,Z2190⟩,⟨(R u121 Z3038 121),Z6470,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4328 u103 103),Z7624,(R u65 Z845 65)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5260 u103 103),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2342,(R Z5806 u114 114),Z2342,Z2342⟩,⟨Z3378,Z6690,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,Z7042,(R u68 Z163 68)⟩,⟨Z1100,(R Z4588 u106 106),Z1100,Z1100⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5405 u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2684 52),(R Z6110 u80 80),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R Z384 u80 80),Z3826,Z7241,(R Z384 u80 80)⟩,⟨Z1231,Z4708,Z1231,Z1231⟩,⟨Z1999,(R Z5658 u103 103),Z1999,Z1999⟩,⟨(R u52 Z2878 52),(R Z6310 u80 80),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4194,(R Z7458 u80 80),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1392,(R Z5165 u48 48),Z1392,Z1392⟩,⟨Z2224,(R (R Z5740 u103 103) u114 114),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6518,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4358,Z7663,(R Z913 u114 114)⟩,⟨Z1597,Z5284,Z1597,Z1597⟩,⟨Z2412,Z5828,Z2412,Z2412⟩,⟨Z3425,(R Z6781 u80 80),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z6852,(R u65 Z22 65)⟩,⟨Z961,Z4510,Z7714,Z961⟩,⟨(R u65 Z1698 65),(R Z5316 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2488 128),(R Z5859 u114 114),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3707,Z7114,(R u65 Z207 65)⟩,⟨Z1135,(R Z4628 u114 114),Z1135,Z1135⟩,⟨(R u117 Z1917 117),(R (R Z5457 u48 48) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z6174 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3877,(R Z7301 u80 80),(R Z461 u14 14)⟩,⟨(R Z1310 u58 58),Z5072,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2079 u103 103),Z5683,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2936 121),Z6358,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4234,Z7525,(R u79 Z742 79)⟩,⟨(R u96 Z1426 96),Z5191,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2273,(R (R Z5769 u48 48) u106 106),Z2273,Z2273⟩,⟨(R u128 Z3298 128),Z6578,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3548,(R Z6940 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4540 u103 103),Z7754,(R u52 (R u4 Z990 4) 52)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5362,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2585 u58 58),Z5989,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u78 Z274 78),Z3739,Z7142,(R u78 Z274 78)⟩,⟨Z1172,(R Z4660 u48 48),Z1172,Z1172⟩,⟨Z1949,Z5477,Z1949,Z1949⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6220,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u79 Z532 79),Z4123,Z7392,(R u79 Z532 79)⟩,⟨Z1336,(R Z5095 u48 48),Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z5704,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z6422,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4285 u48 48),Z7578,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u29 Z1464 29),Z5219,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2308,Z5791,Z2308,Z2308⟩,⟨Z3337,Z6642,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,Z7003,(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),(R (R Z4568 u106 106) u114 114),Z7797,(R u117 Z1059 117)⟩,⟨Z1815,(R Z5390 u48 48),Z1815,Z1815⟩,⟨(R u52 Z2668 52),Z6058,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u4 Z345 4),Z3789,Z7204,(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R Z4684 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1972,(R Z5496 u114 114),Z1972,Z1972⟩,⟨(R u53 Z2818 53),Z6277,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4170,(R Z7438 u80 80),(R u68 Z580 68)⟩,⟨Z1365,(R Z5147 u103 103),Z1365,Z1365⟩,⟨Z2198,(R (R Z5726 u103 103) u114 114),Z2198,Z2198⟩,⟨Z3052,Z6482,Z3052,Z3052⟩⟩,⟨⟨Z864,Z4338,Z7637,Z864⟩,⟨(R u29 Z1564 29),(R Z5267 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2347,Z5811,Z2347,Z2347⟩,⟨Z3385,Z6721,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,(R Z7070 u80 80),(R u68 Z167 68)⟩,⟨Z1115,(R Z4596 u48 48),Z1115,Z1115⟩,⟨(R u68 Z1853 68),Z5411,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2692 52),Z6122,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u1 Z395 1),Z3831,Z7248,(R u1 Z395 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z4718,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2030,(R Z5663 u106 106),Z2030,Z2030⟩,⟨Z2901,(R Z6317 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z640 79),Z4207,(R Z7465 u80 80),(R u79 Z640 79)⟩,⟨Z1397,Z5169,Z1397,Z1397⟩,⟨Z2236,(R Z5747 u103 103),Z2236,Z2236⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z6537,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z917,Z4367,Z7670,Z917⟩,⟨(R u96 Z1634 96),Z5288,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5834,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3432,(R Z6790 u80 80),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z6821,(R u1 Z9 1)⟩,⟨Z941,Z4480,Z7688,Z941⟩,⟨(R u96 Z1643 96),(R Z5294 u48 48),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2431 79),(R (R Z5842 u48 48) u114 114),(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u68 Z172 68),Z3675,(R Z7078 u80 80),(R u68 Z172 68)⟩,⟨Z1121,Z4606,Z1121,Z1121⟩,⟨Z1871,Z5445,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6134,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3841,Z7265,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z4727,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2052 u48 48),(R Z5669 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2922 57),(R Z6325 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4216 u106 106),(R Z7476 u80 80),(R u78 Z687 78)⟩,⟨Z1410,(R Z5175 u48 48),Z1410,Z1410⟩,⟨Z2241,(R Z5756 u106 106),Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),Z6546,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z6870,(R u65 Z29 65)⟩,⟨Z969,(R Z4520 u103 103),Z7724,Z969⟩,⟨Z1720,Z5322,Z1720,Z1720⟩,⟨(R Z2502 u80 80),Z5914,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨Z225,Z3719,Z7123,Z225⟩,⟨Z1151,Z4638,Z1151,Z1151⟩,⟨Z1931,(R Z5465 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z6188,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3882,Z7340,(R u78 Z478 78)⟩,⟨Z1319,Z5079,Z1319,Z1319⟩,⟨(R u57 Z2086 57),(R Z5689 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z6374,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4244,Z7542,(R u79 Z747 79)⟩,⟨(R u96 Z1432 96),Z5200,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2289 u106 106),(R (R Z5775 u106 106) u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6602,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,Z6967,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4552 u103 103),Z7763,(R u68 Z1010 68)⟩,⟨Z1782,(R Z5372 u103 103),Z1782,Z1782⟩,⟨(R u52 Z2622 52),Z6006,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨Z304,Z3756,Z7164,Z304⟩,⟨Z1179,(R Z4669 u48 48),Z1179,Z1179⟩,⟨Z1957,Z5483,Z1957,Z1957⟩,⟨(R u53 Z2763 53),Z6242,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4132,(R Z7416 u80 80),(R u4 Z551 4)⟩,⟨Z1341,Z5130,Z1341,Z1341⟩,⟨Z2154,(R (R Z5712 u103 103) u106 106),Z2154,Z2154⟩,⟨(R u57 Z3015 57),Z6440,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4302,Z7599,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5252 u114 114),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2319 u61 61),(R Z5797 u48 48),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3355,Z6658,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3606,Z7018,(R u4 Z154 4)⟩,⟨Z1082,(R Z4575 u106 106),Z7827,Z1082⟩,⟨(R u4 Z1825 4),(R (R Z5397 u48 48) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u52 Z2674 52),Z6074,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u4 Z353 4),Z3800,Z7221,(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z4695,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1982,Z5505,Z1982,Z1982⟩,⟨(R u117 Z2833 117),(R Z6301 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z595 u80 80),Z4178,(R Z7449 u80 80),(R Z595 u80 80)⟩,⟨Z1377,(R Z5154 u106 106),Z1377,Z1377⟩,⟨Z2213,(R (R (R Z5732 u48 48) u103 103) u114 114),Z2213,Z2213⟩,⟨(R u128 Z3084 128),Z6502,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z885,(R Z4344 u48 48),Z7649,Z885⟩,⟨(R u96 Z1584 96),(R Z5273 u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2365 62),(R Z5819 u48 48),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z6745,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,Z6835,(R u1 Z13 1)⟩,⟨Z947,Z4496,Z7699,Z947⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5300 u114 114),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u79 Z2440 79),(R Z5847 u48 48),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3684,Z7091,(R u1 Z176 1)⟩,⟨Z1125,Z4619,Z1125,Z1125⟩,⟨(R u53 Z1885 53),Z5449,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6148,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,Z7274,(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),Z5061,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z6330 u80 80),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z697 78),Z4220,Z7498,(R u78 Z697 78)⟩,⟨(R Z1419 u32 32),(R Z5180 u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2252,(R (R Z5761 u48 48) u106 106),Z2252,Z2252⟩,⟨(R Z3237 u61 61),Z6554,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,Z6889,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4528 u48 48) u103 103),Z7737,(R u4 Z978 4)⟩,⟨Z1734,(R Z5353 u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5966,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z251,Z3729,Z7129,Z251⟩,⟨Z1156,Z4647,Z1156,Z1156⟩,⟨Z1938,(R Z5469 u106 106),Z1938,Z1938⟩,⟨(R u117 Z2751 117),Z6198,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3886,Z7365,(R Z514 u15 15)⟩,⟨Z1326,Z5084,Z1326,Z1326⟩,⟨(R u57 Z2097 57),(R Z5694 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2976 121),Z6386,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4254,Z7553,(R u79 Z751 79)⟩,⟨Z1444,Z5207,Z1444,Z1444⟩,⟨Z2293,(R Z5780 u106 106),Z2293,Z2293⟩,⟨Z3319,Z6616,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,Z6978,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4560 u106 106),Z7778,(R u53 Z1027 53)⟩,⟨Z1790,(R Z5378 u106 106),Z1790,Z1790⟩,⟨Z2659,Z6030,Z2659,Z2659⟩⟩,⟨⟨(R u79 Z321 79),Z3776,(R Z7188 u80 80),(R u79 Z321 79)⟩,⟨Z1183,(R Z4674 u114 114),Z1183,Z1183⟩,⟨Z1964,(R (R Z5488 u48 48) u114 114),Z1964,Z1964⟩,⟨(R (R Z2805 u114 114) u126 126),Z6254,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨(R u4 Z560 4),Z4154,(R Z7424 u80 80),(R u4 Z560 4)⟩,⟨Z1348,Z5135,Z1348,Z1348⟩,⟨(R Z2161 u58 58),(R (R Z5718 u48 48) u103 103),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3029 121),Z6458,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z833,Z4322,Z7615,Z833⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5257,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2323,(R Z5802 u114 114),Z2323,Z2323⟩,⟨Z3373,Z6678,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,Z7031,(R u68 Z160 68)⟩,⟨Z1092,(R Z4585 u106 106),Z1092,Z1092⟩,⟨(R u4 Z1833 4),(R Z5402 u48 48),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2680 52),Z6090,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u68 Z372 68),Z3808,Z7234,(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),Z4705,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1988,(R Z5655 u103 103),Z1988,Z1988⟩,⟨(R u117 Z2847 117),(R Z6306 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4186,(R Z7455 u80 80),(R (R Z621 u14 14) u15 15)⟩,⟨Z1389,Z5161,Z1389,Z1389⟩,⟨Z2220,(R (R Z5737 u48 48) u103 103),Z2220,Z2220⟩,⟨(R u128 Z3091 128),Z6513,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z895,Z4354,Z7656,Z895⟩,⟨(R u96 Z1588 96),(R Z5279 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2389 78),(R Z5824 u114 114),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3420,Z6760,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6844,(R u1 Z18 1)⟩,⟨Z954,Z4503,Z7707,Z954⟩,⟨(R u65 Z1689 65),Z5309,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2483 128),(R Z5854 u114 114),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3691,Z7109,(R u1 Z186 1)⟩,⟨Z1129,(R Z4625 u114 114),Z1129,Z1129⟩,⟨(R u117 Z1905 117),(R (R Z5454 u103 103) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z6160,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z440,Z3874,Z7284,Z440⟩,⟨Z1300,(R Z5067 u114 114),Z1300,Z1300⟩,⟨Z2072,(R Z5680 u48 48),Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z6340 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4227 u48 48),Z7516,(R (R u78 Z701 78) u80 80)⟩,⟨Z1423,Z5186,Z1423,Z1423⟩,⟨Z2266,(R Z5765 u106 106),Z2266,Z2266⟩,⟨Z3263,Z6570,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3545,Z6914,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4536 u103 103),Z7745,(R u52 (R u4 Z986 4) 52)⟩,⟨Z1739,Z5358,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3735,Z7139,(R u78 Z263 78)⟩,⟨Z1162,(R Z4655 u48 48),Z1162,Z1162⟩,⟨Z1946,(R Z5474 u48 48),Z1946,Z1946⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6212,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u79 Z525 79),Z3954,Z7384,(R u79 Z525 79)⟩,⟨Z1331,(R Z5092 u106 106),Z1331,Z1331⟩,⟨(R u121 Z2123 121),Z5699,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z6410,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4278,Z7567,(R (R u79 Z755 79) u80 80)⟩,⟨(R u29 Z1455 29),(R Z5215 u48 48),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2299,(R Z5787 u106 106),Z2299,Z2299⟩,⟨Z3327,Z6634,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3586,Z6992,(R u4 Z143 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z4565 u106 106) u114 114),Z7787,(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1805,Z5386,Z1805,Z1805⟩,⟨(R Z2663 u116 116),Z6046,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3783,(R Z7197 u80 80),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z4680 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1968,(R Z5493 u48 48),Z1968,Z1968⟩,⟨(R u53 Z2809 53),Z6270,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4164 u48 48),(R Z7428 u80 80),(R u4 Z566 4)⟩,⟨Z1362,(R (R Z5141 u48 48) u103 103),Z1362,Z1362⟩,⟨Z2194,(R Z5722 u103 103),Z2194,Z2194⟩,⟨(R u121 Z3039 121),Z6473,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4330 u106 106),Z7627,(R u65 Z849 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5261 u48 48) u103 103),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2344,Z5807,Z2344,Z2344⟩,⟨Z3380,Z6692,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,Z7048,(R u68 Z164 68)⟩,⟨Z1101,Z4590,Z1101,Z1101⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5407 u114 114),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2689 52),(R Z6112 u80 80),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z387,Z3827,Z7242,Z387⟩,⟨Z1235,Z4710,Z1235,Z1235⟩,⟨Z2000,(R Z5659 u103 103),Z2000,Z2000⟩,⟨(R Z2883 u64 64),(R Z6313 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4195,(R Z7462 u80 80),(R u78 Z632 78)⟩,⟨Z1393,(R Z5166 u114 114),Z1393,Z1393⟩,⟨Z2225,(R (R Z5742 u103 103) u114 114),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6520,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),Z4359,Z7664,(R Z914 u114 114)⟩,⟨(R u79 Z1598 79),(R Z5285 u48 48),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2413,Z5829,Z2413,Z2413⟩,⟨Z3427,(R Z6782 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z6853,(R u65 Z23 65)⟩,⟨Z964,Z4511,Z7715,Z964⟩,⟨(R u65 Z1700 65),(R Z5317 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R Z5861 u114 114),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z208 65),Z3710,Z7115,(R u65 Z208 65)⟩,⟨Z1136,Z4630,Z1136,Z1136⟩,⟨Z1924,(R (R Z5458 u103 103) u114 114),Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z6176 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3878,(R Z7304 u80 80),(R Z462 u14 14)⟩,⟨(R Z1311 u58 58),Z5073,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2080 u103 103),Z5684,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2937 121),Z6361,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4236,Z7527,(R u79 Z743 79)⟩,⟨(R u96 Z1427 96),Z5196,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2274,(R (R Z5770 u48 48) u106 106),Z2274,Z2274⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6580,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,(R Z6942 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4542 u103 103),Z7755,(R u68 Z999 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5366 u48 48) u103 103),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2613,Z5990,Z2613,Z2613⟩⟩,⟨⟨Z277,Z3741,Z7149,Z277⟩,⟨Z1174,(R Z4661 u48 48),Z1174,Z1174⟩,⟨Z1950,Z5478,Z1950,Z1950⟩,⟨(R u53 Z2759 53),Z6222,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z538 79),Z4124,(R Z7399 u80 80),(R u79 Z538 79)⟩,⟨Z1337,(R Z5096 u114 114),Z1337,Z1337⟩,⟨Z2140,Z5706,Z2140,Z2140⟩,⟨(R u57 Z3011 57),Z6426,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4286 u48 48),Z7582,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5221,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2310,Z5792,Z2310,Z2310⟩,⟨Z3341,Z6644,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,Z7005,(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R Z4570 u106 106),Z7805,(R u117 Z1062 117)⟩,⟨(R Z1816 u103 103),Z5392,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u52 Z2669 52),Z6061,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u4 Z346 4),Z3791,Z7209,(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R Z4689 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1973,(R Z5498 u114 114),Z1973,Z1973⟩,⟨(R u53 Z2819 53),Z6278,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4171,(R Z7440 u80 80),(R u68 Z581 68)⟩,⟨Z1367,(R (R Z5150 u48 48) u106 106),Z1367,Z1367⟩,⟨Z2206,(R Z5727 u103 103),Z2206,Z2206⟩,⟨(R u52 Z3060 52),Z6484,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z873,Z4340,Z7639,Z873⟩,⟨(R u29 Z1566 29),(R Z5268 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2348,Z5813,Z2348,Z2348⟩,⟨Z3386,Z6725,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,(R Z7071 u80 80),(R u68 Z168 68)⟩,⟨Z1116,(R Z4598 u114 114),Z1116,Z1116⟩,⟨(R u68 Z1857 68),Z5412,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6124,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3833,Z7253,(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),Z4719,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2033,(R (R Z5665 u48 48) u106 106),Z2033,Z2033⟩,⟨(R u128 Z2905 128),(R Z6318 u80 80),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4210 u103 103),(R Z7468 u80 80),(R u78 Z683 78)⟩,⟨Z1398,Z5171,Z1398,Z1398⟩,⟨Z2237,(R Z5749 u103 103),Z2237,Z2237⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6538,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z922,Z4368,Z7674,Z922⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5289,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2424 u15 15) u48 48),Z5836,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3441,Z6800,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z6823,(R u1 Z10 1)⟩,⟨Z942,Z4484,Z7692,Z942⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5295 u48 48),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u79 Z2434 79),(R Z5843 u48 48),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u68 Z173 68),Z3677,(R Z7079 u80 80),(R u68 Z173 68)⟩,⟨Z1122,Z4610,Z1122,Z1122⟩,⟨(R u53 Z1874 53),Z5446,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6138,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,Z7268,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z4728,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,(R Z5671 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2926 57),(R Z6326 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4217,(R Z7479 u80 80),(R u78 Z688 78)⟩,⟨(R Z1415 u32 32),(R Z5177 u48 48),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2242,(R Z5757 u106 106),Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),Z6549,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z6871,(R u65 Z30 65)⟩,⟨Z970,(R Z4522 u103 103),Z7727,Z970⟩,⟨Z1723,Z5324,Z1723,Z1723⟩,⟨Z2507,Z5954,Z2507,Z2507⟩⟩,⟨⟨Z228,Z3725,Z7124,Z228⟩,⟨Z1152,Z4640,Z1152,Z1152⟩,⟨Z1933,(R (R Z5466 u48 48) u106 106),Z1933,Z1933⟩,⟨(R u117 Z2748 117),Z6190,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3883,Z7350,(R Z490 u106 106)⟩,⟨Z1320,Z5080,Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R Z5690 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z6378,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4250,Z7543,(R u79 Z748 79)⟩,⟨(R u96 Z1433 96),(R Z5201 u48 48),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2290 u106 106),(R (R Z5776 u106 106) u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6606,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3570,Z6968,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4554 u106 106),Z7770,(R u68 Z1013 68)⟩,⟨Z1787,(R Z5374 u106 106),Z1787,Z1787⟩,⟨(R u52 Z2623 52),Z6010,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z306 u15 15),Z3757,Z7167,(R Z306 u15 15)⟩,⟨Z1180,(R Z4670 u48 48),Z1180,Z1180⟩,⟨Z1961,Z5484,Z1961,Z1961⟩,⟨(R u117 Z2782 117),Z6246,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4146 u103 103),(R Z7417 u80 80),(R u4 Z554 4)⟩,⟨Z1342,(R Z5131 u48 48),Z1342,Z1342⟩,⟨(R Z2157 u58 58),(R (R Z5713 u103 103) u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3026 121),Z6450,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z811,Z4309,Z7601,Z811⟩,⟨Z1500,Z5253,Z1500,Z1500⟩,⟨(R Z2320 u61 61),(R Z5798 u48 48),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3357,Z6660,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7019,(R u4 Z155 4)⟩,⟨Z1087,(R Z4576 u106 106),Z7833,Z1087⟩,⟨(R u4 Z1827 4),(R Z5398 u48 48),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u52 Z2677 52),Z6078,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,Z7224,(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),Z4696,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1984,Z5507,Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R Z6302 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,Z4179,(R Z7450 u80 80),Z599⟩,⟨Z1381,(R Z5156 u106 106),Z1381,Z1381⟩,⟨Z2216,(R (R Z5733 u48 48) u103 103),Z2216,Z2216⟩,⟨(R u128 Z3085 128),Z6506,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z887,(R Z4346 u114 114),Z7653,Z887⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5276 u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2376,(R Z5820 u48 48),Z2376,Z2376⟩,⟨Z3415,(R Z6749 u80 80),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3477,Z6836,(R u1 Z14 1)⟩,⟨Z948,Z4498,Z7700,Z948⟩,⟨Z1659,(R Z5302 u114 114),Z1659,Z1659⟩,⟨(R u79 Z2443 79),(R Z5849 u48 48),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u1 Z180 1),Z3686,Z7092,(R u1 Z180 1)⟩,⟨Z1126,Z4620,Z1126,Z1126⟩,⟨(R u53 Z1887 53),Z5450,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2735 53),Z6150,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,Z7275,(R u65 Z427 65)⟩,⟨Z1288,(R Z5062 u103 103),Z1288,Z1288⟩,⟨Z2068,Z5676,Z2068,Z2068⟩,⟨(R u121 Z2930 121),(R Z6333 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4222,Z7501,(R u78 Z698 78)⟩,⟨(R Z1420 u32 32),(R Z5182 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2256,(R (R Z5762 u106 106) u114 114),Z2256,Z2256⟩,⟨(R u128 Z3242 128),Z6557,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,Z6904,(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z4530 u103 103) u114 114),Z7738,(R u52 (R u4 Z980 4) 52)⟩,⟨Z1735,Z5354,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5969 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z253 u14 14),Z3730,Z7132,(R Z253 u14 14)⟩,⟨Z1158,Z4648,Z1158,Z1158⟩,⟨Z1939,(R Z5470 u106 106),Z1939,Z1939⟩,⟨(R u117 Z2752 117),Z6202,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3907,Z7367,(R Z515 u15 15)⟩,⟨Z1328,Z5087,Z1328,Z1328⟩,⟨(R u57 Z2100 57),(R Z5695 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),Z6402,(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4266,Z7557,(R (R u79 Z752 79) u80 80)⟩,⟨(R u29 Z1448 29),(R Z5211 u103 103),(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨(R Z2294 u106 106),(R Z5782 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3321,Z6618,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,Z6985,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R Z4562 u48 48) u106 106),Z7779,(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1791,(R Z5379 u106 106),Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6034,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z330 u103 103),Z3778,(R Z7190 u80 80),(R Z330 u103 103)⟩,⟨Z1186,(R Z4676 u114 114),Z1186,Z1186⟩,⟨Z1965,(R Z5489 u48 48),Z1965,Z1965⟩,⟨Z2806,Z6258,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z4158,(R Z7425 u80 80),(R u4 Z561 4)⟩,⟨Z1349,Z5137,Z1349,Z1349⟩,⟨(R Z2162 u58 58),(R (R Z5719 u103 103) u114 114),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3036 121),Z6462,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4326 u103 103),Z7619,(R u65 Z840 65)⟩,⟨(R u62 Z1518 62),(R (R Z5258 u103 103) u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2325,(R Z5803 u114 114),Z2325,Z2325⟩,⟨Z3375,Z6680,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R Z7038 u80 80),(R u68 Z161 68)⟩,⟨Z1093,(R Z4586 u106 106),Z1093,Z1093⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5403 u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2681 52),Z6106,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,Z7235,(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),Z4706,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1990,(R (R Z5656 u48 48) u103 103),Z1990,Z1990⟩,⟨Z2859,(R Z6308 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4187,(R Z7456 u80 80),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1390,Z5162,Z1390,Z1390⟩,⟨Z2221,(R (R Z5738 u103 103) u114 114),Z2221,Z2221⟩,⟨(R u128 Z3097 128),Z6514,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z901,Z4355,Z7657,Z901⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5281,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5825 u114 114),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3422,Z6761,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6845,(R u65 Z20 65)⟩,⟨Z956,Z4504,Z7708,Z956⟩,⟨(R u65 Z1692 65),Z5311,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,(R Z5856 u114 114),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z202 65),Z3692,Z7111,(R u65 Z202 65)⟩,⟨Z1130,(R Z4626 u114 114),Z1130,Z1130⟩,⟨(R u117 Z1907 117),(R Z5455 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z6170,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z450,Z3875,Z7287,Z450⟩,⟨Z1302,Z5069,Z1302,Z1302⟩,⟨(R Z2077 u103 103),(R Z5681 u114 114),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2934 121),Z6350,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4228 u48 48),Z7518,(R (R u78 Z702 78) u80 80)⟩,⟨Z1424,Z5187,Z1424,Z1424⟩,⟨(R Z2267 u48 48),(R Z5767 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u128 Z3295 128),Z6574,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,(R Z6934 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4538 u103 103),Z7750,(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),Z5359,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2573 52),Z5982,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u78 Z268 78),Z3737,Z7140,(R u78 Z268 78)⟩,⟨Z1163,(R Z4656 u48 48),Z1163,Z1163⟩,⟨Z1947,(R Z5475 u114 114),Z1947,Z1947⟩,⟨(R u53 Z2756 53),Z6214,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3971,Z7388,(R u79 Z526 79)⟩,⟨Z1334,Z5093,Z1334,Z1334⟩,⟨(R u121 Z2125 121),Z5701,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z6414,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4282,Z7574,(R (R u79 Z756 79) u80 80)⟩,⟨(R u29 Z1458 29),(R Z5216 u114 114),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2302,(R Z5789 u48 48),Z2302,Z2302⟩,⟨Z3331,Z6638,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3587,Z6997,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R (R Z4566 u106 106) u114 114),Z7788,(R u117 Z1053 117)⟩,⟨(R Z1813 u103 103),Z5387,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,Z6050,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R Z7198 u80 80),(R u4 Z340 4)⟩,⟨Z1205,(R Z4682 u114 114),Z1205,Z1205⟩,⟨Z1969,(R Z5494 u114 114),Z1969,Z1969⟩,⟨(R u53 Z2810 53),Z6273,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z569,(R Z4166 u114 114),(R Z7430 u80 80),Z569⟩,⟨Z1363,(R (R Z5142 u103 103) u114 114),Z1363,Z1363⟩,⟨Z2195,(R Z5724 u103 103),Z2195,Z2195⟩,⟨(R u121 Z3040 121),Z6474,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4332 u106 106),Z7633,(R u65 Z851 65)⟩,⟨(R u78 Z1543 78),(R (R Z5262 u103 103) u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2345,Z5808,Z2345,Z2345⟩,⟨Z3382,(R Z6716 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,Z7050,(R u68 Z165 68)⟩,⟨Z1113,Z4592,Z1113,Z1113⟩,⟨(R u68 Z1848 68),Z5408,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2690 52),Z6114,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3829,Z7244,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z4712,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2001,(R Z5660 u103 103),Z2001,Z2001⟩,⟨(R u128 Z2894 128),(R Z6314 u80 80),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4196,(R Z7463 u80 80),(R u78 Z634 78)⟩,⟨Z1394,Z5167,Z1394,Z1394⟩,⟨Z2230,(R Z5744 u103 103),Z2230,Z2230⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z6533,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z915 u114 114),Z4365,Z7667,(R Z915 u114 114)⟩,⟨(R u79 Z1599 79),(R Z5286 u114 114),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2415,Z5831,Z2415,Z2415⟩,⟨Z3428,(R Z6787 u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z6857,(R u65 Z24 65)⟩,⟨Z966,(R (R Z4514 u103 103) u106 106),Z7719,Z966⟩,⟨Z1706,Z5318,Z1706,Z1706⟩,⟨(R u128 Z2492 128),Z5865,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3712,Z7119,(R u65 Z212 65)⟩,⟨Z1137,Z4632,Z1137,Z1137⟩,⟨Z1926,(R Z5460 u103 103),Z1926,Z1926⟩,⟨(R u117 Z2743 117),Z6178,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z464,Z3879,Z7317,Z464⟩,⟨(R Z1313 u58 58),Z5076,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2081 u103 103),Z5686,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2938 121),Z6362,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4238,Z7533,(R u79 Z744 79)⟩,⟨Z1429,(R Z5197 u103 103),Z1429,Z1429⟩,⟨Z2275,(R (R Z5771 u48 48) u106 106),Z2275,Z2275⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6581,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3551,(R Z6943 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4544 u103 103),Z7756,(R u68 Z1002 68)⟩,⟨Z1765,(R Z5368 u103 103),Z1765,Z1765⟩,⟨(R u52 Z2618 52),Z5994,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨Z281,Z3750,Z7154,Z281⟩,⟨Z1176,(R Z4662 u48 48),Z1176,Z1176⟩,⟨Z1951,Z5480,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6224,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,Z4125,(R Z7405 u80 80),Z543⟩,⟨Z1338,Z5098,Z1338,Z1338⟩,⟨Z2147,(R (R Z5708 u103 103) u106 106),Z2147,Z2147⟩,⟨(R u57 Z3012 57),Z6430,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4291 u114 114),Z7588,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5249,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2313,Z5793,Z2313,Z2313⟩,⟨Z3351,Z6653,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3594,Z7006,(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R Z4572 u106 106),Z7812,(R u117 Z1065 117)⟩,⟨(R Z1817 u103 103),Z5393,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2671 52),Z6062,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,Z7212,(R u4 Z347 4)⟩,⟨(R u96 Z1210 96),(R Z4690 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1974,Z5500,Z1974,Z1974⟩,⟨(R u53 Z2820 53),Z6284,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4174,(R Z7441 u80 80),(R u68 Z586 68)⟩,⟨Z1370,(R (R Z5151 u106 106) u114 114),Z1370,Z1370⟩,⟨Z2207,(R Z5728 u103 103),Z2207,Z2207⟩,⟨(R u52 Z3061 52),Z6493,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨Z875,(R Z4341 u48 48),Z7640,Z875⟩,⟨(R u29 Z1568 29),(R Z5269 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2353,Z5815,Z2353,Z2353⟩,⟨Z3388,(R Z6733 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,(R Z7074 u80 80),(R u68 Z169 68)⟩,⟨Z1117,(R Z4600 u114 114),Z1117,Z1117⟩,⟨(R u68 Z1859 68),Z5414,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z6126,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,Z7254,(R u1 Z398 1)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z4720,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2034,(R (R Z5666 u106 106) u114 114),Z2034,Z2034⟩,⟨(R Z2908 u116 116),(R Z6321 u80 80),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4211 u103 103),(R Z7470 u80 80),(R u78 Z684 78)⟩,⟨Z1403,(R (R Z5172 u48 48) u114 114),Z1403,Z1403⟩,⟨Z2238,(R Z5751 u103 103),Z2238,Z2238⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z6541,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨Z935,(R Z4469 u103 103),Z7678,Z935⟩,⟨(R u96 Z1637 96),Z5291,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z5838 u48 48) u114 114),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3445,Z6811,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39153 ok39153)
