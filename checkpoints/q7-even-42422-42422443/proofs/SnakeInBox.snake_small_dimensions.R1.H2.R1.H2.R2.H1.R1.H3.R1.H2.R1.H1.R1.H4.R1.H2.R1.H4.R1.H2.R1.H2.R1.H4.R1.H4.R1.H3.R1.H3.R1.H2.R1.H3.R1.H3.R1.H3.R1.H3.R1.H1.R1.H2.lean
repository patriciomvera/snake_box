import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s10890 : Store4 := (node (node (node (node (node (lf 1597579) (lf 57731139018789) (lf 6711525428) (lf 1597579)) (node (lf 14698373275) (lf 1693419988264484920) (lf 117655797940308) (lf 14698373275)) (node (lf 62125695672361) (lf 3514795) (lf 999917874599100438) (lf 62125695672361)) (node (lf 15638143177) (lf 94566456344620) (lf 15638143177) (lf 15638143177))) (node (node (lf 1646737) (lf 62129454227497) (lf 8053850164) (lf 1646737)) (node (lf 1288063580436119566) (lf 3260681) (lf 8456634452) (lf 1288063580436119566)) (node (lf 1556646) (lf 3424627) (lf 855774093315112996) (lf 1556646)) (node (lf 62128917192721) (lf 94566053838892) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 5435957261) (lf 15973564586) (lf 102261292957754) (lf 5435957261)) (node (lf 7046832169) (lf 3457327) (lf 126450683117664) (lf 7046832169)) (node (lf 12550750362) (lf 3473791) (lf 122058542121022) (lf 12550750362)) (node (lf 122610110881991) (lf 95665967759406) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 10182981059645284720644) (lf 13577312605488510795824) (lf 1035930176393625658) (lf 10182981059645284720644)) (node (lf 33538393350157) (lf 3342661) (lf 999887087601975308) (lf 33538393350157)) (node (lf 1613893) (lf 783720899873718316) (lf 1613893) (lf 1613893)) (node (lf 14899962058) (lf 981880384332185646) (lf 14899962058) (lf 14899962058)))) (node (node (node (lf 172037) (lf 1892455) (lf 6443139124) (lf 172037)) (node (lf 10738679956) (lf 1007707) (lf 119854821228628) (lf 10738679956)) (node (lf 797232803100295312) (lf 3457381) (lf 999917874867535898) (lf 797232803100295312)) (node (lf 6107521091) (lf 94564711563308) (lf 6107521091) (lf 6107521091))) (node (node (lf 1812045835) (lf 15638249640) (lf 8053882932) (lf 1812045835)) (node (lf 1319057) (lf 3260685) (lf 119854821277786) (lf 1319057)) (node (lf 66524279119897) (lf 3375481) (lf 999903581887250468) (lf 66524279119897)) (node (lf 6107603027) (lf 94566053871660) (lf 6107603027) (lf 6107603027))) (node (node (lf 11879456911) (lf 7584211047) (lf 102263037788218) (lf 11879456911)) (node (lf 15637749925) (lf 3473717) (lf 126451354222688) (lf 15637749925)) (node (lf 69823216705583) (lf 6442876935) (lf 999917878491414608) (lf 69823216705583)) (node (lf 53332287348821) (lf 837765195719196718) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 963853893275631750) (lf 811091) (lf 102263038017594) (lf 963853893275631750)) (node (lf 96768634470564) (lf 3375445) (lf 675618015605342222) (lf 96768634470564)) (node (lf 4899528773) (lf 94563637559340) (lf 4899528773) (lf 4899528773)) (node (lf 14967062742) (lf 95665565466670) (lf 14967062742) (lf 14967062742)))) (node (node (node (lf 1351813) (lf 127558852591782) (lf 8456405044) (lf 1351813)) (node (lf 2214813719) (lf 1720444884832141374) (lf 8053850196) (lf 2214813719)) (node (lf 31339638579237) (lf 3457387) (lf 122056528560160) (lf 31339638579237)) (node (lf 14027415693) (lf 963864886311043116) (lf 14027415693) (lf 14027415693))) (node (node (lf 1155085) (lf 909387) (lf 8053981236) (lf 1155085)) (node (lf 55528894341157) (lf 3326229) (lf 119854821310554) (lf 55528894341157)) (node (lf 33539064487963) (lf 3473785) (lf 999917876343930928) (lf 33539064487963)) (node (lf 51133264076821) (lf 94566053969964) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 1812111379) (lf 8523735143) (lf 1035930175722487866) (lf 1812111379)) (node (lf 3959808043) (lf 3359035) (lf 126452293746788) (lf 3959808043)) (node (lf 12819325103) (lf 102262098051079) (lf 127558247841884) (lf 12819325103)) (node (lf 14564376776) (lf 981880382318870574) (lf 14564376776) (lf 14564376776))) (node (node (lf 5972959257) (lf 8523817079) (lf 119854821228622) (lf 5972959257)) (node (lf 91277957943850287122169894) (lf 3440987) (lf 855765297222058004) (lf 91277957943850287122169894)) (node (lf 7047094345) (lf 94566456131628) (lf 7047094345) (lf 7047094345)) (node (lf 53332555800609) (lf 95665565597742) (lf 53332555800609) (lf 53332555800609)))) (node (node (node (lf 1237127) (lf 66527500755045) (lf 119854821228596) (lf 1237127)) (node (lf 4228128791) (lf 3514795) (lf 8053882964) (lf 4228128791)) (node (lf 31339638464533) (lf 3441009) (lf 999913477223612448) (lf 31339638464533)) (node (lf 13557596300) (lf 981879284820557868) (lf 13557596300) (lf 13557596300))) (node (node (lf 1417357) (lf 614443) (lf 102262098214970) (lf 1417357)) (node (lf 94569275629700) (lf 3375405) (lf 1035947769519194202) (lf 94569275629700)) (node (lf 94905178115550791936065562) (lf 3359103) (lf 118753430536252) (lf 94905178115550791936065562)) (node (lf 12544200349672429731860) (lf 95663954493486) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 1220629) (lf 16040911023) (lf 1035930175722520634) (lf 1220629)) (node (lf 12550791339) (lf 3506491) (lf 126451891175526) (lf 12550791339)) (node (lf 1450145) (lf 7516979205) (lf 1450145) (lf 1450145)) (node (lf 12765696388745191374922) (lf 95665565368366) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 14563877013) (lf 8523800663) (lf 8456536142) (lf 14563877013)) (node (lf 131403519221903) (lf 3318163) (lf 8560262109091584475156) (lf 131403519221903)) (node (lf 14027399365) (lf 837764096744439852) (lf 14027399365) (lf 14027399365)) (node (lf 1585320401323098144) (lf 102261292744756) (lf 1585320401323098144) (lf 1585320401323098144))))) (node (node (node (node (lf 1335443) (lf 13134568226422340206660) (lf 7516831796) (lf 1335443)) (node (lf 981886983751221386) (lf 1693419988264353848) (lf 119853210615892) (lf 981886983751221386)) (node (lf 62125695672337) (lf 3375461) (lf 122055857766422) (lf 62125695672337)) (node (lf 1663051) (lf 963864884029325356) (lf 1663051) (lf 1663051))) (node (node (lf 1384601) (lf 66527500738633) (lf 8456503348) (lf 1384601)) (node (lf 1288063580033433614) (lf 3293449) (lf 8456699988) (lf 1288063580033433614)) (node (lf 1556630) (lf 3473779) (lf 972867685371576356) (lf 1556630)) (node (lf 12396644407632502259728) (lf 94566456492076) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 5436088337) (lf 7584194661) (lf 1035930175722389562) (lf 5436088337)) (node (lf 7046897705) (lf 3309873) (lf 7517012064) (lf 7046897705)) (node (lf 33539064504365) (lf 3506559) (lf 999917877686108228) (lf 33539064504365)) (node (lf 122610110881943) (lf 837765193437495342) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 83572884127876) (lf 974947) (lf 1035930176930496570) (lf 83572884127876)) (node (lf 90673421238059478307651620) (lf 3457359) (lf 999917873928011788) (lf 90673421238059478307651620)) (node (lf 11953868501719538221060) (lf 783720900679024684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14698496154) (lf 981880384734838830) (lf 14698496154) (lf 14698496154)))) (node (node (node (lf 303109) (lf 108203214782563847118798918) (lf 6711574580) (lf 303109)) (node (lf 10738679948) (lf 1007675) (lf 6711672916) (lf 10738679948)) (node (lf 3959857203) (lf 3539301) (lf 122056126201882) (lf 3959857203)) (node (lf 6107521035) (lf 94565516869676) (lf 6107521035) (lf 6107521035))) (node (node (lf 9597722763) (lf 15638003880) (lf 8456536116) (lf 9597722763)) (node (lf 11208532131) (lf 3326221) (lf 119855223930970) (lf 11208532131)) (node (lf 1405154423310975000) (lf 3408249) (lf 972867685640241188) (lf 1405154423310975000)) (node (lf 6107619411) (lf 94566456524844) (lf 6107619411) (lf 6107619411))) (node (node (lf 14026940557) (lf 8523751535) (lf 981886980865081402) (lf 14026940557)) (node (lf 1400875) (lf 3522869) (lf 126452293746784) (lf 1400875)) (node (lf 8523341883) (lf 7516618757) (lf 122059750080592) (lf 8523341883)) (node (lf 66526963769431) (lf 837765196256067630) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1677910037) (lf 811059) (lf 102263038083130) (lf 1677910037)) (node (lf 96768634470540) (lf 3424597) (lf 999887087736193038) (lf 96768634470540)) (node (lf 5436416069) (lf 94564442865708) (lf 5436416069) (lf 5436416069)) (node (lf 1827034) (lf 95665968119854) (lf 1827034) (lf 1827034)))) (node (node (node (lf 1613957) (lf 130857387475110) (lf 119853210615860) (lf 1613957)) (node (lf 2214813711) (lf 1720444884832075838) (lf 8456503380) (lf 2214813711)) (node (lf 31339638579221) (lf 3285391) (lf 122056528592928) (lf 31339638579221)) (node (lf 14027366541) (lf 981879283478380588) (lf 14027366541) (lf 14027366541))) (node (node (lf 1206973497100812292) (lf 909355) (lf 8456634420) (lf 1206973497100812292)) (node (lf 774711505958748292) (lf 3162391) (lf 119855223963738) (lf 774711505958748292)) (node (lf 94905178124558541550665770) (lf 3187075) (lf 122057602596912) (lf 94905178124558541550665770)) (node (lf 48933972254741) (lf 94566456623148) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 10134659219) (lf 8523735119) (lf 102262098362426) (lf 10134659219)) (node (lf 11745468587) (lf 3391803) (lf 8053981284) (lf 11745468587)) (node (lf 1564847) (lf 8456355847) (lf 1564847) (lf 1564847)) (node (lf 14564376728) (lf 95663954755630) (lf 14564376728) (lf 14564376728))) (node (node (lf 5973155865) (lf 8121147495) (lf 8053850190) (lf 5973155865)) (node (lf 91277957943850287122169870) (lf 3473755) (lf 972858889278554132) (lf 91277957943850287122169870)) (node (lf 13490512069) (lf 837764094328520748) (lf 13490512069) (lf 13490512069)) (node (lf 53332555735073) (lf 95665968316462) (lf 53332555735073) (lf 53332555735073)))) (node (node (node (lf 79791760605869320014184452) (lf 66528037642343) (lf 119855223881780) (lf 79791760605869320014184452)) (node (lf 4228128783) (lf 3178761) (lf 8456536148) (lf 4228128783)) (node (lf 33538661720085) (lf 3457393) (lf 999917875270189088) (lf 33538661720085)) (node (lf 12322920481182758551566) (lf 981879285223211052) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 5301985295) (lf 109412288176133264657432618) (lf 102262635085882) (lf 5301985295)) (node (lf 1368103) (lf 3440941) (lf 119854821408858) (lf 1368103)) (node (lf 94905178124557991190806554) (lf 3383707) (lf 122060286918716) (lf 94905178124557991190806554)) (node (lf 12544200349672429617172) (lf 95664222928942) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 46732801155093) (lf 62129454063665) (lf 102262098395194) (lf 46732801155093)) (node (lf 12550758563) (lf 3522875) (lf 126452293828710) (lf 12550758563)) (node (lf 12752126112) (lf 7516979207) (lf 12752126112) (lf 12752126112)) (node (lf 12765696388745191374874) (lf 95665968021550) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 1269787) (lf 66528440295481) (lf 8053981262) (lf 1269787)) (node (lf 8781505959783715651750) (lf 3375457) (lf 122055723548692) (lf 8781505959783715651750)) (node (lf 14564270277) (lf 837764097147093036) (lf 14564270277) (lf 14564270277)) (node (lf 1585320401323032608) (lf 102262098051124) (lf 1585320401323032608) (lf 1585320401323032608))))) (node (node (node (node (lf 1597603) (lf 13134568226422340206628) (lf 8053702708) (lf 1597603)) (node (lf 10805797005) (lf 1693419987324829752) (lf 119853479051348) (lf 10805797005)) (node (lf 11216124826914795094032) (lf 3391845) (lf 999887088541499418) (lf 11216124826914795094032)) (node (lf 6107553867) (lf 981879282807242796) (lf 6107553867) (lf 6107553867))) (node (node (lf 1646745) (lf 66527500738601) (lf 126450683117620) (lf 1646745)) (node (lf 6509830169) (lf 3195149) (lf 119853479100506) (lf 6509830169)) (node (lf 1360022) (lf 3539315) (lf 90166127984676) (lf 1360022)) (node (lf 12396716465226540187664) (lf 1035922479141126188) (lf 12396716465226540187664) (lf 12396716465226540187664))) (node (node (lf 5436219409) (lf 7584194605) (lf 102262098264122) (lf 5436219409)) (node (lf 11342766245) (lf 3375413) (lf 8053882976) (lf 11342766245)) (node (lf 1564735) (lf 3539327) (lf 122058944774212) (lf 1564735)) (node (lf 122609976533143) (lf 837765194645454894) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1237015) (lf 974931) (lf 1035930177333149754) (lf 1237015)) (node (lf 90673421184014633310388236) (lf 3244369) (lf 122055186677772) (lf 90673421184014633310388236)) (node (lf 109964384813188) (lf 783720901215895596) (lf 109964384813188) (lf 109964384813188)) (node (lf 53332555817045) (lf 95664223289390) (lf 53332555817045) (lf 53332555817045)))) (node (node (node (lf 565253) (lf 130857454854342) (lf 7516880948) (lf 565253)) (node (lf 10335977612) (lf 1720444884832141422) (lf 126450683084884) (lf 10335977612)) (node (lf 3959840787) (lf 3424615) (lf 999889287967440928) (lf 3959840787)) (node (lf 1794251) (lf 94566053740588) (lf 1794251) (lf 1794251))) (node (node (lf 10403029131) (lf 909411) (lf 126451354222644) (lf 10403029131)) (node (lf 11476967587) (lf 3277077) (lf 1035947767908565082) (lf 11476967587)) (node (lf 1405189058262794264) (lf 3424633) (lf 999917875538624548) (lf 1405189058262794264)) (node (lf 48933972369477) (lf 1035922479812231212) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 14027202705) (lf 7584211023) (lf 981886981401952314) (lf 14027202705)) (node (lf 3154485291) (lf 3277113) (lf 8456634464) (lf 3154485291)) (node (lf 8523341871) (lf 7516618759) (lf 122060286951512) (lf 8523341871)) (node (lf 66526963769429) (lf 837765196658720814) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 3825410069) (lf 679987) (lf 7516880974) (lf 3825410069)) (node (lf 95119165653132) (lf 3359067) (lf 855762000700489742) (lf 95119165653132)) (node (lf 5973286981) (lf 94564711301164) (lf 5973286981) (lf 5973286981)) (node (lf 1827030) (lf 95665968152622) (lf 1827030) (lf 1827030)))) (node (node (node (lf 188423) (lf 1908841) (lf 1035947767908483124) (lf 188423)) (node (lf 4228128795) (lf 14093884496544902529086) (lf 126450683117652) (lf 4228128795)) (node (lf 33538930286629) (lf 3375473) (lf 999903581618815008) (lf 33538930286629)) (node (lf 13960298692) (lf 8486484153190006341676) (lf 13960298692) (lf 13960298692))) (node (node (lf 1155211) (lf 811083) (lf 8456699956) (lf 1155211)) (node (lf 92370051022980) (lf 3408159) (lf 1035947768579670106) (lf 92370051022980)) (node (lf 94905178124558541550665754) (lf 3219847) (lf 104459779162168) (lf 94905178124558541550665754)) (node (lf 51132995510293) (lf 94566456688684) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 10403094675) (lf 8523735087) (lf 102262635233338) (lf 10403094675)) (node (lf 11611234467) (lf 3440955) (lf 8456634468) (lf 11611234467)) (node (lf 1564849) (lf 119854821228549) (lf 1564849) (lf 1564849)) (node (lf 14564262040) (lf 95664223191086) (lf 14564262040) (lf 14564262040))) (node (node (lf 10268893333) (lf 8121147479) (lf 8456503374) (lf 10268893333)) (node (lf 91277957943849737030778894) (lf 3490139) (lf 81370034962452) (lf 91277957943849737030778894)) (node (lf 14027399367) (lf 837764095402262572) (lf 14027399367) (lf 14027399367)) (node (lf 53332287299617) (lf 102260219002932) (lf 53332287299617) (lf 53332287299617)))) (node (node (node (lf 1253521) (lf 66528037642341) (lf 6711672884) (lf 1253521)) (node (lf 4228079639) (lf 3211529) (lf 126451354222676) (lf 4228079639)) (node (lf 11363464596172608782372) (lf 3482023) (lf 122056528855072) (lf 11363464596172608782372)) (node (lf 1712209) (lf 94564711661612) (lf 1712209) (lf 1712209))) (node (node (lf 783705509597364358) (lf 1958059) (lf 102263037739066) (lf 783705509597364358)) (node (lf 15503581351) (lf 3457325) (lf 119855224062042) (lf 15503581351)) (node (lf 12752216234) (lf 3408255) (lf 14898921532) (lf 12752216234)) (node (lf 1761367) (lf 95665028235310) (lf 1761367) (lf 1761367))) (node (node (lf 10182836929063844724740) (lf 13577312605488510992464) (lf 102262635266106) (lf 10182836929063844724740)) (node (lf 1417261) (lf 3350935) (lf 8456700016) (lf 1417261)) (node (lf 4765294659) (lf 8456699909) (lf 4765294659) (lf 4765294659)) (node (lf 104576584816600607743361050) (lf 981880382990008366) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 6107389979) (lf 66527500640313) (lf 8456699982) (lf 6107389979)) (node (lf 1450033) (lf 3408225) (lf 999887088273063958) (lf 1450033)) (node (lf 14564335817) (lf 94563637772332) (lf 14564335817) (lf 14564335817)) (node (lf 827491) (lf 102262634922036) (lf 827491) (lf 827491))))) (node (node (node (node (lf 106501) (lf 13134568224772871192612) (lf 8456355892) (lf 106501)) (node (lf 10403094669) (lf 1040507) (lf 119854284357716) (lf 10403094669)) (node (lf 11879702701) (lf 3424613) (lf 855768595756974106) (lf 11879702701)) (node (lf 5302214667) (lf 94564443127852) (lf 5302214667) (lf 5302214667))) (node (node (lf 1646761) (lf 15638249672) (lf 7517012020) (lf 1646761)) (node (lf 6509830161) (lf 3244301) (lf 119854284406874) (lf 6509830161)) (node (lf 12752044182) (lf 3252619) (lf 7969849213937586257956) (lf 12752044182)) (node (lf 14027391120) (lf 94565517000748) (lf 14027391120) (lf 14027391120))) (node (node (lf 9731956877) (lf 7315693613) (lf 102262635135034) (lf 9731956877)) (node (lf 11879653541) (lf 3424565) (lf 8456536160) (lf 11879653541)) (node (lf 4228341807) (lf 5637570567) (lf 999917877820325958) (lf 4228341807)) (node (lf 118761685827734) (lf 837765194913890350) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 10256777027746147745798) (lf 974899) (lf 102262635364410) (lf 10256777027746147745798)) (node (lf 90673421238057828838834188) (lf 3260753) (lf 7969669057857863204878) (lf 90673421238057828838834188)) (node (lf 127008023060679) (lf 783720901618548780) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967062742) (lf 95665028595758) (lf 14967062742) (lf 14967062742)))) (node (node (node (lf 1220741) (lf 130857454854310) (lf 8053751860) (lf 1220741)) (node (lf 10738630796) (lf 14093884496544902529086) (lf 7516979284) (lf 10738630796)) (node (lf 33538930286643) (lf 3359083) (lf 999895885037305888) (lf 33538930286643)) (node (lf 1663115) (lf 94566456393772) (lf 1663115) (lf 1663115))) (node (node (lf 11476787339) (lf 1007727) (lf 126451891093556) (lf 11476787339)) (node (lf 1351717) (lf 3293461) (lf 119854284439642) (lf 1351717)) (node (lf 11511308765289616048152) (lf 3449251) (lf 122056797290532) (lf 11511308765289616048152)) (node (lf 51133264076869) (lf 1035922480349102124) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 1543675923) (lf 7584210991) (lf 102261293056058) (lf 1543675923)) (node (lf 3959791659) (lf 3309881) (lf 8456700000) (lf 3959791659)) (node (lf 1564859) (lf 102262098051077) (lf 1044957173837004888) (lf 1564859)) (node (lf 66526963769417) (lf 95665565319214) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 3825475609) (lf 13651140118577370775602) (lf 8053751886) (lf 3825475609)) (node (lf 96768634421388) (lf 3391835) (lf 999887088138846228) (lf 96768634421388)) (node (lf 7047028805) (lf 94566053478444) (lf 7047028805) (lf 7047028805)) (node (lf 53332555800657) (lf 1035923579323858990) (lf 53332555800657) (lf 53332555800657)))) (node (node (node (lf 1171591) (lf 62129454243941) (lf 119854284357684) (lf 1171591)) (node (lf 2214780943) (lf 3416479) (lf 7517012052) (lf 2214780943)) (node (lf 33538930286613) (lf 3408241) (lf 999906880153747488) (lf 33538930286613)) (node (lf 13960298636) (lf 981879284283686956) (lf 13960298636) (lf 13960298636))) (node (node (lf 1187981) (lf 811051) (lf 102261292908602) (lf 1187981)) (node (lf 94569074278532) (lf 3490079) (lf 1035947769116541018) (lf 94569074278532)) (node (lf 94905178124558541550600218) (lf 3416479) (lf 107758314094652) (lf 94905178124558541550600218)) (node (lf 12544200349672429731908) (lf 95663149187118) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 10403111059) (lf 7449731119) (lf 102263037886522) (lf 10403111059)) (node (lf 12550774955) (lf 3473723) (lf 8456700004) (lf 12550774955)) (node (lf 1564833) (lf 119854821228551) (lf 1564833) (lf 1564833)) (node (lf 1794139) (lf 95665028497454) (lf 1794139) (lf 1794139))) (node (node (lf 10805780631) (lf 8523800679) (lf 8053882958) (lf 10805780631)) (node (lf 97318524510351) (lf 3539291) (lf 999917874464882708) (lf 97318524510351)) (node (lf 15638012103) (lf 837764096207568940) (lf 15638012103) (lf 15638012103)) (node (lf 1585320401323098192) (lf 102261024309300) (lf 1585320401323098192) (lf 1585320401323098192)))) (node (node (node (lf 1384593) (lf 62129454227529) (lf 7516979252) (lf 1384593)) (node (lf 4228046863) (lf 3227913) (lf 8053981268) (lf 4228046863)) (node (lf 11363464594523139899412) (lf 3391859) (lf 1044957170078908448) (lf 11363464594523139899412)) (node (lf 62128917192783) (lf 94565516967980) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 3288473613) (lf 1663147) (lf 102261024522298) (lf 3288473613)) (node (lf 3825606697) (lf 3522861) (lf 119855224127578) (lf 3825606697)) (node (lf 12752216218) (lf 3441023) (lf 999917877283455038) (lf 12752216218)) (node (lf 48934106587207) (lf 95665565106222) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 10182981044251920580612) (lf 13577312605488510992432) (lf 102263037919290) (lf 10182981044251920580612)) (node (lf 33538393350181) (lf 3547567) (lf 127550328954940) (lf 33538393350181)) (node (lf 13356277955) (lf 8456699911) (lf 13356277955) (lf 13356277955)) (node (lf 12765696388194831515674) (lf 981880383795314734) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 50031738707979) (lf 1693419988264484952) (lf 117654187327572) (lf 50031738707979)) (node (lf 62125695688749) (lf 3473761) (lf 855766398747000854) (lf 62125695688749)) (node (lf 15638077641) (lf 94566053691436) (lf 15638077641) (lf 15638077641)) (node (lf 843875) (lf 102263037575220) (lf 843875) (lf 843875))))))
set_option maxRecDepth 524288 in
private def p10890 : Prog := (q (q (ReplayFast.packedGroup 6 0x6340cb41ff83fe0cda05ec3e3017a12e20d6c25705b903ce13f81ad0091024e04981d9047203ca159c19d0565161e03e85868b1f05840c18031033116360c183908b17090c10e825c863b0124170c2e104b903c616082c701e2097c05d831c8b13020c02a808e8b0f06a40c281da8b0b0b1c130458382c201222bac24f04bd12062ac8068855f0b842ae40fb817a03ea152c28903520a9213cc27104f21202074c21d04860aac0af80fd06820abc0744495863e0b1c02980df04bd0d9605e81208657063401c8198859f08741c1815e856b0a2c2c142ab8496090c0af821d055508ce03e8293052208cc11882650569018612a803b00c20a3a0b9c10b028615d2023c21d008d0176036805c8093090c19540178092005a03ac17300e907162458243091d03de1b280bd038903161a282928143053c172406181420adc1a140418082001a02fc029000d00be02f806080230314008401b80360b3c0954017805e03dc00b42ed83520bb2023c21b092900ae023802b002d160e16e82d7027115ae121856a885b109c10c842c8b030b44162457f82f2004a187c04d034d057e1258271051d01d60af8012801f01d4007416982d20ca217ac32905050bb617682f486030c3c18045798af209722bec21d04fd15ee19f82c304fd0ac615880528af30b0c18c4575819e04ca2b5c24b04e208740ae828e872305840cc42ab85560d02170c2e1062d0e0e2ba833e8657087410142b185c20caa157c31f0ad50aae163825e82d30ce4146415d8abe097207dc25901f5017602e812b00bf0b3c157403382d2057402f82b1006509b6019826d0555072e02581a6839307240e681cb070507261c681c907210ac613682b0803f009c00f81a68aef096405e820e83230644120405180a2017a076c28f0a0e04ca063c0eb01da031c05a457585860a02156c2c3067d0aa615482ac8ae7107c26180b1073d15c613882908adf015c00c456d84ca08c40ec431b819a0c6a14ac255052915ae05780528abb02c40294555829a0a42133c2910466099c09d44d9829a127612a8292866f09cc190432f828e0344105432d80fa04e2192c1a902c90c8e11a81d8863b0854107431b8076095c07943138072034c08380ea862302ec07a413d81b604f200ec01d03a90c1e0c682b285cb035c09e429b85360b0c19081b902260a0a0b8c1710186069617281a482a3054424e42b38072065a103c33903b208c414641418532059209bc0810281041600d82070209019e03382b3026d07860c681e0860b042c09d4301839a07940fb42f983520bd60c281d885df073413f42eb81a204ea173c21904fd0ad61458554852b0a1c14a40b385160ad2008c0110165082e14584d8840707f4101405d801201720b1c1ff041500ce0068162800f001c0194067802a019a030c00900c1017e004805e85230a1c14842e1866e0c12154c31305510b7e18982e685970b7c16542bf85be0afa15bc301056d0b7618e8310858f0c7418d42c3865e0cb2151c32f058d0a6e19782ea84df0cbc183426d85ba0b82103c2f905850816192826e83bf0c8c137401b8546006a09bc29b003504d60a5807d026a09b414381370472099c119828f067a0cdc17781da83bb0a1c17a4133851604ca09dc28b027504d6145813482730a2c09c41db8512077a0ecc28903b1059614481da80d30a240ee405383fa081201ec1fd040d003e0078052803300640344017802e00f2031c00f00c502e600880b8816b004405a40b7802202da009c01302c90cee12380b101c50cd619c8302825b01b409642c985920af618e82bc85c70c741714333823a0c26184831d05910c9e183832f05750a7614e801a85db0bb419d82fb03ed0c7e18e8308853f0c9c14f801a85cb0b9400d42b386660aca152c337063e09ba14ec2a505390c86197832104dd0a9619a82a485cb0a7c19382e48aab04dc0ef82db85b60b7c17b430f8aaa0bb211dc23b04ba1574187456985be0b6a0f1c27704a20a320e2c1c5024d05060a0823f03c50b3e17c82ce8acf092c1464311862208ea2b2c33b05d90a4e143829285eb094c14941d383ca103a09fc14f027d07460e8802503a50a6614c82f48ac70cdc1774297852e0bba2b0c2790519157e19c83148abb0cec18a455b84960a3e143828e861b0cbc18642d3867e0a3214ac29505a603c22acc23b05e60c74188423d847a155e0a7813c851b0a1c14642c1863a0b02169c2c1063a0d02029c05300c504b609682a180360b3418982a08157004406280ab016902ce05580b2856b04ec05182d3066e0ad2168c33b05a1155619d82fa852f0a5c19e43ef83fa091c1f74553850e094c0c2828d04ca076226cc07d02750eb61d684d88a0f0cf425ac33705a5127606c813c875b0eb4230814f027e127404084b487df02c410343ad89b609c4143814b05220cf414b82d3075a0fbc03d8135021610b21f7c4db04e20a1c0a58291067a0a5c16985530a0e04dc068815307dd0eb61d6807b0aa701f425a84c9831a078a1d6c4db04e20a1c0a58291067a0a5c169842d0216050c09d83ad019603441f78107007203aa24ec4c9029e127409e433986760ce224ec55303ca12722a9c13f00f60a242a981db035212722a9c0d907de0bbc14b833d09b60954146827109b10d9612c80bd042508a606880cf06c9089e11380270451) (q (ReplayFast.packedGroup 6 0x40c7812b0afe0662169c1850ab212e2033c24b04bd005600a8066859b09942b342a983fa0c82079c227028603ca02fc2a900bd049e121812680ef01dc2b742cb8432085c002421381620dea107c227099605ca105c1170232149200ec01d02fb05f40d341d583aa02020edc4a10946087424d41d5808a124a0b7c045010104ee13881e5055e081c17a4131855e0a0a063c27305cd01861298236804f052c2aa850705d5004e0a68060800b004c2338005026e12ea009c4dd0296031a002c4dd09a600141d880a103b6031c2334005810204c423384310162050c06e849f03ca149405b80b9000a000c01380230026018c0ea853709ea06cc29c40c1867e0a8c1a082bd063e091c067810b028602c411380e3023a00fc08f803d02de030409641318102137409d849f03ca04c419e856303d70b2c19241db8276052c233413b82a205341f840c789ba10c40858131067a12d40b983b106260fc406881db018e0baa098c1dd08f5031e0638131067a0c4c24e83f0826304c403d80c7096a132410584ba818f052418983f0810310840408455041e020422a810b03d612a416683a106560c1c01c84c902f201ec0098005018e032c109813a859b020422a821302e508ce0fe853483d711cc040845503d60a642c38490842715a41a284cf010211540a582cc83d7108426782d9010211540f580b3074107ae26783430102115418983e902920b32040c13f03d6020425441eb829e075c210813d03d6084c05083a1098a02dc11942cd83ba11ca0c1c3390aca06ac0c185608427133c0a8814d07d1083e0a584ce8193004410980c9041d0b2e03d813e807f039c01f80e2840f159410342b389720a5e14b8592855f073402242a5849609541eb42a184e20414156857c82ef092c14940c982ee0324115429584e20e0c082424988a21194231827108c2110c0e68105067e0b0c2be845882bb092c0ae8566846f09c41464233816214a209ac14b0269034e0a980d2844f091c2ae4225848e157405883328043086c10c8426803b008400e41df8492086c0ef4205849a067c12e41df8af20bba0edc0d1026506c6126819f0b1506be0cf82608347092c12e4197821e102a09ac1350a0e08ca0c1c23103b505b607f831a825700d40c781968253018c01180b4824f087418e4111843a1252087c59502bd0416138856681fb0a24146833f06460cf2079c327067503b6058855d0612047a06dc10b019e02c409c8581023d02ce0a58172810b052412a80d101d9011604280f3016609c4125804501420544146821d0486092c1a080db058e0dac1dc80ff04bd011607980b304e20114042824b07ee0a3406dc21d048609c406d40f3816609c40228085089e155c0a780a102a2032c1ce83e5029a03fc14a80bb0241036e1a0833f01e60c7c161805302220a02042c0b304e2011404284c303fa06a4229841f0aae053c050815101b615cc1f380b704aa05341478521067e049c08782c303620a0a07dc11100a5021602284a7026e114a022c0b3010a041407d80fd02960874138815f059e0aac2b58341067e0cf407980bf008a0c7c16185630216012413f816d00e606bc09582f9059a0b7c0d140fd8166021408280fb083a06a4085824b04e203f40a2814907ca1304189839d02860d9411384df024f0a1c19082d281fb042c138828702be0cfc19e8321096a08dc10540fb810a04140d480b304e2130c1ad835903fa107c08582a5067a03ec1cf831307ce052407e40fb828603ea07ec28703fa042c19082d502e60a3c1cf8255024d02160598271010a0514094815f06820cfc18f82c301fa087416782ab0ad603cc024827f017e0114085800d02da01cc0958349054103f609480b301fa1072042c0b30252021407ec10b049609c4264807b051a0cf407984b5029604ec0b980d1073a0c4c1f24085883a0634264814b055615ac07e819d02b602140cb4129816609c420f810b099201ec0a58291067a12d40b9813b073e0344093c31307cd049619082f103b1041605984a70826042c252810501e708740fe8271050e0d0419f831f058603cc19041058296057a07dc10b019e09c414381fd048e02c40ef8205063e0af416585690aba0cec073811d02660894111803f0252052408240b381f6053c22b815307d6049c25584cd0846042c1278475007603440a284c900f604ec05982d700ca0b041888124824f034414584cd049e108c08584c7065e07f410e824305ae0c7c16382dd0aba09740c182b3074503ee07d8457014205441d183eb0846131c12384cd01fe093c10e82af04bd03ee26682f708ea0934211810b01f60fac01d814701a2132403d813b01660b5c03282c10622049a07dc2f7084613342638243043a042c26380fb062613241d1807b028615742cbc13909970b4418142f7895606a423a858705ee15a426583eb065e042c21144cb85ee15a4178828b0846042c0ff84cb01a60e8c06781430659165619e84b502e506b60c281ac8b27094c146410780f6132207dc0d1019e0fac18983a281a7034c08380fa8a6b090c16e44f18112023c016808286470c842b18322836314d40d884f1001e048a2c8c0ab01dd05ee0bd81d485b70b6c1924585833e09342c2439180620e42180c19f060212e2260c215043615dc26044b983ca0be219bc56306490bfe16382fe84af) (ReplayFast.packedGroup 6 0x54421f40b58812042c0e284930102123c0a5810f02be0e1c1a0833d063e12d4245804f043a03a402980cb022a04ca017c1a9005d027e067810b0286041a04ec2710ae2026615682ee812f07f410e823a812b0594206409184b20902044c29705f101c61948070810b052c0a683ca810715dc124406387e6051c235405781fa08bc0924055819e111a001c1d1000501360c081c6809713cc08c8522808b02c412380e6804b009417c4033833e07ec17e82fb0ac608c2017c207023500b614d833e8057090c106402585320d0c0304023843a04ba00bc21d044d000e00b813f0006020400b80c904e20a1c09b804500f6120c0ef847f038a122c0d5810503fa08740c1833f052a0c0c19080fb0811005e00180170102011421f81d502960204022843f03aa077c1c3810f0811005e0408045087e07540ef847f038a122c13c84090516092c082821d02160d0419f816302d20c7c246805301a6045404283d28007035400b80030112003c0fc4003802e03540458089000605540fa800f004607c404e40238a12025428d4003811204ac0c9824f01d600e4007802300c6000c05b802d0a12146c0488500804703ac0128023045602e4015802d83e2072406f850c805700ac0198010802f03540f980170256093c0478055005a13940178533013203840e4854c805b023c02a812b005a00be02a804d00c600940d3402d813e093c04c80eb01c200440e4820f025207941c682a1071500ae2a1854f040214b200cc11506d1005e06a81f3005e0554095804b005a006404b802b002e03e40c8401982aa015c00c808300460b942ab80d9021100be04380d50256064c025824f03e6007c0d3817f007205d405c802f0a8a153427d8551016a14ba017c24f02b603bc0174129872e0e64150839a813b141404e84fc81d714c40f8850e806714c406f852c805f03ac01984ef0a22143c28b851f04fa06d401740ef80ae053c27840eb83e200ca04fc4e103e2138a04bc1f5012e027a06ac1f303cd026607580ef01aa04a204bc09703e202620f9c1ed03c100ce27b854d0a02150c01985468133026404d84e682d309c40b48280825704ac0f94171851605c2127c24f0a7907d628a853f03e215020f9c51d0a9607d42a6412b83e604ac28d41f383e207cc2a4424f8a2607c429d409f89d6027c27e41bb829606ea0bdc1e502f506ee0b985070ae105ee0d481ba812f05ec04c809709d905ee27f809b09d101e603c817a818b15a4062423583ca0bb2118c3390aa500d610382fa800300d4000414183ca0502078c24f01e1083e1cd81e5071d083617080528417156c2af806683ff090c122801083f307e428e412d825a00420fcc50b0122140a071c0cf01c507be06782b4825f090c158857c822f067c20240218042087421240a9815203fc008821d06dd02a61dd821d077d00be05f8117005d01060b5804080db02a40d3402f80da00bc097412d843a085c1d74009801204b209dc1a90275077e0b7848e828306a40a041bf843a083a083c1e5020d06ee09280fc82ff05fc0d3416586d203fc1db411b85f607e2083c07d05b60cb2028c411071e014422440b5823602d2008c39d07120eac0088145020e0e4c0dd81a900e60a640ec8235050e0db411283a9067e09c40e6829a820f041c09b8374820f00440a9836106da0eac0088145074e05dc19e84b502160cbc1758107072500461d5836d07120ea4138839d055e00441c9813709920dd403d810b0296009c1488361067e0e9c161816505dd004613881a903ca081c09d82e903720484008820a837707941c44165842a086c2bb83a482c709d418682c303fe058c0df827e81930324208842b019202841b8824702a20f0409f807b026e106c2118433086a079410e81bb066e0c5a064c0a101920eac09f813707360ed41d9821d048601ec0ea838f03520abc0f2815106ce093c2ab823f02ca077c179819d063e160c0ca41c185121202064c0c909aa091409b849b03aa05441f6824f01fe070417982c704c2067c23c41c1896612e423c40c9827e01ec11882890192001404084a3035207940a883f3019a093c07f81c105e605920e0c24701620c7c15e823307de163c07240c9827e01ec118825d016213340648227060615940f784a08193133410a82cb09b608f410680c909420abc0f2852b0a5e07040e8425d848e0874113830304de159418c815103aa06ec0f783da8463091c09b84bd097e0874113826f063204dc25e815103760f8a0b8c10b055101c6021828304fe01c40b8422d849a067c0ef4125846208b4092404184da01020a0c14100e50896039829105260a642b641ef83ca0c92039c34300e615c40ee829303de01f421d407380e60d0c2b881dd052610ec0f7c25502a20f3a039c34305b2099c1a18292803701cc00d40f381fe03ca0efc1f705fe09720ddc0ff0ae900f60068009055e06ea005c00b001a00f20edc11f0592039a088c247022103b612380ec81e7033c07940db8286036a049c095012506b613981de80d70a240d6404f84e20b3a024c105066a0122019c1b5009e01ac019407180e201bc141418f84e215ec2c9412b83de146205ac2010366102a02fc27104ee12da028c49b0162091c08580cf0286076c11380ed044a0c0c185806d05a20afc09c803f01ce017c02840ad81de03ac05680b48003))) (q (q (ReplayFast.packedGroup 6 0x482003c01f0192000c0c684c9016a014403d8007076610cc067814300cd001e121821d055e0a2c003840706e2067c126822d019e049c04b8161036a021c01b819502fa05fc27c40078486087403d80050702067c1268205024e00ac18c8161015e0b0c0ca8199050a00740438115009500160858017019e050c2cb4003800a000c005847d049a02040cf84d703fa0324235801f076a033c0ff835d06be1324007803d00a201ec08580db016204e40f7805b00560b5c0c38221043e0af4003803f0539000e00580050102000c00f804306f207fc0a5817706820cf416384b506fe0814096818d0992003c03d8305019602441144003800a02040018043001e0914125802f015205dc01c843b068203fc2c24025842a02e4041400382a2054c00282450496002c040800f03c2000c07b80a90876092405c808a801701a4035800b02960172005c01f00160dfc040800b08de01a4012843b03ca003c0a2814308ee02c429280ab0241002e0028033003e00a4035824b00d20094040800b0296111a005c1e50112098c0054033803e07fa014c06b00d200940028081047201b40cf805503ca01d401982e3013600a202ac055071901b61bf80cf087501a6034806b897e002426b4069804a0014034805d06ae0d5400f8399001e12c4060817680d3007c040806900e60a6425c843b010201cc14c84b9000a05dc19e84b500da0dfa034c00502ee0e3419e84b500da111a033c10b02720b5c18f82bd07de0e44022405d804a1132026c167009a0842023c1a903ca081c19482e9055e04ec17780470372030c085810d00b9018e25e800909a9001e01f800701cd0186030855f0361017e0a58440808f0a240bd4043826e0092020c14b029a00e201ec00f08d6050c1da402f810a018a014c2530335002e14482d28013075c0128009005211a405a846b060210f2004c029001210cc05a84350602101a004c01f00120ecc014809f01690026121801f005206a405a81e50012002c15c802f0162050c071400b8052002c05a4009805202d400f80090017159425c8029016a007c04f83808013090c181800b058a042c0d481e5005e02c40a181010206089c1f7811f043e096c0d9805b046a0d4c004402f86520ba41818243076a08741578053050a04640dc402983ae00d2004c0cf0286042c058824703520a7c153802f0052039c15d82a302e2047413d8008805300a4003402f819e050c08580b1048e036c0ed807f000d00a60a18029031600ba01ac025003e0142017c1a9019e042c06d813905ae0b6418f829907de06d40344025803e009401a802f0132032405a82430496054401e8237043a0d0418f82c70362019c04a801706f900f6121824b050e0e3420783d90162136406680ff068208cc18f82bd058e06240c583ef01ca01041304035805e0094064824b0932054411b83d50682007c00880ff0192126413881ff029a08f40478047041500be0b78025019200f40178151004a02cc064402f855e09c412582870352079411b817b006a00bc03e82a106820cfc19e826b04b60b042b1829b02a20c9404983ba807b0324012824b007a0a3419e8563008607940f5404382a20324012824b007a0a341a083e1029a010c00f839880870b040b68470807b0324012803d00be054405680a1047a0f841a08399029a023a01ec15103ca032413182650496028409f855703fe01ec0658141038206140a683ce804b031403580c9050e001413881cd016e06a40bd813b03ca00940178207006a01bc1748329008600f40db81b905de05ac08980c3069a069205bc06b018a00140e680c9003e0e5c0a78151027a0f7c20b80b7029a12bc05885290a4e048c0e181e8818b05bc035c0c90132007c24b8005071605440fe8271048e0a941eb828d019a0d04035846c8167028411e80b304e20314198857d055e0262062c0a1047a02cc10e81ff0aae08fc18f82c70406068c0b0819d032902ce0ff827107ba00440a6855501fe0d04105831f0436034c1ca8415002e12b2056c10509b205441f040a98166052c062408b833e09dc0ae40778432086c22d403980720f32038c27103520794017820700e200d201cc3c307920f2c1e2806106820b1c0d883c68007132400180770245007e0508001803e000401c808b02ae05642c88120811716240454099890a1224064815107a20264243814d05550266243815107a203fc0508384812f049c2c68096811f09140694035806a07da03ec10504e2026203cc24d035d01b60b9800e802b043400a401f860e0cac0bc8039003e0c3c056400f801e0dbc03680a107f9003e002806d07fa003c20c807d086a023c1a080790449023e0408435048a03741638117049601b41fe826103460544054407d801e10640e9808080f305340a883be80db01b4040407585e60d0416681d880db10d4007841900fa052c0a0840e801f001409b83fd086a003c0a5833902ed003e18a8405026e0ff40a581dd06820b040f081ed010210a40078039000a0dbc0ff820502da085416583bf0aee10ba007c18d04ae06640bc807500da023c03c800f038d02fe05f80c304bd034e06680ff01e102e610d821708b902d60b7849301720f4c0a68255010209c41478341016a0e1c245831f0102102400b848e816b020405a843f01720f4c0a680d7091603a424740b9816a) (ReplayFast.packedGroup 4 0x6f4009803b004e029c05280150145007e00380030376007c1b14029882e06ec1cb4025800e000c10c8251041210b405480108013000c00380b500420abc0128041013a002403b82488013001c00182af00420094020857106860adc1a082c1063e00e412a800107f60ddc22580cd08b60fbc0b081e1099206340f6800900f606640ca80a301ea072c03280bb009900960148025049100a6001800703c60cfc16180c708b5009600380030aee08540c784388043001c00182af016a01f415080010006001c00882710ace0d041608215004a052c0dd8401004205b42bb83ba804b009421b804102da00e2011c44100be065a00ec2af03ca007200fc00704aa000c138814901a20a3c19e84c9096a01ec182401d84e20a1c0d48237005a09a41358056800b033c10e810b0286005c00280ed061601ec02c82bf011a00c4022400f8022050c205400b888a10340a1838a800f001c005800f000602d424d84d5060211e2007c003003e02d424d84b30022135421584c9019e09140a1810b00f604e423c82d7033e0b1c0d6820500f2134410a80ff0aee0fb2005c0070192117a003c007000603241ff845708d2087421e824d033e007c109802a801300ec21c40078006007c0038063001200d410e841b07360abc0df80b101e6008c0a28273017a)) (q (ReplayFast.packedGroup 3 0xacc03840018012000405a8007000a000c125801d00250026001800704e202d40028047026a00040038003001604141a0831f0496003c0ff821d02220a5400c8052800b00040048003000e003400a800503760e2a002c001016a001c001801100c200141be40118046004200ac001088a004e001800704e2159c1a0831f0882000c00b8372801b000400483f50006001c05a814b081a07fc205824b0ae20d0416382a1009e15ac02481cf017e06840068347003500260018007016a09c401080010012052c04e8571042a0cfc1a182c3056e04c40618025075a15dc014801f084e0d2c1de822303c213240f6840300f6) (ReplayFast.packedGroup 1 0x43001200041fd83f5000e000c082833f058609c4157857d07f1000600480b5000e0014001827100020d441a78445055e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10890 : (runProg 5 (evenMask 217) (s10890,get4 s10890 0) p10890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h91 h92 h94 h96 h102 h103 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u102 Z2787 102) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u126 (R (R (R (R Z3208 u94 94) u110 110) u118 118) u125 125) 126)
  have u122 := (R u126 (R (R (R (R Z3209 u94 94) u110 110) u118 118) u125 125) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s10890 := ⟨⟨⟨⟨⟨(R u65 Z30 65),Z2576,(R (R (R Z5367 u90 90) u103 103) u114 114),(R u65 Z30 65)⟩,⟨(R u78 Z635 78),(R (R Z3074 u58 58) u64 64),(R (R Z5758 u106 106) u124 124),(R u78 Z635 78)⟩,⟨Z1195,Z3763,(R Z7284 u47 47),Z1195⟩,⟨(R u68 Z1864 68),(R (R Z5147 u103 103) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩,⟨⟨(R u68 Z170 68),Z2679,(R (R (R Z5400 u90 90) u112 112) u124 124),(R u68 Z170 68)⟩,⟨(R (R u15 Z729 15) u47 47),Z3355,(R (R (R Z5785 u106 106) u120 120) u127 127),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z3837,(R Z7522 u94 94),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨Z2050,(R (R Z5175 u112 112) u124 124),Z2050,Z2050⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R (R Z5545 u106 106) u114 114),(R u4 Z347 4)⟩,⟨(R u4 Z989 4),Z3540,(R (R Z5838 u112 112) u114 114),(R u4 Z989 4)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3884,(R (R Z7791 u47 47) u110 110),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2220,(R (R Z5207 u90 90) u127 127),Z2220,Z2220⟩⟩,⟨⟨(R Z466 u14 14),(R Z2883 u64 64),(R Z5577 u120 120),(R Z466 u14 14)⟩,⟨Z1090,Z3641,(R Z6790 u47 47),Z1090⟩,⟨Z1712,(R Z5067 u114 114),Z1712,Z1712⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z5289 u124 124),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2613,(R (R (R Z5375 u90 90) u106 106) u112 112),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R u57 (R u53 Z3122 53) 57),(R (R Z5765 u106 106) u124 124),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R Z1231 u120 120),Z3780,(R Z7389 u47 47),(R Z1231 u120 120)⟩,⟨(R u53 Z1888 53),(R (R Z5151 u106 106) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z5405 u90 90) u114 114) u124 124),(R u1 Z180 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z3376,(R (R Z5820 u112 112) u124 124),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1410,Z3858,(R Z7536 u47 47),Z1410⟩,⟨(R u57 Z2089 57),(R (R Z5180 u114 114) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u68 Z366 68),(R u53 Z2807 53),(R (R Z5550 u106 106) u127 127),(R u68 Z366 68)⟩,⟨(R u68 Z1012 68),Z3568,(R (R Z5843 u112 112) u120 120),(R u68 Z1012 68)⟩,⟨Z1568,(R (R Z4287 u90 90) u112 112),(R Z7834 u47 47),Z1568⟩,⟨Z2243,(R Z5231 u120 120),Z2243,Z2243⟩⟩,⟨⟨(R Z541 u79 79),(R u57 Z2926 57),(R (R Z5583 u120 120) u127 127),(R Z541 u79 79)⟩,⟨(R (R Z1124 u94 94) u118 118),Z3707,(R Z6913 u110 110),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u4 Z1822 4),(R (R Z5078 u90 90) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z5295 u112 112) u124 124),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z2663 u113 113) u123 123),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u15 Z706 15),(R (R Z3234 u47 47) u64 64),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u15 Z706 15)⟩,⟨Z1290,Z3806,(R (R Z7441 u47 47) u92 92),Z1290⟩,⟨(R u102 Z1954 102),(R Z5162 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩⟩,⟨⟨Z228,(R u53 Z2728 53),(R (R (R Z5412 u90 90) u120 120) u124 124),Z228⟩,⟨Z882,Z3420,(R (R Z5825 u114 114) u124 124),Z882⟩,⟨Z1453,Z3862,(R Z7679 u47 47),Z1453⟩,⟨Z2149,(R (R Z5187 u120 120) u124 124),Z2149,Z2149⟩⟩,⟨⟨(R u1 Z392 1),(R u53 Z2817 53),(R Z5567 u112 112),(R u1 Z392 1)⟩,⟨(R u53 Z1038 53),Z3589,(R (R Z5856 u114 114) u127 127),(R u53 Z1038 53)⟩,⟨(R u96 Z1581 96),(R Z4407 u120 120),(R (R Z7849 u47 47) u110 110),(R u96 Z1581 96)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5269 u106 106),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z564 4),(R u57 Z3000 57),(R (R Z5729 u103 103) u124 124),(R u4 Z564 4)⟩,⟨Z1151,Z3737,(R Z7119 u92 92),Z1151⟩,⟨(R u4 Z1837 4),(R (R Z5087 u90 90) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2467,(R (R Z5307 u120 120) u124 124),Z2467,Z2467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z2668,(R (R Z5394 u90 90) u124 124),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u15 Z711 15),Z3337,(R (R (R Z5776 u106 106) u114 114) u124 124),(R u15 Z711 15)⟩,⟨Z1302,Z3828,(R Z7476 u47 47),Z1302⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5169 u124 124),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R u53 Z2735 53),(R (R Z5538 u103 103) u120 120),(R u102 (R u78 Z274 78) 102)⟩,⟨(R (R Z916 u90 90) u114 114),Z3527,(R Z5831 u127 127),(R (R Z916 u90 90) u114 114)⟩,⟨Z1472,Z3880,(R (R Z7759 u94 94) u110 110),Z1472⟩,⟨(R Z2159 u58 58),(R (R Z5201 u90 90) u112 112),(R Z2159 u58 58),(R Z2159 u58 58)⟩⟩,⟨⟨Z440,(R u117 Z2845 117),(R Z5572 u114 114),Z440⟩,⟨(R u117 Z1064 117),Z3595,(R (R Z5863 u120 120) u124 124),(R u117 Z1064 117)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z4657 u112 112) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2316 u47 47),(R (R Z5274 u106 106) u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩⟩,⟨⟨(R u68 Z587 68),(R u57 Z3011 57),(R (R (R Z5742 u103 103) u114 114) u127 127),(R u68 Z587 68)⟩,⟨Z1165,Z3756,Z7165,Z1165⟩,⟨(R u68 Z1857 68),(R Z5112 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z5334 u90 90) u114 114),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2581 u58 58),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u65 Z31 65)⟩,⟨(R Z651 u79 79),(R (R Z3075 u58 58) u64 64),(R (R Z5761 u106 106) u112 112),(R Z651 u79 79)⟩,⟨Z1198,Z3775,(R (R Z7287 u47 47) u110 110),Z1198⟩,⟨Z1871,(R Z5148 u106 106),Z1871,Z1871⟩⟩,⟨⟨(R u68 Z171 68),Z2680,(R (R (R Z5402 u90 90) u112 112) u127 127),(R u68 Z171 68)⟩,⟨(R (R u15 Z731 15) u47 47),Z3357,(R (R (R Z5787 u106 106) u124 124) u127 127),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z3839,(R Z7526 u94 94),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,⟨(R Z2052 u38 38),(R (R Z5177 u112 112) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩⟩,⟨⟨(R u4 Z352 4),(R u53 Z2754 53),(R Z5546 u106 106),(R u4 Z352 4)⟩,⟨(R u4 Z990 4),Z3550,(R (R (R Z5839 u112 112) u114 114) u120 120),(R u4 Z990 4)⟩,⟨Z1505,Z3885,(R Z7809 u47 47),Z1505⟩,⟨Z2222,(R Z5224 u103 103),Z2222,Z2222⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R u57 Z2920 57),(R Z5578 u124 124),(R (R Z490 u90 90) u106 106)⟩,⟨Z1098,Z3684,(R Z6875 u47 47),Z1098⟩,⟨(R Z1734 u38 38),(R Z5069 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z5291 u127 127),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2634,(R (R (R Z5376 u90 90) u106 106) u114 114),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R u57 (R u53 Z3123 53) 57),(R (R (R Z5768 u106 106) u112 112) u114 114),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u57 Z1242 57),Z3783,(R (R Z7392 u47 47) u110 110),(R u57 Z1242 57)⟩,⟨(R u53 Z1891 53),(R (R Z5153 u106 106) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u65 Z202 65)⟩,⟨(R u65 Z840 65),Z3380,(R (R Z5822 u112 112) u127 127),(R u65 Z840 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z3859,(R Z7557 u110 110),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u57 Z2095 57),(R (R Z5182 u114 114) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u68 Z373 68),(R u53 Z2808 53),(R Z5562 u120 120),(R u68 Z373 68)⟩,⟨Z1023,Z3570,(R (R Z5846 u112 112) u127 127),Z1023⟩,⟨(R u15 Z1569 15),(R (R Z4297 u90 90) u120 120),(R (R Z7837 u47 47) u110 110),(R u15 Z1569 15)⟩,⟨Z2248,(R Z5232 u124 124),Z2248,Z2248⟩⟩,⟨⟨(R u4 Z548 4),(R u57 Z2927 57),(R (R Z5585 u124 124) u127 127),(R u4 Z548 4)⟩,⟨(R (R Z1126 u94 94) u118 118),Z3710,(R Z6943 u47 47),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u4 Z1831 4),(R (R Z5081 u90 90) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R Z5297 u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z2665 u113 113) u123 123),(R (R Z5390 u90 90) u112 112),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u15 Z707 15),(R (R Z3235 u47 47) u64 64),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u15 Z707 15)⟩,⟨Z1291,Z3823,(R (R Z7450 u47 47) u94 94),Z1291⟩,⟨(R u102 Z1963 102),(R Z5166 u114 114),(R u102 Z1963 102),(R u102 Z1963 102)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R u53 Z2729 53),(R (R (R Z5414 u90 90) u120 120) u127 127),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z913 u114 114),Z3422,(R (R Z5827 u114 114) u127 127),(R Z913 u114 114)⟩,⟨Z1469,Z3866,(R (R Z7682 u47 47) u110 110),Z1469⟩,⟨Z2151,(R (R Z5189 u120 120) u127 127),Z2151,Z2151⟩⟩,⟨⟨(R u65 Z415 65),(R u53 Z2820 53),(R (R Z5568 u112 112) u120 120),(R u65 Z415 65)⟩,⟨(R u117 Z1053 117),Z3591,(R (R (R Z5857 u114 114) u120 120) u124 124),(R u117 Z1053 117)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z4551 u103 103) u127 127),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5270 u106 106) u112 112),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R u57 Z3001 57),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u4 Z566 4)⟩,⟨Z1153,Z3738,(R Z7132 u94 94),Z1153⟩,⟨(R u68 Z1848 68),(R Z5105 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2469,(R (R Z5311 u124 124) u127 127),Z2469,Z2469⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z2671,(R (R Z5396 u90 90) u127 127),(R u4 Z158 4)⟩,⟨(R u15 Z713 15),Z3351,(R (R (R Z5778 u106 106) u114 114) u127 127),(R u15 Z713 15)⟩,⟨Z1305,Z3829,(R Z7480 u47 47),Z1305⟩,⟨(R Z2001 u47 47),(R Z5171 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩⟩,⟨⟨(R u15 Z301 15),(R u53 Z2736 53),(R (R Z5539 u103 103) u124 124),(R u15 Z301 15)⟩,⟨Z917,Z3530,(R (R Z5832 u120 120) u124 124),Z917⟩,⟨Z1473,Z3881,(R (R Z7760 u47 47) u94 94),Z1473⟩,⟨(R Z2162 u58 58),(R (R Z5202 u90 90) u114 114),(R Z2162 u58 58),(R Z2162 u58 58)⟩⟩,⟨⟨Z456,Z2878,(R (R Z5573 u114 114) u120 120),Z456⟩,⟨(R u117 Z1067 117),Z3596,(R (R Z5865 u120 120) u127 127),(R u117 Z1067 117)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z4659 u112 112) u120 120),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2318 u47 47),(R (R Z5276 u106 106) u127 127),(R Z2318 u47 47),(R Z2318 u47 47)⟩⟩,⟨⟨Z599,Z3061,(R (R (R Z5747 u103 103) u120 120) u124 124),Z599⟩,⟨Z1177,Z3758,(R (R Z7167 u47 47) u110 110),Z1177⟩,⟨(R u68 Z1859 68),(R Z5114 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z5336 u90 90) u120 120),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2582 u58 58),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u65 Z33 65)⟩,⟨(R u78 Z680 78),(R (R Z3078 u58 58) u64 64),(R (R Z5762 u106 106) u114 114),(R u78 Z680 78)⟩,⟨(R Z1207 u32 32),Z3776,(R Z7304 u47 47),(R Z1207 u32 32)⟩,⟨(R u53 Z1885 53),(R Z5149 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩⟩,⟨⟨(R u68 Z172 68),Z2681,(R (R Z5403 u90 90) u114 114),(R u68 Z172 68)⟩,⟨(R u15 Z765 15),Z3373,(R (R Z5817 u112 112) u114 114),(R u15 Z765 15)⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z3841,(R (R Z7527 u94 94) u110 110),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨(R Z2053 u38 38),(R Z5178 u114 114),(R Z2053 u38 38),(R Z2053 u38 38)⟩⟩,⟨⟨(R u4 Z353 4),(R u53 Z2757 53),(R (R Z5547 u106 106) u120 120),(R u4 Z353 4)⟩,⟨(R u68 Z999 68),Z3563,(R (R (R Z5840 u112 112) u114 114) u124 124),(R u68 Z999 68)⟩,⟨Z1553,Z3886,(R (R Z7812 u47 47) u110 110),Z1553⟩,⟨Z2233,(R Z5228 u112 112),Z2233,Z2233⟩⟩,⟨⟨Z493,(R u57 Z2921 57),(R Z5580 u127 127),Z493⟩,⟨Z1099,Z3691,(R (R Z6878 u47 47) u110 110),Z1099⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5070 u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2349,(R (R Z5292 u112 112) u114 114),Z2349,Z2349⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z2660 u113 113) u123 123),(R (R (R Z5378 u90 90) u106 106) u120 120),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z5769 u106 106) u112 112),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u57 Z1254 57),Z3787,(R Z7408 u47 47),(R u57 Z1254 57)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5154 u106 106) u124 124),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩⟩,⟨⟨(R u65 Z206 65),(R u53 Z2726 53),(R (R Z5408 u90 90) u120 120),(R u65 Z206 65)⟩,⟨(R u65 Z843 65),Z3417,(R Z5823 u114 114),(R u65 Z843 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z3860,(R Z7558 u47 47),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2138,(R Z5183 u120 120),Z2138,Z2138⟩⟩,⟨⟨(R u68 Z379 68),(R u53 Z2809 53),(R Z5563 u124 124),(R u68 Z379 68)⟩,⟨(R u53 Z1027 53),Z3585,(R (R (R Z5849 u112 112) u120 120) u127 127),(R u53 Z1027 53)⟩,⟨(R u15 Z1573 15),(R (R Z4299 u90 90) u120 120),(R (R Z7843 u47 47) u110 110),(R u15 Z1573 15)⟩,⟨Z2254,(R Z5234 u127 127),Z2254,Z2254⟩⟩,⟨⟨(R u4 Z560 4),(R u57 Z2928 57),(R (R (R Z5713 u103 103) u106 106) u120 120),(R u4 Z560 4)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3733,(R Z7005 u110 110),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u4 Z1833 4),(R (R Z5082 u90 90) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R Z5302 u114 114) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2666,(R Z5392 u90 90),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u15 Z708 15),(R Z3237 u47 47),(R (R Z5774 u106 106) u114 114),(R u15 Z708 15)⟩,⟨Z1299,Z3826,(R Z7458 u47 47),Z1299⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5167,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R u53 Z2731 53),(R (R (R Z5416 u90 90) u124 124) u127 127),(R u102 (R u78 Z263 78) 102)⟩,⟨(R (R Z914 u90 90) u114 114),Z3462,(R Z5828 u120 120),(R (R Z914 u90 90) u114 114)⟩,⟨Z1470,Z3868,(R (R Z7701 u92 92) u110 110),Z1470⟩,⟨Z2154,(R (R Z5191 u124 124) u127 127),Z2154,Z2154⟩⟩,⟨⟨(R u65 Z418 65),(R u53 Z2821 53),(R (R Z5569 u112 112) u124 124),(R u65 Z418 65)⟩,⟨(R u117 Z1056 117),Z3593,(R (R (R Z5859 u114 114) u120 120) u127 127),(R u117 Z1056 117)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z4637 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z5271 u106 106) u114 114),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z574 68),(R u57 Z3002 57),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u68 Z574 68)⟩,⟨Z1155,Z3739,(R (R Z7133 u94 94) u110 110),Z1155⟩,⟨(R u68 Z1851 68),(R Z5109 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2472,(R (R Z5330 u90 90) u106 106),Z2472,Z2472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z2677,(R (R (R Z5397 u90 90) u112 112) u114 114),(R u68 Z168 68)⟩,⟨(R u15 Z717 15),Z3352,(R (R Z5779 u106 106) u120 120),(R u15 Z717 15)⟩,⟨(R Z1310 u58 58),Z3830,(R (R Z7483 u47 47) u110 110),(R Z1310 u58 58)⟩,⟨Z2030,(R (R Z5172 u112 112) u114 114),Z2030,Z2030⟩⟩,⟨⟨(R Z328 u79 79),(R u117 Z2745 117),(R (R Z5541 u103 103) u127 127),(R Z328 u79 79)⟩,⟨(R u91 Z961 91),Z3531,(R (R Z5834 u120 120) u127 127),(R u91 Z961 91)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3882,(R (R (R Z7763 u47 47) u94 94) u110 110),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2189,(R (R Z5204 u90 90) u120 120),Z2189,Z2189⟩⟩,⟨⟨(R Z461 u14 14),(R Z2880 u64 64),(R (R Z5574 u114 114) u124 124),(R Z461 u14 14)⟩,⟨Z1076,Z3613,(R (R (R Z5870 u120 120) u124 124) u127 127),Z1076⟩,⟨(R u1 Z1663 1),(R (R Z4725 u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2320,(R Z5286 u114 114),Z2320,Z2320⟩⟩,⟨⟨(R u15 Z615 15),Z3072,(R (R (R Z5751 u103 103) u124 124) u127 127),(R u15 Z615 15)⟩,⟨Z1182,Z3759,(R Z7199 u47 47),Z1182⟩,⟨(R u68 Z1862 68),(R (R Z5138 u103 103) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5337 u90 90) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z2585 u58 58),(R (R (R Z5372 u90 90) u103 103) u127 127),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z683 78),(R u57 (R u53 Z3116 53) 57),(R (R Z5764 u106 106) u120 120),(R u78 Z683 78)⟩,⟨(R u96 Z1210 96),Z3778,(R Z7353 u94 94),(R u96 Z1210 96)⟩,⟨(R u53 Z1887 53),(R (R Z5150 u106 106) u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z5404 u90 90) u114 114) u120 120),(R u68 Z173 68)⟩,⟨(R u15 Z767 15),Z3375,(R (R Z5819 u112 112) u120 120),(R u15 Z767 15)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3854,Z7534,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5179 u114 114) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z361 68),(R u53 Z2760 53),(R (R Z5548 u106 106) u124 124),(R u68 Z361 68)⟩,⟨(R u68 Z1008 68),Z3566,(R (R (R Z5842 u112 112) u114 114) u127 127),(R u68 Z1008 68)⟩,⟨(R u15 Z1567 15),(R (R Z4275 u90 90) u106 106),(R Z7824 u47 47),(R u15 Z1567 15)⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z5229 u114 114),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩⟩,⟨⟨(R Z517 u27 27),(R u57 Z2922 57),(R (R Z5581 u120 120) u124 124),(R Z517 u27 27)⟩,⟨Z1101,Z3692,Z6912,Z1101⟩,⟨Z1799,(R Z5072 u127 127),Z1799,Z1799⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R Z5294 u112 112) u120 120),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z2661 u113 113) u123 123),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z3233 u64 64),(R (R (R Z5770 u106 106) u112 112) u120 120),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1289,Z3801,(R Z7431 u47 47),Z1289⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5156 u106 106) u127 127),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R u53 Z2727 53),(R (R Z5409 u90 90) u124 124),(R u65 Z213 65)⟩,⟨Z864,Z3418,(R (R Z5824 u114 114) u120 120),Z864⟩,⟨(R Z1420 u32 32),Z3861,(R (R Z7561 u47 47) u110 110),(R Z1420 u32 32)⟩,⟨Z2147,(R Z5184 u124 124),Z2147,Z2147⟩⟩,⟨⟨(R u1 Z389 1),(R u53 Z2810 53),(R (R Z5566 u112 112) u114 114),(R u1 Z389 1)⟩,⟨(R u53 Z1032 53),Z3586,(R (R (R Z5851 u112 112) u124 124) u127 127),(R u53 Z1032 53)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z4405 u120 120),(R Z7846 u47 47),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2259,(R (R Z5265 u103 103) u124 124),Z2259,Z2259⟩⟩,⟨⟨(R u4 Z563 4),(R (R u57 Z2929 57) u58 58),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u4 Z563 4)⟩,⟨(R (R Z1128 u94 94) u118 118),Z3735,(R Z7079 u47 47),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u4 Z1834 4),(R (R Z5085 u90 90) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2465,(R Z5303 u120 120),Z2465,Z2465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z2667,(R (R Z5393 u90 90) u120 120),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u15 Z710 15),Z3331,(R (R (R Z5775 u106 106) u114 114) u120 120),(R u15 Z710 15)⟩,⟨Z1300,Z3827,(R Z7465 u47 47),Z1300⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5168 u120 120),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R u53 Z2732 53),(R (R Z5536 u103 103) u114 114),(R u102 (R u78 Z269 78) 102)⟩,⟨(R (R Z915 u90 90) u114 114),Z3465,(R Z5829 u124 124),(R (R Z915 u90 90) u114 114)⟩,⟨Z1471,Z3875,(R (R Z7744 u94 94) u110 110),Z1471⟩,⟨(R Z2157 u58 58),(R (R Z5198 u90 90) u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R u53 Z2822 53),(R (R Z5571 u112 112) u127 127),(R u65 Z424 65)⟩,⟨(R u117 Z1058 117),Z3594,(R (R (R Z5861 u114 114) u124 124) u127 127),(R u117 Z1058 117)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z4639 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2295,(R (R Z5273 u106 106) u120 120),Z2295,Z2295⟩⟩,⟨⟨(R u68 Z577 68),(R u57 Z3010 57),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u68 Z577 68)⟩,⟨Z1158,Z3741,(R Z7164 u47 47),Z1158⟩,⟨(R u68 Z1854 68),(R Z5111 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z5333 u90 90) u112 112),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z2678,(R (R (R Z5399 u90 90) u112 112) u120 120),(R u68 Z169 68)⟩,⟨(R u15 Z722 15),Z3353,(R (R (R Z5783 u106 106) u120 120) u124 124),(R u15 Z722 15)⟩,⟨(R Z1313 u58 58),Z3835,(R Z7486 u47 47),(R Z1313 u58 58)⟩,⟨Z2038,(R (R Z5174 u112 112) u120 120),Z2038,Z2038⟩⟩,⟨⟨(R u4 Z346 4),(R u117 Z2751 117),(R (R Z5544 u106 106) u112 112),(R u4 Z346 4)⟩,⟨(R u4 Z987 4),Z3534,(R (R Z5836 u124 124) u127 127),(R u4 Z987 4)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3883,(R Z7788 u47 47),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2191,(R (R Z5205 u90 90) u124 124),Z2191,Z2191⟩⟩,⟨⟨(R Z462 u14 14),(R Z2881 u64 64),(R (R Z5576 u114 114) u127 127),(R Z462 u14 14)⟩,⟨Z1087,Z3620,(R Z6561 u94 94),Z1087⟩,⟨(R u65 Z1689 65),(R (R Z4727 u124 124) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2321 u47 47),(R Z5288 u120 120),(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨Z619,(R (R Z3073 u58 58) u64 64),(R (R Z5754 u106 106) u112 112),Z619⟩,⟨Z1186,Z3761,(R Z7261 u110 110),Z1186⟩,⟨(R u68 Z1863 68),(R (R Z5145 u103 103) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5339 u90 90) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10890 ok10890)
